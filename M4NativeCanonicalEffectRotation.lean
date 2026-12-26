module
public import M4NativeLocalSupport
public import PlatypusV2.M4ProjectiveEffectLaw

@[expose] public section

/-! Single-site calibration reuses the existing canonical outcome, including
literal active and inactive sector complements and unrelated prior support. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Kronecker
open PlatypusV2.M4Logdet PlatypusV2.M4FiniteDesignPhase PlatypusV2.M4ProjectiveEffectLaw

private theorem canonical_sample_vector (a : Fin 3) :
    sampleVector (0,0,0,0) a = if a=2 then 1 else 0 := by
  fin_cases a <;> norm_num [sampleVector, projectiveVector, radialCoord,
    PlatypusV2.M4FiniteDesign.nodes, phaseVec]

private theorem canonical_sample_intertwine (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : U*Uᴴ=1) (v : Fin 3 → ℂ) (hrow : ∀ a, U 2 a=star (v a)) :
    sampleProjector (0,0,0,0)*U = U * vecMulVec v (star v) := by
  have hcol (a : Fin 3) : (∑ b, U a b * v b) = if a=2 then 1 else 0 := by
    have H := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℂ => X a 2) hU
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, hrow, star_star, Matrix.one_apply] using H
  ext a b
  simp only [sampleProjector, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    canonical_sample_vector]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, hcol]
  by_cases ha : a=2
  · subst a
    simp [ite_mul, hrow]
  · simp [ha]

theorem canonical_effect_pullback (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : U*Uᴴ=1) (hU' : Uᴴ*U=1) (v : Fin 3 → ℂ)
    (hrow : ∀ a, U 2 a=star (v a)) :
    Uᴴ * sampleEffect (0,0,0,0) * U = planeEffect v := by
  have H := canonical_sample_intertwine U hU v hrow
  unfold sampleEffect planeEffect
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, H,
    Matrix.mul_sub, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  rfl

noncomputable def nativeOneSiteRotate {k : ℕ} (s : NativeSectorStates k)
    (j : Fin k) (U : Matrix (Fin 3) (Fin 3) ℂ) : NativeSectorStates k :=
  fun A => if h : j∈A then activeSiteConjugation A ⟨j,h⟩ U (s A) else s A

theorem native_one_site_rotation_exact {k : ℕ} (s : NativeSectorStates k)
    (j : Fin k) (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U*Uᴴ=1)
    (A : Finset (Fin k)) :
    let V := U ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)
    nativeSectorReindexed j A (nativeOneSiteRotate s j U A) =
      V * nativeSectorReindexed j A (s A) * Vᴴ := by
  dsimp only
  by_cases ha : j∈A
  · rw [nativeOneSiteRotate, dite_eq_left ha]
    exact (native_active_sector_filter_covariance j A ha U (s A)).symm
  · rw [nativeOneSiteRotate, dite_eq_right ha]
    change (Matrix.reindex (splitSite j) (splitSite j) (m4NativeEnvironment (embedSector A (s A)))) = _
    rw [native_inactive_site_kronecker j A ha]
    simp only [nativeSectorReindexed, native_inactive_site_kronecker j A ha,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hU]

theorem native_one_site_rotation_valid {k : ℕ} (s : NativeSectorStates k)
    (j : Fin k) (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U*Uᴴ=1) (hU' : Uᴴ*U=1)
    (A : Finset (Fin k)) (hσ : (s A).PosSemidef) :
    (nativeOneSiteRotate s j U A).PosSemidef ∧
      (nativeOneSiteRotate s j U A).trace = (s A).trace := by
  have H := native_one_site_rotation_exact s j U hU A
  dsimp only at H
  have hV : (U ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ))ᴴ *
      (U ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hU', Matrix.one_mul, Matrix.one_kronecker_one]
  refine ⟨nativeSectorReindexed_psd_reflect j A _ (H.symm ▸
    (nativeSectorReindexed_psd j A _ hσ).mul_mul_conjTranspose_same _), ?_⟩
  rw [← nativeSectorReindexed_trace j A (nativeOneSiteRotate s j U A), H,
    Matrix.trace_mul_cycle, hV, Matrix.one_mul, nativeSectorReindexed_trace]

/-- A common physical rotation at j preserves every prior support test at
any distinct site, with no restriction on the sector or tested matrix. -/
theorem native_one_site_rotation_preserves_other {k : ℕ} (s : NativeSectorStates k)
    (i j : Fin k) (hij : i≠j) (U P : Matrix (Fin 3) (Fin 3) ℂ)
    (A : Finset (Fin k))
    (h : localSite i P * m4NativeEnvironment (embedSector A (s A)) = 0) :
    localSite i P * m4NativeEnvironment (embedSector A (nativeOneSiteRotate s j U A)) = 0 := by
  unfold nativeOneSiteRotate
  split
  · rename_i hj
    rw [native_active_filter_common_basis j A hj U (s A)]
    exact localSite_support_preserved hij P U _ h
  · exact h

private theorem native_site_likelihood_trace {k : ℕ}
    (j : Fin k) (A : Finset (Fin k)) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ)
    (hσ : σ.PosSemidef) (L : Matrix (Fin 3 × OtherWords j) (Fin 3 × OtherWords j) ℂ) :
    activeTrace (nativeSectorColumns j A σ) L = (L * nativeSectorReindexed j A σ).trace.re := by
  let W := nativeSectorColumns j A σ
  change (Wᴴ * L * W).trace.re = _
  rw [Matrix.trace_mul_cycle, nativeSectorColumns_gram j A σ hσ, Matrix.trace_mul_comm]

/-- The actual likelihood of the canonical effect on the same-site rotated
native block is exactly the arbitrary physical plane likelihood on the
original block. The identity holds for both active and inactive sectors. -/
theorem nativeSiteZ_rotate_to_canonical {k : ℕ} (s : NativeSectorStates k)
    (j : Fin k) (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U*Uᴴ=1) (hU' : Uᴴ*U=1)
    (v : Fin 3 → ℂ) (hvU : ∀ a, U 2 a=star (v a))
    (A : Finset (Fin k)) (hσ : (s A).PosSemidef) :
    nativeSiteZ j (nativeOneSiteRotate s j U) (0,0,0,0) A =
      activeTrace (nativeSectorColumns j A (s A))
        (planeEffect v ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)) := by
  have hr := (native_one_site_rotation_valid s j U hU hU' A hσ).1
  unfold nativeSiteZ nativeSiteEffect
  rw [native_site_likelihood_trace j A _ hr, native_site_likelihood_trace j A _ hσ,
    native_one_site_rotation_exact s j U hU A]
  let V := U ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)
  let L := sampleEffect (0,0,0,0) ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)
  let X := nativeSectorReindexed j A (s A)
  have hp : Vᴴ*L*V = planeEffect v ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ) := by
    dsimp only [V,L]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      canonical_effect_pullback U hU hU' v hvU]
  change (L * (V*X*Vᴴ)).trace.re = _
  rw [← hp, ← Matrix.mul_assoc L, ← Matrix.mul_assoc L,
    Matrix.trace_mul_comm _ Vᴴ, ← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ]

#print axioms canonical_effect_pullback
#print axioms native_one_site_rotation_exact
#print axioms native_one_site_rotation_valid
#print axioms native_one_site_rotation_preserves_other
#print axioms nativeSiteZ_rotate_to_canonical
end PlatypusV2.M4HalfDamping
