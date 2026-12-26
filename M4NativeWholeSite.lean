module
public import M4NativeSitePosterior

@[expose] public section

/-! Reassemble a positive-likelihood branch as a valid next native M4
sector mixture. The identity is a physical matrix equality at the same site,
not a conditional claim about its entropy. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open PlatypusV2.M4Logdet PlatypusV2.M4FiniteDesignPhase
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

abbrev NativeSectorStates (k : ℕ) := ∀ A : Finset (Fin k), Matrix (ActiveWords A) (ActiveWords A) ℂ

noncomputable def nativeSiteEnvironment {k : ℕ} (j : Fin k) (m : Finset (Fin k) → ℝ)
    (σ : NativeSectorStates k) : Matrix (Fin 3 × OtherWords j) (Fin 3 × OtherWords j) ℂ :=
  Matrix.reindex (splitSite j) (splitSite j) (m4NativeEnvironment (sectorMixture m σ))

theorem nativeSiteEnvironment_sum {k : ℕ} (j : Fin k) (m : Finset (Fin k) → ℝ)
    (σ : NativeSectorStates k) :
    nativeSiteEnvironment j m σ = ∑ A, m A • nativeSectorReindexed j A (σ A) := by
  ext x y
  change m4NativeEnvironment (sectorMixture m σ) (joinSite j x) (joinSite j y) = _
  rw [native_environment_sector_mixture, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro A _
  rw [Matrix.smul_apply]
  congr 1
  change _ = m4NativeEnvironment (embedSector A (σ A)) (joinSite j x) (joinSite j y)
  rw [native_environment_embedded_sector]

noncomputable def nativeSiteEffect {k : ℕ} (j : Fin k) (x : PhysicalSample) :
    Matrix (Fin 3 × OtherWords j) (Fin 3 × OtherWords j) ℂ :=
  sampleEffect x ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)

noncomputable def nativeSiteZ {k : ℕ} (j : Fin k) (σ : NativeSectorStates k)
    (x : PhysicalSample) (A : Finset (Fin k)) : ℝ :=
  activeTrace (nativeSectorColumns j A (σ A)) (nativeSiteEffect j x)

noncomputable def nativeSiteNextMass {k : ℕ} (j : Fin k) (m : Finset (Fin k) → ℝ)
    (σ : NativeSectorStates k) (x : PhysicalSample) (t : ℝ) (A : Finset (Fin k)) : ℝ :=
  m A * (if j∈A then nativeSiteZ j σ x A else t) / t

noncomputable def nativeSiteNextBlocks {k : ℕ} (j : Fin k) (σ : NativeSectorStates k)
    (x : PhysicalSample) : NativeSectorStates k :=
  fun A => if h : j∈A then actualActivePosterior j A h x (σ A) else σ A

theorem native_site_next_blocks_valid {k : ℕ} (j : Fin k) (σ : NativeSectorStates k)
    (x : PhysicalSample) (hσ : ∀ A, (σ A).PosSemidef) (htr : ∀ A, (σ A).trace=1) :
    ∀ A, (nativeSiteNextBlocks j σ x A).PosSemidef ∧
      (nativeSiteNextBlocks j σ x A).trace=1 := by
  intro A
  unfold nativeSiteNextBlocks
  by_cases h : j∈A
  · rw [dite_eq_left h]
    exact actual_active_posterior_psd_trace j A h x _ (hσ A)
  · rw [dite_eq_right h]
    exact ⟨hσ A,htr A⟩

theorem native_site_whole_posterior_eq_filter {k : ℕ} (j : Fin k)
    (m : Finset (Fin k) → ℝ) (hm : ∀ A, 0 ≤ m A) (σ : NativeSectorStates k)
    (hσ : ∀ A, (σ A).PosSemidef) (x : PhysicalSample) (t : ℝ) (ht : 0 < t) :
    let G := packedSector (fun A => if j∈A then m A else 0) (fun A => nativeSectorColumns j A (σ A))
    nativeSiteEnvironment j (nativeSiteNextMass j m σ x t) (nativeSiteNextBlocks j σ x) =
      filteredGram ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ inactiveSiteReference j m σ)
        (CFC.sqrt (t⁻¹ • nativeSiteEffect j x)) G := by
  dsimp only
  let W (A : Finset (Fin k)) := nativeSectorColumns j A (σ A)
  let G := packedSector (fun A => if j∈A then m A else 0) W
  let B := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ inactiveSiteReference j m σ
  let L := nativeSiteEffect j x
  let K := CFC.sqrt (sampleEffect x) ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)
  let X (A : Finset (Fin k)) := nativeSectorReindexed j A (σ A)
  change nativeSiteEnvironment j (nativeSiteNextMass j m σ x t) (nativeSiteNextBlocks j σ x) =
    filteredGram B (CFC.sqrt (t⁻¹ • L)) G
  let U (A : Finset (Fin k)) := if j∈A then m A • X A else 0
  let D (A : Finset (Fin k)) := if j∈A then 0 else m A • X A
  have hB : (∑ A, D A) = B := by
    have H := native_inactive_site_mixture_kronecker j m σ
    change nativeSiteEnvironment j (fun A => if j∈A then 0 else m A) σ = B at H
    rw [nativeSiteEnvironment_sum] at H
    rw [← H]
    apply Finset.sum_congr rfl
    intro A _
    by_cases hj : j∈A <;> simp [D,X,hj]
  have hG : (∑ A, U A) = G*Gᴴ := by
    rw [packedSector_gram_sum _ (fun A => by split <;> simp_all)]
    simp_rw [W, nativeSectorColumns_gram j _ _ (hσ _)]
    apply Finset.sum_congr rfl
    intro A _
    by_cases hj : j∈A <;> simp [U,X,hj]
  have hA (A : Finset (Fin k)) :
      nativeSiteNextMass j m σ x t A * 1 = nativeSiteNextMass j m σ x t A := mul_one _
  have hStep (A : Finset (Fin k)) :
      nativeSiteNextMass j m σ x t A • nativeSectorReindexed j A (nativeSiteNextBlocks j σ x A) =
      D A + t⁻¹ • (K * U A * Kᴴ) := by
    by_cases hj : j∈A
    · have H := weighted_actual_active_posterior j A hj x (σ A) (hσ A) (m A) t
      dsimp only at H
      rw [actual_active_filtered_trace j A hj x _ (hσ A)] at H
      change (m A*nativeSiteZ j σ x A/t) • nativeSectorReindexed j A (actualActivePosterior j A hj x (σ A)) =
        (m A/t) • nativeSectorReindexed j A (actualActiveFiltered j A hj x (σ A)) at H
      have hRaw : nativeSectorReindexed j A (actualActiveFiltered j A hj x (σ A)) =
          K * X A * Kᴴ :=
        (native_active_sector_filter_covariance j A hj (CFC.sqrt (sampleEffect x)) (σ A)).symm
      rw [hRaw] at H
      simp only [nativeSiteNextMass, nativeSiteNextBlocks, hj, ite_true, dite_eq_left, D, U, zero_add,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [H]
      congr 1
      ring
    · simp [nativeSiteNextMass, nativeSiteNextBlocks, D,U,X,hj, mul_div_cancel_right₀ _ ht.ne']
  have hL : L.PosSemidef := (sampleEffect_psd x).kronecker Matrix.PosSemidef.one
  have hK : CFC.sqrt L = K := sqrt_sector_effect _ (sampleEffect_psd x)
  have hS : CFC.sqrt (t⁻¹ • L) = Real.sqrt (t⁻¹) • K := by
    have hP := (CFC.sqrt_nonneg L).posSemidef.smul (Real.sqrt_nonneg t⁻¹)
    rw [← hK]
    apply CFC.sqrt_unique _ hP.nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (inv_nonneg.mpr ht.le),
      CFC.sqrt_mul_sqrt_self L hL.nonneg]
  rw [nativeSiteEnvironment_sum]
  simp_rw [hStep]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hB, hG]
  unfold filteredGram
  rw [hS, Matrix.smul_mul, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt (inv_nonneg.mpr ht.le), Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc (K*G) Gᴴ Kᴴ, Matrix.mul_assoc K G Gᴴ]

#print axioms native_site_next_blocks_valid
#print axioms native_site_whole_posterior_eq_filter
end PlatypusV2.M4HalfDamping
