module
public import M4NativeLocalSupport

@[expose] public section

namespace PlatypusV2.M4HalfDamping
open Matrix
open PlatypusV2.M4FiniteDesignPhase
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

/-- Passing the actual common native environment plane test forces zero
diagonal block in the excluded one-dimensional active input direction.
This closes the direction from physical terminal support to the conditional
common-isometry adapter, independent of arbitrary inactive resets. -/
theorem native_support_implies_active_projection_zero {k : ℕ} (j : Fin k)
    (A : Finset (Fin k)) (hj : j∈A) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ)
    (x : PhysicalSample) (h : nativePosteriorTest A σ j x) :
    activeSiteConjugation A ⟨j,hj⟩ (sampleProjector x) σ = 0 := by
  let D := activeSiteConjugation A ⟨j,hj⟩ (sampleProjector x) σ
  have H := native_active_filter_common_basis j A hj (sampleProjector x) σ
  change localSite j (sampleProjector x) * m4NativeEnvironment (embedSector A σ) = 0 at h
  rw [h, Matrix.zero_mul] at H
  have hZ : nativeSectorReindexed j A D = 0 := by
    unfold nativeSectorReindexed
    change Matrix.reindex (splitSite j) (splitSite j) (m4NativeEnvironment (embedSector A
      (activeSiteConjugation A ⟨j,hj⟩ (sampleProjector x) σ))) = 0
    rw [H, Matrix.reindex_apply]
    rfl
  have hE : (nativeSectorReindexed j A D).PosSemidef := hZ.symm ▸ Matrix.PosSemidef.zero
  have hp : D.PosSemidef := nativeSectorReindexed_psd_reflect j A D hE
  apply hp.trace_eq_zero_iff.mp
  rw [← nativeSectorReindexed_trace j A D, hZ, Matrix.trace_zero]


/-- Entrywise left annihilation on the native active input, before invoking
any positivity or spectral calculus. Inactive coordinates are evaluated
at a single common diagonal word, whose reset scalar is nonzero. -/
theorem native_support_implies_active_left_zero {k : ℕ} (j : Fin k)
    (A : Finset (Fin k)) (hj : j∈A) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ)
    (x : PhysicalSample) (h : nativePosteriorTest A σ j x)
    (u v : ActiveWords A) :
    (∑ a : Fin 3, sampleProjector x (u ⟨j,hj⟩) a *
        σ (Function.update u ⟨j,hj⟩ a) v) = 0 := by
  classical
  let K := sampleProjector x
  let E := Matrix.reindexRingEquiv ℂ (splitSite j)
  let R := E (m4NativeEnvironment (embedSector A σ))
  have H := congrArg E h
  change E (localSite j K * m4NativeEnvironment (embedSector A σ)) = E 0 at H
  rw [map_mul, map_zero] at H
  have hK : E (localSite j K) = K ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ) :=
    reindex_localSite j K
  rw [hK] at H
  let U : OtherWords j := fun i => if hi : i.val ∈ A then u ⟨i.val,hi⟩ else 0
  let V : OtherWords j := fun i => if hi : i.val ∈ A then v ⟨i.val,hi⟩ else 0
  let r : ℂ := ∏ i : Fin k, if i ∈ A then 1 else 1/3
  have hr : r ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split <;> norm_num
  have Hu (a : Fin 3) :
      restrictWord A (joinSite j (a,U)) = Function.update u ⟨j,hj⟩ a := by
    funext i
    by_cases hi : i.val=j
    · have hi' : i = ⟨j,hj⟩ := Subtype.ext hi
      subst i
      simp [restrictWord,joinSite]
    · have hi' : i ≠ ⟨j,hj⟩ := fun hh => hi (congrArg Subtype.val hh)
      simp [restrictWord,joinSite,U,hi,hi',i.property]
  have Hv : restrictWord A (joinSite j (v ⟨j,hj⟩,V)) = v := by
    funext i
    by_cases hi : i.val=j
    · have hi' : i = ⟨j,hj⟩ := Subtype.ext hi
      subst i
      simp [restrictWord,joinSite]
    · simp [restrictWord,joinSite,V,hi,i.property]
  have Hr (a : Fin 3) :
      sectorResetFactor A (joinSite j (a,U)) (joinSite j (v ⟨j,hj⟩,V)) = r := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i∈A
    · simp [hi]
    · have hij : i ≠ j := fun he => hi (he.symm ▸ hj)
      simp [hi,hij,joinSite,U,V]
  have HE (a : Fin 3) :
      R (a,U) (v ⟨j,hj⟩,V) = σ (Function.update u ⟨j,hj⟩ a) v * r := by
    change m4NativeEnvironment (embedSector A σ) (joinSite j (a,U))
      (joinSite j (v ⟨j,hj⟩,V)) = _
    rw [native_environment_embedded_sector, Hu, Hv, Hr]
  have H' := congrArg
    (fun X : Matrix (Fin 3 × OtherWords j) (Fin 3 × OtherWords j) ℂ =>
      X (u ⟨j,hj⟩,U) (v ⟨j,hj⟩,V)) H
  change ((K ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)) * R)
    (u ⟨j,hj⟩,U) (v ⟨j,hj⟩,V) = 0 at H'
  have HH :
      ((K ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)) * R)
        (u ⟨j,hj⟩,U) (v ⟨j,hj⟩,V) =
      (∑ a : Fin 3, K (u ⟨j,hj⟩) a * σ (Function.update u ⟨j,hj⟩ a) v) * r := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
    simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, HE, ← mul_assoc]
    rw [Finset.sum_mul]
  rw [HH] at H'
  exact (mul_eq_zero.mp H').resolve_right hr

#print axioms native_support_implies_active_projection_zero
#print axioms native_support_implies_active_left_zero

end PlatypusV2.M4HalfDamping
