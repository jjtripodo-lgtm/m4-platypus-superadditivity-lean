module
public import M4NativeWholeSite
public import PlatypusV2.M4NativeReceiverPinchEntropy

@[expose] public section

/-! Literal native one-site coherent-information recurrence. Entropy is
invariant under the actual site/complement reindexing; the per-sector
receiver reset charge is linear and preserved by the verified martingale. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open PlatypusV2.M4Logdet PlatypusV2.M4FiniteDesignPhase
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

private theorem physicalEntropy_roots {N : Type*} [Fintype N] [DecidableEq N]
    (X : Matrix N N ℂ) (hX : X.PosSemidef) :
    spectralEntropy X hX = (X.charpoly.roots.map (fun z => Real.negMulLog z.re)).sum := by
  rw [hX.isHermitian.roots_charpoly_eq_eigenvalues]
  simp only [spectralEntropy, Finset.sum, Multiset.map_map, Function.comp_def]
  rfl

theorem physicalEntropy_reindex {N P : Type*} [Fintype N] [DecidableEq N]
    [Fintype P] [DecidableEq P] (e : N ≃ P) (X : Matrix N N ℂ)
    (hX : X.PosSemidef) (hY : (Matrix.reindex e e X).PosSemidef) :
    spectralEntropy (Matrix.reindex e e X) hY = spectralEntropy X hX := by
  rw [physicalEntropy_roots, physicalEntropy_roots, Matrix.charpoly_reindex]

theorem nativeMixture_psd {k : ℕ} (m : Finset (Fin k) → ℝ) (hm : ∀ A, 0 ≤ m A)
    (σ : NativeSectorStates k) (hσ : ∀ A, (σ A).PosSemidef) : (sectorMixture m σ).PosSemidef := by
  unfold sectorMixture
  exact (Finset.sum_nonneg (fun A _ => ((embedSector_psd A _ (hσ A)).smul (hm A)).nonneg)).posSemidef

noncomputable def nativeSectorObjective {k : ℕ} (m : Finset (Fin k) → ℝ) (hm : ∀ A, 0 ≤ m A)
    (σ : NativeSectorStates k) (hσ : ∀ A, (σ A).PosSemidef) : ℝ :=
  M4Likelihood.H m + (∑ A, m A*((numResets A : ℝ)*Real.log 3)) -
    spectralEntropy (m4NativeEnvironment (sectorMixture m σ))
      (native_environment_psd _ (nativeMixture_psd m hm σ hσ))

noncomputable def nativeSiteActiveMass {k : ℕ} (j : Fin k) (m : Finset (Fin k) → ℝ) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin k) => j∈A), m A

noncomputable def nativeSitePacked {k : ℕ} (j : Fin k) (m : Finset (Fin k) → ℝ)
    (σ : NativeSectorStates k) :
    Matrix (Fin 3 × OtherWords j) (Finset (Fin k) × (Fin 3 × OtherWords j)) ℂ :=
  packedSector (fun A => if j∈A then m A else 0) (fun A => nativeSectorColumns j A (σ A))

noncomputable def nativeSiteTick {k : ℕ} (j : Fin k) (m : Finset (Fin k) → ℝ)
    (σ : NativeSectorStates k) (x : PhysicalSample) : ℝ :=
  activeTrace (nativeSitePacked j m σ) (nativeSiteEffect j x) / nativeSiteActiveMass j m

theorem nativeSiteTick_nonneg {k : ℕ} (j : Fin k) (m : Finset (Fin k) → ℝ)
    (hm : ∀ A, 0 ≤ m A) (σ : NativeSectorStates k) (x : PhysicalSample) :
    0 ≤ nativeSiteTick j m σ x :=
  div_nonneg (activeTrace_nonneg _ _ ((sampleEffect_psd x).kronecker Matrix.PosSemidef.one))
    (Finset.sum_nonneg fun A _ => hm A)

theorem nativeSiteNextMass_nonneg {k : ℕ} (j : Fin k) (m : Finset (Fin k) → ℝ)
    (hm : ∀ A, 0 ≤ m A) (σ : NativeSectorStates k) (x : PhysicalSample) (t : ℝ)
    (ht : 0 ≤ t) (A : Finset (Fin k)) : 0 ≤ nativeSiteNextMass j m σ x t A := by
  apply div_nonneg (mul_nonneg (hm A) _) ht
  split
  · exact activeTrace_nonneg _ _ ((sampleEffect_psd x).kronecker Matrix.PosSemidef.one)
  · exact ht

theorem nativeSiteNextMass_normalized {k : ℕ} (j : Fin k) (m : Finset (Fin k) → ℝ)
    (hm : ∀ A, 0 ≤ m A) (hm1 : ∑ A, m A = 1) (σ : NativeSectorStates k)
    (x : PhysicalSample) (ht : 0 < nativeSiteTick j m σ x) :
    (∑ A, nativeSiteNextMass j m σ x (nativeSiteTick j m σ x) A)=1 := by
  let A : Finset (Finset (Fin k)) := Finset.univ.filter (fun A => j∈A)
  let t := nativeSiteTick j m σ x
  let a := nativeSiteActiveMass j m
  have ha : 0 < a := (div_pos_iff.mp ht).resolve_right
    (fun h => (not_lt_of_ge (activeTrace_nonneg _ _ ((sampleEffect_psd x).kronecker Matrix.PosSemidef.one))) h.1)
    |>.2
  have haT : (∑ B ∈ A, m B * nativeSiteZ j σ x B) = t*a := by
    rw [show t*a = activeTrace (nativeSitePacked j m σ) (nativeSiteEffect j x)
      from div_mul_cancel₀ _ ha.ne', nativeSitePacked,
      packed_activeTrace _ _ (fun B => by split <;> simp_all)]
    unfold A
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro B _
    by_cases hi : j∈B <;> simp [hi,nativeSiteZ]
  unfold nativeSiteNextMass
  rw [← Finset.sum_div]
  apply (div_eq_iff ht.ne').mpr
  rw [one_mul]
  calc
    _ = ∑ B, ((if j∈B then m B*(nativeSiteZ j σ x B-t) else 0)+m B*t) := by
      apply Finset.sum_congr rfl
      intro B _
      by_cases hi : j∈B <;> simp [hi,t]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hm1, one_mul]
      change (∑ B ∈ A, m B * nativeSiteZ j σ x B) - a*t + t = t
      rw [haT]
      ring

private theorem objective_entropy_congr {N : Type*} [Fintype N] [DecidableEq N]
    (U V : Matrix N N ℂ) (hU : U.PosSemidef) (hV : V.PosSemidef) (H : U=V) :
    spectralEntropy U hU = spectralEntropy V hV := by subst V; rfl

private theorem nativeFiltered_spectral_entropy {k : ℕ} (j : Fin k) (m : Finset (Fin k) → ℝ)
    (σ : NativeSectorStates k) (x : PhysicalSample) (t : ℝ) (ht : 0 < t)
    (hm : ∀ A, 0 ≤ m A) (hσ : ∀ A, (σ A).PosSemidef) (htr : ∀ A, (σ A).trace=1) :
    let m' := nativeSiteNextMass j m σ x t
    let σ' := nativeSiteNextBlocks j σ x
    effectEntropy ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ inactiveSiteReference j m σ)
      (nativeSitePacked j m σ) (Matrix.PosSemidef.one.kronecker (inactiveSiteReference_psd j m hm σ hσ))
      (t⁻¹ • nativeSiteEffect j x) =
    spectralEntropy (m4NativeEnvironment (sectorMixture m' σ'))
      (native_environment_psd _ (nativeMixture_psd m' (nativeSiteNextMass_nonneg j m hm σ x t ht.le)
        σ' (fun A => (native_site_next_blocks_valid j σ x hσ htr A).1))) := by
  dsimp only
  let m' := nativeSiteNextMass j m σ x t
  let σ' := nativeSiteNextBlocks j σ x
  have hP := native_environment_psd _ (nativeMixture_psd m'
    (nativeSiteNextMass_nonneg j m hm σ x t ht.le) σ'
    (fun A => (native_site_next_blocks_valid j σ x hσ htr A).1))
  have H := native_site_whole_posterior_eq_filter j m hm σ hσ x t ht
  let B := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ inactiveSiteReference j m σ
  let G := nativeSitePacked j m σ
  let F := CFC.sqrt (t⁻¹ • nativeSiteEffect j x)
  let hB : B.PosSemidef := Matrix.PosSemidef.one.kronecker (inactiveSiteReference_psd j m hm σ hσ)
  change nativeSiteEnvironment j m' σ' = filteredGram B F G at H
  change spectralEntropy (filteredGram B F G) (filteredGram_psd B F G hB) =
    spectralEntropy (m4NativeEnvironment (sectorMixture m' σ')) hP
  exact (objective_entropy_congr _ _ _ (hP.submatrix (splitSite j).symm) H.symm).trans
    (physicalEntropy_reindex (splitSite j) _ hP _)

/-- Literal native one-site coherent-information recurrence at a nonzero
active mass. Every positive-probability branch is again an admissible state;
the branch distribution and sector marginals are preserved exactly. -/
theorem native_one_site_objective_step {k : ℕ} (j : Fin k)
    (m : Finset (Fin k) → ℝ) (hm : ∀ A, 0 ≤ m A) (hm1 : ∑ A, m A=1)
    (σ : NativeSectorStates k) (hσ : ∀ A, (σ A).PosSemidef)
    (htr : ∀ A, (σ A).trace=1) (ha : 0 < nativeSiteActiveMass j m) :
    let t (x : PhysicalSample) := nativeSiteTick j m σ x
    let p (x : PhysicalSample) := sampleWeight x*t x
    let m' (x : PhysicalSample) := nativeSiteNextMass j m σ x (t x)
    let σ' (x : PhysicalSample) := nativeSiteNextBlocks j σ x
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
    (∀ x, 0 < p x → (∑ A, m' x A)=1) ∧
    (∀ A, (∑ x, p x*m' x A)=m A) ∧
    nativeSectorObjective m hm σ hσ ≤ nativeSiteActiveMass j m*(Real.log (3/2)-55/168) +
      ∑ x, p x * nativeSectorObjective (m' x)
        (nativeSiteNextMass_nonneg j m hm σ x (t x) (nativeSiteTick_nonneg j m hm σ x))
        (σ' x) (fun A => (native_site_next_blocks_valid j σ x hσ htr A).1) := by
  dsimp only
  let t (x : PhysicalSample) := nativeSiteTick j m σ x
  let p (x : PhysicalSample) := sampleWeight x*t x
  let m' (x : PhysicalSample) := nativeSiteNextMass j m σ x (t x)
  let σ' (x : PhysicalSample) := nativeSiteNextBlocks j σ x
  let A : Finset (Finset (Fin k)) := Finset.univ.filter (fun A => j∈A)
  let a := nativeSiteActiveMass j m
  let G := nativeSitePacked j m σ
  let B := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ inactiveSiteReference j m σ
  let hB : B.PosSemidef := Matrix.PosSemidef.one.kronecker (inactiveSiteReference_psd j m hm σ hσ)
  let lin (m : Finset (Fin k) → ℝ) := ∑ A, m A*((numResets A : ℝ)*Real.log 3)
  have HT := actual_one_site_plane_step (inactiveSiteReference j m σ)
    (inactiveSiteReference_psd j m hm σ hσ) A m (fun S => nativeSectorColumns j S (σ S))
    hm hm1 (fun S _ => nativeSectorColumns_activeTrace_one j S _ (hσ S) (htr S)) ha
  -- Translate both inactive-sector tests to membership of the selected digit.
  have hA (S : Finset (Fin k)) : S∈A ↔ j∈S := by simp [A]
  simp_rw [hA] at HT
  change (∀ x, 0 ≤ p x) ∧ (∑ x, p x=1) ∧ (∀ S, (∑ x, p x * m' x S)=m S) ∧
    M4Likelihood.H m - filteredEntropy B 1 G hB ≤ a*(Real.log (3/2)-55/168) +
      ∑ x, p x * (M4Likelihood.H (m' x) -
       effectEntropy B G hB ((t x)⁻¹ • nativeSiteEffect j x)) at HT
  obtain ⟨hp,hp1,hmart,HT⟩ := HT
  have hPos (x : PhysicalSample) (hx : 0 < p x) : 0 < t x := by
    by_contra h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sampleWeight_nonneg x)
      (le_of_not_gt h))) hx
  refine ⟨hp,hp1,fun x hx => nativeSiteNextMass_normalized j m hm hm1 σ x (hPos x hx),hmart,?_⟩
  have hlin : (∑ x, p x * lin (m' x)) = lin m := by
    unfold lin
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hmart]
  have hOrig : nativeSiteEnvironment j m σ = filteredGram B 1 G := by
    have H := native_site_gram_identification j m hm σ hσ
    change nativeSiteEnvironment j m σ = B + G*Gᴴ at H
    simpa only [filteredGram, Matrix.one_mul] using H
  have hO : filteredEntropy B 1 G hB =
      spectralEntropy (m4NativeEnvironment (sectorMixture m σ))
        (native_environment_psd _ (nativeMixture_psd m hm σ hσ)) := by
    let hP := native_environment_psd _ (nativeMixture_psd m hm σ hσ)
    change spectralEntropy (filteredGram B 1 G) (filteredGram_psd B 1 G hB) =
      spectralEntropy (m4NativeEnvironment (sectorMixture m σ)) hP
    exact (objective_entropy_congr _ _ _ (hP.submatrix (splitSite j).symm) hOrig.symm).trans
      (physicalEntropy_reindex (splitSite j) _ hP _)
  rw [hO] at HT
  have hSame :
      (∑ x, p x * (M4Likelihood.H (m' x) -
        effectEntropy B G hB ((t x)⁻¹ • nativeSiteEffect j x))) =
        (∑ x, p x * nativeSectorObjective (m' x)
          (nativeSiteNextMass_nonneg j m hm σ x (t x) (nativeSiteTick_nonneg j m hm σ x))
          (σ' x) (fun A => (native_site_next_blocks_valid j σ x hσ htr A).1)) -
        ∑ x, p x * lin (m' x) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h0 : p x=0
    · simp only [h0, zero_mul, sub_zero]
    have hP := hPos x (lt_of_le_of_ne (hp x) (Ne.symm h0))
    rw [nativeFiltered_spectral_entropy j m σ x (t x) hP hm hσ htr]
    unfold nativeSectorObjective lin
    ring
  rw [hSame, hlin] at HT
  change M4Likelihood.H m + lin m - spectralEntropy (m4NativeEnvironment (sectorMixture m σ)) _ ≤
    a*(Real.log (3/2)-55/168) + ∑ x, p x * nativeSectorObjective (m' x)
      (nativeSiteNextMass_nonneg j m hm σ x (t x) (nativeSiteTick_nonneg j m hm σ x))
      (σ' x) (fun A => (native_site_next_blocks_valid j σ x hσ htr A).1)
  linarith only [HT]

#print axioms physicalEntropy_reindex
#print axioms nativeSiteNextMass_normalized
#print axioms native_one_site_objective_step
end PlatypusV2.M4HalfDamping
