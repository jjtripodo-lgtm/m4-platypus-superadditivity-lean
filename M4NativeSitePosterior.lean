module
public import PlatypusV2.M4NativeActiveFilter
public import M4NativeSiteGram
public import M4PosteriorRecomposition

@[expose] public section

/-! Actual native active-sector posterior states and ambient Gram agreement.
The positive survival trace is computed from the physical design effect,
not an independent probability parameter. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open PlatypusV2.M4Logdet PlatypusV2.M4FiniteDesignPhase
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

def extendActiveWord {k : ℕ} (A : Finset (Fin k)) (x : ActiveWords A) :
    EnvironmentWords k := fun i => if h : i∈A then x ⟨i,h⟩ else 0

theorem restrict_extend_active {k : ℕ} (A : Finset (Fin k)) (x : ActiveWords A) :
    restrictWord A (extendActiveWord A x) = x := by
  funext i
  simp [restrictWord, extendActiveWord, i.property]

noncomputable def allResetScale {k : ℕ} (A : Finset (Fin k)) : ℝ :=
  ∏ i : Fin k, if i∈A then 1 else 1/3

theorem allResetScale_pos {k : ℕ} (A : Finset (Fin k)) : 0 < allResetScale A := by
  apply Finset.prod_pos
  intro i _
  split <;> norm_num

theorem nativeSectorReindexed_psd_reflect {k : ℕ} (j : Fin k) (A : Finset (Fin k))
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ)
    (h : (nativeSectorReindexed j A σ).PosSemidef) : σ.PosSemidef := by
  let e (x : ActiveWords A) := splitSite j (extendActiveWord A x)
  have hSub : (nativeSectorReindexed j A σ).submatrix e e = allResetScale A • σ := by
    ext x y
    change m4NativeEnvironment (embedSector A σ)
      ((splitSite j).symm (splitSite j (extendActiveWord A x)))
      ((splitSite j).symm (splitSite j (extendActiveWord A y))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, native_environment_embedded_sector,
      restrict_extend_active, restrict_extend_active, Matrix.smul_apply, Complex.real_smul, mul_comm]
    congr 1
    unfold sectorResetFactor allResetScale
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i∈A <;> norm_num [hi, extendActiveWord]
  have q := h.submatrix e
  rw [hSub] at q
  have q' := q.smul (inv_nonneg.mpr (allResetScale_pos A).le)
  rw [smul_smul, inv_mul_cancel₀ (allResetScale_pos A).ne', one_smul] at q'
  exact q'

noncomputable def actualActiveFiltered {k : ℕ} (j : Fin k) (A : Finset (Fin k)) (hj : j∈A)
    (x : PhysicalSample) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    Matrix (ActiveWords A) (ActiveWords A) ℂ :=
  activeSiteConjugation A ⟨j,hj⟩ (CFC.sqrt (sampleEffect x)) σ

theorem actual_active_filtered_psd {k : ℕ} (j : Fin k) (A : Finset (Fin k)) (hj : j∈A)
    (x : PhysicalSample) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) (hσ : σ.PosSemidef) :
    (actualActiveFiltered j A hj x σ).PosSemidef := by
  let K := CFC.sqrt (sampleEffect x) ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)
  have H : nativeSectorReindexed j A (actualActiveFiltered j A hj x σ) =
      K * nativeSectorReindexed j A σ * Kᴴ :=
    (native_active_sector_filter_covariance j A hj (CFC.sqrt (sampleEffect x)) σ).symm
  apply nativeSectorReindexed_psd_reflect j A
  rw [H]
  exact (nativeSectorReindexed_psd j A σ hσ).mul_mul_conjTranspose_same _

theorem actual_active_filtered_trace {k : ℕ} (j : Fin k) (A : Finset (Fin k)) (hj : j∈A)
    (x : PhysicalSample) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) (hσ : σ.PosSemidef) :
    (actualActiveFiltered j A hj x σ).trace.re =
      activeTrace (nativeSectorColumns j A σ)
        (sampleEffect x ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)) := by
  let L := sampleEffect x ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)
  let W := nativeSectorColumns j A σ
  let K := CFC.sqrt (sampleEffect x) ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)
  have hL : L.PosSemidef := (sampleEffect_psd x).kronecker Matrix.PosSemidef.one
  have hK : CFC.sqrt L = K := sqrt_sector_effect _ (sampleEffect_psd x)
  have hW : W*Wᴴ = nativeSectorReindexed j A σ := nativeSectorColumns_gram j A σ hσ
  have heq : nativeSectorReindexed j A (actualActiveFiltered j A hj x σ) =
      K * nativeSectorReindexed j A σ * Kᴴ :=
    (native_active_sector_filter_covariance j A hj (CFC.sqrt (sampleEffect x)) σ).symm
  have H := (activeTrace_sqrt_columns W L hL)
  rw [hK] at H
  change (actualActiveFiltered j A hj x σ).trace.re = activeTrace W L
  rw [← H, ← nativeSectorReindexed_trace j A (actualActiveFiltered j A hj x σ), heq]
  change (K * nativeSectorReindexed j A σ * Kᴴ).trace.re =
    (((K*W)ᴴ) * (1 : Matrix (Fin 3 × OtherWords j) (Fin 3 × OtherWords j) ℂ) * (K*W)).trace.re
  rw [Matrix.mul_one, Matrix.trace_mul_comm (K*W)ᴴ (K*W), Matrix.conjTranspose_mul,
     ← Matrix.mul_assoc (K*W) Wᴴ Kᴴ, Matrix.mul_assoc K W Wᴴ, hW]

/-- Physical normalized active posterior (zero branches take any fixed density). -/
noncomputable def actualActivePosterior {k : ℕ} (j : Fin k) (A : Finset (Fin k)) (hj : j∈A)
    (x : PhysicalSample) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    Matrix (ActiveWords A) (ActiveWords A) ℂ :=
  let z := (actualActiveFiltered j A hj x σ).trace.re
  if z=0 then referenceSectorState A else z⁻¹ • actualActiveFiltered j A hj x σ

theorem actual_active_posterior_psd_trace {k : ℕ} (j : Fin k) (A : Finset (Fin k)) (hj : j∈A)
    (x : PhysicalSample) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) (hσ : σ.PosSemidef) :
    (actualActivePosterior j A hj x σ).PosSemidef ∧
      (actualActivePosterior j A hj x σ).trace=1 := by
  let R := actualActiveFiltered j A hj x σ
  have hR : R.PosSemidef := actual_active_filtered_psd j A hj x σ hσ
  have hz : 0 ≤ R.trace.re := hR.trace_nonneg.1
  have ht : R.trace = (R.trace.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im, Complex.zero_im] using hR.trace_nonneg.2.symm
  unfold actualActivePosterior
  change (if R.trace.re=0 then referenceSectorState A else R.trace.re⁻¹ • R).PosSemidef ∧
    (if R.trace.re=0 then referenceSectorState A else R.trace.re⁻¹ • R).trace=1
  by_cases h0 : R.trace.re=0
  · rw [ite_eq_left h0]
    refine ⟨?_,?_⟩
    · apply Matrix.posSemidef_diagonal_iff.mpr
      intro i
      by_cases hi : i=(fun _ => 0) <;> simp [hi]
    · simp [referenceSectorState, Matrix.trace_diagonal, Finset.sum_ite_eq']
  · rw [ite_eq_right h0]
    refine ⟨hR.smul (inv_nonneg.mpr hz),?_⟩
    rw [Matrix.trace_smul, Complex.real_smul, ht, ← Complex.ofReal_mul, Complex.ofReal_re,
      inv_mul_cancel₀ h0, Complex.ofReal_one]

theorem nativeSectorReindexed_smul {k : ℕ} (j : Fin k) (A : Finset (Fin k))
    (a : ℝ) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    nativeSectorReindexed j A (a • σ) = a • nativeSectorReindexed j A σ := by
  ext u v
  change m4NativeEnvironment (embedSector A (a • σ)) (joinSite j u) (joinSite j v) =
    a • m4NativeEnvironment (embedSector A σ) (joinSite j u) (joinSite j v)
  rw [native_environment_embedded_sector, native_environment_embedded_sector, Matrix.smul_apply,
     smul_mul_assoc]

/-- A normalized next physical sector decomposes into its exact weighted
unnormalized local-filter contribution; at zero likelihood both sides vanish.
In particular no state is invented to represent a positive posterior branch. -/
theorem weighted_actual_active_posterior {k : ℕ} (j : Fin k) (A : Finset (Fin k)) (hj : j∈A)
    (x : PhysicalSample) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) (hσ : σ.PosSemidef)
    (m t : ℝ) :
    let z := (actualActiveFiltered j A hj x σ).trace.re
    (m*z/t) • nativeSectorReindexed j A (actualActivePosterior j A hj x σ) =
      (m/t) • nativeSectorReindexed j A (actualActiveFiltered j A hj x σ) := by
  dsimp only
  let R := actualActiveFiltered j A hj x σ
  let z := R.trace.re
  have hR : R.PosSemidef := actual_active_filtered_psd j A hj x σ hσ
  change (m*z/t) • nativeSectorReindexed j A (actualActivePosterior j A hj x σ) =
    (m/t) • nativeSectorReindexed j A R
  by_cases hz : z=0
  · have hzR : R.trace=0 := Complex.ext hz hR.trace_nonneg.2.symm
    have h0 := hR.trace_eq_zero_iff.mp hzR
    have hEnv : nativeSectorReindexed j A R = 0 := by
      rw [h0]
      simpa only [zero_smul] using
        (nativeSectorReindexed_smul j A 0 (0 : Matrix (ActiveWords A) (ActiveWords A) ℂ))
    simp only [hz, mul_zero, zero_div, zero_smul, hEnv, smul_zero]
  · unfold actualActivePosterior
    change (m*z/t) • nativeSectorReindexed j A (if z=0 then referenceSectorState A else z⁻¹ • R) = _
    rw [ite_eq_right hz, nativeSectorReindexed_smul, smul_smul]
    congr 1
    rw [div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ hz, mul_one]

#print axioms weighted_actual_active_posterior
#print axioms nativeSectorReindexed_psd_reflect
#print axioms actual_active_filtered_trace
#print axioms actual_active_posterior_psd_trace
end PlatypusV2.M4HalfDamping
