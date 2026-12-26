module
public import M4LiteralKronLikelihood
public import M4SectorEntropyCost
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace PlatypusV2.M4FiniteDesignPhase
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Kronecker
open PlatypusV2.M4Logdet

variable {r d n S : Type*} [Fintype r] [Fintype d] [Fintype n] [Fintype S]

/-- Literal weighted concatenation of sector Gram columns. -/
noncomputable def packedSector (m : S → ℝ) (W : S → Matrix (r × d) n ℂ) :
    Matrix (r × d) (S × n) ℂ :=
  fun i c => W c.1 i c.2 * (Real.sqrt (m c.1) : ℂ)

theorem packed_activeTrace (m : S → ℝ) (W : S → Matrix (r × d) n ℂ)
    (hm : ∀ s, 0 ≤ m s) (L : Matrix (r × d) (r × d) ℂ) :
    activeTrace (packedSector m W) L = ∑ s, m s * activeTrace (W s) L := by
  change (∑ c : S × n, (((packedSector m W)ᴴ * L) * packedSector m W) c c).re =
    ∑ s, m s * (∑ c : n, ((W s)ᴴ * L * W s) c c).re
  have hp (s : S) (c : n) (j : r × d) :
      ((packedSector m W)ᴴ * L) (s,c) j =
        (Real.sqrt (m s) : ℂ) * ((W s)ᴴ * L) c j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, packedSector, star_mul,
      Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, mul_assoc]
  have hdiag (s : S) (c : n) :
      (((packedSector m W)ᴴ * L) * packedSector m W) (s,c) (s,c) =
        (m s : ℂ) * ((W s)ᴴ * L * W s) c c := by
    have hs : (Real.sqrt (m s) : ℂ) * (Real.sqrt (m s) : ℂ) = (m s : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hm s)
    rw [Matrix.mul_apply (M := (packedSector m W)ᴴ * L),
      Matrix.mul_apply (M := (W s)ᴴ * L), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp, ← hs]
    unfold packedSector
    ring
  rw [Fintype.sum_prod_type, Complex.re_sum]
  simp_rw [Complex.re_sum, hdiag, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Finset.mul_sum]

variable [DecidableEq d] [DecidableEq S]

omit [Fintype d] in
private theorem tensor_effect_mean :
    (∑ x : PhysicalSample, sampleWeight x • (sampleEffect x ⊗ₖ (1 : Matrix d d ℂ))) =
      (1 : Matrix (Fin 3 × d) (Fin 3 × d) ℂ) := by
  rw [← Matrix.one_kronecker_one, ← sampleEffect_average]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    ← smul_mul_assoc, Finset.sum_mul]

/-- Literal one-site random-plane step for an arbitrary correlated sector law.
The output branch masses and posteriors are computed from actual Gram traces. -/
theorem actual_one_site_plane_step
    (T : Matrix d d ℂ) (hT : T.PosSemidef) (A : Finset S)
    (m : S → ℝ) (W : S → Matrix (Fin 3 × d) n ℂ)
    (hm : ∀ s, 0 ≤ m s) (hm1 : ∑ s, m s = 1)
    (hW : ∀ s ∈ A, activeTrace (W s) (1 : Matrix (Fin 3 × d) (Fin 3 × d) ℂ) = 1)
    (ha : 0 < ∑ s ∈ A, m s) :
    let a := ∑ s ∈ A, m s
    let G := packedSector (fun s => if s ∈ A then m s else 0) W
    let B := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ T
    let L (x : PhysicalSample) := sampleEffect x ⊗ₖ (1 : Matrix d d ℂ)
    let t (x : PhysicalSample) := activeTrace G (L x) / a
    let p (x : PhysicalSample) := sampleWeight x * t x
    let Z (x : PhysicalSample) (s : S) :=
      if s ∈ A then activeTrace (W s) (L x) else t x
    let m' (x : PhysicalSample) (s : S) := m s * Z x s / t x
    let hB : B.PosSemidef := Matrix.PosSemidef.one.kronecker hT
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
    (∀ s, (∑ x, p x * m' x s) = m s) ∧
    M4Likelihood.H m - filteredEntropy B 1 G hB ≤
      a*(Real.log (3/2)-55/168) +
        ∑ x, p x * (M4Likelihood.H (m' x) -
          effectEntropy B G hB ((t x)⁻¹ • L x)) := by
  dsimp only
  let a := ∑ s ∈ A, m s
  let G := packedSector (fun s => if s ∈ A then m s else 0) W
  let B := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ T
  let L (x : PhysicalSample) := sampleEffect x ⊗ₖ (1 : Matrix d d ℂ)
  let t (x : PhysicalSample) := activeTrace G (L x) / a
  let p (x : PhysicalSample) := sampleWeight x * t x
  let Z (x : PhysicalSample) (s : S) :=
    if s ∈ A then activeTrace (W s) (L x) else t x
  let m' (x : PhysicalSample) (s : S) := m s * Z x s / t x
  let hB : B.PosSemidef := Matrix.PosSemidef.one.kronecker hT
  change (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ (∀ s, (∑ x, p x * m' x s) = m s) ∧
    M4Likelihood.H m - filteredEntropy B 1 G hB ≤ a*(Real.log (3/2)-55/168) +
    ∑ x, p x * (M4Likelihood.H (m' x) - effectEntropy B G hB ((t x)⁻¹ • L x))
  have hpF (F : Matrix (Fin 3 × d) (Fin 3 × d) ℂ) :
      activeTrace G F = ∑ s ∈ A, m s * activeTrace (W s) F := by
    have hF (s : S) : 0 ≤ (if s ∈ A then m s else 0) := by split <;> simp_all
    rw [packed_activeTrace _ _ hF]
    have hFilter : (Finset.univ.filter fun s : S => s ∈ A) = A := by ext; simp
    rw [← hFilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s ∈ A <;> simp [hs]
  have haG : activeTrace G 1 = a := by
    rw [hpF]
    apply Finset.sum_congr rfl
    intro s hs
    rw [hW s hs, mul_one]
  have hLP (x : PhysicalSample) : (L x).PosSemidef :=
    (sampleEffect_psd x).kronecker Matrix.PosSemidef.one
  have hLC (x : PhysicalSample) : Commute (L x) B := by
    show (sampleEffect x ⊗ₖ (1 : Matrix d d ℂ)) * ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ T) =
      ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ T) * (sampleEffect x ⊗ₖ (1 : Matrix d d ℂ))
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have ht (x : PhysicalSample) : 0 ≤ t x :=
    div_nonneg (activeTrace_nonneg G _ (hLP x)) ha.le
  have hLift := likelihood_normalized_filter_jensen B G hB sampleWeight L
    sampleWeight_nonneg (fun x => ⟨hLP x,hLC x⟩) tensor_effect_mean (haG ▸ ha)
  rw [haG] at hLift
  change ((∑ x, p x) = 1) ∧ _ ∧
    (∑ x, p x * effectEntropy B G hB ((t x)⁻¹ • L x)) ≤ filteredEntropy B 1 G hB at hLift
  have hZ (x : PhysicalSample) (s : S) : 0 ≤ Z x s := by
    unfold Z
    split
    · exact activeTrace_nonneg _ _ (hLP x)
    · exact ht x
  have hRow (x : PhysicalSample) : (∑ s, m s * Z x s) = t x := by
    have htMass : (∑ s ∈ A, m s * activeTrace (W s) (L x)) = t x*a :=
      (hpF (L x)).symm.trans (div_mul_cancel₀ _ ha.ne').symm
    have hFilter : (Finset.univ.filter fun s : S => s ∈ A) = A := by ext; simp
    calc
      (∑ s, m s * Z x s) =
          ∑ s, ((if s ∈ A then m s * (activeTrace (W s) (L x)-t x) else 0) + m s*t x) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : s ∈ A <;> simp [Z, hs]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, hFilter]
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hm1, one_mul, htMass]
        change t x * a - a * t x + t x = t x
        ring
  have hCol (s : S) : (∑ x, sampleWeight x * Z x s) = 1 := by
    by_cases hs : s ∈ A
    · simp only [Z, hs, ite_true]
      have H := congrArg (activeTrace (W s)) (tensor_effect_mean (d := d))
      simpa only [map_sum, map_smul, smul_eq_mul, hW s hs, L] using H
    · simpa only [Z, hs, ite_false, p] using hLift.1
  have hCost (s : S) (hs : s ∈ A) :
      (∑ x, sampleWeight x * M4Likelihood.phi (Z x s)) ≤ Real.log (3/2)-55/168 := by
    simpa only [Z, hs, ite_true, L, M4Likelihood.phi, M4FiniteDesign.phi] using
      actual_kron_likelihood_cost (W s) (hW s hs)
  refine ⟨fun x => mul_nonneg (sampleWeight_nonneg x) (ht x), hLift.1, ?_, ?_⟩
  · intro s
    calc
      (∑ x, p x * m' x s) = ∑ x, m s * (sampleWeight x * Z x s) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h0 : t x = 0
        · have hz0 : m s*Z x s = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg
              (fun u _ => mul_nonneg (hm u) (hZ x u))).mp ((hRow x).trans h0) s (Finset.mem_univ s)
          simp only [p, m', h0, mul_zero, zero_mul]
          rw [mul_left_comm, hz0, mul_zero]
        · dsimp only [p, m']
          field_simp
      _ = _ := by rw [← Finset.mul_sum, hCol, mul_one]
  have H := M4Likelihood.active_sector_entropy_loss sampleWeight m Z t A (Real.log (3/2)-55/168)
      sampleWeight_nonneg sampleWeight_total hm hm1 hZ hRow hCol
      (fun x s hs => by simp only [Z, hs, ite_false]) hCost
  change M4Likelihood.H m - (∑ x, p x * M4Likelihood.H (m' x)) ≤
    a*(Real.log (3/2)-55/168) at H
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  linarith [hLift.2.2]

#print axioms packed_activeTrace
#print axioms actual_one_site_plane_step
end PlatypusV2.M4FiniteDesignPhase
