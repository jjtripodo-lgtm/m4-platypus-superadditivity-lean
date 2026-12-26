module
public import M4OneSitePlaneStep

@[expose] public section

/-! The normalized one-site tilted-Gram step only needs an operator mean
and a pure-input cost, not a fixed quadrature or independent sector law. -/
namespace PlatypusV2.M4FiniteDesignPhase
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Kronecker
open PlatypusV2.M4Logdet

variable {d n S : Type*} [Fintype d] [Fintype n] [Fintype S] [DecidableEq d] [DecidableEq S]

omit [Fintype S] [DecidableEq S] in
theorem arbitrary_effect_kron_cost {I : Type*} [Fintype I]
    (w : I → ℝ) (E : I → Matrix (Fin 3) (Fin 3) ℂ)
    (δ : ℝ) (hw : ∀ x, 0≤w x) (hE : ∀ x, (E x).PosSemidef)
    (hPure : ∀ ψ : Fin 3 → ℂ, sliceMass ψ=1 →
      (∑ x, w x * M4FiniteDesign.phi (quad (E x) ψ)) ≤ δ)
    (W : Matrix (Fin 3 × d) n ℂ)
    (hW : activeTrace W (1 : Matrix (Fin 3 × d) (Fin 3 × d) ℂ) = 1) :
    (∑ x, w x * M4FiniteDesign.phi
      (activeTrace W (E x ⊗ₖ (1 : Matrix d d ℂ)))) ≤ δ := by
  choose y hy hscale using fun e : d × n => normalize_slice (siteSlice W e)
  let mass (e : d × n) := sliceMass (siteSlice W e)
  have hm (e : d × n) : 0 ≤ mass e :=
    Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _)
  have hm1 : (∑ e, mass e) = 1 := by
    simpa only [← Matrix.one_kronecker_one, kron_activeTrace_eq_slices, quad_one_eq_mass, mass] using hW
  have H (x : I) : activeTrace W (E x ⊗ₖ (1 : Matrix d d ℂ)) =
      ∑ e, mass e * quad (E x) (y e) := by
    rw [kron_activeTrace_eq_slices]
    apply Finset.sum_congr rfl
    intro e _
    rw [hscale e, quad_smul_real, Real.sq_sqrt (hm e)]
  have hJ (x : I) : M4FiniteDesign.phi (∑ e, mass e * quad (E x) (y e)) ≤
      ∑ e, mass e * M4FiniteDesign.phi (quad (E x) (y e)) :=
    Real.convexOn_mul_log.map_sum_le (fun e _ => hm e) hm1
      (fun e _ => ((hE x).dotProduct_mulVec_nonneg (y e)).1)
  simp_rw [H]
  calc
    _ ≤ ∑ x, w x * ∑ e, mass e*M4FiniteDesign.phi (quad (E x) (y e)) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hJ x) (hw x))
    _ = ∑ e, mass e * ∑ x, w x*M4FiniteDesign.phi (quad (E x) (y e)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ e, mass e*δ :=
      Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hPure (y e) (hy e)) (hm e))
    _ = _ := by rw [← Finset.sum_mul, hm1, one_mul]

theorem arbitrary_effect_one_site_step
    {I : Type*} [Fintype I] (w : I → ℝ) (E : I → Matrix (Fin 3) (Fin 3) ℂ)
    (δ : ℝ) (hw : ∀ x, 0≤w x) (hw1 : ∑ x, w x=1)
    (hE : ∀ x, (E x).PosSemidef)
    (hE1 : (∑ x, w x • E x) = 1)
    (hPure : ∀ ψ : Fin 3 → ℂ, sliceMass ψ=1 →
      (∑ x, w x * M4FiniteDesign.phi (quad (E x) ψ)) ≤ δ)
    (T : Matrix d d ℂ) (hT : T.PosSemidef) (A : Finset S)
    (m : S → ℝ) (W : S → Matrix (Fin 3 × d) n ℂ)
    (hm : ∀ s, 0 ≤ m s) (hm1 : ∑ s, m s = 1)
    (hW : ∀ s ∈ A, activeTrace (W s) (1 : Matrix (Fin 3 × d) (Fin 3 × d) ℂ) = 1)
    (ha : 0 < ∑ s ∈ A, m s) :
    let a := ∑ s ∈ A, m s
    let G := packedSector (fun s => if s ∈ A then m s else 0) W
    let B := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ T
    let L (x : I) := E x ⊗ₖ (1 : Matrix d d ℂ)
    let t (x : I) := activeTrace G (L x) / a
    let p (x : I) := w x * t x
    let Z (x : I) (s : S) :=
      if s ∈ A then activeTrace (W s) (L x) else t x
    let m' (x : I) (s : S) := m s * Z x s / t x
    let hB : B.PosSemidef := Matrix.PosSemidef.one.kronecker hT
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
    (∀ s, (∑ x, p x * m' x s) = m s) ∧
    M4Likelihood.H m - filteredEntropy B 1 G hB ≤
      a*δ +
        ∑ x, p x * (M4Likelihood.H (m' x) -
          effectEntropy B G hB ((t x)⁻¹ • L x)) := by
  dsimp only
  let a := ∑ s ∈ A, m s
  let G := packedSector (fun s => if s ∈ A then m s else 0) W
  let B := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ T
  let L (x : I) := E x ⊗ₖ (1 : Matrix d d ℂ)
  let t (x : I) := activeTrace G (L x) / a
  let p (x : I) := w x * t x
  let Z (x : I) (s : S) :=
    if s ∈ A then activeTrace (W s) (L x) else t x
  let m' (x : I) (s : S) := m s * Z x s / t x
  let hB : B.PosSemidef := Matrix.PosSemidef.one.kronecker hT
  change (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ (∀ s, (∑ x, p x * m' x s) = m s) ∧
    M4Likelihood.H m - filteredEntropy B 1 G hB ≤ a*δ +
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
  have hLP (x : I) : (L x).PosSemidef :=
    (hE x).kronecker Matrix.PosSemidef.one
  have hLC (x : I) : Commute (L x) B := by
    show (E x ⊗ₖ (1 : Matrix d d ℂ)) * ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ T) =
      ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ T) * (E x ⊗ₖ (1 : Matrix d d ℂ))
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have ht (x : I) : 0 ≤ t x :=
    div_nonneg (activeTrace_nonneg G _ (hLP x)) ha.le
  have hMean : (∑ x, w x • L x) = 1 := by
    rw [← Matrix.one_kronecker_one, ← hE1]
    ext i j
    simp only [L, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      ← smul_mul_assoc, Finset.sum_mul]
  have hLift := likelihood_normalized_filter_jensen B G hB w L
    hw (fun x => ⟨hLP x,hLC x⟩) hMean (haG ▸ ha)
  rw [haG] at hLift
  change ((∑ x, p x) = 1) ∧ _ ∧
    (∑ x, p x * effectEntropy B G hB ((t x)⁻¹ • L x)) ≤ filteredEntropy B 1 G hB at hLift
  have hZ (x : I) (s : S) : 0 ≤ Z x s := by
    unfold Z
    split
    · exact activeTrace_nonneg _ _ (hLP x)
    · exact ht x
  have hRow (x : I) : (∑ s, m s * Z x s) = t x := by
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
  have hCol (s : S) : (∑ x, w x * Z x s) = 1 := by
    by_cases hs : s ∈ A
    · simp only [Z, hs, ite_true]
      have H := congrArg (activeTrace (W s)) (hMean)
      simpa only [map_sum, map_smul, smul_eq_mul, hW s hs, L] using H
    · simpa only [Z, hs, ite_false, p] using hLift.1
  have hCost (s : S) (hs : s ∈ A) :
      (∑ x, w x * M4Likelihood.phi (Z x s)) ≤ δ := by
    simpa only [Z, hs, ite_true, L, M4Likelihood.phi, M4FiniteDesign.phi] using
      arbitrary_effect_kron_cost w E δ hw hE hPure (W s) (hW s hs)
  refine ⟨fun x => mul_nonneg (hw x) (ht x), hLift.1, ?_, ?_⟩
  · intro s
    calc
      (∑ x, p x * m' x s) = ∑ x, m s * (w x * Z x s) := by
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
  have H := M4Likelihood.active_sector_entropy_loss w m Z t A δ
      hw hw1 hm hm1 hZ hRow hCol
      (fun x s hs => by simp only [Z, hs, ite_false]) hCost
  change M4Likelihood.H m - (∑ x, p x * M4Likelihood.H (m' x)) ≤
    a*δ at H
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  linarith [hLift.2.2]

#print axioms arbitrary_effect_kron_cost
#print axioms arbitrary_effect_one_site_step
end PlatypusV2.M4FiniteDesignPhase
