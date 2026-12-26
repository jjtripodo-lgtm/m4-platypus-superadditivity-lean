module
public import PlatypusV2.M4FiniteDesignScalar
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The actual complex projective moments through degree six for the weighted
qutrit ensemble of the finite design. Root-of-unity orthogonality cancels the
off-diagonal multinomial terms; the checked rational barycentric moments
supply the remaining coefficients without polynomial brute force. -/
namespace PlatypusV2.M4FiniteDesignPhase
open scoped BigOperators Matrix

noncomputable def ζ : ℂ := Complex.exp (((2*Real.pi/7 : ℝ) : ℂ) * Complex.I)

theorem phase_pow_eq_one_iff (n : ℕ) : ζ^n = 1 ↔ 7 ∣ n := by
  unfold ζ
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z,hz⟩
    have hm := congrArg Complex.im hz
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_one, mul_zero,
      zero_mul, add_zero, zero_add] at hm
    norm_num [Complex.mul_re, Complex.mul_im] at hm
    have he : (n : ℝ) = 7 * (z : ℝ) := by
      apply (mul_right_cancel₀ Real.pi_ne_zero)
      linear_combination 7 / 2 * hm
    exact Int.natCast_dvd_natCast.mp ⟨z, by exact_mod_cast he⟩
  · rintro ⟨q,rfl⟩
    refine ⟨(q : ℤ), ?_⟩
    push_cast
    ring

theorem phase_star : star ζ = ζ^6 := by
  have hN : ‖ζ‖ = 1 := by unfold ζ; exact Complex.norm_exp_ofReal_mul_I _
  have hs : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq,hN,one_pow]
  have h1 : ζ * star ζ = 1 := by
    simpa only [Complex.star_def, hs, Complex.ofReal_one] using Complex.mul_conj ζ
  have h7 : ζ^7 = 1 := (phase_pow_eq_one_iff 7).2 (by decide)
  have hn : ζ ≠ 0 := by unfold ζ; exact Complex.exp_ne_zero _
  apply mul_left_cancel₀ hn
  rw [h1, ← pow_succ', h7]

theorem phase_pair_sum (a b : ℕ) (ha : a ≤ 6) (hb : b ≤ 6) :
    (∑ k ∈ Finset.range 7, (ζ ^ (a+6*b)) ^ k) = if a=b then (7:ℂ) else 0 := by
  have hd : (7 ∣ a+6*b) ↔ a=b := by
    constructor
    · rintro ⟨c,hc⟩
      omega
    · intro h
      exact ⟨b, by omega⟩
  by_cases h : a=b
  · have hζ := (phase_pow_eq_one_iff (a+6*b)).2 (hd.2 h)
    rw [hζ, ite_eq_left h]
    simp
  · have hζ : ζ^(a+6*b) ≠ 1 := fun hn => h (hd.1 ((phase_pow_eq_one_iff _).1 hn))
    rw [ite_eq_right h, geom_sum_eq hζ]
    have hpow : (ζ^(a+6*b))^7 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, (phase_pow_eq_one_iff 7).2 (by decide), one_pow]
    rw [hpow, sub_self, zero_div]

abbrev Counts := Fin 3 → ℕ

def countSet (m : ℕ) : Finset Counts :=
  (Finset.univ : Finset (Fin 3)).piAntidiag m

private theorem sum_count {m : ℕ} {a : Counts} (ha : a ∈ countSet m) :
    a 0 + a 1 + a 2 = m := by
  simpa only [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 ha).1

noncomputable def phaseMon (a : Counts) (k l : ℕ) : ℂ :=
  ζ^(k*a 0) * ζ^(l*a 1)

private theorem phaseMon_pair (a b : Counts) (k l : ℕ) :
    phaseMon a k l * phaseMon b (6*k) (6*l) =
      (ζ^(a 0+6*b 0))^k * (ζ^(a 1+6*b 1))^l := by
  unfold phaseMon
  rw [← pow_mul, ← pow_mul]
  calc
    _ = ζ^(k*a 0 + 6*k*b 0) * ζ^(l*a 1 + 6*l*b 1) := by rw [pow_add, pow_add]; ring
    _ = _ := by
      congr 1 <;> congr 1 <;> ring

theorem phase_orthogonality {m : ℕ} (hm : m ≤ 6) {a b : Counts}
    (ha : a ∈ countSet m) (hb : b ∈ countSet m) :
    (∑ k ∈ Finset.range 7, ∑ l ∈ Finset.range 7,
      phaseMon a k l * phaseMon b (6*k) (6*l)) =
      if a=b then (49:ℂ) else 0 := by
  have sa := sum_count ha
  have sb := sum_count hb
  simp_rw [phaseMon_pair, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [phase_pair_sum _ _ (by omega) (by omega), phase_pair_sum _ _ (by omega) (by omega)]
  have h : a=b ↔ a 0=b 0 ∧ a 1=b 1 := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨h0,h1⟩
      funext j
      fin_cases j
      · exact h0
      · exact h1
      · norm_num at *; omega
  by_cases h0 : a 0 = b 0
  · by_cases h1 : a 1 = b 1
    · have h2 : a=b := h.mpr ⟨h0,h1⟩
      norm_num [h0,h1,h2]
    · have h2 : a≠b := fun he => h1 (h.mp he).2
      simp [h0,h1,h2]
  · have h2 : a≠b := fun he => h0 (h.mp he).1
    simp [h0,h2]

#print axioms phase_pow_eq_one_iff
#print axioms phase_star
#print axioms phase_orthogonality
noncomputable def phaseVec (k l : ℕ) : Fin 3 → ℂ := fun i => if i=0 then ζ^k else if i=1 then ζ^l else 1
noncomputable def coeff (x : Fin 3 → ℂ) (a : Counts) : ℂ :=
  (Nat.multinomial Finset.univ a : ℂ) * ∏ i : Fin 3, (x i)^(a i)

theorem phase_power_expand (x : Fin 3 → ℂ) (m k l : ℕ) :
    (∑ i : Fin 3, x i * phaseVec k l i)^m =
      ∑ a ∈ countSet m, coeff x a * phaseMon a k l := by
  unfold countSet
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  apply Finset.sum_congr rfl
  intro a _
  simp [coeff, phaseMon, phaseVec, Fin.prod_univ_three, mul_pow, ← pow_mul]
  ring

private theorem sum_swap_four {L R A B C : Type*} [AddCommMonoid C]
    (l : Finset L) (r : Finset R) (a : Finset A) (b : Finset B) (f : L → R → A → B → C) :
    (∑ k ∈ l, ∑ j ∈ r, ∑ x ∈ a, ∑ y ∈ b, f k j x y) =
    ∑ x ∈ a, ∑ y ∈ b, ∑ k ∈ l, ∑ j ∈ r, f k j x y := by
  calc
    _ = ∑ k ∈ l, ∑ x ∈ a, ∑ y ∈ b, ∑ j ∈ r, f k j x y := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ x ∈ a, ∑ k ∈ l, ∑ y ∈ b, ∑ j ∈ r, f k j x y := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm

theorem phase_aggregate (x y : Fin 3 → ℂ) {m : ℕ} (hm : m ≤ 6) :
    (∑ k ∈ Finset.range 7, ∑ l ∈ Finset.range 7,
      (∑ i : Fin 3, x i * phaseVec k l i)^m *
      (∑ i : Fin 3, y i * phaseVec (6*k) (6*l) i)^m) =
      49 * ∑ a ∈ countSet m, coeff x a * coeff y a := by
  simp_rw [phase_power_expand, Finset.sum_mul, Finset.mul_sum]
  rw [sum_swap_four]
  apply Finset.sum_congr rfl
  intro a ha
  have hterm (b : Counts) (hb : b ∈ countSet m) :
      (∑ k ∈ Finset.range 7, ∑ l ∈ Finset.range 7,
        coeff x a * phaseMon a k l * (coeff y b * phaseMon b (6*k) (6*l))) =
      if b=a then 49 * (coeff x a * coeff y b) else 0 := by
    calc
      _ = (coeff x a * coeff y b) * ∑ k ∈ Finset.range 7, ∑ l ∈ Finset.range 7,
          phaseMon a k l * phaseMon b (6*k) (6*l) := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = _ := by
        rw [phase_orthogonality hm ha hb]
        by_cases h : b=a
        · subst b
          simp only [ite_true]
          ring
        · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left ha]

#print axioms phase_power_expand
#print axioms phase_aggregate

private theorem phaseVec_star (k l : ℕ) (i : Fin 3) :
    star (phaseVec k l i) = phaseVec (6*k) (6*l) i := by
  fin_cases i <;> simp [phaseVec, star_pow, phase_star, ← pow_mul]

private theorem star_phase_sum (x : Fin 3 → ℂ) (k l : ℕ) :
    star (∑ i : Fin 3, x i * phaseVec k l i) =
      ∑ i : Fin 3, star (x i) * phaseVec (6*k) (6*l) i := by
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, phaseVec_star, mul_comm]

private theorem coeff_mul_star (x : Fin 3 → ℂ) (a : Counts) :
    coeff x a * coeff (fun i => star (x i)) a =
      (((Nat.multinomial Finset.univ a : ℝ)^2 *
        ∏ i : Fin 3, (Complex.normSq (x i))^(a i) : ℝ) : ℂ) := by
  unfold coeff
  push_cast
  have h (i : Fin 3) :
      ((Complex.normSq (x i) : ℝ) : ℂ) = x i * star (x i) := by
    simpa only [Complex.star_def] using (Complex.mul_conj (x i)).symm
  simp_rw [h, mul_pow, Finset.prod_mul_distrib]
  ring

noncomputable def phaseNormSum (m : ℕ) (x : Fin 3 → ℂ) : ℝ :=
  ∑ k ∈ Finset.range 7, ∑ l ∈ Finset.range 7,
    (Complex.normSq (∑ i : Fin 3, x i * phaseVec k l i))^m

theorem actual_phase_norm_moment (x : Fin 3 → ℂ) {m : ℕ} (hm : m ≤ 6) :
    phaseNormSum m x =
      49 * ∑ a ∈ countSet m, (Nat.multinomial Finset.univ a : ℝ)^2 *
        ∏ i : Fin 3, (Complex.normSq (x i))^(a i) := by
  apply Complex.ofReal_injective
  unfold phaseNormSum
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h (z : ℂ) : ((Complex.normSq z : ℝ) : ℂ) = z * star z := by
    simpa only [Complex.star_def] using (Complex.mul_conj z).symm
  simp_rw [h, mul_pow, star_phase_sum, phase_aggregate x (fun i => star (x i)) hm, coeff_mul_star,
    Complex.ofReal_mul, Complex.ofReal_pow]

#print axioms actual_phase_norm_moment

open PlatypusV2.M4FiniteDesign

noncomputable def radialCoord (i j : Fin 7) (d : Fin 3) : ℝ :=
  if d=0 then (nodes i : ℝ) else
  if d=1 then (1-(nodes i : ℝ))*(nodes j : ℝ)
  else (1-(nodes i : ℝ))*(1-(nodes j : ℝ))

noncomputable def radialWeight (i j : Fin 7) : ℝ :=
  (2*(weights i : ℝ)*(1-(nodes i : ℝ)))*weights j

theorem radialCoord_nonneg (i j : Fin 7) (d : Fin 3) : 0 ≤ radialCoord i j d := by
  have hi0 : 0 ≤ (nodes i : ℝ) := by unfold nodes; push_cast; positivity
  have hj0 : 0 ≤ (nodes j : ℝ) := by unfold nodes; push_cast; positivity
  have hi1 : (nodes i : ℝ) ≤ 1 := by
    have h : (i : ℕ) ≤ 6 := by omega
    have hc : (i.val : ℝ) ≤ 6 := by exact_mod_cast h
    unfold nodes
    push_cast
    linarith
  have hj1 : (nodes j : ℝ) ≤ 1 := by
    have h : (j : ℕ) ≤ 6 := by omega
    have hc : (j.val : ℝ) ≤ 6 := by exact_mod_cast h
    unfold nodes
    push_cast
    linarith
  unfold radialCoord
  split_ifs <;> positivity

theorem radialWeight_nonneg (i j : Fin 7) : 0 ≤ radialWeight i j := by
  fin_cases i <;> fin_cases j <;> norm_num [radialWeight,nodes,weights,Matrix.cons_val]

theorem radialCoord_total (i j : Fin 7) : ∑ d : Fin 3, radialCoord i j d = 1 := by
  simp [Fin.sum_univ_three, radialCoord]
  ring

private theorem radialMoment_exact (a : Counts) (ha : a 0 + a 1 + a 2 ≤ 6) :
    (∑ i : Fin 7, ∑ j : Fin 7, radialWeight i j * ∏ d : Fin 3, (radialCoord i j d)^(a d)) =
      2*(Nat.factorial (a 0):ℝ)*Nat.factorial (a 1)*Nat.factorial (a 2)/
        Nat.factorial (a 0 + a 1 + a 2 + 2) := by
  have h := congrArg (fun z : ℚ => (z : ℝ)) (simplexMoment_exact (a 0) (a 1) (a 2) ha)
  push_cast at h
  rw [← h]
  unfold simplexMoment
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [radialWeight, radialCoord, Fin.prod_univ_three]
  ring

private theorem count_moment_coefficient (a : Counts) {m : ℕ} (hm : m ≤ 6) (ha : a ∈ countSet m) :
    (Nat.multinomial Finset.univ a : ℝ)^2 *
      (∑ i : Fin 7, ∑ j : Fin 7, radialWeight i j * ∏ d : Fin 3, (radialCoord i j d)^(a d)) =
    (2/((m+1:ℝ)*(m+2:ℝ))) * (Nat.multinomial Finset.univ a : ℝ) := by
  have t := sum_count ha
  have hN : ((Nat.factorial (a 0) : ℝ) * Nat.factorial (a 1) * Nat.factorial (a 2)) *
      (Nat.multinomial Finset.univ a : ℝ) = Nat.factorial m := by
    have h := Nat.multinomial_spec (Finset.univ : Finset (Fin 3)) a
    rw [Fin.prod_univ_three, Fin.sum_univ_three, t] at h
    exact_mod_cast h
  rw [radialMoment_exact a (by omega), t]
  calc
    _ = 2 * (Nat.multinomial Finset.univ a : ℝ) *
        (((Nat.factorial (a 0) : ℝ) * Nat.factorial (a 1) * Nat.factorial (a 2)) *
          (Nat.multinomial Finset.univ a : ℝ)) / Nat.factorial (m+2) := by ring
    _ = _ := by
      rw [hN]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp; ring

noncomputable def radialSample (i j : Fin 7) (ψ : Fin 3 → ℂ) (d : Fin 3) : ℂ :=
  (Real.sqrt (radialCoord i j d) : ℂ) * ψ d

private theorem radialSample_normSq (i j : Fin 7) (ψ : Fin 3 → ℂ) (d : Fin 3) :
    Complex.normSq (radialSample i j ψ d) = radialCoord i j d * Complex.normSq (ψ d) := by
  rw [radialSample, Complex.normSq_mul, Complex.normSq_ofReal,
    Real.mul_self_sqrt (radialCoord_nonneg i j d)]

/-- Literal projective vectors, with conjugated phases. Their Hermitian pairing
with psi is exactly the amplitude whose phase sum occurs in the moment. -/
noncomputable def projectiveVector (i j : Fin 7) (k l : ℕ) (d : Fin 3) : ℂ :=
  (Real.sqrt (radialCoord i j d) : ℂ) * star (phaseVec k l d)

theorem phaseVec_normSq (k l : ℕ) (d : Fin 3) : Complex.normSq (phaseVec k l d) = 1 := by
  have hζ : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    unfold ζ
    rw [Complex.norm_exp_ofReal_mul_I, one_pow]
  fin_cases d <;> simp [phaseVec, map_pow, hζ]

theorem projectiveVector_unit (i j : Fin 7) (k l : ℕ) :
    ∑ d : Fin 3, Complex.normSq (projectiveVector i j k l d) = 1 := by
  unfold projectiveVector
  simp only [Complex.normSq_mul, Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj,
    phaseVec_normSq, mul_one, Real.mul_self_sqrt (radialCoord_nonneg _ _ _)]
  exact radialCoord_total i j

theorem actual_overlap (i j : Fin 7) (k l : ℕ) (ψ : Fin 3 → ℂ) :
    (∑ d : Fin 3, star (projectiveVector i j k l d) * ψ d) =
      ∑ d : Fin 3, radialSample i j ψ d * phaseVec k l d := by
  apply Finset.sum_congr rfl
  intro d _
  unfold projectiveVector radialSample
  rw [star_mul, star_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

noncomputable def physicalMoment (m : ℕ) (ψ : Fin 3 → ℂ) : ℝ :=
  (∑ i : Fin 7, ∑ j : Fin 7, radialWeight i j *
    (∑ k ∈ Finset.range 7, ∑ l ∈ Finset.range 7,
      (Complex.normSq (∑ d : Fin 3, star (projectiveVector i j k l d) * ψ d))^m)) / 49

private theorem radial_weighted_phase_identity (ψ : Fin 3 → ℂ) {m : ℕ} (hm : m ≤ 6) :
    (∑ i : Fin 7, ∑ j : Fin 7, radialWeight i j * phaseNormSum m (radialSample i j ψ)) =
      49 * ∑ a ∈ countSet m, (Nat.multinomial Finset.univ a : ℝ)^2 *
        (∑ i : Fin 7, ∑ j : Fin 7, radialWeight i j * ∏ d : Fin 3, (radialCoord i j d)^(a d)) *
        (∏ d : Fin 3, (Complex.normSq (ψ d))^(a d)) := by
  let f (i j : Fin 7) (a : Counts) : ℝ := radialWeight i j *
    (Nat.multinomial Finset.univ a : ℝ)^2 * (∏ d : Fin 3, (radialCoord i j d)^(a d)) *
    (∏ d : Fin 3, (Complex.normSq (ψ d))^(a d))
  have hh (i j : Fin 7) :
      radialWeight i j * phaseNormSum m (radialSample i j ψ) =
        49 * ∑ a ∈ countSet m, f i j a := by
    rw [actual_phase_norm_moment _ hm]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [f, radialSample_normSq, mul_pow, Finset.prod_mul_distrib]
    ring
  simp_rw [hh, ← Finset.mul_sum]
  congr 1
  have hreorder :
      (∑ i : Fin 7, ∑ j : Fin 7, ∑ a ∈ countSet m, f i j a) =
        ∑ a ∈ countSet m, ∑ i : Fin 7, ∑ j : Fin 7, f i j a := by
    calc
      _ = ∑ i : Fin 7, ∑ a ∈ countSet m, ∑ j : Fin 7, f i j a := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hreorder]
  apply Finset.sum_congr rfl
  intro a _
  have hx (i : Fin 7) : (∑ j : Fin 7, f i j a) =
        (Nat.multinomial Finset.univ a : ℝ)^2 *
          (∑ j : Fin 7, radialWeight i j * ∏ d : Fin 3, (radialCoord i j d)^(a d)) *
          (∏ d : Fin 3, (Complex.normSq (ψ d))^(a d)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    ring
  simp_rw [hx, ← Finset.sum_mul, ← Finset.mul_sum]

/-- The literal finite qutrit ensemble has the projective moments through degree
six, on every complex test vector (the norm factor makes homogeneity explicit). -/
theorem finite_design_physical_moment (ψ : Fin 3 → ℂ) {m : ℕ} (hm : m ≤ 6) :
    physicalMoment m ψ =
      (2/((m+1:ℝ)*(m+2:ℝ))) * (∑ d : Fin 3, Complex.normSq (ψ d))^m := by
  unfold physicalMoment
  simp_rw [actual_overlap]
  change (∑ i : Fin 7, ∑ j : Fin 7, radialWeight i j * phaseNormSum m (radialSample i j ψ)) / 49 = _
  rw [radial_weighted_phase_identity ψ hm]
  rw [show (49:ℝ) * (∑ a ∈ countSet m,
      (Nat.multinomial Finset.univ a : ℝ)^2 *
        (∑ i : Fin 7, ∑ j : Fin 7, radialWeight i j * ∏ d : Fin 3, (radialCoord i j d)^(a d)) *
        (∏ d : Fin 3, (Complex.normSq (ψ d))^(a d))) / 49 =
      ∑ a ∈ countSet m, (Nat.multinomial Finset.univ a : ℝ)^2 *
        (∑ i : Fin 7, ∑ j : Fin 7, radialWeight i j * ∏ d : Fin 3, (radialCoord i j d)^(a d)) *
        (∏ d : Fin 3, (Complex.normSq (ψ d))^(a d)) by ring]
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [count_moment_coefficient a hm ha]
  ring

#print axioms projectiveVector_unit
#print axioms actual_overlap
#print axioms finite_design_physical_moment

end PlatypusV2.M4FiniteDesignPhase
