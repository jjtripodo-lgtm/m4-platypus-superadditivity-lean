module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Scalar and finite quadrature donor for a qutrit projective sixth-moment
design. This file does not identify a channel capacity. -/
namespace PlatypusV2.M4FiniteDesign

open scoped BigOperators Matrix

def nodes (i : Fin 7) : ℚ := i.val / 6
def weights : Fin 7 → ℚ := ![41/840,216/840,27/840,272/840,27/840,216/840,41/840]

def betaQ (a b : ℕ) : ℚ := ∑ i : Fin 7, weights i * (nodes i)^a * (1-nodes i)^b

set_option maxHeartbeats 1200000 in
theorem betaQ_exact (a b : ℕ) (hab : a + b ≤ 7) :
    betaQ a b = (Nat.factorial a : ℚ) * Nat.factorial b / Nat.factorial (a+b+1) := by
  have ha : a ≤ 7 := by omega
  have hb : b ≤ 7 := by omega
  interval_cases a <;> interval_cases b <;>
    first | omega | norm_num [betaQ, nodes, weights, Fin.sum_univ_succ, Nat.factorial_succ]

/-- Positive rational product quadrature in the triangular barycentric chart.
U is size-biased by 2(1-U), and V is uniform. -/
def simplexMoment (a b c : ℕ) : ℚ :=
  ∑ i : Fin 7, ∑ j : Fin 7,
    (2*weights i*(1-nodes i))*weights j *
    (nodes i)^a * ((1-nodes i)*nodes j)^b * ((1-nodes i)*(1-nodes j))^c

theorem simplexMoment_separable (a b c : ℕ) :
    simplexMoment a b c = 2 * betaQ a (b+c+1) * betaQ b c := by
  unfold simplexMoment betaQ
  calc
    _ = ∑ i : Fin 7, (2*(weights i*(nodes i)^a*(1-nodes i)^(b+c+1))) *
        (∑ j : Fin 7, weights j*(nodes j)^b*(1-nodes j)^c) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [mul_pow, pow_add, pow_one]
      ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem simplexMoment_exact (a b c : ℕ) (h : a+b+c ≤ 6) :
    simplexMoment a b c =
      2*(Nat.factorial a : ℚ)*Nat.factorial b*Nat.factorial c/(Nat.factorial (a+b+c+2) : ℚ) := by
  rw [simplexMoment_separable, betaQ_exact _ _ (by omega), betaQ_exact _ _ (by omega)]
  rw [show a + (b+c+1)+1 = a+b+c+2 by omega]
  field_simp [show (Nat.factorial (b+c+1):ℚ) ≠ 0 by positivity]

/-- Bound the degree-six Taylor remainder without a logarithm integration rule. -/
theorem one_sub_mul_log_upper (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (1-p) * Real.log (1-p) ≤
      -p + p^2/2 + p^3/6 + p^4/12 + p^5/20 + p^6/30 + p^6/6 := by
  rcases h1.eq_or_lt with rfl | h1
  · norm_num
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (show |p| < 1 by simpa [abs_of_nonneg h0] using h1)
  have hf := hs.summable.sum_le_tsum (Finset.range 6) (fun _ _ => by positivity)
  rw [hs.tsum_eq] at hf
  have h₀ : 0 ≤ 1-p := by linarith
  have hmul : (1-p) * Real.log (1-p) ≤
      (1-p)*(-(∑ j ∈ Finset.range 6, p^(j+1)/(j+1))) :=
    mul_le_mul_of_nonneg_left (by linarith) h₀
  have he : (1-p)*(-(∑ j ∈ Finset.range 6, p^(j+1)/(j+1))) =
      -p + p^2/2 + p^3/6 + p^4/12 + p^5/20 + p^6/30 + p^7/6 := by
    norm_num [Finset.sum_range_succ]
    ring
  have hpow : p^7 ≤ p^6 := by
    rw [pow_succ]
    calc
      _ ≤ p^6 * 1 := mul_le_mul_of_nonneg_left h1.le (pow_nonneg h0 _)
      _ = _ := by ring
  linarith only [hmul, he, hpow]

noncomputable def truncCost (p : ℝ) := -p + p^2/2 + p^3/6 + p^4/12 + p^5/20 + p^6/30 + p^6/6
noncomputable def phi (w : ℝ) := w * Real.log w

theorem rank_two_phi_le (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    phi ((3/2)*(1-p)) ≤ (3/2)*(1-p)*Real.log (3/2) + (3/2)*truncCost p := by
  rcases h1.eq_or_lt with rfl | h1
  · norm_num [phi,truncCost]
  have hp : 0 < 1-p := by linarith
  unfold phi
  rw [Real.log_mul (by norm_num) hp.ne']
  have H := mul_le_mul_of_nonneg_left (one_sub_mul_log_upper p h0 h1.le)
    (by norm_num : (0:ℝ) ≤ 3/2)
  unfold truncCost
  linarith only [H]

/-- Exact cost budget for any finite distribution with the qutrit pure-state
moments through six. The projective-design crosswalk is separate. -/
theorem finite_sixth_moment_cost {ι : Type*} [Fintype ι] (w p : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hs : ∑ i, w i = 1)
    (hm : ∀ j : ℕ, 1 ≤ j → j ≤ 6 →
        ∑ i, w i * (p i)^j = 2/((j+1:ℝ)*(j+2:ℝ))) :
    (∑ i, w i * phi ((3/2)*(1-p i))) ≤ Real.log (3/2) - 55/168 := by
  have H := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (rank_two_phi_le (p i) (hp0 i) (hp1 i)) (hw i))
  have Hexp : (∑ i, w i * ((3/2)*(1-p i)*Real.log (3/2) + (3/2)*truncCost (p i))) =
      (∑ i, w i - ∑ i, w i * p i)*(3/2)*Real.log (3/2) +
      (3/2)* (-(∑ i, w i*p i) + (∑ i, w i*(p i)^2)/2 +
      (∑ i, w i*(p i)^3)/6 + (∑ i, w i*(p i)^4)/12 +
      (∑ i, w i*(p i)^5)/20 + (∑ i, w i*(p i)^6)/30 + (∑ i, w i*(p i)^6)/6) := by
    have hV (i : ι) : w i * ((3/2)*(1-p i)*Real.log (3/2) + (3/2)*truncCost (p i)) =
        (w i - w i*p i)*((3/2)*Real.log (3/2)) - (w i*p i)*(3/2) +
        (w i*(p i)^2)*((3/2)/2) + (w i*(p i)^3)*((3/2)/6) +
        (w i*(p i)^4)*((3/2)/12) + (w i*(p i)^5)*((3/2)/20) +
        (w i*(p i)^6)*((3/2)/30) + (w i*(p i)^6)*((3/2)/6) := by
      unfold truncCost
      ring
    simp_rw [hV, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [Finset.sum_sub_distrib]
    ring
  have h₁ := hm 1 (by decide) (by decide)
  have h₂ := hm 2 (by decide) (by decide)
  have h₃ := hm 3 (by decide) (by decide)
  have h₄ := hm 4 (by decide) (by decide)
  have h₅ := hm 5 (by decide) (by decide)
  have h₆ := hm 6 (by decide) (by decide)
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆
  rw [Hexp, hs, h₁,h₂,h₃,h₄,h₅,h₆] at H
  norm_num at H ⊢
  linarith only [H]

#print axioms betaQ_exact
#print axioms simplexMoment_exact
#print axioms one_sub_mul_log_upper
#print axioms finite_sixth_moment_cost

end PlatypusV2.M4FiniteDesign

/-! Scalar upper comparison with the finite qutrit sixth-moment cost
log(3/2)-55/168. The capacity/Haar-to-finite-ensemble reduction is not asserted. -/
namespace PlatypusV2.M4FiniteDesignEnvelope

noncomputable def factorA : ℝ := (3/2) * Real.exp (-55/168)
noncomputable def rUpper : ℝ := 151621/100000
noncomputable def finiteEnvelope (x : ℝ) : ℝ :=
  factorA*x + 3 * (x*((1-x)/2)^2)^((1/3:ℝ))

theorem factorA_eq_exp_cost : factorA = Real.exp (Real.log (3/2) - 55/168) := by
  unfold factorA
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
  rw [show (-55 / 168 : ℝ) = -(55 / 168) by norm_num]

private theorem factorA_upper : factorA ≤ 1081214 / 1000000 := by
  have h := Real.sum_le_exp_of_nonneg (x := (55/168:ℝ)) (by norm_num) 9
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h
  unfold factorA
  rw [show (-55/168:ℝ) = -(55/168) by ring, Real.exp_neg]
  exact (mul_inv_le_iff₀ (Real.exp_pos _)).2 (by linarith)

private theorem coefficient_cube :
    1 ≤ (rUpper - factorA) * rUpper ^ 2 := by
  have h := mul_le_mul_of_nonneg_right factorA_upper (sq_nonneg rUpper)
  norm_num [rUpper] at h ⊢
  linarith

private theorem rUpper_log :
    Real.log rUpper < (6005 / 10000 : ℝ) * Real.log 2 := by
  have t : (1 + (51621/251621:ℝ)) / (1 - (51621/251621:ℝ)) = rUpper := by
    norm_num [rUpper]
  have h := Real.log_div_le_sum_range_add (x := (51621/251621:ℝ))
    (by norm_num) (by norm_num) 8
  rw [t] at h
  norm_num [Finset.sum_range_succ] at h
  have u : (1 + (1/3:ℝ)) / (1 - (1/3:ℝ)) = 2 := by norm_num
  have hh := Real.sum_range_le_log_div (x := (1/3:ℝ)) (by norm_num) (by norm_num) 8
  rw [u] at hh
  norm_num [Finset.sum_range_succ] at hh
  linarith only [h, hh]

theorem finiteEnvelope_le_rUpper {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    finiteEnvelope x ≤ rUpper := by
  let y : ℝ := (1-x)/2
  let u : ℝ := (rUpper - factorA) * x
  let v : ℝ := rUpper * y
  let b : ℝ := (x*y^2)^((1/3:ℝ))
  have hR : 0 < rUpper := by norm_num [rUpper]
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hRA : 0 ≤ rUpper-factorA := by
    have h := factorA_upper
    norm_num [rUpper] at h ⊢
    linarith
  have hu : 0 ≤ u := mul_nonneg hRA hx0
  have hv : 0 ≤ v := mul_nonneg hR.le hy
  have hxy : 0 ≤ x*y^2 := mul_nonneg hx0 (sq_nonneg y)
  have hb3 : b ^ 3 = x*y^2 := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxy]
    norm_num
  have h₁ : 0 ≤ (u - v)^2 * (u + 8*v) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have h₂ : x*y^2 ≤ u * v^2 := by
    have h₃ := mul_le_mul_of_nonneg_right coefficient_cube hxy
    calc
      x*y^2 = 1 * (x*y^2) := by ring
      _ ≤ (rUpper - factorA) * rUpper^2 * (x*y^2) := h₃
      _ = u*v^2 := by dsimp [u,v]; ring
  have h₃ : (3*b)^3 ≤ (u+2*v)^3 := by nlinarith only [h₁, h₂, hb3]
  have h₄ : 3*b ≤ u+2*v := by
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h₃
  have e : factorA*x + (u+2*v) = rUpper := by dsimp [u,v,y]; ring
  unfold finiteEnvelope
  change factorA*x + 3*b ≤ rUpper
  linarith only [h₄,e]

theorem finiteEnvelope_nats_lt {x : ℝ} (hx0 : 1/3 ≤ x) (hx1 : x ≤ 1) :
    Real.log (finiteEnvelope x) < (6005 / 10000 : ℝ) * Real.log 2 := by
  have hx : 0 < x := by linarith
  have ha : 0 < factorA := by unfold factorA; positivity
  have hp : 0 < finiteEnvelope x :=
    add_pos_of_pos_of_nonneg (mul_pos ha hx)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg hx.le (sq_nonneg _)) _))
  exact (Real.log_le_log hp (finiteEnvelope_le_rUpper hx.le hx1)).trans_lt rUpper_log

/-- Uniform bound for the exact supremum occurring in the capacity argument. -/
theorem finiteEnvelope_sup_nats_lt :
    sSup ((fun x => Real.log (finiteEnvelope x)) '' (Set.Icc (1/3:ℝ) 1)) <
      (6005/10000:ℝ) * Real.log 2 := by
  have hn : ((fun x => Real.log (finiteEnvelope x)) '' (Set.Icc (1/3:ℝ) 1)).Nonempty :=
    ⟨_, ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩⟩
  refine (csSup_le hn ?_).trans_lt rUpper_log
  rintro _ ⟨x, hx, rfl⟩
  have hx' : 0 < x := by linarith [hx.1]
  have ha : 0 < factorA := by unfold factorA; positivity
  have hp : 0 < finiteEnvelope x :=
    add_pos_of_pos_of_nonneg (mul_pos ha hx')
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg hx'.le (sq_nonneg _)) _))
  exact Real.log_le_log hp (finiteEnvelope_le_rUpper hx'.le hx.2)

#print axioms factorA_eq_exp_cost
#print axioms finiteEnvelope_sup_nats_lt
#print axioms finiteEnvelope_le_rUpper
#print axioms finiteEnvelope_nats_lt

end PlatypusV2.M4FiniteDesignEnvelope
