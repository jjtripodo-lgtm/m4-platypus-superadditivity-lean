module
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact finite entropy cost of conditioning by likelihood weights. -/
namespace PlatypusV2.M4Likelihood
open scoped BigOperators

noncomputable def H {S : Type*} [Fintype S] (m : S → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (m i)

noncomputable def phi (x : ℝ) := x * Real.log x

private theorem negMulLog_div_likelihood (m z t : ℝ)
    (hn : t = 0 → m*z = 0) :
    t * Real.negMulLog (m*z/t) =
      z * Real.negMulLog m - m * phi z + (m*z)*Real.log t := by
  by_cases hm : m = 0
  · subst m
    simp [phi]
  by_cases hz : z = 0
  · subst z
    simp [phi]
  have ht : t ≠ 0 := fun h => (mul_ne_zero hm hz) (hn h)
  unfold phi Real.negMulLog
  rw [Real.log_div (mul_ne_zero hm hz) ht, Real.log_mul hm hz]
  field_simp
  ring

/-- Exact Shannon cost identity for a normalized collection of posterior laws.
The expression at zero total likelihood can be the zero distribution because
its branch mass is zero; the term at a zero propensity is literally zero. -/
theorem entropy_tilt_identity {I S : Type*} [Fintype I] [Fintype S]
    (w : I → ℝ) (m : S → ℝ) (z : I → S → ℝ) (t : I → ℝ)
    (hm : ∀ s, 0 ≤ m s) (hz : ∀ i s, 0 ≤ z i s)
    (hrow : ∀ i, (∑ s, m s*z i s) = t i)
    (hcol : ∀ s, (∑ i, w i*z i s) = 1) :
    H m - (∑ i, (w i*t i) * H (fun s => m s*z i s/t i)) =
      (∑ s, m s * (∑ i, w i * phi (z i s))) - ∑ i, w i * phi (t i) := by
  have hp (i : I) : t i * H (fun s => m s*z i s/t i) =
      (∑ s, z i s * Real.negMulLog (m s)) - (∑ s, m s * phi (z i s)) + phi (t i) := by
    have hzero (s : S) (ht : t i = 0) : m s*z i s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hm j) (hz i j))).mp
        ((hrow i).trans ht) s (Finset.mem_univ s)
    unfold H
    rw [Finset.mul_sum]
    simp_rw [negMulLog_div_likelihood _ _ _ (hzero _)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, phi]
  have hBayes : (∑ i, w i * ∑ s, z i s * Real.negMulLog (m s)) = H m := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, one_mul, H]
  have hSwap : (∑ i, w i * ∑ s, m s * phi (z i s)) =
      (∑ s, m s * ∑ i, w i * phi (z i s)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [mul_assoc, hp, mul_add, mul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hBayes, hSwap]
  ring

/-- Only the active sectors pay entropy cost. Inactive sectors have common
likelihood equal to the total likelihood, so their divergences cancel algebraically.
The bound does not assume any independence between sector labels. -/
theorem active_sector_entropy_loss {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S]
    (w : I → ℝ) (m : S → ℝ) (z : I → S → ℝ) (t : I → ℝ)
    (A : Finset S) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hm : ∀ s, 0 ≤ m s) (hm1 : ∑ s, m s = 1) (hz : ∀ i s, 0 ≤ z i s)
    (hrow : ∀ i, (∑ s, m s*z i s) = t i)
    (hcol : ∀ s, (∑ i, w i*z i s) = 1)
    (hInactive : ∀ i s, s ∉ A → z i s = t i)
    (hCost : ∀ s ∈ A, (∑ i, w i * phi (z i s)) ≤ c) :
    H m - (∑ i, (w i*t i) * H (fun s => m s*z i s/t i)) ≤
      (∑ s ∈ A, m s) * c := by
  have ht (i : I) : 0 ≤ t i := (hrow i) ▸ Finset.sum_nonneg (fun s _ => mul_nonneg (hm s) (hz i s))
  have ht1 : ∑ i, w i * t i = 1 := by
    calc
      (∑ i, w i*t i) = ∑ i, ∑ s, m s*(w i*z i s) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hrow i, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hcol, mul_one]
        exact hm1
  have hvent : 0 ≤ ∑ i, w i * phi (t i) := by
    have H := Real.convexOn_mul_log.map_sum_le (fun i _ => hw i) hw1 (fun i _ => ht i)
    simpa only [smul_eq_mul, ht1, Real.log_one, mul_zero, phi] using H
  rw [entropy_tilt_identity w m z t hm hz hrow hcol]
  have he : (∑ s, m s * (∑ i, w i * phi (z i s))) - ∑ i, w i * phi (t i) =
      ∑ s, m s * ((∑ i, w i * phi (z i s)) - ∑ i, w i * phi (t i)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hm1, one_mul]
  rw [he]
  calc
    _ ≤ ∑ s : S, if s ∈ A then m s*c else 0 := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : s ∈ A
      · simp only [hs, ite_true]
        exact mul_le_mul_of_nonneg_left (by linarith [hCost s hs]) (hm s)
      · simp only [hs, ite_false, hInactive _ s hs, sub_self, mul_zero, le_refl]
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_mul]; simp

#print axioms entropy_tilt_identity
#print axioms active_sector_entropy_loss
end PlatypusV2.M4Likelihood
