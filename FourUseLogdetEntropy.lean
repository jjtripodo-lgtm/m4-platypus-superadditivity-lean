module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

open scoped BigOperators
namespace PlatypusV2.FourUse

private noncomputable def xlogx (x : ℝ) : ℝ := x * Real.log x

private theorem xlogx_remainder (u x : ℝ) (hu : 0 < u) (hx : 0 ≤ x) :
    0 ≤ xlogx (u+x) - xlogx u - x*(Real.log u+1) ∧
    xlogx (u+x) - xlogx u - x*(Real.log u+1) ≤ x^2/u := by
  let y := 1 + x/u
  have hy : 0 < y := by dsimp [y]; positivity
  have hxy : u+x = u*y := by dsimp [y]; field_simp
  have hlog : Real.log (u+x) = Real.log u + Real.log y := by
    rw [hxy, Real.log_mul hu.ne' hy.ne']
  have hlow := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hy)
    (show 0 ≤ u+x by positivity)
  have hhigh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy)
    (show 0 ≤ u+x by positivity)
  have hl : (u+x)*(1-y⁻¹) = x := by
    rw [show (u+x)*(1-y⁻¹) = (u+x)-(u+x)*y⁻¹ by ring]
    have h : (u+x)*y⁻¹ = u := by rw [hxy, mul_assoc, mul_inv_cancel₀ hy.ne', mul_one]
    rw [h]; ring
  have hh : (u+x)*(y-1) = x + x^2/u := by dsimp [y]; field_simp; ring
  rw [hl] at hlow
  rw [hh] at hhigh
  unfold xlogx
  rw [hlog]
  constructor <;> linarith only [hlow, hhigh]

theorem entropy_ge_weighted_of_shifted_logdet {ι : Type*} [Fintype ι]
    (a b c : ι → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (hm : (∑ i, a i) = q*(∑ i, b i)+(1-q)*(∑ i,c i))
    (hlog : ∀ u : ℝ, 0 < u →
      q*(∑ i, Real.log (u+b i))+(1-q)*(∑ i, Real.log (u+c i)) ≤
        ∑ i, Real.log (u+a i)) :
    q*(∑ i, Real.negMulLog (b i))+(1-q)*(∑ i, Real.negMulLog (c i)) ≤
      ∑ i, Real.negMulLog (a i) := by
  classical
  let G (v : ι → ℝ) (u : ℝ) := ∑ i, xlogx (u + v i)
  let C (u : ℝ) := G a u - q * G b u - (1-q)*G c u
  let M : ℝ := ∑ i, (a i)^2
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  have hxcont : Continuous xlogx := Real.continuous_mul_log
  have hgcont (v : ι → ℝ) : Continuous (G v) :=
    continuous_finsetSum _ (fun i _ => hxcont.comp (continuous_id.add continuous_const))
  have hcont : Continuous C :=
    ((hgcont a).sub (continuous_const.mul (hgcont b))).sub
      (continuous_const.mul (hgcont c))
  have hgd (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (u : ℝ) (hu : 0 < u) :
      HasDerivAt (G v) (∑ i, (Real.log (u+v i)+1)) u := by
    apply HasDerivAt.fun_sum
    intro i _
    have hp : u + v i ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hu (hv i))
    exact (Real.hasDerivAt_mul_log hp).comp_add_const u (v i)
  have hCd (u : ℝ) (hu : 0 < u) :
      HasDerivAt C
        ((∑ i, (Real.log (u+a i)+1)) - q*(∑ i, (Real.log (u+b i)+1)) -
          (1-q)*(∑ i, (Real.log (u+c i)+1))) u :=
    (((hgd a ha u hu).sub ((hgd b hb u hu).const_mul q))).sub
      ((hgd c hc u hu).const_mul (1-q))
  have hderiv (u : ℝ) (hu : 0 < u) : 0 ≤ deriv C u := by
    rw [(hCd u hu).deriv]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    have H := hlog u hu
    ring_nf at H ⊢
    linarith only [H]
  have hmono (R : ℝ) (hR : 0 < R) : C 0 ≤ C R := by
    have H := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) R) hcont.continuousOn
      (fun z hz => ((hCd z (by rw [interior_Icc] at hz; exact hz.1))).differentiableAt.differentiableWithinAt)
      (fun z hz => hderiv z (by rw [interior_Icc] at hz; exact hz.1))
    exact H ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR.le
  have hbound (R : ℝ) (hR : 0 < R) : C R ≤ M/R := by
    let E (v : ι → ℝ) := ∑ i, (xlogx (R+v i) - xlogx R - v i*(Real.log R+1))
    have hE (v : ι → ℝ) : E v =
        G v R - (Fintype.card ι : ℝ)*xlogx R - (∑ i, v i)*(Real.log R+1) := by
      simp [E, G, Finset.sum_sub_distrib, Finset.sum_mul]
    have hcb : C R = E a - q * E b - (1-q)*E c := by
      rw [hE a, hE b, hE c, hm]
      dsimp [C]
      ring
    have hEa : E a ≤ M/R := by
      simp only [M, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => by simpa only [div_eq_mul_inv] using (xlogx_remainder R (a i) hR (ha i)).2)
    have hEb : 0 ≤ E b := Finset.sum_nonneg (fun i _ => (xlogx_remainder R (b i) hR (hb i)).1)
    have hEc : 0 ≤ E c := Finset.sum_nonneg (fun i _ => (xlogx_remainder R (c i) hR (hc i)).1)
    rw [hcb]
    linarith only [hEa, mul_nonneg hq0 hEb, mul_nonneg (sub_nonneg.mpr hq1) hEc]
  have hzero : C 0 ≤ 0 := by
    by_contra! hp
    let R := (M+1)/C 0
    have hR : 0 < R := by dsimp [R]; positivity
    have h := (le_div_iff₀ hR).mp ((hmono R hR).trans (hbound R hR))
    have he : C 0 * R = M+1 := by dsimp [R]; field_simp
    linarith only [h, he]
  have hL (v : ι → ℝ) : (∑ i, Real.negMulLog (v i)) = - G v 0 := by
    simp only [G, xlogx, Real.negMulLog, zero_add, neg_mul, Finset.sum_neg_distrib]
  rw [hL a, hL b, hL c]
  dsimp [C] at hzero
  linarith only [hzero]

#print axioms PlatypusV2.FourUse.entropy_ge_weighted_of_shifted_logdet
end PlatypusV2.FourUse
