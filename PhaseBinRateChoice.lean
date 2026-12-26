module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
open Filter Topology
namespace PlatypusV2.PhaseBins

noncomputable def assistedCodeDimension (n : ℕ) : ℕ := 2 ^ ⌊(3/5:ℝ)*(n:ℝ)⌋₊

theorem assistedCodeDimension_le_exp (n : ℕ) :
    (assistedCodeDimension n : ℝ) ≤ Real.exp ((3/5:ℝ)*(n:ℝ)*Real.log 2) := by
  unfold assistedCodeDimension
  push_cast
  rw [show (2:ℝ) ^ ⌊(3/5:ℝ)*(n:ℝ)⌋₊ =
        Real.exp ((⌊(3/5:ℝ)*(n:ℝ)⌋₊:ℝ)*Real.log 2) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Real.log_nonneg (by norm_num)))

theorem assistedCodeDimension_rate :
    Tendsto (fun n : ℕ => Real.log (assistedCodeDimension n : ℝ) / ((n:ℝ)*Real.log 2)) atTop
      (𝓝 (3/5:ℝ)) := by
  have hx := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (3/5:ℝ)) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hx.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [Function.comp_apply, assistedCodeDimension, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  field_simp

theorem assistedPolyExp {b : ℝ} (hb : 0<b) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^3 * Real.exp (-(n:ℝ)*b)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 b hb).comp ht
  have h := hp.mul_const (Real.exp b)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply, show (3:ℝ) = ((3:ℕ):ℝ) from rfl, Real.rpow_natCast]
  rw [mul_assoc, ← Real.exp_add]
  have hv : -b*((n:ℝ)+1)+b = -(n:ℝ)*b := by ring
  rw [hv]

theorem assistedCodeDimension_eventually_ge_two :
    ∀ᶠ n : ℕ in atTop, 2 ≤ assistedCodeDimension n := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hfloor : 1 ≤ ⌊(3/5:ℝ)*(n:ℝ)⌋₊ :=
    (Nat.le_floor_iff (by positivity)).2 (by push_cast; linarith)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℕ)≤2) hfloor : (2:ℕ)^1 ≤ _) 

theorem assistedCodeDimension_eventually_fits :
    ∀ᶠ n : ℕ in atTop, (assistedCodeDimension n : ℝ) ≤ (2:ℝ)^n / ((n:ℝ)+1)^3 := by
  let b : ℝ := (1 - 3/5)*Real.log 2
  have hb : 0 < b := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hsmall : ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^3 * Real.exp (-(n:ℝ)*b) < 1 :=
    (tendsto_order.1 (assistedPolyExp hb)).2 1 zero_lt_one
  filter_upwards [hsmall] with n hn
  have hp : 0 < ((n:ℝ)+1)^3 := by positivity
  have he : ((n:ℝ)+1)^3 ≤ Real.exp ((n:ℝ)*b) := by
    have hx := (le_div_iff₀ (Real.exp_pos (-(n:ℝ)*b))).2 hn.le
    simpa [Real.exp_neg, show -(n:ℝ)*b = -((n:ℝ)*b) by ring] using hx
  apply (le_div_iff₀ hp).2
  calc
    _ ≤ Real.exp ((3/5:ℝ)*(n:ℝ)*Real.log 2) * Real.exp ((n:ℝ)*b) :=
      mul_le_mul (assistedCodeDimension_le_exp n) he hp.le (Real.exp_pos _).le
    _ = (2:ℝ)^n := by
      rw [← Real.exp_add, ← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_nat_mul]
      rw [Real.log_exp]
      congr 1
      dsimp [b]
      ring

theorem assisted_phase_score_tendsto {η gap q : ℝ}
    (hgap : (3/5:ℝ)*Real.log 2 < gap - 2*η) (hq0 : 0≤q) (hq1 : q<1) :
    Tendsto (fun n : ℕ =>
      Real.sqrt (2 * (assistedCodeDimension n : ℝ) * ((n:ℝ)+1)^3 *
        Real.exp (-(n:ℝ)*(gap-2*η))) + 4*((n:ℝ)+1)^3*q^n)
      atTop (𝓝 0) := by
  let b := gap - 2*η - (3/5:ℝ)*Real.log 2
  have hb : 0<b := sub_pos.mpr hgap
  have hroot : Tendsto (fun n : ℕ =>
      Real.sqrt (2 * (assistedCodeDimension n : ℝ) * ((n:ℝ)+1)^3 *
        Real.exp (-(n:ℝ)*(gap-2*η)))) atTop (𝓝 0) := by
    have hh := ((assistedPolyExp hb).const_mul 2).sqrt
    simp only [mul_zero, Real.sqrt_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Filter.Eventually.of_forall fun n => Real.sqrt_nonneg _) (Filter.Eventually.of_forall fun n => ?_)
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ 2 * Real.exp ((3/5:ℝ)*(n:ℝ)*Real.log 2) * ((n:ℝ)+1)^3 *
          Real.exp (-(n:ℝ)*(gap-2*η)) := by
        gcongr
        exact assistedCodeDimension_le_exp n
      _ = 2 * (((n:ℝ)+1)^3 * Real.exp (-(n:ℝ)*b)) := by
        have he : Real.exp ((3/5:ℝ)*(n:ℝ)*Real.log 2) *
            Real.exp (-(n:ℝ)*(gap-2*η)) = Real.exp (-(n:ℝ)*b) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [b]
          ring
        rw [← he]
        ring
  have htail : Tendsto (fun n : ℕ => 4*((n:ℝ)+1)^3*q^n) atTop (𝓝 0) := by
    by_cases hq : q=0
    · subst q
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simp [zero_pow (Nat.ne_of_gt hn)]
    have hqp : 0<q := lt_of_le_of_ne hq0 (Ne.symm hq)
    have hl : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hqp hq1)
    have hh := (assistedPolyExp hl).const_mul 4
    rw [mul_zero] at hh
    refine hh.congr' (Filter.Eventually.of_forall fun n => ?_)
    have ee : Real.exp (-(n:ℝ)*(-Real.log q)) = q^n := by
      rw [show -(n:ℝ) * (-Real.log q) = (n:ℝ)*Real.log q by ring,
        Real.exp_nat_mul, Real.exp_log hqp]
    rw [ee]
    ring
  simpa only [add_zero] using hroot.add htail

#print axioms assistedCodeDimension_rate
#print axioms assistedCodeDimension_eventually_fits
#print axioms assisted_phase_score_tendsto
end PlatypusV2.PhaseBins
