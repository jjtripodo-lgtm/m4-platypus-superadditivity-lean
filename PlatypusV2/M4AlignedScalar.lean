module
public import PlatypusV2.M4FiniteDesignScalar
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Exact one-site marginal utility of the aligned M4, with the certified
sixth-moment cost and no numerical extremizer premise. -/
namespace PlatypusV2.M4AlignedScalar
open M4FiniteDesignEnvelope
open scoped BigOperators

noncomputable def markedMass (a : ℝ) := a+(1-a)/3
noncomputable def resetTail (a : ℝ) := (1-a)/3
noncomputable def alignedValue (a : ℝ) :=
  markedMass a * Real.binEntropy (a/markedMass a)
noncomputable def planeCost : ℝ := Real.log (3/2)-55/168

theorem marked_pos {a : ℝ} (ha : 0 ≤ a) : 0 < markedMass a := by
  unfold markedMass
  linarith

theorem alignedValue_eq_entropy {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    alignedValue a = Real.binEntropy a +(1-a)*Real.log 3 -
      (Real.negMulLog (markedMass a)+2*Real.negMulLog (resetTail a)) := by
  let x := markedMass a
  let r := resetTail a
  have hx : 0 < x := marked_pos ha.1
  have h1 : x*(a/x)=a := by rw [mul_comm, div_mul_cancel₀ _ hx.ne']
  have hr : x*(1-a/x)=r := by
    rw [mul_sub, mul_one, h1]
    dsimp [x,r,markedMass,resetTail]
    ring
  have H := Real.negMulLog_mul x (a/x)
  have H' := Real.negMulLog_mul x (1-a/x)
  rw [h1] at H
  rw [hr] at H'
  have hr3 : 3*r = 1-a := by dsimp [r, resetTail]; ring
  have HT := Real.negMulLog_mul 3 r
  rw [hr3, show Real.negMulLog (3:ℝ) = -3*Real.log 3 from rfl] at HT
  have hx2 : a/x+(1-a/x)=1 := by ring
  unfold alignedValue
  change x * Real.binEntropy (a/x) = Real.binEntropy a+(1-a)*Real.log 3 -
    (Real.negMulLog x+2*Real.negMulLog r)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  nlinarith only [H,H',HT,congrArg (fun p => p*Real.log 3) hr3,
    congrArg (fun p => p * Real.negMulLog x) hx2]

theorem alignedValue_concave : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) alignedValue := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro a ha b hb u v hu hv huv
  let c := u*a+v*b
  have hc : 0 ≤ c := add_nonneg (mul_nonneg hu ha.1) (mul_nonneg hv hb.1)
  have haX := marked_pos ha.1
  have hbX := marked_pos hb.1
  have hcX := marked_pos hc
  have hX : u*markedMass a+v*markedMass b=markedMass c := by
    unfold markedMass c
    linear_combination (1/3:ℝ)*huv
  have hux : 0 ≤ u*markedMass a/markedMass c := div_nonneg (mul_nonneg hu haX.le) hcX.le
  have hvx : 0 ≤ v*markedMass b/markedMass c := div_nonneg (mul_nonneg hv hbX.le) hcX.le
  have hs : u*markedMass a/markedMass c+v*markedMass b/markedMass c=1 := by
    rw [← add_div, hX, div_self hcX.ne']
  have hqa : a/markedMass a ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg ha.1 haX.le, (div_le_one haX).2 (by unfold markedMass; linarith [ha.2])⟩
  have hqb : b/markedMass b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hb.1 hbX.le, (div_le_one hbX).2 (by unfold markedMass; linarith [hb.2])⟩
  have harg : u*markedMass a/markedMass c*(a/markedMass a)+
      v*markedMass b/markedMass c*(b/markedMass b)=c/markedMass c := by
    dsimp [c]
    field_simp [haX.ne',hbX.ne',hcX.ne']
  have hJ := Real.strictConcave_binEntropy.concaveOn.2 hqa hqb hux hvx hs
  change u*alignedValue a+v*alignedValue b ≤ alignedValue c
  simp only [smul_eq_mul, harg] at hJ
  have H := mul_le_mul_of_nonneg_left hJ hcX.le
  have huX : markedMass c*(u*markedMass a/markedMass c) = u*markedMass a := by
    rw [mul_comm, div_mul_cancel₀ _ hcX.ne']
  have hvX : markedMass c*(v*markedMass b/markedMass c) = v*markedMass b := by
    rw [mul_comm, div_mul_cancel₀ _ hcX.ne']
  rw [mul_add, ← mul_assoc, huX, ← mul_assoc (markedMass c), hvX] at H
  unfold alignedValue
  linarith only [H]

theorem aligned_plus_planeCost_le_envelope {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    alignedValue a+planeCost*a ≤ Real.log (finiteEnvelope (markedMass a)) := by
  by_cases h0 : a=0
  · subst a
    have H3 : (((1/3:ℝ)*((1-1/3)/2)^2)^((1/3:ℝ)))=1/3 := by
      rw [show (1/3:ℝ)*((1-1/3)/2)^2=(1/3:ℝ)^3 by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hA : 0 < factorA := by unfold factorA; positivity
    unfold alignedValue markedMass
    norm_num only [zero_add, sub_zero, zero_div, Real.binEntropy_zero, mul_zero, add_zero]
    unfold finiteEnvelope
    rw [H3]
    exact Real.log_nonneg (by linarith)
  by_cases h1 : a=1
  · subst a
    unfold alignedValue markedMass finiteEnvelope
    norm_num [Real.binEntropy_one, Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)]
    rw [factorA_eq_exp_cost, Real.log_exp]
    exact le_rfl
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm h0)
  have ha1 : a < 1 := lt_of_le_of_ne ha.2 h1
  let x := markedMass a
  let r := resetTail a
  let b := (x*r^2)^((1/3:ℝ))
  have hx : 0 < x := marked_pos ha.1
  have hr : 0 < r := by dsimp [r,resetTail]; linarith
  have hb : 0 < b := Real.rpow_pos_of_pos (mul_pos hx (sq_pos_of_pos hr)) _
  have hA : 0 < factorA := by unfold factorA; positivity
  have hbx : (1-x)/2=r := by dsimp [x,r,markedMass,resetTail]; ring
  have hbl : Real.log b=(Real.log x+2*Real.log r)/3 := by
    dsimp [b]
    rw [Real.log_rpow (mul_pos hx (sq_pos_of_pos hr)),Real.log_mul hx.ne' (sq_pos_of_pos hr).ne',
      Real.log_pow]
    push_cast
    ring
  have hu : 0 < factorA*x/a := div_pos (mul_pos hA hx) ha0
  have hv : 0 < 3*b/(1-a) := div_pos (mul_pos (by norm_num) hb) (sub_pos.mpr ha1)
  have hJ := strictConcaveOn_log_Ioi.concaveOn.2 hu hv ha.1 (sub_nonneg.mpr ha.2)
    (show a+(1-a)=1 by ring)
  change a*Real.log (factorA*x/a)+(1-a)*Real.log (3*b/(1-a)) ≤
     Real.log (a*(factorA*x/a)+(1-a)*(3*b/(1-a))) at hJ
  have hR : a*(factorA*x/a)+(1-a)*(3*b/(1-a)) = finiteEnvelope x := by
    have hF : a*(factorA*x/a) = factorA*x := by rw [mul_comm, div_mul_cancel₀ _ ha0.ne']
    have hB : (1-a)*(3*b/(1-a)) = 3*b := by rw [mul_comm, div_mul_cancel₀ _ (sub_pos.mpr ha1).ne']
    rw [hF,hB]
    unfold finiteEnvelope
    rw [hbx]
  have hVal : alignedValue a+planeCost*a =
      a*Real.log (factorA*x/a)+(1-a)*Real.log (3*b/(1-a)) := by
    rw [alignedValue_eq_entropy ha, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.log_div (mul_pos hA hx).ne' ha0.ne', Real.log_div (mul_pos (by norm_num) hb).ne'
        (sub_pos.mpr ha1).ne', Real.log_mul hA.ne' hx.ne', Real.log_mul (by norm_num) hb.ne',
      hbl, factorA_eq_exp_cost, Real.log_exp]
    unfold planeCost Real.negMulLog
    dsimp [x,r,markedMass,resetTail]
    ring
  rw [hR] at hJ
  exact hVal ▸ hJ

theorem aligned_plus_planeCost_nats_lt {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    alignedValue a+planeCost*a < (6005/10000:ℝ)*Real.log 2 :=
  (aligned_plus_planeCost_le_envelope ha).trans_lt
    (finiteEnvelope_nats_lt (by unfold markedMass; linarith [ha.1])
      (by unfold markedMass; linarith [ha.2]))

#print axioms alignedValue_eq_entropy
#print axioms alignedValue_concave
#print axioms aligned_plus_planeCost_nats_lt
end PlatypusV2.M4AlignedScalar
