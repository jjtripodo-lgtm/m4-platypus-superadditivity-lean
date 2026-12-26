module
public import PlatypusV2.M4FiniteDesignScalar
public import PlatypusV2.M4AlignedScalar

@[expose] public section

/-! General projective moment cost, and a fully rational numeric upper
certificate for the 512-moment entropy envelope. No design existence or
physical all-use result at this stronger constant is asserted here. -/
namespace PlatypusV2.M4HighDesignCost
open scoped BigOperators
open PlatypusV2.M4FiniteDesign

noncomputable def costTail (N : ℕ) : ℝ :=
  Real.log (3/2) - 1/3 + 2 / ((N+1:ℝ)*(N+2)*(N+3))

private theorem scalar_log_partial (N : ℕ) {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    (1-p)*Real.log (1-p) ≤
      -∑ j ∈ Finset.range N, (p^(j+1) - p^(j+2))/((j:ℝ)+1) := by
  rcases h₁.eq_or_lt with rfl | h₁
  · simp
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (show |p| < 1 by simpa [abs_of_nonneg h₀] using h₁)
  have hf := hs.summable.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
  rw [hs.tsum_eq] at hf
  have H := mul_le_mul_of_nonneg_left (show Real.log (1-p) ≤ -(∑ j ∈ Finset.range N,
      p^(j+1)/((j:ℝ)+1)) by linarith only [hf]) (sub_nonneg.mpr h₁.le)
  refine H.trans_eq ?_
  rw [mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show p^(j+2)=p^(j+1)*p from pow_succ p (j+1)]
  ring

private theorem scalar_phi_partial (N : ℕ) {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    phi ((3/2)*(1-p)) ≤ (3/2)*(1-p)*Real.log (3/2) -
      (3/2)*∑ j ∈ Finset.range N, (p^(j+1) - p^(j+2))/((j:ℝ)+1) := by
  rcases h₁.eq_or_lt with rfl | h₁
  · simp [phi]
  have hp : 0 < 1-p := by linarith
  unfold phi
  rw [Real.log_mul (by norm_num) hp.ne']
  have H := mul_le_mul_of_nonneg_left (scalar_log_partial N h₀ h₁.le)
    (by norm_num : (0:ℝ) ≤ 3/2)
  linarith only [H]

private theorem triple_telescope (N : ℕ) :
    (∑ j ∈ Finset.range N, 6 / (((j:ℝ)+1)*(j+2)*(j+3)*(j+4))) =
      1/3 - 2 / ((N+1:ℝ)*(N+2)*(N+3)) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    field_simp; ring

theorem finite_projective_moment_cost {I : Type*} [Fintype I] (N : ℕ) (w p : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (ht : ∑ i, w i=1)
    (hm : ∀ m : ℕ, 1 ≤ m → m ≤ N+1 →
      (∑ i, w i * (p i)^m) = 2 / (((m:ℝ)+1)*(m+2))) :
    (∑ i, w i * phi ((3/2)*(1-p i))) ≤ costTail N := by
  let q (i : I) (j : ℕ) := ((p i)^(j+1) - (p i)^(j+2))/((j:ℝ)+1)
  have H : (∑ i, w i * phi ((3/2)*(1-p i))) ≤
      ∑ i, w i * ((3/2)*(1-p i)*Real.log (3/2) - (3/2)*∑ j ∈ Finset.range N, q i j) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (scalar_phi_partial N (hp₀ i) (hp₁ i)) (hw i))
  have hmean : (∑ i, w i * p i) = 1/3 := by
    have h := hm 1 (by omega) (by omega)
    norm_num at h ⊢
    exact h
  have hOne : (∑ i, w i * ((3/2)*(1-p i)*Real.log (3/2))) = Real.log (3/2) := by
    have hh (i : I) : w i * ((3/2)*(1-p i)*Real.log (3/2)) =
        (w i - w i*p i)*(3/2)*Real.log (3/2) := by ring
    simp_rw [hh,← Finset.sum_mul,Finset.sum_sub_distrib,ht,hmean]
    ring
  have hQ (j : ℕ) (hj : j ∈ Finset.range N) :
      (3/2) * (∑ i, w i * q i j) = 6 / (((j:ℝ)+1)*(j+2)*(j+3)*(j+4)) := by
    have hlt := Finset.mem_range.mp hj
    have h1 := hm (j+1) (by omega) (by omega)
    have h2 := hm (j+2) (by omega) (by omega)
    have hh (i : I) : w i*q i j =
        (w i*(p i)^(j+1)-w i*(p i)^(j+2))/((j:ℝ)+1) := by unfold q; ring
    simp_rw [hh,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,
      ← div_eq_mul_inv,h1,h2]
    push_cast
    have hn : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
    field_simp; ring
  have hExp : (∑ i, w i * ((3/2) * ∑ j ∈ Finset.range N, q i j)) =
      ∑ j ∈ Finset.range N, (3/2) * ∑ i, w i * q i j := by
    simp only [← mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hSplit (i : I) :
      w i * ((3/2)*(1-p i)*Real.log (3/2) - (3/2)*∑ j ∈ Finset.range N, q i j) =
      w i * ((3/2)*(1-p i)*Real.log (3/2)) - w i * ((3/2)*∑ j ∈ Finset.range N, q i j) :=
    mul_sub _ _ _
  simp_rw [hSplit,Finset.sum_sub_distrib] at H
  rw [hOne,hExp,Finset.sum_congr rfl hQ,triple_telescope] at H
  unfold costTail
  linarith only [H]

noncomputable def highA : ℝ := Real.exp (costTail 511)
noncomputable def highR : ℝ := 151213605/100000000

private theorem highA_le : highA ≤ 1074796982/1000000000 := by
  let d : ℝ := 1/3 - 2 / ((512:ℝ)*513*514)
  have hd : 0≤d := by norm_num [d]
  have H := Real.sum_le_exp_of_nonneg hd 9
  have hA : highA = (3/2) / Real.exp d := by
    unfold highA
    rw [show costTail 511 = Real.log (3/2) + -d by unfold costTail; dsimp [d]; ring,
      Real.exp_add, Real.exp_log (by norm_num), Real.exp_neg]
    simp only [div_eq_mul_inv]
  rw [hA,div_le_iff₀ (Real.exp_pos d)]
  norm_num [d,Finset.sum_range_succ,Nat.factorial_succ] at H ⊢
  linarith only [H]

private theorem highR_cube :
    1 ≤ (highR-highA)*highR^2 := by
  have H := mul_le_mul_of_nonneg_right highA_le (sq_nonneg highR)
  norm_num [highR] at H ⊢
  linarith only [H]

theorem highR_log_lt : Real.log highR < (596588/1000000 : ℝ) * Real.log 2 := by
  let t : ℝ := (51213605/251213605:ℝ)
  have ht : (1+t)/(1-t)=highR := by norm_num [t,highR]
  have h := Real.log_div_le_sum_range_add (x:=t) (by norm_num [t]) (by norm_num [t]) 8
  rw [ht] at h
  have h₂ : (1+(1/3:ℝ))/(1-(1/3:ℝ))=2 := by norm_num
  have H := Real.sum_range_le_log_div (x := (1/3:ℝ)) (by norm_num) (by norm_num) 8
  rw [h₂] at H
  norm_num [t,Finset.sum_range_succ] at h H
  linarith only [h,H]

noncomputable def highEnvelope (x:ℝ) : ℝ :=
  highA*x + 3 * (x*((1-x)/2)^2)^((1/3:ℝ))

theorem highEnvelope_bound {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    highEnvelope x ≤ highR := by
  let y : ℝ := (1-x)/2
  let u : ℝ := (highR-highA)*x
  let v : ℝ := highR*y
  let b : ℝ := (x*y^2)^((1/3:ℝ))
  have hR : 0<highR := by norm_num [highR]
  have hy : 0≤y := by dsimp [y]; linarith
  have hRA : 0≤highR-highA := by have H := highA_le; norm_num [highR]; linarith
  have hu : 0≤u := mul_nonneg hRA h₀
  have hv : 0≤v := mul_nonneg hR.le hy
  have hxy : 0≤x*y^2 := by positivity
  have hb3 : b^3=x*y^2 := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxy]
    norm_num
  have h1 : 0≤(u-v)^2*(u+8*v) := mul_nonneg (sq_nonneg _) (by positivity)
  have h2 : x*y^2 ≤ u*v^2 := by
    have H := mul_le_mul_of_nonneg_right highR_cube hxy
    calc
      _ = 1*(x*y^2) := by ring
      _ ≤ _ := H
      _ = _ := by dsimp [u,v]; ring
  have h3 : (3*b)^3 ≤ (u+2*v)^3 := by nlinarith only [h1,h2,hb3]
  have h4 : 3*b ≤ u+2*v := by
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3
  have e : highA*x + (u+2*v)=highR := by dsimp [u,v,y]; ring
  change highA*x + 3*b ≤ highR
  linarith only [h4,e]

theorem highEnvelope_nats_lt {x : ℝ} (h₀ : 1/3≤x) (h₁ : x≤1) :
    Real.log (highEnvelope x) < (596588/1000000:ℝ)*Real.log 2 := by
  have hx : 0<x := by linarith
  have hA : 0<highA := Real.exp_pos _
  have hB : 0<highEnvelope x := by unfold highEnvelope; positivity
  exact (Real.log_le_log hB (highEnvelope_bound hx.le h₁)).trans_lt highR_log_lt

open PlatypusV2.M4AlignedScalar

theorem aligned_plus_highCost_le_envelope {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    alignedValue a+costTail 511*a ≤ Real.log (highEnvelope (markedMass a)) := by
  by_cases h0 : a=0
  · subst a
    have H3 : (((1/3:ℝ)*((1-1/3)/2)^2)^((1/3:ℝ)))=1/3 := by
      rw [show (1/3:ℝ)*((1-1/3)/2)^2=(1/3:ℝ)^3 by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hA : 0 < highA := by unfold highA; positivity
    unfold alignedValue markedMass
    norm_num only [zero_add, sub_zero, zero_div, Real.binEntropy_zero, mul_zero, add_zero]
    unfold highEnvelope
    rw [H3]
    exact Real.log_nonneg (by linarith)
  by_cases h1 : a=1
  · subst a
    unfold alignedValue markedMass highEnvelope
    norm_num [Real.binEntropy_one, Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)]
    rw [highA, Real.log_exp]
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm h0)
  have ha1 : a < 1 := lt_of_le_of_ne ha.2 h1
  let x := markedMass a
  let r := resetTail a
  let b := (x*r^2)^((1/3:ℝ))
  have hx : 0 < x := marked_pos ha.1
  have hr : 0 < r := by dsimp [r,resetTail]; linarith
  have hb : 0 < b := Real.rpow_pos_of_pos (mul_pos hx (sq_pos_of_pos hr)) _
  have hA : 0 < highA := by unfold highA; positivity
  have hbx : (1-x)/2=r := by dsimp [x,r,markedMass,resetTail]; ring
  have hbl : Real.log b=(Real.log x+2*Real.log r)/3 := by
    dsimp [b]
    rw [Real.log_rpow (mul_pos hx (sq_pos_of_pos hr)),Real.log_mul hx.ne' (sq_pos_of_pos hr).ne',
      Real.log_pow]
    push_cast
    ring
  have hu : 0 < highA*x/a := div_pos (mul_pos hA hx) ha0
  have hv : 0 < 3*b/(1-a) := div_pos (mul_pos (by norm_num) hb) (sub_pos.mpr ha1)
  have hJ := strictConcaveOn_log_Ioi.concaveOn.2 hu hv ha.1 (sub_nonneg.mpr ha.2)
    (show a+(1-a)=1 by ring)
  change a*Real.log (highA*x/a)+(1-a)*Real.log (3*b/(1-a)) ≤
     Real.log (a*(highA*x/a)+(1-a)*(3*b/(1-a))) at hJ
  have hR : a*(highA*x/a)+(1-a)*(3*b/(1-a)) = highEnvelope x := by
    have hF : a*(highA*x/a) = highA*x := by rw [mul_comm, div_mul_cancel₀ _ ha0.ne']
    have hB : (1-a)*(3*b/(1-a)) = 3*b := by rw [mul_comm, div_mul_cancel₀ _ (sub_pos.mpr ha1).ne']
    rw [hF,hB]
    unfold highEnvelope
    rw [hbx]
  have hVal : alignedValue a+costTail 511*a =
      a*Real.log (highA*x/a)+(1-a)*Real.log (3*b/(1-a)) := by
    rw [alignedValue_eq_entropy ha, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.log_div (mul_pos hA hx).ne' ha0.ne', Real.log_div (mul_pos (by norm_num) hb).ne'
        (sub_pos.mpr ha1).ne', Real.log_mul hA.ne' hx.ne', Real.log_mul (by norm_num) hb.ne',
      hbl, highA, Real.log_exp]
    unfold Real.negMulLog
    dsimp [x,r,markedMass,resetTail]
    ring
  rw [hR] at hJ
  exact hVal ▸ hJ



theorem aligned_plus_highCost_nats_lt {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    alignedValue a + costTail 511*a < (596588/1000000:ℝ)*Real.log 2 :=
  (aligned_plus_highCost_le_envelope ha).trans_lt
    (highEnvelope_nats_lt (by unfold markedMass; linarith [ha.1])
      (by unfold markedMass; linarith [ha.2]))

#print axioms aligned_plus_highCost_nats_lt

#print axioms finite_projective_moment_cost
#print axioms highEnvelope_nats_lt
end PlatypusV2.M4HighDesignCost
