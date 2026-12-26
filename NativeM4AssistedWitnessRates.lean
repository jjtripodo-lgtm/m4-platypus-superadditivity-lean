module
public import NativeM4AssistedOperationalLower
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! All strictly sub-witness coherent-information rates for the literal joint channel. -/
namespace PlatypusV2.PhaseBins
open Matrix Filter
open scoped BigOperators ComplexOrder Kronecker Topology Classical
open PlatypusV2.M4HalfDamping PlatypusV2.M4Logdet

private theorem eta_upper_dyadic {x : ℝ} (hx : 0<x) (k : ℕ) :
    eta x ≤ (k:ℝ)*x*Real.log 2+((2:ℝ)^k)⁻¹-x := by
  let t : ℝ := (2:ℝ)^k
  have ht : 0<t := by dsimp [t]; positivity
  have hlog : Real.log t = (k:ℝ)*Real.log 2 := Real.log_pow _ _
  have hscale : x*(t*x)⁻¹=t⁻¹ := by field_simp
  have h := Real.log_le_sub_one_of_pos (show 0<(t*x)⁻¹ by positivity)
  rw [Real.log_inv] at h
  have hh := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub,hscale] at hh
  calc
    eta x = (k:ℝ)*x*Real.log 2+x*(-Real.log (t*x)) := by
      rw [eta,Real.log_mul ht.ne' hx.ne',hlog]
      ring
    _ ≤ _ := by dsimp [t] at hh; linarith

private theorem eta_lower_dyadic {x : ℝ} (hx : 0<x) {k : ℕ}
    (h : x≤((2:ℝ)^k)⁻¹) :
    (k:ℝ)*x*Real.log 2≤eta x := by
  have hl := Real.log_le_log hx h
  rw [Real.log_inv,Real.log_pow] at hl
  have h := mul_le_mul_of_nonneg_left (neg_le_neg hl) hx.le
  unfold eta
  linarith only [h]

private theorem witness_env_root_bounds :
    (55/100:ℝ)≤ep ∧ ep≤(56/100:ℝ) ∧ (28/1000:ℝ)≤M4HalfDamping.em ∧ M4HalfDamping.em≤(1/32:ℝ) := by
  have hlo : (523/1000:ℝ)<Real.sqrt eDisc := (Real.lt_sqrt (by norm_num)).2 (by norm_num [eDisc])
  have hhi : Real.sqrt eDisc<(525/1000:ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num [eDisc])
  unfold ep M4HalfDamping.em
  norm_num [eTrace]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem jointNats_lt_log_two : jointNats<Real.log 2 := by
  obtain ⟨hep0,hep1,hem0,hem1⟩ := witness_env_root_bounds
  have hl2 : (2/3:ℝ)≤Real.log 2 := by
    have h := Real.sum_range_le_log_div (x:=(1/3:ℝ)) (by norm_num) (by norm_num) 1
    rw [show (1+(1/3:ℝ))/(1-(1/3:ℝ))=2 by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  have hb0 : 0<b0 := by norm_num [b0]
  have hb1 : 0<b1 := by norm_num [b1]
  have hb2 : 0<b2 := by norm_num [b2]
  have hb3 : 0<b3 := by norm_num [b3]
  have heb2 : 0<e2 := by norm_num [e2,b0,b3]
  have hB0 := eta_upper_dyadic hb0 2
  have hB1 := eta_upper_dyadic hb1 6
  have hB2 := eta_upper_dyadic hb2 1
  have hB3 := eta_upper_dyadic hb3 4
  have hE0 := eta_lower_dyadic hb0 (k:=2) (by norm_num [b0])
  have hE1 := eta_lower_dyadic hb1 (k:=6) (by norm_num [b1])
  have hE2 := eta_lower_dyadic heb2 (k:=2) (by norm_num [e2,b0,b3])
  have hEm := eta_lower_dyadic (show 0<M4HalfDamping.em by linarith) (k:=5) (by norm_num; exact hem1)
  have hEm' : 5*(28/1000:ℝ)*Real.log 2≤eta M4HalfDamping.em := by
    calc
      _ ≤ 5*M4HalfDamping.em*Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hem0 (by norm_num : (0:ℝ)≤5))
          (by linarith)
      _ ≤ _ := by simpa using hEm
  have hEp : (242/1000:ℝ)≤eta ep := by
    have hpl := Real.log_le_sub_one_of_pos (show 0<ep by linarith)
    have hmul : (55/100:ℝ)*(44/100) ≤ ep*(1-ep) :=
      mul_le_mul hep0 (by linarith) (by norm_num) (by linarith)
    have h := mul_le_mul_of_nonneg_left (neg_le_neg hpl) (show 0≤ep by linarith)
    unfold eta
    nlinarith only [hmul,h]
  unfold jointNats receiverNats environmentNats
  norm_num [b0,b1,b2,b3,e2] at hB0 hB1 hB2 hB3 hE0 hE1 hE2 ⊢
  linarith only [hB0,hB1,hB2,hB3,hE0,hE1,hE2,hEm',hEp,hl2]

theorem assisted_witnessEntropy_lt_one_bit :
    assistedReceiverEntropy-assistedEnvironmentEntropy < Real.log 2 := by
  have hB : spectralEntropy (actualJointComplexReceiver actualJointComplexInput) joint_complex_receiver_psd
      = spectralNats receiverOutput := by
    convert spectralEntropy_liftComplex receiverOutput receiverOutput_psd_trace.1 using 2
    rw [actualJointComplexInput,actual_joint_complex_receiver,actual_joint_witness_receiver]
  have hE : spectralEntropy (actualJointComplexEnvironment actualJointComplexInput) joint_complex_environment_psd
      = spectralNats environmentOutput := by
    convert spectralEntropy_liftComplex environmentOutput environmentOutput_psd_trace.1 using 2
    rw [actualJointComplexInput,actual_joint_complex_environment,actual_joint_witness_environment]
  have hh : assistedReceiverEntropy-assistedEnvironmentEntropy = jointNats := by
    unfold jointNats
    rw [← receiverOutput_spectralNats,← environmentOutput_spectralNats,← hB,← hE]
    simp only [assistedReceiverEntropy,assistedEnvironmentEntropy,eigenSpectrumEntropy,spectralEntropy,
      Real.negMulLog,neg_mul,mul_neg]
  rw [hh]
  exact jointNats_lt_log_two

section RateChoice

/-- The desired asymptotic target R is in bits per joint use. -/
noncomputable def assistedCodeDimensionAt (r : ℝ) (n : ℕ) : ℕ := 2^⌊r*(n:ℝ)⌋₊

theorem assistedCodeDimensionAt_pos (r : ℝ) (n : ℕ) : 0<assistedCodeDimensionAt r n := by
  unfold assistedCodeDimensionAt
  positivity

theorem assistedCodeDimensionAt_le_exp {r : ℝ} (hr : 0≤r) (n : ℕ) :
    (assistedCodeDimensionAt r n:ℝ) ≤ Real.exp (r*(n:ℝ)*Real.log 2) := by
  unfold assistedCodeDimensionAt
  push_cast
  rw [show (2:ℝ)^⌊r*(n:ℝ)⌋₊ =
        Real.exp ((⌊r*(n:ℝ)⌋₊:ℝ)*Real.log 2) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg _)))
      (Real.log_nonneg (by norm_num)))

theorem assistedCodeDimensionAt_rate {r : ℝ} (hr : 0≤r) :
    Tendsto (fun n : ℕ => Real.log (assistedCodeDimensionAt r n:ℝ)/((n:ℝ)*Real.log 2))
      atTop (𝓝 r) := by
  have hx := (tendsto_nat_floor_mul_div_atTop (R:=ℝ) (a:=r) hr).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply hx.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hlog : Real.log 2≠0 := (Real.log_pos (by norm_num)).ne'
  simp only [Function.comp_apply,assistedCodeDimensionAt,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  field_simp

theorem assistedCodeDimensionAt_eventually_ge_two {r : ℝ} (hr : 0<r) :
    ∀ᶠ n : ℕ in atTop, 2≤assistedCodeDimensionAt r n := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (1/r)
  filter_upwards [ht] with n hn
  have hfloor : 1≤⌊r*(n:ℝ)⌋₊ := (Nat.le_floor_iff (by positivity)).2 (by
    push_cast
    simpa only [mul_comm] using (div_le_iff₀ hr).mp hn)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℕ)≤2) hfloor : (2:ℕ)^1 ≤ _)

theorem assistedCodeDimensionAt_eventually_fits {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    ∀ᶠ n : ℕ in atTop, (assistedCodeDimensionAt r n : ℝ) ≤ 2^n/((n:ℝ)+1)^3 := by
  let b : ℝ := (1-r)*Real.log 2
  have hb : 0<b := mul_pos (sub_pos.mpr hr1) (Real.log_pos (by norm_num))
  have hsmall : ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^3*Real.exp (-(n:ℝ)*b) < 1 :=
    (tendsto_order.1 (assistedPolyExp hb)).2 1 zero_lt_one
  filter_upwards [hsmall] with n hn
  have hp : 0<((n:ℝ)+1)^3 := by positivity
  have he : ((n:ℝ)+1)^3 ≤ Real.exp ((n:ℝ)*b) := by
    have hx := (le_div_iff₀ (Real.exp_pos (-(n:ℝ)*b))).2 hn.le
    simpa [Real.exp_neg,show -(n:ℝ)*b=-((n:ℝ)*b) by ring] using hx
  apply (le_div_iff₀ hp).2
  calc
    _ ≤ Real.exp (r*(n:ℝ)*Real.log 2)*Real.exp ((n:ℝ)*b) :=
      mul_le_mul (assistedCodeDimensionAt_le_exp hr0 n) he hp.le (Real.exp_pos _).le
    _ = (2:ℝ)^n := by
      rw [← Real.exp_add,← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul,
        Real.log_exp]
      congr 1
      dsimp [b]
      ring

theorem assisted_phase_score_at_tendsto {r η gap q : ℝ}
    (hr : 0≤r) (hgap : r*Real.log 2<gap-2*η) (hq0 : 0≤q) (hq1 : q<1) :
    Tendsto (fun n : ℕ =>
      Real.sqrt (2*(assistedCodeDimensionAt r n:ℝ)*((n:ℝ)+1)^3*
        Real.exp (-(n:ℝ)*(gap-2*η))) + 4*((n:ℝ)+1)^3*q^n)
      atTop (𝓝 0) := by
  let b := gap-2*η-r*Real.log 2
  have hb : 0<b := sub_pos.mpr hgap
  have hroot : Tendsto (fun n : ℕ =>
      Real.sqrt (2*(assistedCodeDimensionAt r n:ℝ)*((n:ℝ)+1)^3*
        Real.exp (-(n:ℝ)*(gap-2*η)))) atTop (𝓝 0) := by
    have hh := ((assistedPolyExp hb).const_mul 2).sqrt
    simp only [mul_zero,Real.sqrt_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Filter.Eventually.of_forall fun n => Real.sqrt_nonneg _) (Filter.Eventually.of_forall fun n => ?_)
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ 2*Real.exp (r*(n:ℝ)*Real.log 2)*((n:ℝ)+1)^3*
        Real.exp (-(n:ℝ)*(gap-2*η)) := by
        gcongr
        exact assistedCodeDimensionAt_le_exp hr n
      _ = 2*(((n:ℝ)+1)^3*Real.exp (-(n:ℝ)*b)) := by
        have he : Real.exp (r*(n:ℝ)*Real.log 2)*Real.exp (-(n:ℝ)*(gap-2*η)) =
            Real.exp (-(n:ℝ)*b) := by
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
    have hl : 0< -Real.log q := neg_pos.mpr (Real.log_neg hqp hq1)
    have hh := (assistedPolyExp hl).const_mul 4
    rw [mul_zero] at hh
    refine hh.congr' (Filter.Eventually.of_forall fun n => ?_)
    have ee : Real.exp (-(n:ℝ)*(-Real.log q))=q^n := by
      rw [show -(n:ℝ)*(-Real.log q)=(n:ℝ)*Real.log q by ring,
        Real.exp_nat_mul,Real.exp_log hqp]
    rw [ee]
    ring
  simpa only [add_zero] using hroot.add htail

noncomputable def assistedBlockFitsAt (r : ℝ) (n : ℕ) : Prop :=
  (max (assistedCodeDimensionAt r n) 2 : ℝ) ≤ 2^n/(n+1:ℝ)^3

/-- Finite-prefix convention: use a literal dimension-one physical code if
there are not yet enough words. At every asymptotic length this is the
rounded requested rate, not a subsequence or a heralded success. -/
noncomputable def assistedOperationalDimensionAt (r : ℝ) (n : ℕ) : ℕ :=
  if assistedBlockFitsAt r n then assistedCodeDimensionAt r n else 1

theorem assistedOperationalDimensionAt_pos (r : ℝ) (n : ℕ) :
    0<assistedOperationalDimensionAt r n := by
  unfold assistedOperationalDimensionAt
  split
  · exact assistedCodeDimensionAt_pos _ _
  · decide

theorem assistedBlockFitsAt_eventually {r : ℝ} (hr0 : 0<r) (hr1 : r<1) :
    ∀ᶠ n in atTop, assistedBlockFitsAt r n := by
  filter_upwards [assistedCodeDimensionAt_eventually_fits hr0.le hr1,
    assistedCodeDimensionAt_eventually_ge_two hr0] with n hf hg
  have hTwo : (2:ℝ)≤assistedCodeDimensionAt r n := by exact_mod_cast hg
  simpa [assistedBlockFitsAt,max_eq_left hTwo] using hf

theorem assistedOperationalDimensionAt_rate {r : ℝ} (hr0 : 0<r) (hr1 : r<1) :
    Tendsto (fun n : ℕ => Real.log (assistedOperationalDimensionAt r n:ℝ) /
      ((n:ℝ)*Real.log 2)) atTop (𝓝 r) := by
  apply (assistedCodeDimensionAt_rate hr0.le).congr'
  filter_upwards [assistedBlockFitsAt_eventually hr0 hr1] with n hn
  simp [assistedOperationalDimensionAt,hn]

end RateChoice

/-- Literal finite-code families at actual rate R, with normalized native
encoders and complete native decoders, and uncut Bell fidelity tending to one. -/
def assistedNativeRateAt (r : ℝ) : Prop :=
  ∃ (Enc : ∀ n, Matrix (AssistedInputWords n) (Fin (assistedOperationalDimensionAt r n)) ℂ)
    (Dec : ∀ n, AssistedDecoderDiscard n → Matrix (Fin (assistedOperationalDimensionAt r n))
      (AssistedReceiverWords n) ℂ),
    (∀ n,(Enc n)ᴴ*Enc n=1 ∧ (∑ d,(Dec n d)ᴴ*Dec n d)=1) ∧
    Tendsto (fun n : ℕ => Real.log (assistedOperationalDimensionAt r n:ℝ) /
      ((n:ℝ)*Real.log 2)) atTop (𝓝 r) ∧
    Tendsto (fun n : ℕ => assistedNativeBell n (assistedOperationalDimensionAt r n)
      (Enc n) (Dec n)) atTop (𝓝 1)

/-- Direct operational achievability at every positive rate strictly below
the exact fixed joint witness. No claim of decoding at the witness endpoint
is needed or supplied. -/
theorem assisted_native_rate_below_exact_witness (r : ℝ) (hr0 : 0<r)
    (hrg : r < (assistedReceiverEntropy-assistedEnvironmentEntropy)/Real.log 2) :
    assistedNativeRateAt r := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hrLog : r*Real.log 2 < assistedReceiverEntropy-assistedEnvironmentEntropy := (lt_div_iff₀ hl).mp hrg
  have hr1 : r<1 := by
    by_contra! hn
    have hMul := mul_le_mul_of_nonneg_right hn hl.le
    rw [one_mul] at hMul
    exact (not_lt_of_ge hMul) (hrLog.trans assisted_witnessEntropy_lt_one_bit)
  let η : ℝ := (assistedReceiverEntropy-assistedEnvironmentEntropy-r*Real.log 2)/4
  have hη : 0<η := div_pos (sub_pos.mpr hrLog) (by norm_num)
  have hgap : r*Real.log 2 < assistedReceiverEntropy-assistedEnvironmentEntropy-2*η := by
    dsimp [η]
    linarith only [hrLog]
  obtain ⟨q,hq0,hq1,h⟩ := assisted_native_finite_decoding hη
  let d := assistedOperationalDimensionAt r
  let goodScore (n : ℕ) := (max 0 (1-assistedPhysicalScore n (d n) η q -
    Real.sqrt (assistedPhysicalScore n (d n) η q)))^2
  have codes (n : ℕ) :
      ∃ (Enc : Matrix (AssistedInputWords n) (Fin (d n)) ℂ)
        (Dec : AssistedDecoderDiscard n → Matrix (Fin (d n)) (AssistedReceiverWords n) ℂ),
        Encᴴ*Enc=1 ∧ (∑ z,(Dec z)ᴴ*Dec z)=1 ∧
        (assistedBlockFitsAt r n → goodScore n≤assistedNativeBell n (d n) Enc Dec) := by
    by_cases hn : assistedBlockFitsAt r n
    · have heq : d n=assistedCodeDimensionAt r n := by simp [d,assistedOperationalDimensionAt,hn]
      rw [heq]
      obtain ⟨Enc,Dec,he,hd,hf⟩ := h n _ (assistedCodeDimensionAt_pos r n) hn
      refine ⟨Enc,Dec,he,hd,fun _ => ?_⟩
      simpa [goodScore,heq] using hf
    · have heq : d n=1 := by simp [d,assistedOperationalDimensionAt,hn]
      rw [heq]
      exact ⟨assistedFallbackEncoder n,assistedFallbackDecoder n,assistedFallbackEncoder_gram n,
        assistedFallbackDecoder_complete n,fun hh => False.elim (hn hh)⟩
  choose Enc Dec hEnc hDec hProb using codes
  refine ⟨Enc,Dec,fun n => ⟨hEnc n,hDec n⟩,assistedOperationalDimensionAt_rate hr0 hr1,?_⟩
  have hD : Tendsto (fun n => assistedPhysicalScore n (d n) η q) atTop (𝓝 0) := by
    have ht := assisted_phase_score_at_tendsto hr0.le hgap hq0 hq1
    have hh : Tendsto (fun n => assistedPhysicalScore n (assistedCodeDimensionAt r n) η q) atTop (𝓝 0) := by
      simpa only [assistedPhysicalScore,neg_mul] using ht
    apply hh.congr'
    filter_upwards [assistedBlockFitsAt_eventually hr0 hr1] with n hn
    simp [d,assistedOperationalDimensionAt,hn]
  have hOne : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hZero : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hAA := (hZero.max ((hOne.sub hD).sub hD.sqrt)).pow 2
  have hB : Tendsto goodScore atTop (𝓝 1) := by simpa [goodScore] using hAA
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hB tendsto_const_nhds
  · exact (assistedBlockFitsAt_eventually hr0 hr1).mono fun n hn => hProb n hn
  · exact Filter.Eventually.of_forall fun n =>
      assistedNativeBell_le_one n _ (assistedOperationalDimensionAt_pos r n)
        (Enc n) (hEnc n) (Dec n) (hDec n)

/-- The strict certified one-block inequality yields the exact real target
6039/10000 bits per joint use (not just a lower, approximate target). -/
theorem assisted_native_rate_6039 : assistedNativeRateAt (6039/10000:ℝ) :=
  assisted_native_rate_below_exact_witness _ (by norm_num)
    ((lt_div_iff₀ (Real.log_pos (by norm_num))).mpr assistedSpectralEntropy_gap)

#print axioms assisted_native_rate_below_exact_witness
#print axioms assisted_native_rate_6039
#print axioms assisted_witnessEntropy_lt_one_bit
#print axioms assistedOperationalDimensionAt_rate
#print axioms assisted_phase_score_at_tendsto
end PlatypusV2.PhaseBins
