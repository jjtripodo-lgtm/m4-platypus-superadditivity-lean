module
public import NativeM4OperationalUpper
public import PlatypusV2.M4HalfDampingSelfComplement

@[expose] public section

/-! Literal zero operational rate for half damping alone in the same
unconditioned finite Kraus encoder/decoder model as the M4 weak converse.
No quantum coding theorem or capacity-as-coherent-information definition. -/
open Matrix Finset Set Filter
open scoped Matrix BigOperators ComplexOrder Topology
open HeterogeneousPlatypus.OperationalConverse PlatypusTraceExpVariational
open PlatypusSpectralEffects PlatypusHockeyScaling PlatypusReverseProfile PlatypusMatrixLogWeights

namespace PlatypusV2.M4HalfDamping
noncomputable section
set_option linter.unusedSectionVars false

def halfCodeIso (n : ℕ) : Matrix (HalfDampingWords n×HalfDampingWords n) (HalfDampingWords n) ℂ :=
  fun b a => (halfTensorAmp a b.1 b.2:ℂ)

theorem half_code_iso_gram (n : ℕ) : (halfCodeIso n)ᴴ*halfCodeIso n=1 := by
  have hW (a a' : Fin 2) :
      (∑ e : Fin 2,∑ b : Fin 2,dampingAmp a b e*dampingAmp a' b e)=if a=a' then 1 else 0 := by
    have hsq : (Real.sqrt 2:ℝ)⁻¹*(Real.sqrt 2)⁻¹=1/2 := by
      rw [← _root_.mul_inv_rev,Real.mul_self_sqrt (by norm_num)]
      norm_num
    fin_cases a <;> fin_cases a' <;> norm_num [dampingAmp,Fin.sum_univ_succ,hsq]
  ext a a'
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply,halfCodeIso,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,← Complex.ofReal_sum]
  change (((∑ e,∑ b,tensorAmp dampingAmp a b e * tensorAmp dampingAmp a' b e) : ℝ):ℂ) = _
  rw [tensorAmp_orthonormal dampingAmp hW]
  by_cases h : a=a' <;> simp [Matrix.one_apply,h]

variable {n : ℕ} {κ γ α : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype γ] [Fintype α]

def halfPureWord (ψ : Matrix (HalfDampingWords n) κ ℂ) :
    Matrix (HalfDampingWords n×HalfDampingWords n) κ ℂ := halfCodeIso n * ψ

def halfRegroupedPureWord (ψ : Matrix (HalfDampingWords n) κ ℂ) :
    Matrix (κ×HalfDampingWords n) (HalfDampingWords n) ℂ :=
  fun rb e => halfPureWord ψ (rb.2,e) rb.1

def halfPurePredecoder (ψ : Matrix (HalfDampingWords n) κ ℂ) :
    Matrix (κ×HalfDampingWords n) (κ×HalfDampingWords n) ℂ :=
  halfRegroupedPureWord ψ * (halfRegroupedPureWord ψ)ᴴ

private theorem half_full_dilation_entry (ρ : Matrix (HalfDampingWords n) (HalfDampingWords n) ℂ)
    (b b' e e' : HalfDampingWords n) :
    (halfCodeIso n*ρ*(halfCodeIso n)ᴴ) (b,e) (b',e') =
      ∑ a,∑ a',ρ a a'*(halfTensorAmp a b e : ℂ)*(halfTensorAmp a' b' e' : ℂ) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply (M := halfCodeIso n),Matrix.conjTranspose_apply,halfCodeIso,
    Complex.star_def,Complex.conj_ofReal]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
  ring

theorem half_pure_marginal_receiver (ψ : Matrix (HalfDampingWords n) κ ℂ) :
    decodedMarginal (halfPurePredecoder ψ)=halfReceiver (ψ*ψᴴ) := by
  have H : halfCodeIso n*(ψ*ψᴴ)*(halfCodeIso n)ᴴ = halfPureWord ψ * (halfPureWord ψ)ᴴ := by
    simp only [halfPureWord,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  ext b b'
  unfold halfReceiver
  simp_rw [← half_full_dilation_entry (ψ*ψᴴ),H]
  unfold decodedMarginal halfPurePredecoder
  simp only [Matrix.sum_apply,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    halfRegroupedPureWord]
  exact Finset.sum_comm

theorem half_pure_marginal_environment (ψ : Matrix (HalfDampingWords n) κ ℂ) :
    ((halfRegroupedPureWord ψ)ᴴ*halfRegroupedPureWord ψ)ᵀ = halfEnvironment (ψ*ψᴴ) := by
  have H : halfCodeIso n*(ψ*ψᴴ)*(halfCodeIso n)ᴴ = halfPureWord ψ * (halfPureWord ψ)ᴴ := by
    simp only [halfPureWord,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  ext e e'
  unfold halfEnvironment
  simp_rw [← half_full_dilation_entry (ψ*ψᴴ),H]
  simp only [Matrix.transpose_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    halfRegroupedPureWord,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

theorem half_receiver_trace (ρ : Matrix (HalfDampingWords n) (HalfDampingWords n) ℂ) :
    (halfReceiver ρ).trace=ρ.trace := by
  rw [← show (halfCodeIso n*ρ*(halfCodeIso n)ᴴ).trace = (halfReceiver ρ).trace from by
    simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,halfReceiver,half_full_dilation_entry]]
  rw [Matrix.trace_mul_cycle,half_code_iso_gram,one_mul]

theorem halfPurePredecoder_psd (ψ : Matrix (HalfDampingWords n) κ ℂ) :
    (halfPurePredecoder ψ).PosSemidef := posSemidef_self_mul_conjTranspose _

theorem halfPurePredecoder_trace (ψ : Matrix (HalfDampingWords n) κ ℂ) :
    (halfPurePredecoder ψ).trace = (ψ*ψᴴ).trace := by
  calc
    _ = (decodedMarginal (halfPurePredecoder ψ)).trace := (decodedMarginal_trace _).symm
    _ = _ := by rw [half_pure_marginal_receiver,half_receiver_trace]

/-- Total entropy function permits applying the unchanged literal native
self-complementary statement without a proof-index cast at each side. -/
def halfEntropy (σ : Matrix (HalfDampingWords n) (HalfDampingWords n) ℂ) : ℝ := by
  classical
  exact if h : σ.IsHermitian then matEntropy h else 0

theorem half_entropy_hermitian {σ : Matrix (HalfDampingWords n) (HalfDampingWords n) ℂ}
    (h : σ.IsHermitian) : halfEntropy σ=matEntropy h := by
  classical
  simp [halfEntropy,h]

theorem half_pure_predecoder_coherent_zero (ψ : Matrix (HalfDampingWords n) κ ℂ) :
    let hA := halfPurePredecoder_psd ψ
    matEntropy (decodedMarginal_psd hA).isHermitian - matEntropy hA.isHermitian=0 := by
  dsimp only
  have hR := half_entropy_hermitian (decodedMarginal_psd (halfPurePredecoder_psd ψ)).isHermitian
  let W := halfRegroupedPureWord ψ
  have hBE : matEntropy (halfPurePredecoder_psd ψ).isHermitian =
      halfEntropy ((Wᴴ*W)ᵀ) :=
    (pure_gram_transpose_entropy_agrees W).trans (half_entropy_hermitian _).symm
  rw [← hR,hBE,half_pure_marginal_receiver,show (Wᴴ*W)ᵀ=halfEnvironment (ψ*ψᴴ) from
    half_pure_marginal_environment ψ]
  exact halfDamping_all_block_entropy_difference_zero (ψ*ψᴴ) halfEntropy

def halfEncoderMass (L : Matrix (HalfDampingWords n) κ ℂ) : ℝ := (L*Lᴴ).trace.re

-- Branch normalization specialized to the half-damping physical amplitudes.
omit [DecidableEq κ] [Nonempty κ] in
theorem halfEncoderMass_nonneg (L : Matrix (HalfDampingWords n) κ ℂ) : 0 ≤ halfEncoderMass L :=
  (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose L).trace_nonneg).1

omit [Nonempty κ] in
theorem halfEncoderMass_sum (L : γ → Matrix (HalfDampingWords n) κ ℂ) (hL : (∑ a, (L a)ᴴ*L a)=1) :
    ∑ a, halfEncoderMass (L a) = (Fintype.card κ:ℝ) := by
  unfold halfEncoderMass
  simp_rw [Matrix.trace_mul_comm (L _) (L _)ᴴ]
  rw [← Complex.re_sum, ← Matrix.trace_sum,hL,Matrix.trace_one]
  norm_cast

omit [DecidableEq κ] [Nonempty κ] in
theorem halfEncoder_gram_trace_real (L : Matrix (HalfDampingWords n) κ ℂ) :
    (L*Lᴴ).trace = (halfEncoderMass L : ℂ) := by
  apply Complex.ext
  · rfl
  · rw [(posSemidef_self_mul_conjTranspose L).isHermitian.trace_eq_sum_eigenvalues,Complex.im_sum]
    simp

omit [DecidableEq κ] [Nonempty κ] [Fintype κ] in
theorem halfPurePredecoder_real_scale (L : Matrix (HalfDampingWords n) κ ℂ) (s : ℝ) :
    halfPurePredecoder ((s:ℂ) • L) = ((s*s:ℝ):ℂ) • halfPurePredecoder L := by
  have h : halfRegroupedPureWord ((s:ℂ) • L) = (s:ℂ) • halfRegroupedPureWord L := by
    ext rb e
    simp [halfRegroupedPureWord,halfPureWord,Matrix.mul_smul,Matrix.smul_apply]
  unfold halfPurePredecoder
  rw [h,conjTranspose_smul]
  simp only [Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_mul]

omit [DecidableEq κ] [Nonempty κ] in
theorem halfNormalizeEncoder_gram_trace (L : Matrix (HalfDampingWords n) κ ℂ) (ht : 0 < halfEncoderMass L) :
    let ψ := (((Real.sqrt (halfEncoderMass L))⁻¹ : ℝ) : ℂ) • L
    (ψ*ψᴴ).trace = 1 := by
  let s := (Real.sqrt (halfEncoderMass L))⁻¹
  have hs : s*s = (halfEncoderMass L)⁻¹ := by
    unfold s
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt ht.le]
  change (((s:ℂ) • L) * ((s:ℂ) • L)ᴴ).trace = 1
  rw [conjTranspose_smul]
  simp only [Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,
    smul_eq_mul,← Complex.ofReal_mul,hs,halfEncoder_gram_trace_real,Complex.ofReal_inv]
  exact inv_mul_cancel₀ (show (halfEncoderMass L : ℂ) ≠ 0 by exact_mod_cast ht.ne')

/-- With M code dimensions, applying each encoder Kraus operator to
half of the normalized Bell vector gives the corresponding pure amplitude
matrix divided by sqrt(M). This definition expands the resulting mixture
directly in the native Stinespring coordinates. -/
noncomputable def halfEncoderPredecoderMixture (L : γ → Matrix (HalfDampingWords n) κ ℂ) :
    Matrix (κ × (HalfDampingWords n)) (κ × (HalfDampingWords n)) ℂ :=
  (((Fintype.card κ : ℂ)⁻¹) • ∑ a, halfPurePredecoder (L a))

noncomputable def halfPhysicalBellCodeFidelity (L : γ → Matrix (HalfDampingWords n) κ ℂ)
    (D : α → Matrix κ (HalfDampingWords n) ℂ) : ℝ :=
  (krausApply (liftedDecoder D) (halfEncoderPredecoderMixture L)*bellEffect).trace.re

theorem half_choose_normalized_encoder_branch
    (L : γ → Matrix (HalfDampingWords n) κ ℂ) (hL : (∑ a, (L a)ᴴ*L a)=1)
    (D : α → Matrix κ (HalfDampingWords n) ℂ) (hD : (∑ a, (D a)ᴴ*D a)=1) :
    ∃ ψ : Matrix (HalfDampingWords n) κ ℂ, (ψ*ψᴴ).trace = 1 ∧
      halfPhysicalBellCodeFidelity L D ≤
        (krausApply (liftedDecoder D) (halfPurePredecoder ψ)*bellEffect).trace.re := by
  let P := krausPull (liftedDecoder D) bellEffect
  let t a := halfEncoderMass (L a)
  let G a := pairing (halfPurePredecoder (L a)) P
  let M := (Fintype.card κ:ℝ)
  let w a := t a/M
  let f a := G a/t a
  have hM : 0 < M := by unfold M; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card κ)
  have ht (a : γ) : 0 ≤ t a := halfEncoderMass_nonneg _
  have hw0 (a : γ) : 0 ≤ w a := div_nonneg (ht a) hM.le
  have hw1 : ∑ a, w a = 1 := by
    change (∑ a, t a/M) = 1
    rw [← Finset.sum_div,show (∑ a, t a)=M from halfEncoderMass_sum L hL,div_self hM.ne']
  have hP : Effect P := krausPull_effect _ (liftedDecoder_complete D hD)
    bellEffect_psd complement_bellEffect_psd
  have hscale (a : γ) : w a*f a = G a/M := by
    by_cases H : 0 < t a
    · unfold w f
      field_simp [hM.ne',H.ne']
    · have hs : t a = 0 := le_antisymm (le_of_not_gt H) (ht a)
      have hApsd := halfPurePredecoder_psd (L a)
      have hlo := pairing_psd_nonneg hApsd hP
      have hhi := pairing_psd_nonneg hApsd (effect_complement hP)
      rw [pairing_complement,halfPurePredecoder_trace] at hhi
      change 0 ≤ G a at hlo
      change 0 ≤ t a - G a at hhi
      have hG : G a = 0 := by linarith only [hlo,hhi,hs]
      simp [w,f,hs,hG]
  have hsum : halfPhysicalBellCodeFidelity L D = ∑ a, w a*f a := by
    unfold halfPhysicalBellCodeFidelity halfEncoderPredecoderMixture
    rw [← krausPull_trace_pair, ← pairing_trace]
    have hr : ((Fintype.card κ : ℂ)⁻¹) = ((M⁻¹:ℝ):ℂ) := by simp [M]
    rw [hr,pairing_real_smul,pairing_trace,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
    simp_rw [hscale,div_eq_mul_inv]
    change M⁻¹ * (∑ i, G i) = ∑ i, G i*M⁻¹
    rw [← Finset.sum_mul,mul_comm]
  obtain ⟨a,ha,hf⟩ := choose_positive_fidelity_branch w f hw0 hw1 hsum.le
  have ht0 : 0 < t a := by
    by_contra! H
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg H hM.le)) ha
  let s := (Real.sqrt (t a))⁻¹
  let ψ : Matrix (HalfDampingWords n) κ ℂ := (s:ℂ) • L a
  have hs : s*s = (t a)⁻¹ := by
    unfold s
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt ht0.le]
  refine ⟨ψ,halfNormalizeEncoder_gram_trace (L a) ht0,hf.trans_eq ?_⟩
  rw [← krausPull_trace_pair, ← pairing_trace]
  change f a = pairing (halfPurePredecoder ((s:ℂ) • L a)) P
  rw [halfPurePredecoder_real_scale,pairing_real_smul,hs]
  unfold f G
  rw [div_eq_mul_inv,mul_comm]



/-- Arbitrary finite physical Kraus encoder and decoder families. The
predecoder entropy difference is derived for the actual channel above. -/
theorem half_physical_finite_weak_converse
    (L : γ → Matrix (HalfDampingWords n) κ ℂ) (hL : (∑ a, (L a)ᴴ*L a)=1)
    (D : α → Matrix κ (HalfDampingWords n) ℂ) (hD : (∑ a, (D a)ᴴ*D a)=1)
    {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) (1/2)) (hfid : 1-ε≤halfPhysicalBellCodeFidelity L D) :
    (1-2*ε)*Real.log (Fintype.card κ : ℝ) ≤ Real.binEntropy ε := by
  obtain ⟨ψ,hψ,hf⟩ := half_choose_normalized_encoder_branch L hL D hD
  have hA := halfPurePredecoder_psd ψ
  have hA1 : (halfPurePredecoder ψ).trace.re=1 := by
    rw [halfPurePredecoder_trace,hψ,Complex.one_re]
  have hpre : matEntropy (decodedMarginal_psd hA).isHermitian-matEntropy hA.isHermitian≤(n:ℝ)*0 := by
    rw [half_pure_predecoder_coherent_zero,mul_zero]
  simpa only [mul_zero,zero_add] using
    finite_matrix_code_converse D hD hA hA1 hε (show (0:ℝ)≤0 from le_rfl) (hfid.trans hf) hpre

/-- The vanishing-error operational rate of half damping alone is at most
zero in bits per use; successful codes may use arbitrary joint Kraus
encoding and decoding across the whole block. -/
theorem half_operational_weak_converse_bits
    (K G J : ℕ → Type*) [∀ n, Fintype (K n)] [∀ n, Fintype (G n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (K n)] [∀ n, Nonempty (K n)]
    (L : ∀ n, G n → Matrix (HalfDampingWords n) (K n) ℂ)
    (D : ∀ n, J n → Matrix (K n) (HalfDampingWords n) ℂ)
    (hL : ∀ n, (∑ a, (L n a)ᴴ*L n a)=1)
    (hD : ∀ n, (∑ a, (D n a)ᴴ*D n a)=1)
    (ε : ℕ → ℝ) (R : ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hF : ∀ᶠ n in atTop, ε n∈Icc (0:ℝ) (1/2) ∧ 1-ε n≤halfPhysicalBellCodeFidelity (L n) (D n))
    (hR : ∀ s>0, ∀ᶠ n in atTop, R-s ≤ Real.log (Fintype.card (K n):ℝ)/((n:ℝ)*Real.log 2)) :
    R≤0 := by
  have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb (s : ℝ) (hs : 0<s) :
      ∀ᶠ n in atTop, 0<n ∧ ε n ∈ Icc (0:ℝ) (1/2) ∧
        R*Real.log 2-s ≤ Real.log (Fintype.card (K n):ℝ)/(n:ℝ) ∧
      (1-2*ε n)*Real.log (Fintype.card (K n):ℝ) ≤ (n:ℝ)*0+Real.binEntropy (ε n) := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hF,hR (s/Real.log 2) (div_pos hs hLog)] with n hn hFn hRn
    obtain ⟨hεn,hfid⟩ := hFn
    refine ⟨hn,hεn,?_,by simpa using half_physical_finite_weak_converse (L n) (hL n) (D n) (hD n) hεn hfid⟩
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    apply (le_div_iff₀ hn').mpr
    have H := (le_div_iff₀ (mul_pos hn' hLog)).mp hRn
    have hes : (s/Real.log 2)*Real.log 2=s := div_mul_cancel₀ s hLog.ne'
    have he : (R-s/Real.log 2)*((n:ℝ)*Real.log 2)=(R*Real.log 2-s)*(n:ℝ) := by
      calc
        _ = ((R-s/Real.log 2)*Real.log 2)*(n:ℝ) := by ring
        _ = _ := by rw [sub_mul,hes]
    simpa only [he] using H
  apply le_of_mul_le_mul_right _ hLog
  rw [zero_mul]
  by_contra! h
  let s := (R*Real.log 2)/2
  have hs : 0<s := half_pos h
  have H := weak_converse_of_block_bounds hε hi (hb s hs)
  dsimp [s] at H
  linarith only [h,H]

#print axioms half_code_iso_gram
#print axioms half_pure_marginal_receiver
#print axioms half_pure_marginal_environment
#print axioms half_pure_predecoder_coherent_zero
#print axioms half_choose_normalized_encoder_branch
#print axioms half_physical_finite_weak_converse
#print axioms half_operational_weak_converse_bits

end
end PlatypusV2.M4HalfDamping
