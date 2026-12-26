module
public import PhaseBinUncutDecoupling
public import PhaseBinRateChoice
public import PhaseBinBellDecoder
public import PhaseBinBellCeiling
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-! Native receiver-coordinate unrotation of the literal Kraus decoder.
The environment basis change is only a relabeling of the discarded pure
purification; it leaves the actual Bell probability unchanged. -/
namespace PlatypusV2.PhaseBins
open Matrix
open scoped BigOperators Kronecker MatrixOrder ComplexOrder Classical

section Rotate
variable {G B E D : Type*}
  [Fintype G] [DecidableEq G] [Nonempty G] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]

omit [Fintype G] [DecidableEq G] [Nonempty G] [DecidableEq B] [DecidableEq E] in
theorem rotateOutputBasis_kronecker (U : Matrix B B ℂ) (Z : Matrix E E ℂ)
    (V : Matrix (B×E) G ℂ) :
    rotateOutputBasis U Z V = (Uᴴ ⊗ₖ Zᴴ)*V := by
  ext ⟨b,e⟩ x
  simp only [rotateOutputBasis,Matrix.mul_apply,bipartiteColumn,Matrix.transpose_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b' _
  apply Finset.sum_congr rfl
  intro e' _
  ring

omit [DecidableEq G] [Nonempty G] [DecidableEq B] [DecidableEq E] in
theorem rotateOutputBasis_right_mul {K : Type*} (U : Matrix B B ℂ) (Z : Matrix E E ℂ)
    (V : Matrix (B×E) G ℂ) (C : Matrix G K ℂ) :
    rotateOutputBasis U Z (V*C) = rotateOutputBasis U Z V * C := by
  rw [rotateOutputBasis_kronecker,rotateOutputBasis_kronecker,Matrix.mul_assoc]

noncomputable def nativeDecoderOfRotated (U : Matrix B B ℂ) (K : D→Matrix G B ℂ) :
    D→Matrix G B ℂ := fun d => K d * Uᴴ

omit [DecidableEq G] [Nonempty G] [DecidableEq D] in
theorem nativeDecoderOfRotated_complete (U : Matrix B B ℂ) (hU : U*Uᴴ=1)
    (K : D→Matrix G B ℂ) (hK : (∑ d,(K d)ᴴ*K d)=1) :
    (∑ d,(nativeDecoderOfRotated U K d)ᴴ * nativeDecoderOfRotated U K d)=1 := by
  simp only [nativeDecoderOfRotated,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have h (d : D) : U*(K d)ᴴ*(K d*Uᴴ) = U*((K d)ᴴ*K d)*Uᴴ := by
    simp only [Matrix.mul_assoc]
  simp_rw [h]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,hK,Matrix.mul_one,hU]

omit [DecidableEq G] [Nonempty G] [DecidableEq B] [DecidableEq E] in
theorem decodedAmplitude_rotateOutputBasis
    (U : Matrix B B ℂ) (Z : Matrix E E ℂ) (V : Matrix (B×E) G ℂ) (K : D→Matrix G B ℂ) :
    decodedAmplitude (uniformIsometryParentAmp (rotateOutputBasis U Z V)) K =
      decodedAmplitude (uniformIsometryParentAmp V) (nativeDecoderOfRotated U K) *
        (Zᴴᵀ ⊗ₖ (1 : Matrix D D ℂ)) := by
  ext ⟨g,r⟩ ⟨e,d⟩
  let s : ℂ := Real.sqrt ((Fintype.card G:ℝ)⁻¹)
  have hRight :
      (decodedAmplitude (uniformIsometryParentAmp V) (nativeDecoderOfRotated U K) *
        (Zᴴᵀ ⊗ₖ (1 : Matrix D D ℂ))) (g,r) (e,d) =
      ∑ f : E, (∑ b : B, (s*V (b,f) g) * (K d * Uᴴ) r b) * Zᴴ e f := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.transpose_apply,
      Matrix.one_apply, mul_ite,mul_one,mul_zero, Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      decodedAmplitude,uniformIsometryParentAmp,nativeDecoderOfRotated,s]
  rw [hRight]
  simp only [decodedAmplitude,uniformIsometryParentAmp,rotateOutputBasis_kronecker,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.kronecker_apply,s]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  -- The outer three sums are receiver index, original receiver index, and original E.
  rw [Finset.sum_comm (s := (Finset.univ : Finset B)) (t := (Finset.univ : Finset B))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset E)) (t := (Finset.univ : Finset B))]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e' _
  apply Finset.sum_congr rfl
  intro b' _
  ring

omit [Nonempty G] [DecidableEq B] in
theorem nativeDecoderOfRotated_fidelity
    (U : Matrix B B ℂ) (Z : Matrix E E ℂ) (hZ : Z*Zᴴ=1)
    (V : Matrix (B×E) G ℂ) (K : D→Matrix G B ℂ) :
    physicalBellFidelity (uniformIsometryParentAmp (rotateOutputBasis U Z V)) K =
      physicalBellFidelity (uniformIsometryParentAmp V) (nativeDecoderOfRotated U K) := by
  let A := decodedAmplitude (uniformIsometryParentAmp V) (nativeDecoderOfRotated U K)
  let R := Zᴴᵀ ⊗ₖ (1 : Matrix D D ℂ)
  have hR : R*Rᴴ=1 := by
    have hz : Zᴴᵀᴴ=Zᵀ := by
      rw [Matrix.transpose_conjTranspose,← Matrix.conjTranspose_transpose,
        Matrix.conjTranspose_conjTranspose]
    have hZ' : Zᴴᵀ*Zᵀ=1 := by rw [← Matrix.transpose_mul,hZ,Matrix.transpose_one]
    dsimp only [R]
    rw [Matrix.conjTranspose_kronecker, hz,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,hZ',Matrix.mul_one,Matrix.one_kronecker_one]
  unfold physicalBellFidelity
  rw [decodedAmplitude_rotateOutputBasis]
  change (((A*R)*(A*R)ᴴ)*bellEffect).trace.re = ((A*Aᴴ)*bellEffect).trace.re
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc (A*R) Rᴴ Aᴴ,Matrix.mul_assoc A R Rᴴ,
    hR,Matrix.mul_one]

end Rotate

section Native
open PlatypusV2.M4HalfDamping
open Filter
open scoped Topology

abbrev AssistedDecoderDiscard (n : ℕ) := AssistedEnvironmentWords n ⊕ AssistedReceiverWords n

noncomputable def assistedNativeBell (n K : ℕ)
    (Enc : Matrix (AssistedInputWords n) (Fin K) ℂ)
    (Dec : AssistedDecoderDiscard n → Matrix (Fin K) (AssistedReceiverWords n) ℂ) : ℝ :=
  physicalBellFidelity (uniformIsometryParentAmp (assistedWordStinespring n * Enc)) Dec

/-- One true finite native encoder and a complete native decoder, without
heralding or original environment access. -/
theorem assisted_native_finite_decoding {η : ℝ} (hη : 0<η) :
    ∃ q : ℝ, 0≤q ∧ q<1 ∧ ∀ (n K : ℕ), 0<K →
      (max K 2 : ℝ) ≤ 2^n/(n+1:ℝ)^3 →
      ∃ (Enc : Matrix (AssistedInputWords n) (Fin K) ℂ)
        (Dec : AssistedDecoderDiscard n → Matrix (Fin K) (AssistedReceiverWords n) ℂ),
        Encᴴ*Enc=1 ∧ (∑ d,(Dec d)ᴴ*Dec d)=1 ∧
        (max 0 (1-assistedPhysicalScore n K η q-Real.sqrt (assistedPhysicalScore n K η q)))^2 ≤
          assistedNativeBell n K Enc Dec := by
  obtain ⟨q,hq0,hq1,h⟩ := assistedPhysicalCodes_uncut_decoupling hη
  refine ⟨q,hq0,hq1,fun n K hK hfit => ?_⟩
  obtain ⟨c,L,S,σ,f,τ,hEnc,hτ,hτ1,hΨ,hHerm,hNorm⟩ := h n K hK hfit
  let Enc := assistedLiteralEncoder n K c S L σ f
  let Ψ := assistedCodeAmp (assistedRotatedType n c) S L σ f
  let ε := 2*assistedPhysicalScore n K η q+2*Real.sqrt (assistedPhysicalScore n K η q)
  let g₀ : Fin K := ⟨0,hK⟩
  let _ : Nonempty (Fin K) := ⟨g₀⟩
  have hn : hermitianTraceNorm (Ψ*Ψᴴ-referenceProduct (Fin K) τ)
      ((positiveGram (A:=Ψ)).isHermitian.sub (reference_product_positive (G:=Fin K) hτ).isHermitian) ≤ ε := hNorm
  obtain ⟨Dec,hDec,hF⟩ := actual_phase_bin_bell_decoder g₀ Ψ hΨ τ hτ hτ1 ε hn
  let U := eigenWordUnitary joint_complex_receiver_psd n
  let Z := eigenWordUnitary joint_complex_environment_psd n
  have hΨeq : Ψ = uniformIsometryParentAmp
      (rotateOutputBasis U Z (assistedWordStinespring n * Enc)) := by
    dsimp only [Ψ,assistedCodeAmp,assistedRotatedType,Enc,assistedLiteralEncoder,assistedTypeStinespring]
    rw [← rotateOutputBasis_right_mul,Matrix.mul_assoc]
  refine ⟨Enc,nativeDecoderOfRotated U Dec,hEnc,nativeDecoderOfRotated_complete _ (eigenWordUnitary_cogram _ _) _ hDec,?_⟩
  rw [hΨeq,nativeDecoderOfRotated_fidelity U Z (eigenWordUnitary_cogram _ _) _ _] at hF
  have hε : 1-ε/2=1-assistedPhysicalScore n K η q-Real.sqrt (assistedPhysicalScore n K η q) := by
    dsimp [ε]
    ring
  rw [hε] at hF
  exact hF

noncomputable def assistedFallbackEncoder (n : ℕ) : Matrix (AssistedInputWords n) (Fin 1) ℂ :=
  fun a _ => if a=(fun _ => (0,0)) then 1 else 0

noncomputable def assistedFallbackDecoder (n : ℕ) :
    AssistedDecoderDiscard n → Matrix (Fin 1) (AssistedReceiverWords n) ℂ :=
  fun d _ b => if d=Sum.inr b then 1 else 0

theorem assistedFallbackEncoder_gram (n : ℕ) :
    (assistedFallbackEncoder n)ᴴ * assistedFallbackEncoder n = 1 := by
  ext a b
  have hab : a=b := Subsingleton.elim _ _
  simp only [assistedFallbackEncoder,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,hab,ite_true]
  simp_rw [apply_ite,star_one,star_zero]
  simp

theorem assistedFallbackDecoder_complete (n : ℕ) :
    (∑ d, (assistedFallbackDecoder n d)ᴴ*assistedFallbackDecoder n d)=1 := by
  ext a b
  simp only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_unique,
    Matrix.conjTranspose_apply,assistedFallbackDecoder,Matrix.one_apply]
  simp_rw [apply_ite,star_one,star_zero,ite_mul,one_mul,zero_mul]
  by_cases hab : a=b
  · subst b
    simp
  · rw [ite_eq_right hab]
    apply Finset.sum_eq_zero
    intro d _
    by_cases h : d=Sum.inr a
    · subst d
      simp [hab]
    · simp [h]

noncomputable def assistedBlockFits (n : ℕ) : Prop :=
  (max (assistedCodeDimension n) 2 : ℝ) ≤ 2^n/(n+1:ℝ)^3

noncomputable def assistedOperationalDimension (n : ℕ) : ℕ :=
  if assistedBlockFits n then assistedCodeDimension n else 1

theorem assistedBlockFits_eventually : ∀ᶠ n in atTop, assistedBlockFits n := by
  filter_upwards [assistedCodeDimension_eventually_fits,assistedCodeDimension_eventually_ge_two] with n hFit hn
  have hn' : (2:ℝ) ≤ assistedCodeDimension n := by exact_mod_cast hn
  simpa [assistedBlockFits,max_eq_left hn'] using hFit

theorem assistedOperationalDimension_rate :
    Tendsto (fun n : ℕ => Real.log (assistedOperationalDimension n : ℝ) /
      ((n:ℝ)*Real.log 2)) atTop (𝓝 (3/5:ℝ)) := by
  apply assistedCodeDimension_rate.congr'
  filter_upwards [assistedBlockFits_eventually] with n hn
  simp [assistedOperationalDimension,hn]

set_option maxHeartbeats 1600000 in
theorem assistedPhysicalScore_tendsto (q : ℝ) (hq0 : 0≤q) (hq1 : q<1) :
    Tendsto (fun n => assistedPhysicalScore n (assistedCodeDimension n)
      (Real.log 2/1000) q) atTop (𝓝 0) := by
  have hg := assistedSpectralEntropy_gap
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hgap : (3/5:ℝ)*Real.log 2 <
      assistedReceiverEntropy-assistedEnvironmentEntropy-2*(Real.log 2/1000) := by
    calc
      _ < (6019/10000:ℝ)*Real.log 2 := mul_lt_mul_of_pos_right (by norm_num) hl
      _ = (6039/10000:ℝ)*Real.log 2-2*(Real.log 2/1000) := by ring
      _ < _ := sub_lt_sub_right hg _
  have ht := assisted_phase_score_tendsto (gap:=assistedReceiverEntropy-assistedEnvironmentEntropy)
    (η:=Real.log 2/1000) hgap hq0 hq1
  simpa only [assistedPhysicalScore,neg_mul] using ht

theorem assistedOperationalDimension_pos (n : ℕ) : 0<assistedOperationalDimension n := by
  unfold assistedOperationalDimension
  split
  · unfold assistedCodeDimension
    positivity
  · decide

theorem assistedNativeBell_le_one (n K : ℕ) (hK : 0<K)
    (Enc : Matrix (AssistedInputWords n) (Fin K) ℂ)
    (hEnc : Encᴴ*Enc=1)
    (Dec : AssistedDecoderDiscard n→Matrix (Fin K) (AssistedReceiverWords n) ℂ)
    (hDec : ∑ d,(Dec d)ᴴ*Dec d=1) :
    assistedNativeBell n K Enc Dec≤1 := by
  let V := assistedWordStinespring n * Enc
  have hV : Vᴴ*V=1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc _ _ Enc,
      Matrix.mul_assoc Encᴴ,assistedWordStinespring_gram,Matrix.mul_one,hEnc]
  let Ψ := uniformIsometryParentAmp V
  have hΨ : (Ψ*Ψᴴ).trace=1 := by
    dsimp only [Ψ]
    rw [Matrix.trace_mul_comm,uniformIsometryParentAmp_receiver,Matrix.trace_transpose,
      receiverMarginalOf_trace,uniformIsometryOutput_trace_of_gram _ (by simpa using hK) hV]
  let _ : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
  exact physical_fidelity_le_one Ψ Dec hΨ hDec

/-- Literal deterministic CPTP code sequence at 3/5 bits per joint use,
with normalized finite branches and eventual arbitrarily high uncut
Bell entanglement fidelity. Small lengths use a one-dimensional code. -/
theorem assisted_native_operational_achievable :
    ∃ (Enc : ∀ n, Matrix (AssistedInputWords n) (Fin (assistedOperationalDimension n)) ℂ)
      (Dec : ∀ n, AssistedDecoderDiscard n → Matrix (Fin (assistedOperationalDimension n))
        (AssistedReceiverWords n) ℂ),
      (∀ n,(Enc n)ᴴ*Enc n=1 ∧ (∑ d,(Dec n d)ᴴ*Dec n d)=1) ∧
      Tendsto (fun n : ℕ => Real.log (assistedOperationalDimension n : ℝ) /
        ((n:ℝ)*Real.log 2)) atTop (𝓝 (3/5:ℝ)) ∧
      Tendsto (fun n : ℕ => assistedNativeBell n (assistedOperationalDimension n)
        (Enc n) (Dec n)) atTop (𝓝 1) := by
  let η : ℝ := Real.log 2/1000
  have hη : 0<η := div_pos (Real.log_pos (by norm_num)) (by positivity)
  obtain ⟨q,hq0,hq1,h⟩ := assisted_native_finite_decoding hη
  let d := assistedOperationalDimension
  let goodScore (n : ℕ) := (max 0 (1-assistedPhysicalScore n (d n) η q -
    Real.sqrt (assistedPhysicalScore n (d n) η q)))^2
  have codes (n : ℕ) :
      ∃ (Enc : Matrix (AssistedInputWords n) (Fin (d n)) ℂ)
        (Dec : AssistedDecoderDiscard n → Matrix (Fin (d n)) (AssistedReceiverWords n) ℂ),
        Encᴴ*Enc=1 ∧ (∑ z,(Dec z)ᴴ*Dec z)=1 ∧
        (assistedBlockFits n → goodScore n≤assistedNativeBell n (d n) Enc Dec) := by
    by_cases hn : assistedBlockFits n
    · have eq : d n=assistedCodeDimension n := by simp [d,assistedOperationalDimension,hn]
      have hPos : 0<assistedCodeDimension n := by unfold assistedCodeDimension; positivity
      rw [eq]
      obtain ⟨Enc,Dec,he,hd,hf⟩ := h n _ hPos hn
      refine ⟨Enc,Dec,he,hd,fun _ => ?_⟩
      simpa [goodScore,eq] using hf
    · have eq : d n=1 := by simp [d,assistedOperationalDimension,hn]
      rw [eq]
      exact ⟨assistedFallbackEncoder n,assistedFallbackDecoder n,assistedFallbackEncoder_gram n,
        assistedFallbackDecoder_complete n,fun hh => False.elim (hn hh)⟩
  choose Enc Dec hEnc hDec hProb using codes
  refine ⟨Enc,Dec,fun n => ⟨hEnc n,hDec n⟩,assistedOperationalDimension_rate,?_⟩
  have hD : Tendsto (fun n => assistedPhysicalScore n (d n) η q) atTop (𝓝 0) := by
    apply (assistedPhysicalScore_tendsto q hq0 hq1).congr'
    filter_upwards [assistedBlockFits_eventually] with n hn
    simp [d,assistedOperationalDimension,hn,η]
  have hOne : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hZero : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hAA := (hZero.max ((hOne.sub hD).sub hD.sqrt)).pow 2
  have hB : Tendsto goodScore atTop (𝓝 1) := by simpa [goodScore] using hAA
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hB tendsto_const_nhds
  · exact assistedBlockFits_eventually.mono fun n hn => hProb n hn
  · exact Filter.Eventually.of_forall fun n =>
      assistedNativeBell_le_one n _ (assistedOperationalDimension_pos n) (Enc n) (hEnc n) (Dec n) (hDec n)

end Native

#print axioms assisted_native_finite_decoding
#print axioms assisted_native_operational_achievable
#print axioms rotateOutputBasis_kronecker
#print axioms nativeDecoderOfRotated_complete
#print axioms nativeDecoderOfRotated_fidelity
end PlatypusV2.PhaseBins
