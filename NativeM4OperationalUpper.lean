module
public import M4LiteralRegularizedHighDesign
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Data.Fintype.BigOperators
public import PlatypusReverseProfile
public import PhysicalGibbsCompression
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PlatypusUnitaryEntropy
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section
/-!
Operational M4 upper, in the actual unconditioned finite Kraus code model.

The generic measured-Bell, singular-reference and Schmidt lemmas below are
the author's existing public files at heterogeneous-platypus-capacity
commit 5043147beea571e7839947584fd59ca8641de175. The named bodies are placed
in this module to reuse the 4.36 closure with no cyclic imports; the port
adds only an unused-section-instance annotation in the generic proofs.
The M4-specific native Gram/marginal channel join and operational ceiling
are last, following the separately verified numerical bound.
-/

-- upstream 5043147b body: PlatypusOperationalConverseScalar.lean




/-!
This file checks the scalar part of a *weak operational converse*, not
the quantum facts that instantiate it. In particular the Bell-measurement
relative-entropy inequality, its reference probability, the decoder DPI,
and the pure-branch coherent-information identity are separate inputs.
Logarithms are natural; distance/fidelity conventions are not hidden:
`F` is the success probability of the Bell projector.
-/
namespace HeterogeneousPlatypus.OperationalConverse

open Finset Set Filter
open scoped Topology

noncomputable def bernoulliRelEnt (F q : ℝ) : ℝ :=
  F * (Real.log F - Real.log q) +
  (1-F) * (Real.log (1-F) - Real.log (1-q))

/-- For a Bell test whose reference success probability is `1/M²`.
The endpoint `F=1` is admitted (`0 * Real.log 0` is zero). -/
theorem bell_test_relative_entropy_lower {M F : ℝ} (hM : 1 < M) (hF : F ≤ 1) :
    2*F*Real.log M - Real.binEntropy F ≤ bernoulliRelEnt F (M^2)⁻¹ := by
  have hM2 : 1 < M^2 := by nlinarith
  have hq : (M^2)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).2 hM2
  have hlog : Real.log (1-(M^2)⁻¹) ≤ 0 := by
    apply Real.log_nonpos (sub_nonneg.mpr hq.le)
    exact sub_le_self _ (inv_nonneg.mpr (sq_nonneg _))
  unfold bernoulliRelEnt
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  simp only [Real.log_inv,Real.log_pow,Nat.cast_ofNat]
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hF) hlog
  linarith only [h]

/-- The high fidelity flag is a Bell acceptance probability, not its
square root. `post` and `pre` are the coherent information after and
before decoding for a pure input purification branch. The measured DPI
input is recorded separately from the decoder DPI input. -/
theorem finite_block_bell_converse
    {n : ℕ} {M ε F pre post C : ℝ}
    (hM : 1 ≤ M) (hε : ε ∈ Icc (0:ℝ) (1/2))
    (hF : F ∈ Icc (0:ℝ) 1) (hfid : 1-ε ≤ F)
    (hC : 0 ≤ C)
    (hMax : pre ≤ (n:ℝ)*C) (hDec : post ≤ pre)
    (hMeasured : 1 < M → bernoulliRelEnt F (M^2)⁻¹ ≤ post+Real.log M) :
    (1-2*ε)*Real.log M ≤ (n:ℝ)*C + Real.binEntropy ε := by
  by_cases H : M = 1
  · rw [H,Real.log_one,mul_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hC)
      (Real.binEntropy_nonneg hε.1 (hε.2.trans (by norm_num)))
  · have hM' : 1 < M := lt_of_le_of_ne hM (Ne.symm H)
    have hD := (bell_test_relative_entropy_lower hM' hF.2).trans (hMeasured hM')
    have hF' : Real.binEntropy F ≤ Real.binEntropy ε := by
      rw [← Real.binEntropy_one_sub F]
      exact Real.binEntropy_strictMonoOn.monotoneOn ⟨sub_nonneg.mpr hF.2,by
          rw [← one_div]; linarith [hε.2]⟩
        ⟨hε.1,by rw [← one_div]; exact hε.2⟩ (by linarith)
    have hh := mul_le_mul_of_nonneg_right (show 1-ε ≤ F from hfid)
      (Real.log_nonneg hM)
    linarith only [hD,hF',hh,hDec,hMax]

/-- A normalized finite decomposition of acceptance probabilities has
at least one positive-mass branch at least as good as the total target.
The branch is a witness for the upper bound, not an operational decoder. -/
theorem choose_positive_fidelity_branch {ι : Type*} [Fintype ι]
    (w f : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {F : ℝ} (hF : F ≤ ∑ i, w i*f i) :
    ∃ i, 0 < w i ∧ F ≤ f i := by
  classical
  by_contra! H
  have hpoint (i : ι) : w i*f i ≤ w i*F := by
    by_cases h : 0 < w i
    · exact mul_le_mul_of_nonneg_left (H i h).le (hw0 i)
    · have hh : w i = 0 := le_antisymm (le_of_not_gt h) (hw0 i)
      simp [hh]
  have hpos : ∃ i, 0 < w i := by
    by_contra! hh
    have hz (i : ι) : w i = 0 := le_antisymm (hh i) (hw0 i)
    simp [hz] at hw1
  obtain ⟨k,hk⟩ := hpos
  have hs := Finset.sum_lt_sum (s := (Finset.univ : Finset ι))
    (fun i _ => hpoint i) ⟨k,Finset.mem_univ _,mul_lt_mul_of_pos_left (H k hk) hk⟩
  rw [← Finset.sum_mul,hw1,one_mul] at hs
  exact (not_lt_of_ge hF) hs

/-- Any fixed claimed rate eventually not exceeding the achieved block
rates (and hence any usual vanishing-error achievable rate) is at most C.
The index filter is arbitrary and nontrivial. Positive block length is
an eventual assumption; the finite-block lemma itself allowed n=0. -/
theorem weak_converse_of_block_bounds
    {α : Type*} {l : Filter α} [NeBot l] {n : α → ℕ}
    {ε M : α → ℝ} {r C : ℝ}
    (hεlim : Tendsto ε l (𝓝 0))
    (hN : Tendsto (fun a => ((n a : ℝ))⁻¹) l (𝓝 0))
    (hdata : ∀ᶠ a in l, 0 < n a ∧ ε a ∈ Icc (0:ℝ) (1/2) ∧
      r ≤ Real.log (M a)/(n a:ℝ) ∧
      (1-2*ε a)*Real.log (M a) ≤ (n a:ℝ)*C+Real.binEntropy (ε a)) :
    r ≤ C := by
  have hL : Tendsto (fun a => (1-2*ε a)*r) l (𝓝 r) := by
    have h : Tendsto (fun a => (1-2*ε a)*r) l (𝓝 ((1-2*0)*r)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hεlim)).mul tendsto_const_nhds
    simpa using h
  have hR : Tendsto (fun a => C+Real.log 2*((n a:ℝ)⁻¹)) l (𝓝 C) := by
    have hh : Tendsto (fun a => C+Real.log 2*((n a:ℝ)⁻¹)) l (𝓝 (C+Real.log 2*0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hN)
    simpa using hh
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [hdata] with a ha
  obtain ⟨hn,hε,hr,hBlock⟩ := ha
  have hn' : 0 < (n a:ℝ) := by exact_mod_cast hn
  have hF : 0 ≤ 1-2*ε a := by linarith [hε.2]
  have hB := (le_div_iff₀ hn').mp hr
  have ht := mul_le_mul_of_nonneg_left hB hF
  have hu : Real.binEntropy (ε a) ≤ Real.log 2 := Real.binEntropy_le_log_two
  have hv : (1-2*ε a)*r*(n a:ℝ) ≤ C*(n a:ℝ)+Real.log 2 := by
    linarith only [ht,hBlock,hu]
  calc
    _ ≤ (C*(n a:ℝ)+Real.log 2)/(n a:ℝ) := (le_div_iff₀ hn').mpr hv
    _ = _ := by field_simp [hn'.ne']

#print axioms bell_test_relative_entropy_lower
#print axioms finite_block_bell_converse
#print axioms choose_positive_fidelity_branch
#print axioms weak_converse_of_block_bounds
end HeterogeneousPlatypus.OperationalConverse


-- upstream 5043147b body: PlatypusOperationalBellTest.lean



namespace HeterogeneousPlatypus.OperationalConverse
open Matrix Finset
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Matrix of the projector onto the normalized maximally entangled vector,
in the standard paired code bases. No square root is needed for entries. -/
noncomputable def bellEffect : Matrix (ι × ι) (ι × ι) ℂ :=
  fun a b => if a.1=a.2 ∧ b.1=b.2 then (Fintype.card ι : ℂ)⁻¹ else 0

/-- The maximally mixed reference register tensor its partner's density. -/
noncomputable def bellReference (R : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  fun a b => if a.1=b.1 then (Fintype.card ι:ℂ)⁻¹ * R a.2 b.2 else 0

omit [Nonempty ι] in
theorem bellEffect_hermitian : (bellEffect (ι := ι)).IsHermitian := by
  apply IsHermitian.ext
  intro a b
  unfold bellEffect
  by_cases ha : a.1=a.2 <;> by_cases hb : b.1=b.2 <;> simp [ha,hb]

theorem bellEffect_idempotent : bellEffect (ι := ι) * bellEffect = bellEffect := by
  ext a b
  by_cases ha : a.1=a.2 <;> by_cases hb : b.1=b.2
  · rw [Matrix.mul_apply, Fintype.sum_prod_type]
    unfold bellEffect
    rw [ite_eq_left ⟨ha,hb⟩]
    simp only [ha,hb,true_and,and_true]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq,mem_univ,ite_true,Finset.sum_const,card_univ,nsmul_eq_mul]
    have hM : (Fintype.card ι : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card ι ≠ 0)
    field_simp [hM]
  · simp [bellEffect, Matrix.mul_apply, ha,hb]
  · simp [bellEffect, Matrix.mul_apply, ha,hb]
  · simp [bellEffect, Matrix.mul_apply, ha,hb]

theorem bellEffect_psd : (bellEffect (ι := ι)).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (bellEffect (ι := ι))
  rwa [bellEffect_hermitian.eq,bellEffect_idempotent] at h

theorem complement_bellEffect_psd : (1-bellEffect (ι := ι)).PosSemidef := by
  have he : (1-bellEffect (ι := ι)).IsHermitian := Matrix.isHermitian_one.sub bellEffect_hermitian
  have h := posSemidef_conjTranspose_mul_self (1-bellEffect (ι := ι))
  rw [he.eq,sub_mul,mul_sub,mul_sub,one_mul,mul_one,one_mul,bellEffect_idempotent,sub_self,sub_zero] at h
  exact h

omit [Nonempty ι] in
/-- Exact probability of the Bell projector under the product reference
`I/M⊗R`, independent of the eigenvalues or rank of R. -/
theorem bell_reference_success (R : Matrix ι ι ℂ) (hR : R.trace = 1) :
    ((bellReference R * bellEffect).trace).re = ((Fintype.card ι : ℝ)^2)⁻¹ := by
  have h : (bellReference R * bellEffect).trace =
      ((Fintype.card ι : ℂ)^2)⁻¹ * R.trace := by
    simp only [Matrix.trace,Matrix.diag_apply]
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_apply,Fintype.sum_prod_type]
      simp only [bellReference,bellEffect,and_true]
      simp_rw [ite_mul, mul_ite, zero_mul, mul_zero, ite_self]
      have hinner (a : ι) : (∑ j : ι, (if i=a then
          if a=j then (↑(Fintype.card ι) : ℂ)⁻¹ * R i j * (↑(Fintype.card ι) : ℂ)⁻¹ else 0
          else 0)) = if i=a then (↑(Fintype.card ι) : ℂ)⁻¹ * R i a * (↑(Fintype.card ι) : ℂ)⁻¹ else 0 := by
        by_cases hi : i=a
        · subst a; simp
        · simp [hi]
      rw [show (∑ a : ι, ∑ j : ι, (if i=a then
          if a=j then (↑(Fintype.card ι) : ℂ)⁻¹ * R i j * (↑(Fintype.card ι) : ℂ)⁻¹ else 0
          else 0)) = ∑ a : ι, if i=a then
            (↑(Fintype.card ι) : ℂ)⁻¹ * R i a * (↑(Fintype.card ι) : ℂ)⁻¹ else 0 by simp_rw [hinner]]
      simp
      ring
    · intro b _ hb
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro c _
      simp [bellEffect,hb.symm]
    · simp
  rw [h,hR,mul_one]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re]

#print axioms bellEffect_psd
#print axioms complement_bellEffect_psd
#print axioms bell_reference_success
end HeterogeneousPlatypus.OperationalConverse


-- upstream 5043147b body: PlatypusOperationalBinaryDPI.lean



/-! An actual two-outcome effect on arbitrary finite complex matrices
instantiates the pinned Frenkel DPI. The reference support condition is
spectral, explicit, and admits singular reference density operators. -/
namespace HeterogeneousPlatypus.OperationalConverse
open Matrix Finset Set
open PlatypusSpectralEffects PlatypusReverseProfile PlatypusFrenkelMajorant
open PlatypusFrenkelMeasurable PlatypusInertiaResolvent PlatypusHockeyScaling
open PlatypusFrenkelEntropy PlatypusMatrixLogWeights PlatypusDiagonalFunctional PlatypusInertiaHermitian
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem effect_of_psd_complement {P : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hC : (1-P).PosSemidef) : Effect P := by
  intro v
  have hp := hP.dotProduct_mulVec_nonneg v
  have hc := hC.dotProduct_mulVec_nonneg v
  have hleft : 0 ≤ (quad P v).re := by
    rw [quad_dot]
    exact (Complex.nonneg_iff.mp hp).1
  have hright : 0 ≤ (quad (1-P) v).re := by
    rw [quad_dot]
    exact (Complex.nonneg_iff.mp hc).1
  rw [quad_sub,Complex.sub_re,quad_identity] at hright
  exact ⟨hleft,sub_nonneg.mp hright⟩

noncomputable def binaryMass (A P : Matrix ι ι ℂ) (b : Bool) : ℝ :=
  if b then pairing A P else A.trace.re - pairing A P

noncomputable def binaryReadout (A P : Matrix ι ι ℂ) : Matrix Bool Bool ℂ :=
  rd (binaryMass A P)

noncomputable def binaryLift (P : Matrix ι ι ℂ) (Q : Matrix Bool Bool ℂ) : Matrix ι ι ℂ :=
  (((Q true true).re : ℂ) • P)+(((Q false false).re : ℂ) • (1-P))

theorem binaryLift_effect {P : Matrix ι ι ℂ} (hP : Effect P) {Q : Matrix Bool Bool ℂ}
    (hQ : Effect Q) : Effect (binaryLift P Q) := by
  intro z
  have hqT := HeterogeneousPlatypus.effect_diagonal_re Q hQ true
  have hqF := HeterogeneousPlatypus.effect_diagonal_re Q hQ false
  have hzP := hP z
  have hzC := effect_complement hP z
  have he : (quad (binaryLift P Q) z).re =
      (Q true true).re * (quad P z).re + (Q false false).re * (quad (1-P) z).re := by
    unfold binaryLift
    have hadd (A B : Matrix ι ι ℂ) : quad (A+B) z = quad A z + quad B z := by
      simp only [quad_dot,Matrix.add_mulVec,dotProduct_add]
    rw [hadd,Complex.add_re,quad_real_smul,quad_real_smul]
  rw [he]
  refine ⟨add_nonneg (mul_nonneg hqT.1 hzP.1) (mul_nonneg hqF.1 hzC.1),?_⟩
  have hT := mul_le_mul_of_nonneg_right hqT.2 hzP.1
  have hF := mul_le_mul_of_nonneg_right hqF.2 hzC.1
  rw [quad_sub,Complex.sub_re,quad_identity] at hF ⊢
  linarith only [hT,hF]

theorem binaryLift_pairing (A P : Matrix ι ι ℂ) (Q : Matrix Bool Bool ℂ) :
    pairing A (binaryLift P Q) = pairing (binaryReadout A P) Q := by
  have hpair :
      pairing A (binaryLift P Q) = (Q true true).re * pairing A P +
        (Q false false).re * pairing A (1-P) := by
    unfold binaryLift
    simp only [pairing_trace,mul_add,Matrix.trace_add,Complex.add_re,Matrix.mul_smul,
      Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  rw [hpair,pairing_complement]
  simp [binaryReadout,binaryMass,rd,pairing,Complex.mul_re]
  ring

omit [DecidableEq ι] in
theorem binaryReadout_trace (A P : Matrix ι ι ℂ) : (binaryReadout A P).trace.re = A.trace.re := by
  simp [binaryReadout,binaryMass,rd,Matrix.trace_diagonal]

theorem binaryReadout_psd {A P : Matrix ι ι ℂ} (hA : A.PosSemidef) (hP : Effect P) :
    (binaryReadout A P).PosSemidef := by
  unfold binaryReadout rd
  apply Matrix.PosSemidef.diagonal
  intro b
  apply Complex.zero_le_real.mpr
  cases b
  · have h := pairing_psd_nonneg hA (effect_complement hP)
    rw [pairing_complement] at h
    exact h
  · exact pairing_psd_nonneg hA hP

omit [DecidableEq ι] in
theorem binaryReadout_pd {B P : Matrix ι ι ℂ} (hB1 : B.trace.re = 1)
    (hq : pairing B P ∈ Ioo (0:ℝ) 1) : (binaryReadout B P).PosDef := by
  unfold binaryReadout rd
  apply Matrix.PosDef.diagonal
  intro b
  apply Complex.zero_lt_real.mpr
  cases b <;> simp [binaryMass,hB1,hq.1,sub_pos.mpr hq.2]

/-- Physical binary measurement DPI with explicit support on the ambient
pair. `A` and `B` may both be singular. If `B` is faithful, `hz` is
vacuous; `0<q<1` makes the binary reference faithful. -/
theorem binary_measurement_relative_entropy
    {A B P : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hP : Effect P)
    (hA1 : A.trace.re = 1) (hB1 : B.trace.re = 1)
    (hz : ∀ i, hB.isHermitian.eigenvalues i = 0 → spectralWeight A hB.isHermitian i = 0)
    (hq : pairing B P ∈ Ioo (0:ℝ) 1) :
    bernoulliRelEnt (pairing A P) (pairing B P) ≤
      entropyDifference A B hA.isHermitian hB.isHermitian := by
  have hA' := binaryReadout_psd hA hP
  have hB' := binaryReadout_pd hB1 hq
  have hDP := PlatypusFrenkelDPI.relativeEntropy_postprocess
    hA hB hA' hB'.posSemidef hz
    (fun i hi => ((hB'.eigenvalues_pos i).ne' hi).elim) (binaryReadout_trace A P)
    (fun Q hQ => ⟨binaryLift P Q,binaryLift_effect hP hQ,binaryLift_pairing A P Q,binaryLift_pairing B P Q⟩)
  have he : entropyDifference (binaryReadout A P) (binaryReadout B P)
      hA'.isHermitian hB'.isHermitian = bernoulliRelEnt (pairing A P) (pairing B P) := by
    unfold binaryReadout
    rw [HeterogeneousPlatypus.entropyDifference_realDiagonal]
    simp [bernoulliRelEnt,binaryMass,hA1,hB1]
    ring
  exact he ▸ hDP

theorem bell_measurement_relative_entropy [Nonempty ι] {A R : Matrix (ι × ι) (ι × ι) ℂ}
    (hA : A.PosSemidef) (hR : R.PosSemidef)
    (hA1 : A.trace.re = 1) (hR1 : R.trace.re = 1)
    (hz : ∀ i, hR.isHermitian.eigenvalues i = 0 → spectralWeight A hR.isHermitian i = 0)
    (hq : pairing R bellEffect ∈ Ioo (0:ℝ) 1) :
    bernoulliRelEnt (pairing A bellEffect) (pairing R bellEffect) ≤
      entropyDifference A R hA.isHermitian hR.isHermitian := by
  exact binary_measurement_relative_entropy hA hR
    (effect_of_psd_complement bellEffect_psd complement_bellEffect_psd) hA1 hR1 hz hq

#print axioms effect_of_psd_complement
#print axioms binary_measurement_relative_entropy
#print axioms bell_measurement_relative_entropy
end HeterogeneousPlatypus.OperationalConverse


-- upstream 5043147b body: PlatypusOperationalKrausPullback.lean



/-! The actual finite Kraus decoder pulls back the Bell effect to the
predecoder register. No second decoder entropy inequality is required. -/
namespace HeterogeneousPlatypus.OperationalConverse
open Matrix Finset Set
open PlatypusSpectralEffects PlatypusFrenkelEntropy PlatypusMatrixLogWeights
open PlatypusInertiaResolvent
open scoped Kronecker ComplexOrder
variable {α ι κ η : Type*} [Fintype α] [Fintype ι] [Fintype κ] [Fintype η]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq η]

noncomputable def krausApply (K : α → Matrix κ η ℂ) (A : Matrix η η ℂ) : Matrix κ κ ℂ :=
  ∑ a, K a * A * (K a)ᴴ

noncomputable def krausPull (K : α → Matrix κ η ℂ) (P : Matrix κ κ ℂ) : Matrix η η ℂ :=
  ∑ a, (K a)ᴴ * P * K a

omit [DecidableEq κ] [DecidableEq η] in
omit [Fintype η] in
theorem krausPull_psd {K : α → Matrix κ η ℂ} {P : Matrix κ κ ℂ} (hP : P.PosSemidef) :
    (krausPull K P).PosSemidef :=
  Matrix.posSemidef_sum _ (fun i _ => hP.conjTranspose_mul_mul_same (K i))

omit [Fintype η] in
theorem krausPull_complement (K : α → Matrix κ η ℂ)
    (hK : (∑ a, (K a)ᴴ * K a) = 1) (P : Matrix κ κ ℂ) :
    krausPull K (1-P) = 1-krausPull K P := by
  unfold krausPull
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Finset.sum_sub_distrib]
  rw [hK]

theorem krausPull_effect (K : α → Matrix κ η ℂ) (hK : (∑ a, (K a)ᴴ * K a) = 1)
    {P : Matrix κ κ ℂ} (hP : P.PosSemidef) (hPc : (1-P).PosSemidef) :
    Effect (krausPull K P) := by
  apply effect_of_psd_complement (krausPull_psd hP)
  rw [← krausPull_complement K hK]
  exact krausPull_psd hPc

omit [DecidableEq κ] [DecidableEq η] in
theorem krausPull_trace_pair (K : α → Matrix κ η ℂ) (A : Matrix η η ℂ) (P : Matrix κ κ ℂ) :
    (A * krausPull K P).trace = (krausApply K A * P).trace := by
  unfold krausPull krausApply
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem krausApply_trace (K : α → Matrix κ η ℂ) (hK : (∑ a, (K a)ᴴ * K a) = 1)
    (A : Matrix η η ℂ) : (krausApply K A).trace = A.trace := by
  have h := (krausPull_trace_pair K A 1).symm
  simpa [krausPull,hK] using h

noncomputable def liftedDecoder (K : α → Matrix κ η ℂ) (a : α) :
    Matrix (ι × κ) (ι × η) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ K a

omit [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η] in
theorem sum_fixed_kronecker (C : Matrix ι ι ℂ) (S : α → Matrix η η ℂ) :
    (∑ a, C ⊗ₖ S a) = C ⊗ₖ (∑ a, S a) := by
  ext i j
  simp [Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]

omit [DecidableEq κ] [Fintype η] in
theorem liftedDecoder_complete (K : α → Matrix κ η ℂ) (hK : (∑ a, (K a)ᴴ * K a) = 1) :
    (∑ a, (liftedDecoder (ι := ι) K a)ᴴ * liftedDecoder K a) = 1 := by
  unfold liftedDecoder
  simp_rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul,
    sum_fixed_kronecker,hK,one_kronecker_one]

noncomputable def uniformCode [Nonempty ι] : Matrix ι ι ℂ :=
  (((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ))

omit [DecidableEq η] [Fintype κ] [DecidableEq κ] in
theorem liftedDecoder_reference (C : Matrix ι ι ℂ) (K : α → Matrix κ η ℂ) (R : Matrix η η ℂ) :
    krausApply (liftedDecoder K) (C ⊗ₖ R) = C ⊗ₖ krausApply K R := by
  unfold krausApply liftedDecoder
  simp_rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul,mul_one,
    sum_fixed_kronecker]

theorem uniformCode_trace [Nonempty ι] : (uniformCode (ι := ι)).trace = 1 := by
  unfold uniformCode
  rw [Matrix.trace_smul, Matrix.trace_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card ι ≠ 0))

theorem uniformCode_pd [Nonempty ι] : (uniformCode (ι := ι)).PosDef := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : uniformCode (ι := ι) =
      Matrix.diagonal (fun _ : ι => (((Fintype.card ι : ℝ)⁻¹):ℂ)) := by
    ext i j
    by_cases H : i=j <;> simp [uniformCode,H,Matrix.smul_apply]
  rw [he]
  apply Matrix.PosDef.diagonal
  intro i
  simpa only [Complex.ofReal_inv] using (Complex.zero_lt_real.mpr (inv_pos.mpr hc))

theorem uniformCode_kronecker_eq_bellReference [Nonempty ι] (R : Matrix ι ι ℂ) :
    uniformCode (ι := ι) ⊗ₖ R = bellReference R := by
  ext i j
  by_cases H : i.1=j.1 <;> simp [kroneckerMap_apply,uniformCode,bellReference,H,Matrix.smul_apply]

/-- Actual pulled Bell measurement, across a dimension-changing decoder.
Requires only reference support for the predecoder state, not a second
decoder data-processing premise. -/
theorem pulled_Bell_relative_entropy [Nonempty ι] (K : α → Matrix ι η ℂ)
    (hK : (∑ a, (K a)ᴴ * K a) = 1) {A : Matrix (ι × η) (ι × η) ℂ}
    (hA : A.PosSemidef) (hA1 : A.trace.re = 1) (R : Matrix η η ℂ) (hR : R.PosDef)
    (hR1 : R.trace = 1) (hM : 1 < (Fintype.card ι : ℝ)) :
    let B := uniformCode (ι := ι) ⊗ₖ R
    let hB := (uniformCode_pd (ι := ι)).kronecker hR
    let F := ((krausApply (liftedDecoder K) A)*bellEffect).trace.re
    bernoulliRelEnt F ((Fintype.card ι : ℝ)^2)⁻¹ ≤
      entropyDifference A B hA.isHermitian hB.isHermitian := by
  dsimp only
  let B := uniformCode (ι := ι) ⊗ₖ R
  let K' := liftedDecoder (ι := ι) K
  let P := krausPull K' bellEffect
  have hB := (uniformCode_pd (ι := ι)).kronecker hR
  have hP : Effect P := krausPull_effect K' (liftedDecoder_complete K hK)
    bellEffect_psd complement_bellEffect_psd
  have hB1 : B.trace.re = 1 := by
    unfold B; rw [trace_kronecker,uniformCode_trace,hR1,mul_one,Complex.one_re]
  have hRef : pairing B P = ((Fintype.card ι : ℝ)^2)⁻¹ := by
    rw [pairing_trace]
    change (B * krausPull K' bellEffect).trace.re = _
    rw [krausPull_trace_pair]
    unfold K' B
    rw [liftedDecoder_reference,uniformCode_kronecker_eq_bellReference]
    exact bell_reference_success _ ((krausApply_trace K hK R).trans hR1)
  have hTrue : pairing A P = ((krausApply K' A)*bellEffect).trace.re := by
    rw [pairing_trace]
    exact congrArg Complex.re (krausPull_trace_pair K' A bellEffect)
  have hq : pairing B P ∈ Ioo (0:ℝ) 1 := by
    rw [hRef]
    have hm2 : 1 < (Fintype.card ι : ℝ)^2 := by nlinarith
    exact ⟨inv_pos.mpr (by linarith),(inv_lt_one₀ (by linarith)).mpr hm2⟩
  have h := binary_measurement_relative_entropy hA hB.posSemidef hP hA1 hB1
    (fun i hi => ((hB.eigenvalues_pos i).ne' hi).elim) hq
  rw [hRef,hTrue] at h
  exact h

#print axioms krausPull_effect
#print axioms krausPull_trace_pair
#print axioms liftedDecoder_complete
#print axioms liftedDecoder_reference
#print axioms pulled_Bell_relative_entropy
end HeterogeneousPlatypus.OperationalConverse


-- upstream 5043147b body: PlatypusOperationalReferenceLimit.lean



namespace HeterogeneousPlatypus.OperationalConverse
open Matrix Finset Set Filter
open PlatypusSpectralComposition PlatypusUnitaryEntropy PlatypusDiagonalFunctional
open PlatypusMatrixLogWeights PlatypusFrenkelEntropy PlatypusInertiaResolvent
open PlatypusTraceExpVariational PlatypusFrenkelCommonLog
open scoped Kronecker ComplexOrder Topology
variable {α ι η : Type*} [Fintype α] [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

noncomputable def decodedMarginal (A : Matrix (ι × η) (ι × η) ℂ) : Matrix η η ℂ :=
  ∑ i : ι, A.submatrix (fun j => (i,j)) (fun j => (i,j))

omit [Fintype η] [DecidableEq ι] [DecidableEq η] in
theorem decodedMarginal_psd {A : Matrix (ι × η) (ι × η) ℂ} (hA : A.PosSemidef) :
    (decodedMarginal A).PosSemidef := by
  exact Matrix.posSemidef_sum _ (fun i _ => hA.submatrix (fun j : η => (i,j)))

omit [DecidableEq ι] [DecidableEq η] in
theorem decodedMarginal_trace (A : Matrix (ι × η) (ι × η) ℂ) :
    (decodedMarginal A).trace = A.trace := by
  unfold decodedMarginal
  rw [Matrix.trace_sum]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply]
  exact (Fintype.sum_prod_type (fun z : ι×η => A z z)).symm

omit [DecidableEq η] in
theorem decodedMarginal_trace_pair (A : Matrix (ι × η) (ι × η) ℂ) (H : Matrix η η ℂ) :
    (A * ((1 : Matrix ι ι ℂ) ⊗ₖ H)).trace = (decodedMarginal A * H).trace := by
  unfold decodedMarginal
  rw [Matrix.sum_mul,Matrix.trace_sum]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.submatrix_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
  · simp [kroneckerMap_apply]
  · intro f _ hf
    simp [kroneckerMap_apply,hf]
  · simp

omit [Fintype η] in
theorem rd_uniform_kronecker [Nonempty ι] (p : η → ℝ) :
    uniformCode (ι := ι) ⊗ₖ rd p =
      rd (fun i : ι × η => p i.2/(Fintype.card ι : ℝ)) := by
  ext i j
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  by_cases h₁ : i=j <;> by_cases h₂ : a=b <;>
    simp [rd,kroneckerMap_apply,uniformCode,Matrix.smul_apply,h₁,h₂,div_eq_mul_inv,mul_comm]

omit [Fintype ι] [Fintype η] in
theorem rd_one_kronecker (p : η → ℝ) :
    (1 : Matrix ι ι ℂ) ⊗ₖ rd p = rd (fun i : ι × η => p i.2) := by
  ext i j
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  by_cases h₁ : i=j <;> by_cases h₂ : a=b <;>
    simp [rd,kroneckerMap_apply,h₁,h₂]

/-- All spectral functions on the product reference are computed without
diagonalizing the coded reference register. -/
theorem spectral_uniform_kronecker [Nonempty ι] {R : Matrix η η ℂ}
    (hR : R.IsHermitian) (hB : (uniformCode (ι := ι) ⊗ₖ R).IsHermitian) (f : ℝ → ℝ) :
    spectralMatrix hB f =
      (1 : Matrix ι ι ℂ) ⊗ₖ spectralMatrix hR (fun x => f (x/(Fintype.card ι:ℝ))) := by
  let U : Matrix η η ℂ := hR.eigenvectorUnitary
  let V : Matrix (ι × η) (ι × η) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ U
  let p (i : ι × η) := hR.eigenvalues i.2 / (Fintype.card ι : ℝ)
  have hu : Uᴴ*U=1 := star_left hR
  have hu' : U*Uᴴ=1 := star_right hR
  have hv : Vᴴ*V=1 := by
    unfold V
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,hu,one_mul,one_kronecker_one]
  have hv' : V*Vᴴ=1 := by
    unfold V
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,hu',one_mul,one_kronecker_one]
  have hmat : uniformCode (ι := ι) ⊗ₖ R = V * rd p * Vᴴ := by
    have hr : R = U * rd hR.eigenvalues * Uᴴ := (spectralMatrix_id hR).symm.trans (form_eq hR id)
    unfold V p
    rw [← rd_uniform_kronecker,conjTranspose_kronecker,conjTranspose_one,
      ← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,← hr]
  rw [spectral_of_form hB p f hmat hv hv', form_eq]
  have hvform : rd (f ∘ p) =
      (1 : Matrix ι ι ℂ) ⊗ₖ rd ((fun x => f (x/(Fintype.card ι:ℝ))) ∘ hR.eigenvalues) :=
    (rd_one_kronecker (ι := ι) ((fun x => f (x/(Fintype.card ι:ℝ))) ∘ hR.eigenvalues)).symm
  unfold V
  rw [hvform,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,one_mul]

/-- Conditional entropy comparison for an arbitrary positive definite
reference marginal; no fullness of rank is required of A. -/
theorem relative_entropy_uniform_reference [Nonempty ι] {A : Matrix (ι × η) (ι × η) ℂ}
    (hA : A.IsHermitian) (hA1 : A.trace.re = 1) {R : Matrix η η ℂ} (hR : R.PosDef) :
    let hB := (uniformCode_pd (ι := ι)).kronecker hR
    entropyDifference A (uniformCode (ι := ι) ⊗ₖ R) hA hB.isHermitian =
      Real.log (Fintype.card ι : ℝ) - matEntropy hA -
        (decodedMarginal A * spectralMatrix hR.isHermitian Real.log).trace.re := by
  dsimp only
  have hM : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hB := (uniformCode_pd (ι := ι)).kronecker hR
  have hD : (decodedMarginal A).trace.re = 1 := by rw [decodedMarginal_trace,hA1]
  have hn : ∑ i, spectralWeight (decodedMarginal A) hR.isHermitian i = 1 := by
    have h := trace_spectralMatrix (decodedMarginal A) hR.isHermitian (fun _ => 1)
    rw [spectralMatrix_const,Complex.ofReal_one,one_smul,mul_one,hD] at h
    simpa using h.symm
  unfold entropyDifference matEntropy
  rw [spectral_uniform_kronecker hR.isHermitian hB.isHermitian,decodedMarginal_trace_pair,
    trace_spectralMatrix]
  simp_rw [trace_spectralMatrix]
  simp_rw [Real.log_div (hR.eigenvalues_pos _).ne' hM.ne',sub_mul,Finset.sum_sub_distrib,
    ← Finset.mul_sum,hn,mul_one]
  ring

noncomputable def smoothEigenvalue [Nonempty η] (t x : ℝ) : ℝ :=
  (1-t)*x+t/(Fintype.card η:ℝ)

noncomputable def smoothMarginal [Nonempty η] {R : Matrix η η ℂ} (hR : R.IsHermitian) (t : ℝ) :
    Matrix η η ℂ :=
  spectralMatrix hR (smoothEigenvalue (η := η) t)

theorem smoothMarginal_pd [Nonempty η] {R : Matrix η η ℂ} (hR : R.PosSemidef)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : (smoothMarginal hR.isHermitian t).PosDef := by
  have hM : 0 < (Fintype.card η:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold smoothMarginal
  rw [form_eq, ← Matrix.star_eq_conjTranspose,
    (Unitary.isUnit_coe (U := hR.isHermitian.eigenvectorUnitary)).posDef_star_right_conjugate_iff]
  apply Matrix.PosDef.diagonal
  intro i
  apply Complex.zero_lt_real.mpr
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr ht.2) (hR.eigenvalues_nonneg i)) (div_pos ht.1 hM)

theorem smoothMarginal_trace [Nonempty η] {R : Matrix η η ℂ} (hR : R.IsHermitian)
    (hR1 : R.trace = 1) (t : ℝ) : (smoothMarginal hR t).trace = 1 := by
  have hM : (Fintype.card η:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card η ≠ 0)
  unfold smoothMarginal
  rw [form_eq,trace_conjugation _ _ (star_left hR),rd,Matrix.trace_diagonal,← Complex.ofReal_sum]
  have hsum : ∑ i, hR.eigenvalues i = 1 := by
    have h := congrArg Complex.re (hR.trace_eq_sum_eigenvalues)
    simpa [hR1,Complex.re_sum] using h.symm
  simp only [Function.comp_apply,smoothEigenvalue,Finset.sum_add_distrib,← Finset.mul_sum,hsum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have hm : (Fintype.card η:ℝ)*(t/(Fintype.card η:ℝ)) = t := by field_simp [hM]
  rw [hm,sub_add_cancel,Complex.ofReal_one]

theorem smoothMarginal_entropy_pair_tendsto [Nonempty η] {R : Matrix η η ℂ} (hR : R.PosSemidef) :
    Tendsto (fun t => ∑ i : η, hR.isHermitian.eigenvalues i *
      Real.log (smoothEigenvalue (η := η) t (hR.isHermitian.eigenvalues i)))
      (𝓝[>] (0:ℝ)) (𝓝 (-matEntropy hR.isHermitian)) := by
  unfold matEntropy
  rw [neg_neg,trace_spectralMatrix]
  simp_rw [spectralWeight_self_eq]
  simp_rw [mul_comm (Real.log _) (_ : ℝ)]
  apply tendsto_finsetSum
  intro i _
  let l := hR.isHermitian.eigenvalues i
  have hl : 0 ≤ l := hR.eigenvalues_nonneg i
  rcases eq_or_lt_of_le hl with H | H
  · change Tendsto (fun t => l*Real.log (smoothEigenvalue (η := η) t l))
      (𝓝[>] (0:ℝ)) (𝓝 (l*Real.log l))
    rw [← H]
    simp
  · have hc : Continuous (fun t => smoothEigenvalue (η := η) t l) := by
      unfold smoothEigenvalue
      fun_prop
    have ht : Tendsto (fun t => smoothEigenvalue (η := η) t l) (𝓝[>] (0:ℝ)) (𝓝 l) := by
      have h := (hc.continuousAt (x := 0)).tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      simpa [smoothEigenvalue] using h
    exact tendsto_const_nhds.mul ((Real.continuousAt_log H.ne').tendsto.comp ht)

#print axioms relative_entropy_uniform_reference
#print axioms smoothMarginal_trace
#print axioms smoothMarginal_entropy_pair_tendsto

/-- Vanishing regularization of the predecoder reference deals with
singular marginals, without ever requiring the decoder output reference
to be faithful. Both the Bell probability and the cross entropy are now
native finite matrices, not postulated entropy estimates. -/
theorem physical_Bell_conditional_bound [Nonempty ι] [Nonempty η]
    (K : α → Matrix ι η ℂ) (hK : (∑ a, (K a)ᴴ * K a) = 1)
    {A : Matrix (ι × η) (ι × η) ℂ} (hA : A.PosSemidef) (hA1 : A.trace.re = 1)
    (hM : 1 < (Fintype.card ι : ℝ)) :
    let F := ((krausApply (liftedDecoder K) A)*bellEffect).trace.re
    let hR := decodedMarginal_psd hA
    let pre := matEntropy hR.isHermitian-matEntropy hA.isHermitian
    F ∈ Icc (0:ℝ) 1 ∧ bernoulliRelEnt F ((Fintype.card ι : ℝ)^2)⁻¹ ≤
      pre + Real.log (Fintype.card ι : ℝ) := by
  dsimp only
  let R := decodedMarginal A
  let hR := decodedMarginal_psd hA
  let K' := liftedDecoder (ι := ι) K
  let P := krausPull K' bellEffect
  let F := ((krausApply K' A)*bellEffect).trace.re
  have hP : PlatypusSpectralEffects.Effect P :=
    krausPull_effect K' (liftedDecoder_complete K hK) bellEffect_psd complement_bellEffect_psd
  have hFpair : PlatypusSpectralEffects.pairing A P = F := by
    rw [pairing_trace]
    exact congrArg Complex.re (krausPull_trace_pair K' A bellEffect)
  have hF0 := PlatypusHockeyScaling.pairing_psd_nonneg hA hP
  have hF1 := PlatypusHockeyScaling.pairing_psd_nonneg hA (PlatypusReverseProfile.effect_complement hP)
  rw [PlatypusReverseProfile.pairing_complement,hA1,hFpair] at hF1
  rw [hFpair] at hF0
  refine ⟨⟨hF0,sub_nonneg.mp hF1⟩,?_⟩
  have hR1re : R.trace.re = 1 := by rw [show R = decodedMarginal A from rfl,decodedMarginal_trace,hA1]
  have hR1im : R.trace.im = 0 := by
    rw [hR.isHermitian.trace_eq_sum_eigenvalues,Complex.im_sum]
    simp
  have hR1 : R.trace = 1 := Complex.ext (by simpa using hR1re) (by simpa using hR1im)
  let E (t : ℝ) := ∑ i : η, hR.isHermitian.eigenvalues i *
    Real.log (smoothEigenvalue (η := η) t (hR.isHermitian.eigenvalues i))
  let V (t : ℝ) := Real.log (Fintype.card ι : ℝ)-matEntropy hA.isHermitian-E t
  have hlim : Tendsto V (𝓝[>] (0:ℝ))
      (𝓝 (Real.log (Fintype.card ι : ℝ)-matEntropy hA.isHermitian-(-matEntropy hR.isHermitian))) :=
    tendsto_const_nhds.sub (smoothMarginal_entropy_pair_tendsto hR)
  have hb : bernoulliRelEnt F ((Fintype.card ι : ℝ)^2)⁻¹ ≤
      Real.log (Fintype.card ι : ℝ)-matEntropy hA.isHermitian-(-matEntropy hR.isHermitian) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ)<1 from zero_lt_one)).filter_mono
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)] with t ht0 ht1
    have ht : t ∈ Ioc (0:ℝ) 1 := ⟨ht0,ht1.le⟩
    let Rt := smoothMarginal hR.isHermitian t
    have hRt : Rt.PosDef := smoothMarginal_pd hR ht
    have h := pulled_Bell_relative_entropy K hK hA hA1 Rt hRt (smoothMarginal_trace _ hR1 t) hM
    dsimp only at h
    rw [relative_entropy_uniform_reference hA.isHermitian hA1 hRt] at h
    have hweight : (R * spectralMatrix hRt.isHermitian Real.log).trace.re = E t := by
      have hcomp : spectralMatrix hRt.isHermitian Real.log =
          spectralMatrix hR.isHermitian (Real.log ∘ smoothEigenvalue (η := η) t) := spectral_comp hR.isHermitian (smoothEigenvalue (η := η) t) Real.log hRt.isHermitian
      rw [hcomp,trace_spectralMatrix]
      simp only [E,Function.comp_apply,spectralWeight_self_eq]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    exact h.trans_eq (by unfold V; rw [← hweight])
  change bernoulliRelEnt F ((Fintype.card ι : ℝ)^2)⁻¹ ≤
    matEntropy hR.isHermitian-matEntropy hA.isHermitian+Real.log (Fintype.card ι : ℝ)
  linarith only [hb]

#print axioms physical_Bell_conditional_bound

/-- Fully matrix-level finite block implication. The one remaining
channel-specific hypothesis is that this state's predecoder coherent
information is at most the optimized n-use channel budget. -/
theorem finite_matrix_code_converse [Nonempty ι] [Nonempty η]
    (K : α → Matrix ι η ℂ) (hK : (∑ a, (K a)ᴴ * K a) = 1)
    {A : Matrix (ι × η) (ι × η) ℂ} (hA : A.PosSemidef) (hA1 : A.trace.re = 1)
    {n : ℕ} {ε C : ℝ} (hε : ε ∈ Icc (0:ℝ) (1/2)) (hC : 0 ≤ C)
    (hfid : 1-ε ≤ ((krausApply (liftedDecoder K) A)*bellEffect).trace.re)
    (hpre : matEntropy (decodedMarginal_psd hA).isHermitian-matEntropy hA.isHermitian ≤ (n:ℝ)*C) :
    (1-2*ε)*Real.log (Fintype.card ι : ℝ) ≤ (n:ℝ)*C + Real.binEntropy ε := by
  have hM : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  rcases eq_or_lt_of_le hM with hM1 | hM'
  · rw [← hM1,Real.log_one,mul_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hC)
      (Real.binEntropy_nonneg hε.1 (hε.2.trans (by norm_num)))
  · obtain ⟨hF,hBell⟩ := physical_Bell_conditional_bound K hK hA hA1 hM'
    exact finite_block_bell_converse hM hε hF hfid hC hpre le_rfl (fun _ => hBell)

#print axioms finite_matrix_code_converse
end HeterogeneousPlatypus.OperationalConverse


-- upstream 5043147b body: PlatypusOperationalPureEntropy.lean



/-! Rectangular Schmidt entropy identity using characteristic-polynomial
roots. Neither dimension matching nor full rank of either reduction is
required; extra zero roots contribute zero entropy. -/
namespace HeterogeneousPlatypus.OperationalConverse
open Matrix Finset Polynomial
open PlatypusTraceExpVariational PlatypusMatrixLogWeights PlatypusFrenkelCommonLog
open scoped ComplexOrder
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

noncomputable def entropyRoot (z : ℂ) : ℝ := -(z.re * Real.log z.re)

theorem matEntropy_roots {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    matEntropy hA = (A.charpoly.roots.map entropyRoot).sum := by
  rw [hA.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  unfold matEntropy entropyRoot
  rw [trace_spectralMatrix]
  simp_rw [spectralWeight_self_eq]
  rw [← Finset.sum_neg_distrib]
  change (∑ i, -(Real.log (hA.eigenvalues i) * hA.eigenvalues i)) =
    ∑ i, -(((RCLike.ofReal (hA.eigenvalues i) : ℂ).re) *
      Real.log ((RCLike.ofReal (hA.eigenvalues i) : ℂ).re))
  simp only [RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re,mul_comm]

theorem pure_gram_entropy_agrees (X : Matrix m n ℂ) :
    matEntropy (posSemidef_self_mul_conjTranspose X).isHermitian =
      matEntropy (posSemidef_conjTranspose_mul_self X).isHermitian := by
  have h := Matrix.charpoly_mul_comm' X Xᴴ
  have hr := congrArg (fun p : ℂ[X] => (p.roots.map entropyRoot).sum) h
  rw [matEntropy_roots,matEntropy_roots]
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_X_pow,Polynomial.roots_X_pow] at hr
  have hz (k : ℕ) : (Multiset.map entropyRoot (k • ({0} : Multiset ℂ))).sum = 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul,Multiset.map_add,Multiset.sum_add,ih]; simp [entropyRoot]
  simpa only [Multiset.map_add,Multiset.sum_add,hz,zero_add] using hr

theorem pure_gram_transpose_entropy_agrees (X : Matrix m n ℂ) :
    matEntropy (posSemidef_self_mul_conjTranspose X).isHermitian =
      matEntropy (posSemidef_conjTranspose_mul_self X).isHermitian.transpose := by
  rw [pure_gram_entropy_agrees,matEntropy_roots,matEntropy_roots,Matrix.charpoly_transpose]

#print axioms pure_gram_entropy_agrees
#print axioms pure_gram_transpose_entropy_agrees
end HeterogeneousPlatypus.OperationalConverse

namespace PlatypusV2.M4HalfDamping
open Matrix Finset Set
open HeterogeneousPlatypus.OperationalConverse PlatypusTraceExpVariational
open PlatypusSpectralEffects PlatypusHockeyScaling PlatypusReverseProfile PlatypusMatrixLogWeights
open scoped ComplexOrder MatrixOrder

noncomputable def m4CodeIso (n : ℕ) : Matrix (InputWords n × EnvironmentWords n) (InputWords n) ℂ :=
  fun b a => (m4TensorAmp a b.1 b.2 : ℂ)

private theorem m4CodeIso_gram (n : ℕ) : (m4CodeIso n)ᴴ*m4CodeIso n=1 := by
  have hW (a a' : Fin 4) :
      (∑ e : Fin 3, ∑ b : Fin 4, m4Amp a b e * m4Amp a' b e)=if a=a' then 1 else 0 := by
    have hSq : resetAmp0*resetAmp0=(1/3:ℝ) := Real.mul_self_sqrt (by norm_num)
    fin_cases a <;> fin_cases a' <;> norm_num [m4Amp,Fin.sum_univ_succ,hSq]
  ext a a'
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply,m4CodeIso,Complex.star_def,Complex.conj_ofReal]
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum]
  change (((∑ e,∑ b,tensorAmp m4Amp a b e * tensorAmp m4Amp a' b e) : ℝ):ℂ) = _
  rw [tensorAmp_orthonormal m4Amp hW]
  by_cases H : a=a' <;> simp [Matrix.one_apply,H]

variable {n : ℕ} {κ γ α : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype γ] [Fintype α]

noncomputable def m4PureWord (ψ : Matrix (InputWords n) κ ℂ) :
    Matrix (InputWords n × EnvironmentWords n) κ ℂ := m4CodeIso n * ψ

noncomputable def m4RegroupedPureWord (ψ : Matrix (InputWords n) κ ℂ) :
    Matrix (κ × InputWords n) (EnvironmentWords n) ℂ := fun rb e => m4PureWord ψ (rb.2,e) rb.1

noncomputable def m4PurePredecoder (ψ : Matrix (InputWords n) κ ℂ) :
    Matrix (κ × InputWords n) (κ × InputWords n) ℂ :=
  m4RegroupedPureWord ψ * (m4RegroupedPureWord ψ)ᴴ

private theorem m4FullDilation_entry (ρ : Matrix (InputWords n) (InputWords n) ℂ)
    (b b' : InputWords n) (e e' : EnvironmentWords n) :
    (m4CodeIso n*ρ*(m4CodeIso n)ᴴ) (b,e) (b',e') =
      ∑ a,∑ a',ρ a a'*(m4TensorAmp a b e : ℂ)*(m4TensorAmp a' b' e' : ℂ) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply (M := m4CodeIso n),Matrix.conjTranspose_apply,m4CodeIso,
    Complex.star_def,Complex.conj_ofReal]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
  ring

omit [DecidableEq κ] [Nonempty κ] in
theorem m4PureMarginal_receiver (ψ : Matrix (InputWords n) κ ℂ) :
    decodedMarginal (m4PurePredecoder ψ)=m4NativeReceiver (ψ*ψᴴ) := by
  have H : m4CodeIso n*(ψ*ψᴴ)*(m4CodeIso n)ᴴ = m4PureWord ψ * (m4PureWord ψ)ᴴ := by
    simp only [m4PureWord,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  ext b b'
  unfold m4NativeReceiver
  simp_rw [← m4FullDilation_entry (ψ*ψᴴ),H]
  unfold decodedMarginal m4PurePredecoder
  simp only [Matrix.sum_apply,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    m4RegroupedPureWord]
  exact Finset.sum_comm

omit [DecidableEq κ] [Nonempty κ] in
theorem m4PureMarginal_environment (ψ : Matrix (InputWords n) κ ℂ) :
    ((m4RegroupedPureWord ψ)ᴴ*m4RegroupedPureWord ψ)ᵀ = m4NativeEnvironment (ψ*ψᴴ) := by
  have H : m4CodeIso n*(ψ*ψᴴ)*(m4CodeIso n)ᴴ = m4PureWord ψ * (m4PureWord ψ)ᴴ := by
    simp only [m4PureWord,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  ext e e'
  unfold m4NativeEnvironment
  simp_rw [← m4FullDilation_entry (ψ*ψᴴ),H]
  simp only [Matrix.transpose_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    m4RegroupedPureWord,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

omit [DecidableEq κ] [Nonempty κ] [Fintype κ] in
theorem m4PurePredecoder_psd (ψ : Matrix (InputWords n) κ ℂ) :
    (m4PurePredecoder ψ).PosSemidef := posSemidef_self_mul_conjTranspose _

omit [DecidableEq κ] [Nonempty κ] in
theorem m4PurePredecoder_trace (ψ : Matrix (InputWords n) κ ℂ) :
    (m4PurePredecoder ψ).trace = (ψ*ψᴴ).trace := by
  calc
    _ = (((m4RegroupedPureWord ψ)ᴴ*m4RegroupedPureWord ψ)ᵀ).trace := by
      rw [Matrix.trace_transpose]
      exact Matrix.trace_mul_comm _ _
    _ = _ := by rw [m4PureMarginal_environment,m4_native_environment_trace]

private theorem m4OperationalEntropy_eq_spectral {A : Type*} [Fintype A] [DecidableEq A]
    (X : Matrix A A ℂ) (hX : X.PosSemidef) :
    matEntropy hX.isHermitian = M4Logdet.spectralEntropy X hX := by
  rw [← entropyRoots_eq_spectral X hX,matEntropy_roots]
  change (X.charpoly.roots.map (fun z => -(z.re*Real.log z.re))).sum =
    (X.charpoly.roots.map (fun z => -z.re*Real.log z.re)).sum
  simp only [neg_mul]

omit [Nonempty κ] in
theorem m4PurePredecoder_coherent_input (ψ : Matrix (InputWords n) κ ℂ) :
    let hA := m4PurePredecoder_psd ψ
    let hR := decodedMarginal_psd hA
    let hρ := posSemidef_self_mul_conjTranspose ψ
    matEntropy hR.isHermitian - matEntropy hA.isHermitian =
      M4Logdet.spectralEntropy (m4NativeReceiver (ψ*ψᴴ)) (native_receiver_psd _ hρ) -
      M4Logdet.spectralEntropy (m4NativeEnvironment (ψ*ψᴴ)) (native_environment_psd _ hρ) := by
  dsimp only
  let hρ := posSemidef_self_mul_conjTranspose ψ
  let hRE := native_receiver_psd _ hρ
  let hEN := native_environment_psd _ hρ
  rw [PlatypusOneSiteBudget.entropy_congr _ hRE.isHermitian (m4PureMarginal_receiver ψ),
    m4OperationalEntropy_eq_spectral _ hRE]
  have H := pure_gram_transpose_entropy_agrees (m4RegroupedPureWord ψ)
  have h := H.trans (PlatypusOneSiteBudget.entropy_congr _ hEN.isHermitian (m4PureMarginal_environment ψ))
  change matEntropy (m4PurePredecoder_psd ψ).isHermitian = _ at h
  rw [h,m4OperationalEntropy_eq_spectral _ hEN]
 
#print axioms m4CodeIso_gram
#print axioms m4PureMarginal_receiver
#print axioms m4PureMarginal_environment
#print axioms m4PurePredecoder_trace
#print axioms m4PurePredecoder_coherent_input
noncomputable def m4EncoderMass (L : Matrix (InputWords n) κ ℂ) : ℝ := (L*Lᴴ).trace.re

omit [DecidableEq κ] [Nonempty κ] in
theorem m4EncoderMass_nonneg (L : Matrix (InputWords n) κ ℂ) : 0 ≤ m4EncoderMass L :=
  (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose L).trace_nonneg).1

omit [Nonempty κ] in
theorem m4EncoderMass_sum (L : γ → Matrix (InputWords n) κ ℂ) (hL : (∑ a, (L a)ᴴ*L a)=1) :
    ∑ a, m4EncoderMass (L a) = (Fintype.card κ:ℝ) := by
  unfold m4EncoderMass
  simp_rw [Matrix.trace_mul_comm (L _) (L _)ᴴ]
  rw [← Complex.re_sum, ← Matrix.trace_sum,hL,Matrix.trace_one]
  norm_cast

omit [DecidableEq κ] [Nonempty κ] in
theorem m4Encoder_gram_trace_real (L : Matrix (InputWords n) κ ℂ) :
    (L*Lᴴ).trace = (m4EncoderMass L : ℂ) := by
  apply Complex.ext
  · rfl
  · rw [(posSemidef_self_mul_conjTranspose L).isHermitian.trace_eq_sum_eigenvalues,Complex.im_sum]
    simp

omit [DecidableEq κ] [Nonempty κ] [Fintype κ] in
theorem m4PurePredecoder_real_scale (L : Matrix (InputWords n) κ ℂ) (s : ℝ) :
    m4PurePredecoder ((s:ℂ) • L) = ((s*s:ℝ):ℂ) • m4PurePredecoder L := by
  have h : m4RegroupedPureWord ((s:ℂ) • L) = (s:ℂ) • m4RegroupedPureWord L := by
    ext rb e
    simp [m4RegroupedPureWord,m4PureWord,Matrix.mul_smul,Matrix.smul_apply]
  unfold m4PurePredecoder
  rw [h,conjTranspose_smul]
  simp only [Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_mul]

omit [DecidableEq κ] [Nonempty κ] in
theorem m4NormalizeEncoder_gram_trace (L : Matrix (InputWords n) κ ℂ) (ht : 0 < m4EncoderMass L) :
    let ψ := (((Real.sqrt (m4EncoderMass L))⁻¹ : ℝ) : ℂ) • L
    (ψ*ψᴴ).trace = 1 := by
  let s := (Real.sqrt (m4EncoderMass L))⁻¹
  have hs : s*s = (m4EncoderMass L)⁻¹ := by
    unfold s
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt ht.le]
  change (((s:ℂ) • L) * ((s:ℂ) • L)ᴴ).trace = 1
  rw [conjTranspose_smul]
  simp only [Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,
    smul_eq_mul,← Complex.ofReal_mul,hs,m4Encoder_gram_trace_real,Complex.ofReal_inv]
  exact inv_mul_cancel₀ (show (m4EncoderMass L : ℂ) ≠ 0 by exact_mod_cast ht.ne')

/-- With M code dimensions, applying each encoder Kraus operator to
half of the normalized Bell vector gives the corresponding pure amplitude
matrix divided by sqrt(M). This definition expands the resulting mixture
directly in the native Stinespring coordinates. -/
noncomputable def m4EncoderPredecoderMixture (L : γ → Matrix (InputWords n) κ ℂ) :
    Matrix (κ × (InputWords n)) (κ × (InputWords n)) ℂ :=
  (((Fintype.card κ : ℂ)⁻¹) • ∑ a, m4PurePredecoder (L a))

noncomputable def m4PhysicalBellCodeFidelity (L : γ → Matrix (InputWords n) κ ℂ)
    (D : α → Matrix κ (InputWords n) ℂ) : ℝ :=
  (krausApply (liftedDecoder D) (m4EncoderPredecoderMixture L)*bellEffect).trace.re

theorem m4_choose_normalized_encoder_branch
    (L : γ → Matrix (InputWords n) κ ℂ) (hL : (∑ a, (L a)ᴴ*L a)=1)
    (D : α → Matrix κ (InputWords n) ℂ) (hD : (∑ a, (D a)ᴴ*D a)=1) :
    ∃ ψ : Matrix (InputWords n) κ ℂ, (ψ*ψᴴ).trace = 1 ∧
      m4PhysicalBellCodeFidelity L D ≤
        (krausApply (liftedDecoder D) (m4PurePredecoder ψ)*bellEffect).trace.re := by
  let P := krausPull (liftedDecoder D) bellEffect
  let t a := m4EncoderMass (L a)
  let G a := pairing (m4PurePredecoder (L a)) P
  let M := (Fintype.card κ:ℝ)
  let w a := t a/M
  let f a := G a/t a
  have hM : 0 < M := by unfold M; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card κ)
  have ht (a : γ) : 0 ≤ t a := m4EncoderMass_nonneg _
  have hw0 (a : γ) : 0 ≤ w a := div_nonneg (ht a) hM.le
  have hw1 : ∑ a, w a = 1 := by
    change (∑ a, t a/M) = 1
    rw [← Finset.sum_div,show (∑ a, t a)=M from m4EncoderMass_sum L hL,div_self hM.ne']
  have hP : Effect P := krausPull_effect _ (liftedDecoder_complete D hD)
    bellEffect_psd complement_bellEffect_psd
  have hscale (a : γ) : w a*f a = G a/M := by
    by_cases H : 0 < t a
    · unfold w f
      field_simp [hM.ne',H.ne']
    · have hs : t a = 0 := le_antisymm (le_of_not_gt H) (ht a)
      have hApsd := m4PurePredecoder_psd (L a)
      have hlo := pairing_psd_nonneg hApsd hP
      have hhi := pairing_psd_nonneg hApsd (effect_complement hP)
      rw [pairing_complement,m4PurePredecoder_trace] at hhi
      change 0 ≤ G a at hlo
      change 0 ≤ t a - G a at hhi
      have hG : G a = 0 := by linarith only [hlo,hhi,hs]
      simp [w,f,hs,hG]
  have hsum : m4PhysicalBellCodeFidelity L D = ∑ a, w a*f a := by
    unfold m4PhysicalBellCodeFidelity m4EncoderPredecoderMixture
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
  let ψ : Matrix (InputWords n) κ ℂ := (s:ℂ) • L a
  have hs : s*s = (t a)⁻¹ := by
    unfold s
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt ht0.le]
  refine ⟨ψ,m4NormalizeEncoder_gram_trace (L a) ht0,hf.trans_eq ?_⟩
  rw [← krausPull_trace_pair, ← pairing_trace]
  change f a = pairing (m4PurePredecoder ((s:ℂ) • L a)) P
  rw [m4PurePredecoder_real_scale,pairing_real_smul,hs]
  unfold f G
  rw [div_eq_mul_inv,mul_comm]


/-- Actual finite Kraus weak converse for the M4 isometry using the
literal 0.596588-bit all-input bound. The decoder may be fully general;
fidelity is the squared Bell overlap of the unconditioned code. -/
theorem m4_physical_finite_weak_converse (hn : 0<n)
    (L : γ → Matrix (InputWords n) κ ℂ) (hL : (∑ a, (L a)ᴴ * L a)=1)
    (D : α → Matrix κ (InputWords n) ℂ) (hD : (∑ a, (D a)ᴴ * D a)=1)
    {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) (1/2)) (hfid : 1-ε≤m4PhysicalBellCodeFidelity L D) :
    (1-2*ε)*Real.log (Fintype.card κ : ℝ) ≤
      (n:ℝ)*((596588/1000000:ℝ)*Real.log 2) + Real.binEntropy ε := by
  obtain ⟨ψ,hψ,hf⟩ := m4_choose_normalized_encoder_branch L hL D hD
  let A := m4PurePredecoder ψ
  have hA := m4PurePredecoder_psd ψ
  have hA1 : A.trace.re=1 := by
    change (m4PurePredecoder ψ).trace.re=1
    rw [m4PurePredecoder_trace,hψ,Complex.one_re]
  have hpre : matEntropy (decodedMarginal_psd hA).isHermitian-matEntropy hA.isHermitian ≤
      (n:ℝ)*((596588/1000000:ℝ)*Real.log 2) := by
    rw [m4PurePredecoder_coherent_input]
    rw [← mul_assoc]
    exact (actual_native_all_use_high_design_upper hn _ (posSemidef_self_mul_conjTranspose ψ) hψ).le
  have hC : 0≤(596588/1000000:ℝ)*Real.log 2 :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  exact finite_matrix_code_converse D hD hA hA1 hε hC (hfid.trans hf) hpre

#print axioms m4_choose_normalized_encoder_branch
#print axioms m4_physical_finite_weak_converse

/-- Genuine weak operational upper in bits per use for M4. Any sequence of
finite CPTP encoders/decoders with squared Bell overlap tending to one and
asymptotic rate at least R must have R ≤ 0.596588. No direct coding theorem
or regularization-as-a-definition of capacity is used. -/
theorem m4_operational_weak_converse_bits
    (K G J : ℕ → Type*) [∀ n, Fintype (K n)] [∀ n, Fintype (G n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (K n)] [∀ n, Nonempty (K n)]
    (L : ∀ n, G n → Matrix (InputWords n) (K n) ℂ)
    (D : ∀ n, J n → Matrix (K n) (InputWords n) ℂ)
    (hL : ∀ n, (∑ a, (L n a)ᴴ*L n a)=1)
    (hD : ∀ n, (∑ a, (D n a)ᴴ*D n a)=1)
    (ε : ℕ → ℝ) (R : ℝ)
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hF : ∀ᶠ n in Filter.atTop, ε n∈Icc (0:ℝ) (1/2) ∧ 1-ε n≤m4PhysicalBellCodeFidelity (L n) (D n))
    (hR : ∀ s>0, ∀ᶠ n in Filter.atTop, R-s ≤ Real.log (Fintype.card (K n):ℝ)/((n:ℝ)*Real.log 2)) :
    R≤(596588/1000000:ℝ) := by
  let C := (596588/1000000:ℝ)*Real.log 2
  have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hi : Filter.Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb (s : ℝ) (hs : 0<s) :
      ∀ᶠ n in Filter.atTop, 0<n ∧ ε n ∈ Icc (0:ℝ) (1/2) ∧
        R*Real.log 2-s ≤ Real.log (Fintype.card (K n):ℝ)/(n:ℝ) ∧
      (1-2*ε n)*Real.log (Fintype.card (K n):ℝ) ≤ (n:ℝ)*C+Real.binEntropy (ε n) := by
    filter_upwards [Filter.eventually_gt_atTop (0:ℕ),hF,hR (s/Real.log 2) (div_pos hs hLog)] with n hn hFn hRn
    obtain ⟨hεn,hfid⟩ := hFn
    refine ⟨hn,hεn,?_,m4_physical_finite_weak_converse hn (L n) (hL n) (D n) (hD n) hεn hfid⟩
    have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    apply (le_div_iff₀ hn').mpr
    have H := (le_div_iff₀ (mul_pos hn' hLog)).mp hRn
    have hes : (s/Real.log 2)*Real.log 2=s := div_mul_cancel₀ s hLog.ne'
    have he : (R-s/Real.log 2)*((n:ℝ)*Real.log 2) =
        (R*Real.log 2-s)*(n:ℝ) := by
      calc
        _ = ((R-s/Real.log 2)*Real.log 2)*(n:ℝ) := by ring
        _ = _ := by rw [sub_mul,hes]
    simpa only [he] using H
  apply le_of_mul_le_mul_right _ hLog
  change R*Real.log 2 ≤ C
  apply le_of_forall_pos_le_add
  intro s hs
  have H := weak_converse_of_block_bounds hε hi (hb s hs)
  linarith only [H]

#print axioms m4_operational_weak_converse_bits
end PlatypusV2.M4HalfDamping
