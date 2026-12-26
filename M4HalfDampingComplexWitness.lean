module
public import PlatypusV2.M4HalfDampingNativeDensity
public import M4NativeOneSiteObjective

@[expose] public section

/-! Complex native Kraus realization of the actual joint witness, and
identity of the original characteristic-root entropy with the same PSD
spectral entropy used for the upper bound. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open PlatypusV2.M4Logdet
open scoped BigOperators MatrixOrder ComplexOrder

abbrev liftComplex {m n : Type*} (X : Matrix m n ℝ) : Matrix m n ℂ :=
  X.map Complex.ofRealHom

private theorem liftComplex_conjTranspose {m n : Type*} (X : Matrix m n ℝ) :
    (liftComplex X)ᴴ = liftComplex Xᵀ := by
  ext i j
  change star ((X j i : ℝ) : ℂ) = ((X j i : ℝ) : ℂ)
  exact Complex.conj_ofReal _

theorem liftComplex_psd {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ)
    (hX : X.PosSemidef) : (liftComplex X).PosSemidef := by
  let S := CFC.sqrt X
  have hs : Sᵀ = S := by
    have ht : Sᴴ = S := (CFC.sqrt_nonneg X).isSelfAdjoint.star_eq
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using ht
  have he : S*Sᵀ=X := by rw [hs]; exact CFC.sqrt_mul_sqrt_self X hX.nonneg
  rw [← he]
  change ((S*Sᵀ).map Complex.ofRealHom).PosSemidef
  rw [Matrix.map_mul]
  change (liftComplex S * liftComplex Sᵀ).PosSemidef
  rw [← liftComplex_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

private theorem liftComplex_trace {n : Type*} [Fintype n] (X : Matrix n n ℝ) :
    (liftComplex X).trace = (X.trace : ℂ) := by
  simp [Matrix.trace, Matrix.diag]

theorem spectralEntropy_liftComplex {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (hX : X.PosSemidef) :
    spectralEntropy (liftComplex X) (liftComplex_psd X hX) = spectralNats X := by
  let Y := liftComplex X
  let hY := liftComplex_psd X hX
  have hRoots :
      spectralEntropy Y hY = (Y.charpoly.roots.map (fun z => Real.negMulLog z.re)).sum := by
    rw [hY.isHermitian.roots_charpoly_eq_eigenvalues]
    simp only [spectralEntropy, Finset.sum, Multiset.map_map, Function.comp_def]
    rfl
  rw [hRoots, spectralNats]
  change (((X.map Complex.ofRealHom).charpoly).roots.map (fun z => Real.negMulLog z.re)).sum = _
  rw [Matrix.charpoly_map, hX.isHermitian.splits_charpoly.roots_map, Multiset.map_map]
  rfl

noncomputable def actualJointComplexInput : Matrix JointInput JointInput ℂ :=
  liftComplex actualJointWitnessInput

noncomputable def actualJointComplexReceiver (ρ : Matrix JointInput JointInput ℂ) :
    Matrix (Fin 8) (Fin 8) ℂ :=
  ∑ e, liftComplex (jointReceiverKraus e) * ρ * (liftComplex (jointReceiverKraus e))ᴴ

noncomputable def actualJointComplexEnvironment (ρ : Matrix JointInput JointInput ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  ∑ b, liftComplex (jointEnvironmentKraus b) * ρ * (liftComplex (jointEnvironmentKraus b))ᴴ

theorem actual_joint_complex_input_psd : actualJointComplexInput.PosSemidef :=
  liftComplex_psd _ actual_joint_witness_input_psd

theorem actual_joint_complex_input_trace : actualJointComplexInput.trace=1 := by
  rw [actualJointComplexInput,liftComplex_trace,actual_joint_witness_input_trace,Complex.ofReal_one]

theorem actual_joint_complex_receiver (ρ : Matrix JointInput JointInput ℝ) :
    actualJointComplexReceiver (liftComplex ρ) = liftComplex (actualJointReceiver ρ) := by
  unfold actualJointComplexReceiver actualJointReceiver
  simp only [liftComplex_conjTranspose, liftComplex]
  ext i j
  simp only [Matrix.sum_apply, Matrix.map_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  rfl

theorem actual_joint_complex_environment (ρ : Matrix JointInput JointInput ℝ) :
    actualJointComplexEnvironment (liftComplex ρ) = liftComplex (actualJointEnvironment ρ) := by
  unfold actualJointComplexEnvironment actualJointEnvironment
  simp only [liftComplex_conjTranspose, liftComplex]
  ext i j
  simp only [Matrix.sum_apply, Matrix.map_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  rfl

theorem joint_complex_receiver_psd :
    (actualJointComplexReceiver actualJointComplexInput).PosSemidef := by
  rw [actualJointComplexInput, actual_joint_complex_receiver, actual_joint_witness_receiver]
  exact liftComplex_psd _ receiverOutput_psd_trace.1

theorem joint_complex_environment_psd :
    (actualJointComplexEnvironment actualJointComplexInput).PosSemidef := by
  rw [actualJointComplexInput, actual_joint_complex_environment, actual_joint_witness_environment]
  exact liftComplex_psd _ environmentOutput_psd_trace.1

theorem actual_joint_complex_coherent_gt :
    (6039/10000:ℝ)*Real.log 2 <
      spectralEntropy (actualJointComplexReceiver actualJointComplexInput) joint_complex_receiver_psd -
      spectralEntropy (actualJointComplexEnvironment actualJointComplexInput) joint_complex_environment_psd := by
  have hB : spectralEntropy (actualJointComplexReceiver actualJointComplexInput) joint_complex_receiver_psd
      = spectralNats receiverOutput := by
    convert spectralEntropy_liftComplex receiverOutput receiverOutput_psd_trace.1 using 2
    rw [actualJointComplexInput,actual_joint_complex_receiver,actual_joint_witness_receiver]
  have hE : spectralEntropy (actualJointComplexEnvironment actualJointComplexInput) joint_complex_environment_psd
      = spectralNats environmentOutput := by
    convert spectralEntropy_liftComplex environmentOutput environmentOutput_psd_trace.1 using 2
    rw [actualJointComplexInput,actual_joint_complex_environment,actual_joint_witness_environment]
  rw [hB,hE]
  exact fixed_isometry_witness_nats_gt


private theorem m4Amp_orthonormal (a a' : Fin 4) :
    (∑ e : Fin 3, ∑ b : Fin 4, m4Amp a b e * m4Amp a' b e) = if a=a' then 1 else 0 := by
  have hr : resetAmp0*resetAmp0 = (1/3:ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  fin_cases a <;> fin_cases a' <;>
    norm_num [Fin.sum_univ_succ,m4Amp,hr]

private theorem dampingAmp_orthonormal (a a' : Fin 2) :
    (∑ e : Fin 2, ∑ b : Fin 2, dampingAmp a b e * dampingAmp a' b e) =
      if a=a' then 1 else 0 := by
  have hr := Real.mul_self_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
  have hri : (Real.sqrt (2:ℝ))⁻¹ * (Real.sqrt (2:ℝ))⁻¹ = (1/2:ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  fin_cases a <;> fin_cases a' <;>
    norm_num [Fin.sum_univ_succ,dampingAmp,hr,hri]

private theorem factoring_two_over_two
    {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → C → ℝ) (g : B → D → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a c * g b d) = (∑ a, ∑ c, f a c) * (∑ b, ∑ d, g b d) := by
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]

theorem actualJointIso_orthonormal (a a' : JointInput) :
    (∑ e : Fin 6, ∑ b : Fin 8,
        isometryImage a.1 a.2 b e * isometryImage a'.1 a'.2 b e) = if a=a' then 1 else 0 := by
  let EB := Equiv.ofBijective _ jointReceiverOrder_bijective
  let EE := Equiv.ofBijective _ jointEnvironmentOrder_bijective
  have he (e : Fin 6) :
      (∑ b : Fin 8, isometryImage a.1 a.2 b e * isometryImage a'.1 a'.2 b e) =
      ∑ b : Fin 4 × Fin 2,
        (m4Amp a.1 b.1 (eP e) * m4Amp a'.1 b.1 (eP e)) *
        (dampingAmp a.2 b.2 (eD e) * dampingAmp a'.2 b.2 (eD e)) := by
    refine Fintype.sum_equiv EB _ _ (fun b => ?_)
    unfold isometryImage
    change _ = (m4Amp a.1 (bP b) (eP e) * m4Amp a'.1 (bP b) (eP e)) *
        (dampingAmp a.2 (bD b) (eD e) * dampingAmp a'.2 (bD b) (eD e))
    ring
  simp_rw [he]
  have hee :
      (∑ e : Fin 6, ∑ b : Fin 4 × Fin 2,
        (m4Amp a.1 b.1 (eP e) * m4Amp a'.1 b.1 (eP e)) *
        (dampingAmp a.2 b.2 (eD e) * dampingAmp a'.2 b.2 (eD e))) =
      ∑ e : Fin 3 × Fin 2, ∑ b : Fin 4 × Fin 2,
        (m4Amp a.1 b.1 e.1 * m4Amp a'.1 b.1 e.1) *
        (dampingAmp a.2 b.2 e.2 * dampingAmp a'.2 b.2 e.2) :=
    Fintype.sum_equiv EE _ _ (fun _ => rfl)
  rw [hee]
  simp_rw [Fintype.sum_prod_type]
  rw [factoring_two_over_two, m4Amp_orthonormal, dampingAmp_orthonormal]
  by_cases ha : a.1=a'.1 <;> by_cases hb : a.2=a'.2 <;>
    simp [ha,hb,Prod.ext_iff]

/-- Kraus completeness for the literal complex receiver on every input,
not just on the lower-bound input. -/
theorem joint_receiver_Kraus_complete :
    (∑ e, (liftComplex (jointReceiverKraus e))ᴴ * liftComplex (jointReceiverKraus e))
      = (1 : Matrix JointInput JointInput ℂ) := by
  ext a a'
  simp only [Matrix.sum_apply,Matrix.mul_apply,liftComplex_conjTranspose,
    liftComplex, Matrix.map_apply, Matrix.transpose_apply, jointReceiverKraus]
  simp only [← map_mul, ← map_sum]
  rw [actualJointIso_orthonormal]
  by_cases h : a=a' <;> simp [Matrix.one_apply,h]

theorem actual_joint_receiver_trace_complex (ρ : Matrix JointInput JointInput ℂ) :
    (actualJointComplexReceiver ρ).trace = ρ.trace := by
  unfold actualJointComplexReceiver
  rw [Matrix.trace_sum]
  let K (e : Fin 6) := liftComplex (jointReceiverKraus e)
  change (∑ e, (K e * ρ * (K e)ᴴ).trace) = ρ.trace
  calc
    _ = ∑ e, ((K e)ᴴ * K e * ρ).trace := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Matrix.trace_mul_comm (K e * ρ) ((K e)ᴴ), ← Matrix.mul_assoc]
    _ = _ := by
      rw [← Matrix.trace_sum, ← Finset.sum_mul]
      change ((_ : Matrix JointInput JointInput ℂ) * ρ).trace=ρ.trace
      rw [joint_receiver_Kraus_complete, Matrix.one_mul]

#print axioms actualJointIso_orthonormal
#print axioms joint_receiver_Kraus_complete
#print axioms actual_joint_receiver_trace_complex


theorem joint_environment_Kraus_complete :
    (∑ b, (liftComplex (jointEnvironmentKraus b))ᴴ * liftComplex (jointEnvironmentKraus b))
      = (1 : Matrix JointInput JointInput ℂ) := by
  ext a a'
  simp only [Matrix.sum_apply,Matrix.mul_apply,liftComplex_conjTranspose,
    liftComplex, Matrix.map_apply, Matrix.transpose_apply, jointEnvironmentKraus]
  simp only [← map_mul, ← map_sum]
  rw [Finset.sum_comm, actualJointIso_orthonormal]
  by_cases h : a=a' <;> simp [Matrix.one_apply,h]

theorem actual_joint_environment_trace_complex (ρ : Matrix JointInput JointInput ℂ) :
    (actualJointComplexEnvironment ρ).trace = ρ.trace := by
  unfold actualJointComplexEnvironment
  rw [Matrix.trace_sum]
  let K (b : Fin 8) := liftComplex (jointEnvironmentKraus b)
  change (∑ b, (K b * ρ * (K b)ᴴ).trace) = ρ.trace
  calc
    _ = ∑ b, ((K b)ᴴ * K b * ρ).trace := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Matrix.trace_mul_comm (K b * ρ) ((K b)ᴴ), ← Matrix.mul_assoc]
    _ = _ := by
      rw [← Matrix.trace_sum, ← Finset.sum_mul]
      change ((_ : Matrix JointInput JointInput ℂ) * ρ).trace=ρ.trace
      rw [joint_environment_Kraus_complete, Matrix.one_mul]

theorem actual_joint_receiver_psd_complex (ρ : Matrix JointInput JointInput ℂ)
    (hρ : ρ.PosSemidef) : (actualJointComplexReceiver ρ).PosSemidef := by
  unfold actualJointComplexReceiver
  exact (Finset.sum_nonneg (fun e _ =>
      (hρ.mul_mul_conjTranspose_same (liftComplex (jointReceiverKraus e))).nonneg)).posSemidef

theorem actual_joint_environment_psd_complex (ρ : Matrix JointInput JointInput ℂ)
    (hρ : ρ.PosSemidef) : (actualJointComplexEnvironment ρ).PosSemidef := by
  unfold actualJointComplexEnvironment
  exact (Finset.sum_nonneg (fun b _ =>
      (hρ.mul_mul_conjTranspose_same (liftComplex (jointEnvironmentKraus b))).nonneg)).posSemidef

#print axioms joint_environment_Kraus_complete
#print axioms actual_joint_environment_trace_complex
#print axioms actual_joint_receiver_psd_complex
#print axioms actual_joint_environment_psd_complex

#print axioms spectralEntropy_liftComplex
#print axioms actual_joint_complex_input_psd
#print axioms actual_joint_complex_input_trace
#print axioms actual_joint_complex_coherent_gt
end PlatypusV2.M4HalfDamping
