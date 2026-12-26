module
public import PlatypusV2.M4HalfDampingWitness
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Actual one-use trace-one input and native Kraus contractions for the strict
M4 × half-damping witness. This is not a channel coding theorem. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open scoped BigOperators

abbrev JointInput := Fin 4 × Fin 2

noncomputable def prep00 : JointInput → ℝ := Pi.single (0,0) 1
noncomputable def prep01 : JointInput → ℝ := Pi.single (0,1) 1
noncomputable def prepActive : JointInput → ℝ :=
  Pi.single (1,0) activeAmp0 + Pi.single (2,1) (Real.sqrt (267/1000 : ℝ))

noncomputable def pureRealInput (v : JointInput → ℝ) : Matrix JointInput JointInput ℝ :=
  Matrix.vecMulVec v v

noncomputable def actualJointWitnessInput : Matrix JointInput JointInput ℝ :=
  weight00 • pureRealInput prep00 + weight01 • pureRealInput prep01 +
    weightActive • pureRealInput prepActive

theorem jointReceiverOrder_bijective : Function.Bijective (fun i : Fin 8 => (bP i,bD i)) := by decide

theorem jointEnvironmentOrder_bijective : Function.Bijective (fun i : Fin 6 => (eP i,eD i)) := by decide

theorem actual_joint_witness_input_psd : actualJointWitnessInput.PosSemidef := by
  have H (v : JointInput → ℝ) : (pureRealInput v).PosSemidef := by
    simpa only [pureRealInput, star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
  exact (((H _).smul (by norm_num [weight00])).add ((H _).smul (by norm_num [weight01]))).add
    ((H _).smul (by norm_num [weightActive]))

private theorem prepActive_trace : (pureRealInput prepActive).trace=1 := by
  have hA : activeAmp0*activeAmp0 = (733/1000:ℝ) := by
    unfold activeAmp0
    exact Real.mul_self_sqrt (by norm_num)
  have hB := Real.mul_self_sqrt (show (0:ℝ) ≤ 267/1000 by norm_num)
  norm_num at hB
  rw [pureRealInput, Matrix.trace_vecMulVec]
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  norm_num [prepActive, Pi.add_apply, Pi.single_apply, Fin.sum_univ_succ, hA, hB]

theorem actual_joint_witness_input_trace : actualJointWitnessInput.trace=1 := by
  have h00 : (pureRealInput prep00).trace = 1 := by
    simp [pureRealInput, Matrix.trace_vecMulVec, prep00]
  have h01 : (pureRealInput prep01).trace = 1 := by
    simp [pureRealInput, Matrix.trace_vecMulVec, prep01]
  rw [actualJointWitnessInput, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, h00,h01,prepActive_trace]
  simpa only [smul_eq_mul, mul_one] using input_weights_total

noncomputable def jointReceiverKraus (e : Fin 6) : Matrix (Fin 8) JointInput ℝ :=
  fun b a => isometryImage a.1 a.2 b e
noncomputable def jointEnvironmentKraus (b : Fin 8) : Matrix (Fin 6) JointInput ℝ :=
  fun e a => isometryImage a.1 a.2 b e

noncomputable def actualJointReceiver (ρ : Matrix JointInput JointInput ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  ∑ e, jointReceiverKraus e * ρ * (jointReceiverKraus e)ᵀ
noncomputable def actualJointEnvironment (ρ : Matrix JointInput JointInput ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  ∑ b, jointEnvironmentKraus b * ρ * (jointEnvironmentKraus b)ᵀ

noncomputable def jointWave (v : JointInput → ℝ) : Matrix (Fin 8) (Fin 6) ℝ :=
  fun b e => ∑ a : JointInput, isometryImage a.1 a.2 b e * v a

theorem jointReceiver_pure (v : JointInput → ℝ) :
    actualJointReceiver (pureRealInput v) = jointWave v * (jointWave v)ᵀ := by
  ext i j
  rw [actualJointReceiver, Matrix.sum_apply, Matrix.mul_apply (M := jointWave v)]
  apply Finset.sum_congr rfl
  intro e _
  rw [pureRealInput, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply,
    Matrix.transpose_apply]
  congr 1
  unfold vecMul dotProduct jointReceiverKraus jointWave
  apply Finset.sum_congr rfl
  intro a _
  change v a * isometryImage a.1 a.2 j e = _
  rw [mul_comm]

theorem jointEnvironment_pure (v : JointInput → ℝ) :
    actualJointEnvironment (pureRealInput v) = (jointWave v)ᵀ * jointWave v := by
  ext i j
  rw [actualJointEnvironment, Matrix.sum_apply, Matrix.mul_apply (M := (jointWave v)ᵀ)]
  apply Finset.sum_congr rfl
  intro b _
  rw [pureRealInput, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply,
    Matrix.transpose_apply]
  congr 1
  unfold vecMul dotProduct jointEnvironmentKraus jointWave
  apply Finset.sum_congr rfl
  intro a _
  change v a * isometryImage a.1 a.2 b j = _
  rw [mul_comm]

private theorem wave_single (a : JointInput) (t : ℝ) :
    jointWave (Pi.single a t) = t • isometryImage a.1 a.2 := by
  ext b e
  simp only [jointWave, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, mul_comm]
  · intro u _ hne
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · simp

private theorem wave_add (v w : JointInput → ℝ) : jointWave (v+w)=jointWave v+jointWave w := by
  ext b e
  simp only [jointWave, Pi.add_apply, mul_add, Finset.sum_add_distrib, Matrix.add_apply]

private theorem wave00 : jointWave prep00 = amp00 := by
  rw [amp00_isometryImage,prep00,wave_single,one_smul]

private theorem wave01 : jointWave prep01 = amp01 := by
  rw [amp01_isometryImage,prep01,wave_single,one_smul]

private theorem waveActive : jointWave prepActive = ampActive := by
  rw [prepActive, wave_add, wave_single, wave_single, ampActive_isometryImage]

/-- Exact original product-channel one-use receiver and environment evaluated
on one and the same normalized physical input, establishing the strict lower
witness with no arbitrary output-matrix substitution. -/
theorem actual_joint_witness_receiver :
    actualJointReceiver actualJointWitnessInput = receiverOutput := by
  unfold actualJointWitnessInput
  have hAdd (A D : Matrix JointInput JointInput ℝ) :
      actualJointReceiver (A+D) = actualJointReceiver A+actualJointReceiver D := by
    simp only [actualJointReceiver, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  have hSmul (a : ℝ) (A : Matrix JointInput JointInput ℝ) :
      actualJointReceiver (a • A) = a • actualJointReceiver A := by
    simp only [actualJointReceiver, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  rw [hAdd,hAdd,hSmul,hSmul,hSmul,jointReceiver_pure,jointReceiver_pure,jointReceiver_pure,
    wave00,wave01,waveActive]
  rfl

theorem actual_joint_witness_environment :
    actualJointEnvironment actualJointWitnessInput = environmentOutput := by
  unfold actualJointWitnessInput
  have hAdd (A D : Matrix JointInput JointInput ℝ) :
      actualJointEnvironment (A+D) = actualJointEnvironment A+actualJointEnvironment D := by
    simp only [actualJointEnvironment, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  have hSmul (a : ℝ) (A : Matrix JointInput JointInput ℝ) :
      actualJointEnvironment (a • A) = a • actualJointEnvironment A := by
    simp only [actualJointEnvironment, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  rw [hAdd,hAdd,hSmul,hSmul,hSmul,jointEnvironment_pure,jointEnvironment_pure,jointEnvironment_pure,
    wave00,wave01,waveActive]
  rfl

theorem actual_native_joint_coherent_gt :
    (6039/10000:ℝ)*Real.log 2 <
      spectralNats (actualJointReceiver actualJointWitnessInput) -
        spectralNats (actualJointEnvironment actualJointWitnessInput) := by
  rw [actual_joint_witness_receiver, actual_joint_witness_environment]
  exact fixed_isometry_witness_nats_gt

#print axioms actual_joint_witness_input_psd
#print axioms actual_joint_witness_input_trace
#print axioms actual_native_joint_coherent_gt
end PlatypusV2.M4HalfDamping
