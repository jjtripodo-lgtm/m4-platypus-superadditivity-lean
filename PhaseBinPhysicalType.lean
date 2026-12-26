module
public import PhaseBinTypeDomination
public import M4HalfDampingComplexWitness

@[expose] public section

/-! Orthogonal three-letter source and exact every-length type domination inside
the literal M4 times half-damping input space. -/
namespace PlatypusV2.PhaseBins
open Matrix
open PlatypusV2.M4HalfDamping
open scoped BigOperators MatrixOrder ComplexOrder

noncomputable def assistedSourceReal : Matrix JointInput (Fin 3) ℝ :=
  fun a j => ![prep00 a, prep01 a, prepActive a] j

noncomputable def assistedSourceFrame : Matrix JointInput (Fin 3) ℂ :=
  liftComplex assistedSourceReal

private theorem assistedSourceReal_gram : assistedSourceRealᵀ * assistedSourceReal = 1 := by
  classical
  have hA : activeAmp0 * activeAmp0 = (733/1000:ℝ) := by
    unfold activeAmp0
    exact Real.mul_self_sqrt (by norm_num)
  have hB : Real.sqrt (267/1000:ℝ) * Real.sqrt (267/1000:ℝ) = (267/1000:ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [assistedSourceReal, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_succ, prep00, prep01, prepActive, Pi.add_apply, Pi.single_apply, hA, hB]
  have hs : Real.sqrt (267:ℝ) / Real.sqrt 1000 = Real.sqrt (267/1000:ℝ) := by
    exact (Real.sqrt_div (by norm_num : (0:ℝ) ≤ 267) 1000).symm
  rw [hs, hB]
  norm_num

theorem assistedSourceFrame_gram : assistedSourceFrameᴴ * assistedSourceFrame = 1 := by
  have ht : assistedSourceFrameᴴ = liftComplex assistedSourceRealᵀ := by
    ext i j
    exact Complex.conj_ofReal _
  rw [ht, assistedSourceFrame]
  change assistedSourceRealᵀ.map Complex.ofRealHom * assistedSourceReal.map Complex.ofRealHom = 1
  rw [← Matrix.map_mul, assistedSourceReal_gram, Matrix.map_one] <;> simp

private theorem assistedSourceReal_density :
    assistedSourceReal * diagonal assistedTypeAlphabet * assistedSourceRealᵀ =
      actualJointWitnessInput := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  change
      (prep00 i * assistedTypeAlphabet 0) * prep00 j +
      (prep01 i * assistedTypeAlphabet 1) * prep01 j +
      (prepActive i * assistedTypeAlphabet 2) * prepActive j = _
  simp only [actualJointWitnessInput, Matrix.add_apply, Matrix.smul_apply, pureRealInput,
    Matrix.vecMulVec_apply, smul_eq_mul]
  norm_num [assistedTypeAlphabet, weight00, weight01, weightActive]
  ring

theorem assistedSourceFrame_density :
    assistedSourceFrame * diagonal (fun j => (assistedTypeAlphabet j : ℂ)) * assistedSourceFrameᴴ =
      actualJointComplexInput := by
  have ht : assistedSourceFrameᴴ = liftComplex assistedSourceRealᵀ := by
    ext i j
    exact Complex.conj_ofReal _
  rw [ht, assistedSourceFrame, actualJointComplexInput]
  have hd : diagonal (fun j => (assistedTypeAlphabet j : ℂ)) =
      (diagonal assistedTypeAlphabet).map Complex.ofRealHom := by
    ext a b
    by_cases h : a=b <;> simp [h]
  rw [hd]
  change assistedSourceReal.map Complex.ofRealHom * (diagonal assistedTypeAlphabet).map Complex.ofRealHom *
      assistedSourceRealᵀ.map Complex.ofRealHom = actualJointWitnessInput.map Complex.ofRealHom
  rw [← Matrix.map_mul, ← Matrix.map_mul, assistedSourceReal_density]

/-- Tensor power in literal word coordinates, including the empty word. -/
noncomputable def wordTensor {A B : Type*} (n : ℕ) (M : Matrix A B ℂ) :
    Matrix (Fin n → A) (Fin n → B) ℂ :=
  fun a b => ∏ i, M (a i) (b i)

theorem wordTensor_mul {A B C : Type*} [Fintype B] (n : ℕ)
    (M : Matrix A B ℂ) (N : Matrix B C ℂ) :
    wordTensor n (M*N) = wordTensor n M * wordTensor n N := by
  classical
  ext a c
  simp only [wordTensor, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.prod_mul_distrib]

theorem wordTensor_conjTranspose {A B : Type*} (n : ℕ) (M : Matrix A B ℂ) :
    wordTensor n Mᴴ = (wordTensor n M)ᴴ := by
  ext a b
  simp [wordTensor, Matrix.conjTranspose_apply]

theorem wordTensor_diagonal {A : Type*} [DecidableEq A] (n : ℕ) (p : A → ℂ) :
    wordTensor n (diagonal p) = diagonal (fun w => ∏ i, p (w i)) := by
  classical
  ext a b
  simp only [wordTensor, Matrix.diagonal_apply]
  rw [Fintype.prod_ite_zero]
  by_cases h : a=b
  · subst b
    simp
  · have hh : ¬ ∀ i, a i=b i := fun h' => h (funext h')
    simp [h, hh]

theorem wordTensor_one {A : Type*} [DecidableEq A] (n : ℕ) :
    wordTensor n (1 : Matrix A A ℂ) = 1 := by
  rw [← Matrix.diagonal_one, wordTensor_diagonal]
  simp

noncomputable def assistedWordFrame (n : ℕ) :
    Matrix (Fin n → JointInput) (Fin n → Fin 3) ℂ :=
  wordTensor n assistedSourceFrame

theorem assistedWordFrame_gram (n : ℕ) :
    (assistedWordFrame n)ᴴ * assistedWordFrame n = 1 := by
  rw [assistedWordFrame, ← wordTensor_conjTranspose, ← wordTensor_mul,
    assistedSourceFrame_gram, wordTensor_one]

theorem assistedWordFrame_density (n : ℕ) :
    assistedWordFrame n * diagonal (fun w => (wordProductMass assistedTypeAlphabet w : ℂ)) *
      (assistedWordFrame n)ᴴ = wordTensor n actualJointComplexInput := by
  rw [← assistedSourceFrame_density, wordTensor_mul, wordTensor_mul, wordTensor_diagonal,
    wordTensor_conjTranspose]
  have h (w : Fin n → Fin 3) :
      (wordProductMass assistedTypeAlphabet w : ℂ) = ∏ i, (assistedTypeAlphabet (w i) : ℂ) := by
    exact map_prod Complex.ofRealHom _ _
  simp only [assistedWordFrame, h]

noncomputable def assistedPhysicalType (n : ℕ) (c : Fin 3 → Fin (n+1)) :
    Matrix (Fin n → JointInput) (Fin n → JointInput) ℂ :=
  assistedWordFrame n * diagonal (fun w => (uniformWordType c w : ℂ)) * (assistedWordFrame n)ᴴ

theorem assistedPhysicalType_psd (n : ℕ) (c : Fin 3 → Fin (n+1)) :
    (assistedPhysicalType n c).PosSemidef := by
  classical
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro w
  change (0:ℂ) ≤ (uniformWordType c w:ℂ)
  have hp : 0 ≤ uniformWordType c w := by
    by_cases h : w ∈ typeWords c <;> simp [uniformWordType,h]
  exact_mod_cast hp

theorem assistedPhysicalType_trace (n : ℕ) (c : Fin 3 → Fin (n+1))
    (hc : ∑ w, uniformWordType c w = 1) : (assistedPhysicalType n c).trace = 1 := by
  classical
  rw [assistedPhysicalType, Matrix.trace_mul_cycle, assistedWordFrame_gram, Matrix.one_mul, Matrix.trace_diagonal]
  exact_mod_cast hc

theorem assistedPhysicalType_domination (n : ℕ) (c : Fin 3 → Fin (n+1))
    (h : (diagonal (fun w => ((wordProductMass assistedTypeAlphabet w /
          wordTypeMass assistedTypeAlphabet c - uniformWordType c w : ℝ) : ℂ))).PosSemidef) :
    (((wordTypeMass assistedTypeAlphabet c : ℂ)⁻¹ • wordTensor n actualJointComplexInput) -
      assistedPhysicalType n c).PosSemidef := by
  classical
  have hd :
      diagonal (fun w => ((wordProductMass assistedTypeAlphabet w /
          wordTypeMass assistedTypeAlphabet c - uniformWordType c w : ℝ) : ℂ)) =
      (wordTypeMass assistedTypeAlphabet c : ℂ)⁻¹ •
        diagonal (fun w => (wordProductMass assistedTypeAlphabet w : ℂ)) -
        diagonal (fun w => (uniformWordType c w : ℂ)) := by
    ext i j
    by_cases hh : i=j <;> simp [hh,div_eq_mul_inv,mul_comm]
  have hg := h.mul_mul_conjTranspose_same (assistedWordFrame n)
  rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    assistedWordFrame_density] at hg
  exact hg

/-- The actual joint-input type state has trace one, polynomial domination
and at least the certified number of eligible codewords at every block length. -/
theorem assistedPhysicalType_exists_every_n (n : ℕ) :
    ∃ c : Fin 3 → Fin (n+1),
      1/(n+1:ℝ)^3 ≤ wordTypeMass assistedTypeAlphabet c ∧
      2^n/(n+1:ℝ)^3 ≤ ((typeWords c).card : ℝ) ∧
      (assistedPhysicalType n c).PosSemidef ∧
      (assistedPhysicalType n c).trace = 1 ∧
      (((wordTypeMass assistedTypeAlphabet c : ℂ)⁻¹ • wordTensor n actualJointComplexInput) -
        assistedPhysicalType n c).PosSemidef := by
  classical
  obtain ⟨c,hMass,hSize,hTrace,hPSD⟩ := assistedType_exists_every_n n
  exact ⟨c,hMass,hSize,assistedPhysicalType_psd n c,assistedPhysicalType_trace n c hTrace,
    assistedPhysicalType_domination n c hPSD⟩

noncomputable def wordKraus {A B C : Type*} (n : ℕ) (K : C → Matrix B A ℂ)
    (c : Fin n → C) : Matrix (Fin n → B) (Fin n → A) ℂ :=
  fun b a => ∏ i, K (c i) (b i) (a i)

noncomputable def wordKrausApply {A B C : Type*} [Fintype A] [Fintype C]
    (n : ℕ) (K : C → Matrix B A ℂ) (ρ : Matrix (Fin n → A) (Fin n → A) ℂ) :
    Matrix (Fin n → B) (Fin n → B) ℂ :=
  ∑ c, wordKraus n K c * ρ * (wordKraus n K c)ᴴ

private theorem wordKraus_mul {A B C D : Type*} [Fintype C] (n : ℕ)
    (L : A → Matrix B C ℂ) (R : A → Matrix C D ℂ)
    (x : Fin n → A) :
    wordKraus n (fun a => L a*R a) x = wordKraus n L x * wordKraus n R x := by
  classical
  ext b d
  simp only [wordKraus, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.prod_mul_distrib]

private theorem wordKraus_conjTranspose {A B C : Type*} (n : ℕ)
    (K : A → Matrix B C ℂ) (x : Fin n → A) :
    wordKraus n (fun a => (K a)ᴴ) x = (wordKraus n K x)ᴴ := by
  ext b a
  simp [wordKraus, Matrix.conjTranspose_apply]

private theorem wordKraus_sum {A B C : Type*} [Fintype A] (n : ℕ)
    (K : A → Matrix B C ℂ) :
    ∑ x, wordKraus n K x = wordTensor n (∑ a, K a) := by
  classical
  ext b c
  simp only [Matrix.sum_apply, wordKraus, wordTensor]
  rw [Fintype.prod_sum]

theorem wordKrausApply_tensor {A B C : Type*} [Fintype A] [Fintype C] (n : ℕ)
    (K : C → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    wordKrausApply n K (wordTensor n ρ) = wordTensor n (∑ a, K a * ρ * (K a)ᴴ) := by
  have hsum := wordKraus_sum n (fun a => K a * ρ * (K a)ᴴ)
  simp only [wordKraus_mul,wordKraus_conjTranspose] at hsum
  exact hsum

theorem wordKrausApply_complete {A B C : Type*} [Fintype B] [Fintype C] [DecidableEq A]
    (n : ℕ) (K : C → Matrix B A ℂ) (hK : (∑ a, (K a)ᴴ*K a)=1) :
    (∑ x, (wordKraus n K x)ᴴ*wordKraus n K x)=1 := by
  have h := wordKraus_sum n (fun a => (K a)ᴴ*K a)
  simpa only [wordKraus_mul,wordKraus_conjTranspose,hK,wordTensor_one] using h

theorem wordKrausApply_trace {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    (n : ℕ) (K : C → Matrix B A ℂ) (hK : (∑ a, (K a)ᴴ*K a)=1)
    (ρ : Matrix (Fin n → A) (Fin n → A) ℂ) :
    (wordKrausApply n K ρ).trace = ρ.trace := by
  classical
  rw [wordKrausApply, Matrix.trace_sum]
  calc
    _ = ∑ x, (((wordKraus n K x)ᴴ * wordKraus n K x)*ρ).trace :=
      Finset.sum_congr rfl fun x _ => Matrix.trace_mul_cycle _ _ _
    _ = ρ.trace := by
      rw [← Matrix.trace_sum, ← Matrix.sum_mul, wordKrausApply_complete n K hK, Matrix.one_mul]

theorem wordKrausApply_psd {A B C : Type*} [Fintype A] [Fintype C]
    (n : ℕ) (K : C → Matrix B A ℂ) {ρ : Matrix (Fin n → A) (Fin n → A) ℂ}
    (hρ : ρ.PosSemidef) : (wordKrausApply n K ρ).PosSemidef :=
  Matrix.posSemidef_sum _ fun x _ => hρ.mul_mul_conjTranspose_same (wordKraus n K x)

theorem wordKrausApply_domination {A B C : Type*} [Fintype A] [Fintype C]
    (n : ℕ) (K : C → Matrix B A ℂ) (s : ℂ) (X Y : Matrix (Fin n → A) (Fin n → A) ℂ)
    (h : (s • X - Y).PosSemidef) :
    (s • wordKrausApply n K X - wordKrausApply n K Y).PosSemidef := by
  have H := wordKrausApply_psd n K h
  simpa only [wordKrausApply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.sum_sub_distrib, ← Finset.smul_sum] using H

/-- Native n-use receiver, with the environment traced over its actual Fin 6 words. -/
noncomputable def assistedWordReceiver (n : ℕ)
    (ρ : Matrix (Fin n → JointInput) (Fin n → JointInput) ℂ) :
    Matrix (Fin n → Fin 8) (Fin n → Fin 8) ℂ :=
  wordKrausApply n (fun e => liftComplex (jointReceiverKraus e)) ρ

/-- Native n-use complement, with the receiver traced over its actual Fin 8 words. -/
noncomputable def assistedWordEnvironment (n : ℕ)
    (ρ : Matrix (Fin n → JointInput) (Fin n → JointInput) ℂ) :
    Matrix (Fin n → Fin 6) (Fin n → Fin 6) ℂ :=
  wordKrausApply n (fun b => liftComplex (jointEnvironmentKraus b)) ρ

theorem assistedWordReceiver_tensor (n : ℕ) (ρ : Matrix JointInput JointInput ℂ) :
    assistedWordReceiver n (wordTensor n ρ) = wordTensor n (actualJointComplexReceiver ρ) :=
  wordKrausApply_tensor _ _ _

theorem assistedWordEnvironment_tensor (n : ℕ) (ρ : Matrix JointInput JointInput ℂ) :
    assistedWordEnvironment n (wordTensor n ρ) = wordTensor n (actualJointComplexEnvironment ρ) :=
  wordKrausApply_tensor _ _ _

theorem assistedWordReceiver_trace (n : ℕ)
    (ρ : Matrix (Fin n → JointInput) (Fin n → JointInput) ℂ) :
    (assistedWordReceiver n ρ).trace = ρ.trace :=
  wordKrausApply_trace _ _ joint_receiver_Kraus_complete _

theorem assistedWordEnvironment_trace (n : ℕ)
    (ρ : Matrix (Fin n → JointInput) (Fin n → JointInput) ℂ) :
    (assistedWordEnvironment n ρ).trace = ρ.trace :=
  wordKrausApply_trace _ _ joint_environment_Kraus_complete _

/-- The same physical type state is simultaneously dominated at the actual
receiver and complement by their respective tensor-power witness states. -/
theorem assistedPhysicalType_outputs_every_n (n : ℕ) :
    ∃ c : Fin 3 → Fin (n+1),
      1/(n+1:ℝ)^3 ≤ wordTypeMass assistedTypeAlphabet c ∧
      2^n/(n+1:ℝ)^3 ≤ ((typeWords c).card : ℝ) ∧
      (assistedPhysicalType n c).PosSemidef ∧
      (assistedPhysicalType n c).trace = 1 ∧
      (((wordTypeMass assistedTypeAlphabet c : ℂ)⁻¹ •
          wordTensor n (actualJointComplexReceiver actualJointComplexInput)) -
        assistedWordReceiver n (assistedPhysicalType n c)).PosSemidef ∧
      (((wordTypeMass assistedTypeAlphabet c : ℂ)⁻¹ •
          wordTensor n (actualJointComplexEnvironment actualJointComplexInput)) -
        assistedWordEnvironment n (assistedPhysicalType n c)).PosSemidef := by
  obtain ⟨c,hm,hs,hρ,ht,hD⟩ := assistedPhysicalType_exists_every_n n
  refine ⟨c,hm,hs,hρ,ht,?_,?_⟩
  · have h := wordKrausApply_domination n (fun e => liftComplex (jointReceiverKraus e)) _ _ _ hD
    change (_ • assistedWordReceiver n (wordTensor n actualJointComplexInput) - _).PosSemidef at h
    rw [assistedWordReceiver_tensor] at h
    exact h
  · have h := wordKrausApply_domination n (fun b => liftComplex (jointEnvironmentKraus b)) _ _ _ hD
    change (_ • assistedWordEnvironment n (wordTensor n actualJointComplexInput) - _).PosSemidef at h
    rw [assistedWordEnvironment_tensor] at h
    exact h

#print axioms assistedPhysicalType_outputs_every_n
#print axioms assistedWordReceiver_trace
#print axioms assistedWordEnvironment_trace
#print axioms assistedPhysicalType_exists_every_n
#print axioms assistedWordFrame_gram
#print axioms assistedSourceFrame_gram
#print axioms assistedSourceFrame_density
end PlatypusV2.PhaseBins
