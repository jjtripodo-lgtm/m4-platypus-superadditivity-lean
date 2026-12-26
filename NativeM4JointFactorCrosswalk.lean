module
public import PhaseBinPhysicalCutParent
public import NativeHalfDampingOperationalZero

@[expose] public section

/-! The product-channel convention behind the operational rate comparison.
The joint lower bound uses bare native joint amplitudes; the separate converters use bare
factor amplitudes separately. Only coordinate permutations are needed. -/

open Matrix
open PlatypusV2.M4HalfDamping
open scoped BigOperators Kronecker

namespace PlatypusV2.PhaseBins
noncomputable section

/-- Native receiver coordinate order is lexicographic M4 × damping. -/
theorem receiver_factor_coordinates (b : Fin 8) :
    (bP b,bD b) = (@finProdFinEquiv 4 2).symm b := by
  fin_cases b <;> decide

/-- Native environment order differs from lexicographic by swapping labels
1 and 3. This is a permutation of the discarded basis, not a channel change. -/
theorem environment_factor_coordinates (e : Fin 6) :
    (eP e,eD e) = (@finProdFinEquiv 3 2).symm (Equiv.swap (1 : Fin 6) 3 e) := by
  fin_cases e <;> decide

def wordPairSplit (n : ℕ) (X Y : Type*) :
    (Fin n → X×Y) ≃ (Fin n → X) × (Fin n → Y) where
  toFun f := (fun i => (f i).1,fun i => (f i).2)
  invFun z := fun i => (z.1 i,z.2 i)
  left_inv f := by funext i; exact Prod.eta (f i)
  right_inv z := rfl

def receiverWordFactors (n : ℕ) :
    AssistedReceiverWords n ≃ InputWords n × HalfDampingWords n :=
  (Equiv.piCongrRight (fun _ : Fin n => (@finProdFinEquiv 4 2).symm)).trans
    (wordPairSplit n _ _)

def environmentWordFactors (n : ℕ) :
    AssistedEnvironmentWords n ≃ EnvironmentWords n × HalfDampingWords n :=
  (Equiv.piCongrRight (fun _ : Fin n =>
    (Equiv.swap (1 : Fin 6) 3).trans (@finProdFinEquiv 3 2).symm)).trans
    (wordPairSplit n _ _)

theorem receiver_word_factors_exact (n : ℕ) (b : AssistedReceiverWords n) :
    receiverWordFactors n b=(bP ∘ b,bD ∘ b) := by
  apply Prod.ext <;> funext i
  · exact (congrArg Prod.fst (receiver_factor_coordinates (b i))).symm
  · exact (congrArg Prod.snd (receiver_factor_coordinates (b i))).symm

theorem environment_word_factors_exact (n : ℕ) (e : AssistedEnvironmentWords n) :
    environmentWordFactors n e=(eP ∘ e,eD ∘ e) := by
  apply Prod.ext <;> funext i
  · exact (congrArg Prod.fst (environment_factor_coordinates (e i))).symm
  · exact (congrArg Prod.snd (environment_factor_coordinates (e i))).symm

def jointOutputFactors (n : ℕ) :
    (AssistedReceiverWords n × AssistedEnvironmentWords n) ≃
      (InputWords n × EnvironmentWords n) × (HalfDampingWords n × HalfDampingWords n) :=
  (Equiv.prodCongr (receiverWordFactors n) (environmentWordFactors n)).trans
    (Equiv.prodProdProdComm _ _ _ _)

def jointInputFactors (n : ℕ) :
    AssistedInputWords n ≃ InputWords n × HalfDampingWords n :=
  wordPairSplit n _ _

theorem native_joint_word_factor (n : ℕ)
    (a : AssistedInputWords n) (b : AssistedReceiverWords n) (e : AssistedEnvironmentWords n) :
    assistedWordStinespring n (b,e) a =
      m4CodeIso n (bP ∘ b,eP ∘ e) (fun i => (a i).1) *
      halfCodeIso n (bD ∘ b,eD ∘ e) (fun i => (a i).2) := by
  simp only [assistedWordStinespring,isometryImage,Complex.ofReal_mul,Finset.prod_mul_distrib]
  unfold m4CodeIso halfCodeIso m4TensorAmp halfTensorAmp
  rw [Complex.ofReal_prod,Complex.ofReal_prod]
  rfl

/-- Exact matrix identity: the native code uses one invocation of each
standalone factor per joint tick. Domain and codomain coordinate maps
are genuine finite equivalences, and the environment orders are explicit. -/
theorem native_joint_stinespring_is_product (n : ℕ) :
    assistedWordStinespring n =
      (m4CodeIso n ⊗ₖ halfCodeIso n).submatrix (jointOutputFactors n) (jointInputFactors n) := by
  ext ⟨b,e⟩ a
  have hb := receiver_word_factors_exact n b
  have he := environment_word_factors_exact n e
  have hout : jointOutputFactors n (b,e)=((bP ∘ b,eP ∘ e),(bD ∘ b,eD ∘ e)) := by
    change (((receiverWordFactors n b).1,(environmentWordFactors n e).1),
      ((receiverWordFactors n b).2,(environmentWordFactors n e).2))=_
    rw [hb,he]
  have hin : jointInputFactors n a=((fun i => (a i).1),(fun i => (a i).2)) := rfl
  rw [Matrix.submatrix_apply,hout,hin,Matrix.kronecker_apply]
  exact native_joint_word_factor n a b e

/-- Exact arithmetic for the separately verified operational endpoints:
3/5 achievable on the joint channel, with separate upper bounds
596588/1000000 and 0. These are bits per joint use and bits per respective
single use, so the difference is per invocation of each factor. -/
theorem native_comparison_gap_rational :
    (3/5:ℚ) - ((596588/1000000:ℚ)+0) = 853/250000 := by norm_num

theorem native_comparison_gap_bits :
    (3/5:ℝ) - ((596588/1000000:ℝ)+0) = 853/250000 := by norm_num

theorem native_comparison_gap_positive :
    0 < (3/5:ℝ) - ((596588/1000000:ℝ)+0) := by rw [native_comparison_gap_bits]; positivity

#print axioms receiver_factor_coordinates
#print axioms environment_factor_coordinates
#print axioms native_joint_stinespring_is_product
#print axioms native_comparison_gap_rational
#print axioms native_comparison_gap_bits
#print axioms native_comparison_gap_positive

end
end PlatypusV2.PhaseBins
