module
public import M4NativeHighDesignFinal
public import M4LiteralRegularizedInformation

@[expose] public section

/-! Exact sharp-design bounds on the existing literal regularized coherent
information, in bits per use. No operational coding theorem is invoked. -/
namespace PlatypusV2.M4HalfDamping
open scoped MatrixOrder ComplexOrder

theorem actualM4Regularized_high_design_le :
    actualM4Regularized ≤ (596588/1000000 : ℝ) := by
  apply csSup_le
  · let a : InputWords 1 := fun _ => 0
    let ρ : Matrix (InputWords 1) (InputWords 1) ℂ := Matrix.diagonal (Pi.single a 1)
    have hρ : ρ.PosSemidef := by
      apply Matrix.posSemidef_diagonal_iff.mpr
      intro i
      by_cases h : i=a <;> simp [h]
    have ht : ρ.trace=1 := by simp [ρ]
    exact ⟨_,1,by decide,ρ,hρ,ht,rfl⟩
  · rintro r ⟨n, hn, ρ, hρ, ht, rfl⟩
    have h := actual_native_all_use_high_design_upper hn ρ hρ ht
    have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [entropyRoots_eq_spectral _ (native_receiver_psd ρ hρ),
      entropyRoots_eq_spectral _ (native_environment_psd ρ hρ)]
    apply (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn) hLog)).mpr
    nlinarith only [h]

theorem actualRegularized_high_design_gap :
    (7312/1000000 : ℝ) <
      actualJointRegularized - (actualM4Regularized + actualHalfRegularized) := by
  linarith only [actualJointRegularized_gt, actualM4Regularized_high_design_le,
    actualHalfRegularized_zero]

theorem actualRegularized_high_design_certificate :
    actualM4Regularized ≤ (596588/1000000 : ℝ) ∧
    actualHalfRegularized = 0 ∧ (6039/10000 : ℝ) < actualJointRegularized ∧
    (7312/1000000 : ℝ) <
      actualJointRegularized - (actualM4Regularized + actualHalfRegularized) :=
  ⟨actualM4Regularized_high_design_le, actualHalfRegularized_zero, actualJointRegularized_gt,
    actualRegularized_high_design_gap⟩

#print axioms actualM4Regularized_high_design_le
#print axioms actualRegularized_high_design_gap
#print axioms actualRegularized_high_design_certificate
end PlatypusV2.M4HalfDamping
