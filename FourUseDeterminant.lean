module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace PlatypusV2.FourUse
open Matrix

theorem det_add_factor {F m n : Type*} [Field F]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (B : Matrix m m F) (U : Matrix m n F) (V : Matrix n m F)
    (hB : IsUnit B.det) :
    (B + U * V).det = B.det * (1 + V * (B⁻¹ * U)).det := by
  have h : B + U * V = B * (1 + (B⁻¹ * U) * V) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc B,
      ← Matrix.mul_assoc B, Matrix.mul_nonsing_inv B hB, Matrix.one_mul]
  conv_lhs => rw [h, Matrix.det_mul]
  exact congrArg (fun z => B.det * z) (Matrix.det_one_add_mul_comm (B⁻¹ * U) V)


#print axioms det_add_factor
end PlatypusV2.FourUse
