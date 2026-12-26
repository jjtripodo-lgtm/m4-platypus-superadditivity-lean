module
public import FourUseDeterminant
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

namespace PlatypusV2.FourUse
open Matrix

theorem det_add_filtered_gram {F m n : Type*} [Field F] [StarRing F]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (B K : Matrix m m F) (W : Matrix m n F)
    (hB : IsUnit B.det)
    (hcomm : Kᴴ * B⁻¹ = B⁻¹ * Kᴴ) :
    (B + (K * W) * (K * W)ᴴ).det =
      B.det * (1 + Wᴴ * (B⁻¹ * (Kᴴ * K)) * W).det := by
  rw [det_add_factor B (K * W) (K * W)ᴴ hB, Matrix.conjTranspose_mul]
  congr 3
  calc
    (Wᴴ * Kᴴ) * (B⁻¹ * (K * W)) = Wᴴ * ((Kᴴ * B⁻¹) * (K * W)) := by
      simp only [Matrix.mul_assoc]
    _ = Wᴴ * (B⁻¹ * (Kᴴ * K)) * W := by
      rw [hcomm]
      simp only [Matrix.mul_assoc]

#print axioms det_add_filtered_gram
end PlatypusV2.FourUse
