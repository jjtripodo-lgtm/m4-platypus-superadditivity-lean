module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Complete dephasing increases von Neumann entropy by bistochastic Jensen
on the squares of a unitary's entries. No entropy integration or invertibility
of the density is needed. -/
namespace PlatypusV2.M4Logdet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def spectralEntropy (X : Matrix n n ℂ) (hX : X.PosSemidef) : ℝ :=
  ∑ i, Real.negMulLog (hX.isHermitian.eigenvalues i)

private theorem absUnitary_row (U : unitary (Matrix n n ℂ)) (i : n) :
    (∑ j, Complex.normSq ((U : Matrix n n ℂ) i j)) = 1 := by
  have H := congrArg (fun C : Matrix n n ℂ => (C i i).re) (Unitary.coe_mul_star_self U)
  simpa only [Matrix.mul_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
    Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using H

private theorem absUnitary_col (U : unitary (Matrix n n ℂ)) (j : n) :
    (∑ i, Complex.normSq ((U : Matrix n n ℂ) i j)) = 1 := by
  have H := congrArg (fun C : Matrix n n ℂ => (C j j).re) (Unitary.coe_star_mul_self U)
  simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
    Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using H

/-- The exact unistochastic conjugation rule for diagonal entries. -/
theorem diagonal_unitary_weights (U : unitary (Matrix n n ℂ)) (a : n → ℝ) (i : n) :
    (((U : Matrix n n ℂ) * Matrix.diagonal (fun j => (a j : ℂ)) *
       (U : Matrix n n ℂ)ᴴ) i i).re =
      ∑ j, Complex.normSq ((U : Matrix n n ℂ) i j) * a j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show ((U : Matrix n n ℂ) i j * (a j : ℂ) * star ((U : Matrix n n ℂ) i j)) =
      ((U : Matrix n n ℂ) i j * star ((U : Matrix n n ℂ) i j)) * (a j : ℂ) by ring]
  simp only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

theorem unitary_makes_diagonal_entropy_grow (U : unitary (Matrix n n ℂ)) (a : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    (∑ i, Real.negMulLog (a i)) ≤
      ∑ i, Real.negMulLog ((((U : Matrix n n ℂ) * Matrix.diagonal (fun j => (a j : ℂ)) *
        (U : Matrix n n ℂ)ᴴ) i i).re) := by
  simp_rw [diagonal_unitary_weights]
  let w (i j : n) := Complex.normSq ((U : Matrix n n ℂ) i j)
  have hRow (i : n) := (Real.strictConcaveOn_negMulLog.concaveOn).le_map_sum
    (fun j : n => fun _ => Complex.normSq_nonneg ((U : Matrix n n ℂ) i j))
    (absUnitary_row U i) (fun j _ => ha j)
  calc
    _ = ∑ i, ∑ j, w i j * Real.negMulLog (a j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, absUnitary_col U j, one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hRow i)

theorem entropy_le_diagonal_shannon (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    spectralEntropy X hX ≤ ∑ i, Real.negMulLog (X i i).re := by
  let U := hX.isHermitian.eigenvectorUnitary
  let a := hX.isHermitian.eigenvalues
  have H := unitary_makes_diagonal_entropy_grow U a hX.eigenvalues_nonneg
  have hSpec : X = (U : Matrix n n ℂ) * Matrix.diagonal (fun j => (a j : ℂ)) *
      (U : Matrix n n ℂ)ᴴ := by
    conv_lhs => rw [hX.isHermitian.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  rwa [← hSpec] at H

theorem spectralEntropy_of_diagonal (a : n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    spectralEntropy (Matrix.diagonal (fun j => (a j : ℂ)))
      (Matrix.posSemidef_diagonal_iff.mpr (fun i => by simpa using ha i)) =
      ∑ i, Real.negMulLog (a i) := by
  let X : Matrix n n ℂ := Matrix.diagonal (fun j => (a j : ℂ))
  have hx : X.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr (fun i => by simpa using ha i)
  apply le_antisymm
  · simpa only [X, Matrix.diagonal_apply_eq, Complex.ofReal_re] using entropy_le_diagonal_shannon X hx
  · let U := hx.isHermitian.eigenvectorUnitary
    let zs := hx.isHermitian.eigenvalues
    have H := unitary_makes_diagonal_entropy_grow (star U) a ha
    have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
    have hSpec : X = (U : Matrix n n ℂ) * Matrix.diagonal (fun j => (zs j : ℂ)) *
        (U : Matrix n n ℂ)ᴴ := by
      conv_lhs => rw [hx.isHermitian.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply]
      rfl
    have hD : ((star U : unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
        Matrix.diagonal (fun j => (a j : ℂ)) *
        ((star U : unitary (Matrix n n ℂ)) : Matrix n n ℂ)ᴴ =
        Matrix.diagonal (fun j => (zs j : ℂ)) := by
      change (U : Matrix n n ℂ)ᴴ * X * ((U : Matrix n n ℂ)ᴴ)ᴴ = _
      rw [Matrix.conjTranspose_conjTranspose]
      conv_lhs => rw [hSpec]
      rw [← Matrix.mul_assoc ((U : Matrix n n ℂ)ᴴ), ← Matrix.mul_assoc ((U : Matrix n n ℂ)ᴴ),
        hU, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
    change (∑ i, Real.negMulLog (a i)) ≤ ∑ i, Real.negMulLog (zs i)
    simpa only [hD, Matrix.diagonal_apply_eq, Complex.ofReal_re] using H

#print axioms entropy_le_diagonal_shannon
#print axioms spectralEntropy_of_diagonal
end PlatypusV2.M4Logdet
