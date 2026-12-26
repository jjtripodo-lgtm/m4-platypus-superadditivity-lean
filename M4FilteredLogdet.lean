module
public import FourUseFilteredDet
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Concavity of the complex positive-definite log determinant, and the finite
full-matrix filtered Gram join. The determinant identity is imported from
the prior scoped donor; no sector support or rank-reduction argument is used. -/
namespace PlatypusV2.M4Logdet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

noncomputable def logNormDet {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : ℝ := Real.log ‖A.det‖

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem logNormDet_congruence (T X : Matrix n n ℂ) (hT : T.det ≠ 0) (hX : X.det ≠ 0) :
    logNormDet (star T * X * T) = 2 * Real.log ‖T.det‖ + logNormDet X := by
  unfold logNormDet
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
  simp only [norm_mul, Complex.star_def, Complex.norm_conj]
  rw [Real.log_mul (ne_of_gt (mul_pos (norm_pos_iff.2 hT) (norm_pos_iff.2 hX)))
      (norm_ne_zero_iff.2 hT),
    Real.log_mul (norm_ne_zero_iff.2 hT) (norm_ne_zero_iff.2 hX)]
  ring

private theorem affine_det_eigs (C : Matrix n n ℂ) (hC : C.IsHermitian) (a b : ℝ) :
    (a • (1 : Matrix n n ℂ) + b • C).det = ∏ i, ((a+b*hC.eigenvalues i : ℝ) : ℂ) := by
  let U := hC.eigenvectorUnitary
  let D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hC.eigenvalues)
  have hU : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  have hc : C = (U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ) := by
    conv_lhs => rw [hC.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
  have hh : a • (1 : Matrix n n ℂ) + b • C =
      (U : Matrix n n ℂ) * (a • (1 : Matrix n n ℂ) + b • D) * star (U : Matrix n n ℂ) := by
    simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hU,
      ← hc]
  have hd : (U : Matrix n n ℂ).det * (star (U : Matrix n n ℂ)).det = 1 := by
    rw [← Matrix.det_mul, hU, Matrix.det_one]
  have hd' : a • (1 : Matrix n n ℂ) + b • D =
      diagonal (fun i => ((a+b*hC.eigenvalues i : ℝ) : ℂ)) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    congr 1
    funext i
    simp [Complex.real_smul, Function.comp_def]
  rw [hh, Matrix.det_mul, Matrix.det_mul]
  rw [mul_right_comm, hd, one_mul, hd', Matrix.det_diagonal]

theorem logNormDet_affine_one (C : Matrix n n ℂ) (hC : C.IsHermitian) (a b : ℝ)
    (hpos : ∀ i, 0 < a+b*hC.eigenvalues i) :
    logNormDet (a • (1 : Matrix n n ℂ) + b • C) =
      ∑ i, Real.log (a+b*hC.eigenvalues i) := by
  unfold logNormDet
  rw [affine_det_eigs _ hC, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Finset.prod_pos (fun i _ => hpos i)),
    Real.log_prod (fun i _ => (hpos i).ne')]

theorem logNormDet_posDef_concave
    (A B : Matrix n n ℂ) (hA : A.PosDef) (hB : B.PosDef) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q * logNormDet A + (1-q) * logNormDet B ≤ logNormDet (q • A + (1-q) • B) := by
  rcases hq0.eq_or_lt with hq | hq
  · subst q
    simp
  rcases hq1.eq_or_lt with hr | hr
  · subst q
    simp
  have hqc : 0 < 1-q := sub_pos.mpr hr
  let S := CFC.sqrt A
  have hSS : S*S=A := by
    simpa only [S, pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have hS : S.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hnA : A.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit |>.ne_zero
  have hnS : S.det ≠ 0 := by
    intro hs
    have H := congrArg Matrix.det hSS
    rw [Matrix.det_mul, hs, zero_mul] at H
    exact hnA H.symm
  let T := S⁻¹
  have hTS : T*S=1 := Matrix.nonsing_inv_mul S hnS.isUnit
  have hST : S*T=1 := Matrix.mul_nonsing_inv S hnS.isUnit
  have hT : T.IsHermitian := hS.inv
  have hu : star T * A * T = 1 := by
    rw [Matrix.star_eq_conjTranspose,hT.eq,←hSS]
    calc
      _ = (T*S)*(S*T) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTS,hST,one_mul]
  have hnT : T.det ≠ 0 := by
    intro ht
    have H := congrArg Matrix.det hTS
    rw [Matrix.det_mul, Matrix.det_one, ht, zero_mul] at H
    norm_num at H
  have Tunit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).2 hnT.isUnit
  let C := star T * B * T
  have hC : C.PosDef := Tunit.posDef_star_left_conjugate_iff.2 hB
  have hBC : logNormDet C = 2 * Real.log ‖T.det‖ + logNormDet B :=
    logNormDet_congruence T B hnT ((Matrix.isUnit_iff_isUnit_det B).1 hB.isUnit).ne_zero
  have hAC : 0 = 2 * Real.log ‖T.det‖ + logNormDet A := by
    have H := logNormDet_congruence T A hnT hnA
    rw [hu] at H
    simpa [logNormDet] using H
  have hAB : (q • A + (1-q) • B).PosDef := (hA.smul hq).add (hB.smul hqc)
  have hMix := logNormDet_congruence T (q • A + (1-q) • B) hnT
    ((Matrix.isUnit_iff_isUnit_det _).1 hAB.isUnit).ne_zero
  have hAffine : star T * (q • A + (1-q) • B) * T =
      q • (1 : Matrix n n ℂ) + (1-q) • C := by
    simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, hu, C]
  rw [hAffine] at hMix
  have hj (i : n) : (1-q) * Real.log (hC.isHermitian.eigenvalues i) ≤
      Real.log (q +(1-q)*hC.isHermitian.eigenvalues i) := by
    have hj0 := strictConcaveOn_log_Ioi.concaveOn.2
      (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
      (show hC.isHermitian.eigenvalues i ∈ Set.Ioi 0 from hC.eigenvalues_pos i)
      hq.le hqc.le (show q+(1-q)=1 by ring)
    simpa only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] using hj0
  have hj1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hj i)
  rw [← Finset.mul_sum] at hj1
  have hcSum : logNormDet C = ∑ i, Real.log (hC.isHermitian.eigenvalues i) := by
    simpa using logNormDet_affine_one C hC.isHermitian 0 1 (by simpa using hC.eigenvalues_pos)
  rw [hcSum] at hBC
  rw [logNormDet_affine_one C hC.isHermitian q (1-q)
    (fun i => add_pos_of_pos_of_nonneg hq (mul_nonneg hqc.le (hC.eigenvalues_pos i).le))] at hMix
  rw [hBC, hMix] at hj1
  have hAC' : logNormDet A = -(2 * Real.log ‖T.det‖) := by linarith only [hAC]
  rw [hAC']
  linarith only [hj1]

#print axioms logNormDet_affine_one
#print axioms logNormDet_posDef_concave
variable {m : Type*} [Fintype m] [DecidableEq m]

noncomputable def compressedGram (B K : Matrix m m ℂ) (W : Matrix m n ℂ) : Matrix n n ℂ :=
  1 + Wᴴ * (B⁻¹ * (Kᴴ * K)) * W

noncomputable def filteredGram (B K : Matrix m m ℂ) (W : Matrix m n ℂ) : Matrix m m ℂ :=
  B + (K*W)*(K*W)ᴴ

omit [Fintype n] in
theorem compressedGram_posDef (B K : Matrix m m ℂ) (W : Matrix m n ℂ)
    (hB : B.PosDef) (hc : Kᴴ * B⁻¹ = B⁻¹ * Kᴴ) :
    (compressedGram B K W).PosDef := by
  unfold compressedGram
  apply Matrix.PosDef.one.add_posSemidef
  have hp := hB.inv.posSemidef.conjTranspose_mul_mul_same (K*W)
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Wᴴ, hc] at hp
  simpa only [Matrix.mul_assoc] using hp

theorem filtered_logNormDet_factor (B K : Matrix m m ℂ) (W : Matrix m n ℂ)
    (hB : B.PosDef) (hc : Kᴴ * B⁻¹ = B⁻¹ * Kᴴ) :
    logNormDet (filteredGram B K W) =
      logNormDet B + logNormDet (compressedGram B K W) := by
  have hBu := (Matrix.isUnit_iff_isUnit_det B).1 hB.isUnit
  have hKu := (Matrix.isUnit_iff_isUnit_det _).1 (compressedGram_posDef B K W hB hc).isUnit
  have hd : (filteredGram B K W).det = B.det * (compressedGram B K W).det :=
    PlatypusV2.FourUse.det_add_filtered_gram B K W hBu hc
  unfold logNormDet
  rw [hd, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hBu.ne_zero) (norm_ne_zero_iff.2 hKu.ne_zero)]

omit [Fintype n] in
theorem compressedGram_affine (B K K₀ K₁ : Matrix m m ℂ) (W : Matrix m n ℂ) (q : ℝ)
    (ha : Kᴴ*K = q • (K₀ᴴ*K₀) + (1-q) • (K₁ᴴ*K₁)) :
    compressedGram B K W = q • compressedGram B K₀ W + (1-q) • compressedGram B K₁ W := by
  unfold compressedGram
  rw [ha]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
  have he : q • (1 : Matrix n n ℂ) + (1-q) • (1 : Matrix n n ℂ) = 1 := by
    rw [← add_smul, show q+(1-q)=1 by ring, one_smul]
  calc
    _ = (q • (1 : Matrix n n ℂ) + (1-q) • 1) +
        (q • (Wᴴ*(B⁻¹*(K₀ᴴ*K₀))*W) + (1-q) • (Wᴴ*(B⁻¹*(K₁ᴴ*K₁))*W)) :=
      congrArg (fun Z : Matrix n n ℂ => Z + _) he.symm
    _ = _ := by abel

/-- The normalized filters used in the finite-design argument only need an
affine Gram identity and commutation with the inverse base. This proves
the exact shifted-logdet comparison for the full output matrices. -/
theorem filtered_logNormDet_concave (B K K₀ K₁ : Matrix m m ℂ) (W : Matrix m n ℂ)
    (hB : B.PosDef) (hc : Kᴴ * B⁻¹ = B⁻¹ * Kᴴ)
    (hc₀ : K₀ᴴ * B⁻¹ = B⁻¹ * K₀ᴴ) (hc₁ : K₁ᴴ * B⁻¹ = B⁻¹ * K₁ᴴ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : Kᴴ*K = q • (K₀ᴴ*K₀) + (1-q) • (K₁ᴴ*K₁)) :
    q * logNormDet (filteredGram B K₀ W) + (1-q) * logNormDet (filteredGram B K₁ W) ≤
      logNormDet (filteredGram B K W) := by
  have H := logNormDet_posDef_concave _ _ (compressedGram_posDef B K₀ W hB hc₀)
    (compressedGram_posDef B K₁ W hB hc₁) q hq0 hq1
  rw [← compressedGram_affine B K K₀ K₁ W q ha] at H
  rw [filtered_logNormDet_factor B K₀ W hB hc₀, filtered_logNormDet_factor B K₁ W hB hc₁,
    filtered_logNormDet_factor B K W hB hc]
  linarith only [H]

#print axioms compressedGram_posDef
#print axioms filtered_logNormDet_factor
#print axioms filtered_logNormDet_concave

end PlatypusV2.M4Logdet
