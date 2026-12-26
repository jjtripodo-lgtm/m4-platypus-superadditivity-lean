module
public import M4FiniteFilterJensen

@[expose] public section

/-! Actual likelihood-normalized finite PSD filters, including exact treatment
of zero-likelihood branches. No lower bound on the nonzero likelihood is used. -/
namespace PlatypusV2.M4Logdet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

omit [DecidableEq m] in
noncomputable def activeTrace (W : Matrix m n ℂ) : Matrix m m ℂ →ₗ[ℝ] ℝ where
  toFun L := (Wᴴ * L * W).trace.re
  map_add' A D := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  map_smul' r A := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      RingHom.id_apply, smul_eq_mul]

private theorem activeTrace_eq_trace (W : Matrix m n ℂ) (L : Matrix m m ℂ)
    (hL : L.PosSemidef) :
    activeTrace W L = ((CFC.sqrt L * W) * (CFC.sqrt L * W)ᴴ).trace.re := by
  rw [Matrix.trace_mul_comm (CFC.sqrt L * W), Matrix.conjTranspose_mul,
    show (CFC.sqrt L)ᴴ = CFC.sqrt L from (CFC.sqrt_nonneg L).isSelfAdjoint.star_eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt L) (CFC.sqrt L),
    CFC.sqrt_mul_sqrt_self L hL.nonneg, ← Matrix.mul_assoc]
  rfl

omit [DecidableEq m] in
theorem activeTrace_nonneg (W : Matrix m n ℂ) (L : Matrix m m ℂ) (hL : L.PosSemidef) :
    0 ≤ activeTrace W L :=
  (hL.conjTranspose_mul_mul_same W).trace_nonneg.1

theorem activeTrace_zero_kills (W : Matrix m n ℂ) (L : Matrix m m ℂ)
    (hL : L.PosSemidef) (hz : activeTrace W L = 0) : L*W = 0 := by
  let A := CFC.sqrt L * W
  have hP := Matrix.posSemidef_self_mul_conjTranspose A
  have hr : (A*Aᴴ).trace.re = 0 := (activeTrace_eq_trace W L hL).symm.trans hz
  have hi : (A*Aᴴ).trace.im = 0 := hP.trace_nonneg.2.symm
  have ht : (A*Aᴴ).trace = 0 := Complex.ext hr hi
  have ha : A = 0 := Matrix.self_mul_conjTranspose_eq_zero.mp (hP.trace_eq_zero_iff.mp ht)
  rw [← CFC.sqrt_mul_sqrt_self L hL.nonneg, Matrix.mul_assoc]
  change CFC.sqrt L * A = 0
  rw [ha, Matrix.mul_zero]

omit [Fintype n] in
private theorem sqrt_fixes_columns (W : Matrix m n ℂ) (L : Matrix m m ℂ)
    (hL : L.PosSemidef) (h : L*W = W) : CFC.sqrt L * W = W := by
  let U := CFC.sqrt L
  have hU : U.PosSemidef := (CFC.sqrt_nonneg L).posSemidef
  have hs : U * U = L := CFC.sqrt_mul_sqrt_self L hL.nonneg
  have hP : (U+1).PosDef := Matrix.PosDef.one.posSemidef_add hU
  have hDet : IsUnit (U+1).det := isUnit_iff_ne_zero.mpr (ne_of_gt hP.det_pos)
  have h0 : (U+1) * ((U-1)*W) = 0 := by
    simp only [← Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hs]
    rw [show L+U-(U+1) = L-1 by abel, Matrix.sub_mul, Matrix.one_mul, h, sub_self]
  apply sub_eq_zero.mp
  change U * W - W = 0
  rw [show U*W-W = (U-1)*W by rw [Matrix.sub_mul, Matrix.one_mul]]
  calc
    _ = (U+1)⁻¹ * ((U+1)*((U-1)*W)) := ((U+1).nonsing_inv_mul_cancel_left ((U-1)*W) hDet).symm
    _ = 0 := by rw [h0, Matrix.mul_zero]

/-- Normalize a finite ensemble by actual active-column trace likelihood.
When a branch has zero likelihood its contribution vanishes and its effect
kills the active columns. The averaged normalized root therefore still fixes
all active columns. The entropy inequality compares literal matrices with
the unfiltered base output, and each positive branch preserves active mass. -/
theorem likelihood_normalized_filter_jensen {ι : Type*} [Fintype ι]
    (B : Matrix m m ℂ) (W : Matrix m n ℂ) (hB : B.PosSemidef)
    (w : ι → ℝ) (L : ι → Matrix m m ℂ)
    (hw : ∀ i, 0 ≤ w i) (hL : ∀ i, (L i).PosSemidef ∧ Commute (L i) B)
    (havg : (∑ i, w i • L i) = 1) (ha : 0 < activeTrace W 1) :
    let t (i : ι) := activeTrace W (L i) / activeTrace W 1
    let p (i : ι) := w i * t i
    let N (i : ι) := (t i)⁻¹ • L i
    (∑ i, p i = 1) ∧
    (∀ i, 0 < t i → activeTrace W (N i) = activeTrace W 1) ∧
    (∑ i, p i * effectEntropy B W hB (N i)) ≤ filteredEntropy B 1 W hB := by
  dsimp only
  let a := activeTrace W 1
  let t (i : ι) := activeTrace W (L i) / a
  let p (i : ι) := w i * t i
  let N (i : ι) := (t i)⁻¹ • L i
  change (∑ i, p i = 1) ∧ (∀ i, 0 < t i → activeTrace W (N i) = a) ∧
    (∑ i, p i * effectEntropy B W hB (N i)) ≤ filteredEntropy B 1 W hB
  have hta (i : ι) : t i * a = activeTrace W (L i) := div_mul_cancel₀ _ ha.ne'
  have ht (i : ι) : 0 ≤ t i := div_nonneg (activeTrace_nonneg W _ (hL i).1) ha.le
  have hp (i : ι) : 0 ≤ p i := mul_nonneg (hw i) (ht i)
  have hs : ∑ i, p i = 1 := by
    have H := congrArg (activeTrace W) havg
    simp only [map_sum, map_smul, smul_eq_mul] at H
    simp only [p, t, ← mul_div_assoc]
    rw [← Finset.sum_div, H, div_self ha.ne']
  have hN (i : ι) : (N i).PosSemidef ∧ Commute (N i) B := by
    refine ⟨(hL i).1.smul (inv_nonneg.mpr (ht i)), ?_⟩
    show ((t i)⁻¹ • L i)*B = B*((t i)⁻¹ • L i)
    simp only [Matrix.smul_mul, Matrix.mul_smul, (hL i).2.eq]
  have hmass (i : ι) (hi : 0 < t i) : activeTrace W (N i) = a := by
    simp only [N, map_smul, smul_eq_mul, ← hta i, ← mul_assoc, inv_mul_cancel₀ hi.ne', one_mul]
  have H := finite_filter_entropy_jensen B W hB p N hp hs hN
  let M := ∑ i, p i • N i
  have hM : M.PosSemidef := (Finset.sum_nonneg fun i _ => ((hN i).1.smul (hp i)).nonneg).posSemidef
  have hMul : M*W = W := by
    have heq (i : ι) : (p i • N i)*W = (w i • L i)*W := by
      by_cases hzi : t i = 0
      · have hk := activeTrace_zero_kills W (L i) (hL i).1 (by rw [← hta i, hzi, zero_mul])
        simp only [p, hzi, mul_zero, zero_smul, Matrix.zero_mul, Matrix.smul_mul, hk, smul_zero]
      · simp only [p, N, smul_smul, mul_assoc, mul_inv_cancel₀ hzi, mul_one]
    unfold M
    rw [Matrix.sum_mul]
    simp only [heq, ← Matrix.sum_mul, havg, Matrix.one_mul]
  have hFix := sqrt_fixes_columns W M hM hMul
  have hOut : filteredGram B (CFC.sqrt M) W = filteredGram B 1 W := by
    simp only [filteredGram, hFix, Matrix.one_mul]
  have hEnt : effectEntropy B W hB M = filteredEntropy B 1 W hB := by
    classical
    let E (G : Matrix m m ℂ) : ℝ := if h : G.PosSemidef then
      ∑ i, Real.negMulLog (h.isHermitian.eigenvalues i) else 0
    calc
      _ = E (filteredGram B (CFC.sqrt M) W) := by
        simp only [E, effectEntropy, filteredEntropy, dite_eq_left (filteredGram_psd _ _ _ hB)]
      _ = E (filteredGram B 1 W) := congrArg E hOut
      _ = _ := by simp only [E, filteredEntropy, dite_eq_left (filteredGram_psd _ _ _ hB)]
  exact ⟨hs, hmass, H.trans_eq hEnt⟩

#print axioms activeTrace_zero_kills
#print axioms likelihood_normalized_filter_jensen
end PlatypusV2.M4Logdet
