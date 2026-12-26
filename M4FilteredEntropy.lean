module
public import M4FilteredLogdet
public import FourUseLogdetEntropy

@[expose] public section

/-! Transfer the full complex filtered shifted-determinant comparison to
ordinary finite von Neumann entropy, with the trace cancellation derived
from the filter Gram identity. -/
namespace PlatypusV2.M4Logdet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

omit [DecidableEq m] in
theorem filteredGram_psd (B K : Matrix m m ℂ) (W : Matrix m n ℂ)
    (hB : B.PosSemidef) : (filteredGram B K W).PosSemidef :=
  hB.add (Matrix.posSemidef_self_mul_conjTranspose (K*W))

omit [DecidableEq m] in
theorem filteredGram_trace (B K : Matrix m m ℂ) (W : Matrix m n ℂ) :
    (filteredGram B K W).trace = B.trace + (Wᴴ*(Kᴴ*K)*W).trace := by
  unfold filteredGram
  rw [Matrix.trace_add, Matrix.trace_mul_comm (K*W) (K*W)ᴴ, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq m] in
theorem filteredGram_trace_affine (B K K₀ K₁ : Matrix m m ℂ) (W : Matrix m n ℂ)
    (q : ℝ) (ha : Kᴴ*K = q • (K₀ᴴ*K₀) + (1-q) • (K₁ᴴ*K₁)) :
    (filteredGram B K W).trace =
      (q : ℂ)*(filteredGram B K₀ W).trace + ((1-q:ℝ):ℂ)*(filteredGram B K₁ W).trace := by
  simp only [filteredGram_trace]
  rw [ha]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, Complex.real_smul]
  push_cast
  ring

noncomputable def filteredEntropy (B K : Matrix m m ℂ) (W : Matrix m n ℂ)
    (hB : B.PosSemidef) : ℝ :=
  ∑ i, Real.negMulLog ((filteredGram_psd B K W hB).isHermitian.eigenvalues i)

/-- Binary concavity of the filter-output entropy in the filter Gram.
The commuting shifts are explicit matrix hypotheses; neither the spectral
log-det comparison, eigenvalue mass equality, nor entropy inequality is assumed. -/
theorem filteredEntropy_concave (B K K₀ K₁ : Matrix m m ℂ) (W : Matrix m n ℂ)
    (hB : B.PosSemidef) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : Kᴴ*K = q • (K₀ᴴ*K₀) + (1-q) • (K₁ᴴ*K₁))
    (hc : ∀ u : ℝ, 0 < u → Kᴴ*(u • (1 : Matrix m m ℂ)+B)⁻¹ =
        (u • (1 : Matrix m m ℂ)+B)⁻¹*Kᴴ)
    (hc₀ : ∀ u : ℝ, 0 < u → K₀ᴴ*(u • (1 : Matrix m m ℂ)+B)⁻¹ =
        (u • (1 : Matrix m m ℂ)+B)⁻¹*K₀ᴴ)
    (hc₁ : ∀ u : ℝ, 0 < u → K₁ᴴ*(u • (1 : Matrix m m ℂ)+B)⁻¹ =
        (u • (1 : Matrix m m ℂ)+B)⁻¹*K₁ᴴ) :
    q * filteredEntropy B K₀ W hB + (1-q) * filteredEntropy B K₁ W hB ≤
      filteredEntropy B K W hB := by
  classical
  let eig (F : Matrix m m ℂ) := (filteredGram_psd B F W hB).isHermitian.eigenvalues
  have hEig (F : Matrix m m ℂ) (i : m) : 0 ≤ eig F i :=
    (filteredGram_psd B F W hB).eigenvalues_nonneg i
  have hTrace (F : Matrix m m ℂ) :
      (filteredGram B F W).trace = ((∑ i, eig F i : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact (filteredGram_psd B F W hB).isHermitian.trace_eq_sum_eigenvalues
  have hm : (∑ i, eig K i) = q*(∑ i, eig K₀ i)+(1-q)*(∑ i, eig K₁ i) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_add, Complex.ofReal_mul, ←hTrace]
    exact filteredGram_trace_affine B K K₀ K₁ W q ha
  have hlog (u : ℝ) (hu : 0 < u) :
      q*(∑ i, Real.log (u+eig K₀ i))+(1-q)*(∑ i, Real.log (u+eig K₁ i)) ≤
       ∑ i, Real.log (u+eig K i) := by
    have hP : (u • (1 : Matrix m m ℂ) + B).PosDef :=
      (Matrix.PosDef.one.smul hu).add_posSemidef hB
    have H := filtered_logNormDet_concave _ K K₀ K₁ W hP (hc u hu) (hc₀ u hu) (hc₁ u hu)
      q hq0 hq1 ha
    have hShift (F : Matrix m m ℂ) :
        filteredGram (u • (1 : Matrix m m ℂ)+B) F W =
          u • (1 : Matrix m m ℂ) + filteredGram B F W := by
      unfold filteredGram; rw [add_assoc]
    have hSpect (F : Matrix m m ℂ) :
        logNormDet (u • (1 : Matrix m m ℂ)+filteredGram B F W) =
          ∑ i, Real.log (u+eig F i) := by
      simpa only [one_smul, one_mul] using
        logNormDet_affine_one (filteredGram B F W) (filteredGram_psd B F W hB).isHermitian u 1
          (fun i => by simpa only [one_mul] using add_pos_of_pos_of_nonneg hu (hEig F i))
    simpa only [hShift,hSpect] using H
  exact PlatypusV2.FourUse.entropy_ge_weighted_of_shifted_logdet
    (eig K) (eig K₀) (eig K₁) q hq0 hq1 (hEig K) (hEig K₀) (hEig K₁) hm hlog

#print axioms filteredGram_trace_affine
#print axioms filteredEntropy_concave
end PlatypusV2.M4Logdet
