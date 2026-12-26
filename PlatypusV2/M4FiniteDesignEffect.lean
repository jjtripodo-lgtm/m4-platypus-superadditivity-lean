module
public import PlatypusV2.M4FiniteDesignEntropy
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Operator normalization for the same literal projective design, proved by
complex polarization of its physical first overlap moment. -/
namespace PlatypusV2.M4FiniteDesignPhase
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

private noncomputable def sesq (A : Matrix (Fin 3) (Fin 3) ℂ) (x y : Fin 3 → ℂ) : ℂ :=
  star x ⬝ᵥ (A *ᵥ y)

private theorem matrix_eq_zero_of_sesq (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hQ : ∀ x, sesq A x x = 0) : A = 0 := by
  have hplus (x y : Fin 3 → ℂ) : sesq A x y + sesq A y x = 0 := by
    have H := hQ (x+y)
    unfold sesq at H ⊢
    rw [star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct] at H
    have hx := hQ x
    have hy := hQ y
    unfold sesq at hx hy
    linear_combination H - hx - hy
  have hI (x y : Fin 3 → ℂ) :
      Complex.I * sesq A x y + (-Complex.I) * sesq A y x = 0 := by
    have H := hplus x (Complex.I • y)
    unfold sesq at H ⊢
    simpa only [Matrix.mulVec_smul, dotProduct_smul, star_smul,
      Complex.star_def, Complex.conj_I, smul_dotProduct, smul_eq_mul] using H
  have hz (x y : Fin 3 → ℂ) : sesq A x y = 0 := by
    have HH : (2 * Complex.I) * sesq A x y = 0 := by
      linear_combination hI x y + Complex.I * hplus x y
    exact (mul_eq_zero.mp HH).resolve_left
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  ext i j
  have H := hz (Pi.single i 1) (Pi.single j 1)
  simpa [sesq, ← Pi.single_star, Matrix.mulVec_single] using H

noncomputable def sampleVector (x : PhysicalSample) : Fin 3 → ℂ :=
  projectiveVector x.1 x.2.1 x.2.2.1 x.2.2.2

noncomputable def sampleProjector (x : PhysicalSample) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.vecMulVec (sampleVector x) (star (sampleVector x))

private theorem sesq_proj (x : PhysicalSample) (ψ : Fin 3 → ℂ) :
    sesq (sampleProjector x) ψ ψ = (sampleP ψ x : ℂ) := by
  unfold sesq sampleProjector
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul]
  have ha : star (sampleVector x) ⬝ᵥ ψ = sampleOverlap ψ x := rfl
  have hb : star ψ ⬝ᵥ sampleVector x = star (sampleOverlap ψ x) := by
    rw [← ha, star_dotProduct]
  rw [ha,hb]
  change star (sampleOverlap ψ x) * sampleOverlap ψ x = _
  simp only [Complex.star_def, Complex.conj_mul', sampleP, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

private theorem sesq_one (ψ : Fin 3 → ℂ) :
    sesq (1 : Matrix (Fin 3) (Fin 3) ℂ) ψ ψ = ((∑ d, Complex.normSq (ψ d) : ℝ) : ℂ) := by
  unfold sesq
  rw [one_mulVec, Complex.ofReal_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro d _
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

theorem sample_projector_average :
    (∑ x : PhysicalSample, sampleWeight x • sampleProjector x) =
      (1/3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  apply sub_eq_zero.mp
  apply matrix_eq_zero_of_sesq
  intro ψ
  unfold sesq
  simp only [Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_sum, dotProduct_smul]
  change (∑ x : PhysicalSample, sampleWeight x • sesq (sampleProjector x) ψ ψ) -
    (1/3 : ℝ) • sesq (1 : Matrix (Fin 3) (Fin 3) ℂ) ψ ψ = 0
  simp only [sesq_proj, sesq_one, Complex.real_smul]
  apply sub_eq_zero.mpr
  have H := (sampleMoment_eq_physical ψ 1).trans (finite_design_physical_moment ψ (m := 1) (by omega))
  have H' : (∑ x : PhysicalSample, sampleWeight x * sampleP ψ x) =
      (1/3 : ℝ) * ∑ d : Fin 3, Complex.normSq (ψ d) := by
    simp only [Nat.cast_one, pow_one] at H
    norm_num at H ⊢
    rw [← H]
  exact_mod_cast H'

/-- The actual two-plane filter Gram for a qutrit sample. The dimension
correction 3/2 makes its finite expectation exactly the identity. -/
noncomputable def sampleEffect (x : PhysicalSample) : Matrix (Fin 3) (Fin 3) ℂ :=
  (3/2 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℂ) - sampleProjector x)

theorem sampleEffect_psd (x : PhysicalSample) : (sampleEffect x).PosSemidef := by
  let v := sampleVector x
  let P := sampleProjector x
  have hv : (∑ i : Fin 3, Complex.normSq (v i)) = 1 := projectiveVector_unit _ _ _ _
  have hi : (∑ i : Fin 3, star (v i)*v i) = 1 := by
    have H := sesq_one v
    rw [hv] at H
    simpa only [sesq, one_mulVec, dotProduct, Pi.star_apply, Complex.ofReal_one] using H
  have hP : Pᴴ = P := by
    ext i j
    change star (v j * star (v i)) = v i * star (v j)
    rw [star_mul, star_star]
  have hP2 : P * P = P := by
    ext i j
    change (∑ k : Fin 3, (v i * star (v k))*(v k * star (v j))) = v i * star (v j)
    calc
      _ = v i * (∑ k : Fin 3, star (v k)*v k) * star (v j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [hi, mul_one]
  have hC : (1-P)ᴴ * (1-P) = 1-P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hP2, sub_self, sub_zero]
  have hps := Matrix.posSemidef_conjTranspose_mul_self (1-P)
  rw [hC] at hps
  exact hps.smul (by norm_num)

theorem sampleEffect_average :
    (∑ x : PhysicalSample, sampleWeight x • sampleEffect x) = 1 := by
  unfold sampleEffect
  simp_rw [smul_comm _ (3/2 : ℝ)]
  rw [← Finset.smul_sum]
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, sampleWeight_total, one_smul,
    sample_projector_average]
  have H : (1 : Matrix (Fin 3) (Fin 3) ℂ) - (1/3 : ℝ) • 1 = (2/3 : ℝ) • 1 := by
    calc
      _ = (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (1/3 : ℝ) • 1 := by rw [one_smul]
      _ = _ := by rw [← sub_smul]; norm_num
  rw [H, smul_smul]
  norm_num

/-- Testing the actual effect against a unit vector gives the exact `3/2`
tilt used by the sixth-moment entropy certificate, with the complex
quadratic form and real scalar both exposed. -/
theorem sampleEffect_pure_test (x : PhysicalSample) (ψ : Fin 3 → ℂ)
    (hψ : (∑ d, Complex.normSq (ψ d)) = 1) :
    star ψ ⬝ᵥ (sampleEffect x *ᵥ ψ) =
      (((3/2:ℝ)*(1-sampleP ψ x)) : ℂ) := by
  change sesq (sampleEffect x) ψ ψ = _
  unfold sampleEffect sesq
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub]
  change (3/2:ℝ) • (sesq (1 : Matrix (Fin 3) (Fin 3) ℂ) ψ ψ -
    sesq (sampleProjector x) ψ ψ) = _
  rw [sesq_proj, sesq_one, hψ, Complex.real_smul, Complex.ofReal_one]

#print axioms sample_projector_average
#print axioms sampleEffect_psd
#print axioms sampleEffect_average
#print axioms sampleEffect_pure_test
end PlatypusV2.M4FiniteDesignPhase
