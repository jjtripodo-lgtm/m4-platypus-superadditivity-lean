module
public import M4LikelihoodFilter
public import PlatypusV2.M4FiniteDesignMixedCost

@[expose] public section

namespace PlatypusV2.M4FiniteDesignPhase
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Kronecker
open PlatypusV2.M4Logdet

variable {d n : Type*} [Fintype d] [Fintype n] [DecidableEq d]

noncomputable def siteSlice (W : Matrix (Fin 3 × d) n ℂ) (e : d × n) (j : Fin 3) :=
  W (j,e.1) e.2

/-- No separability is assumed on the other tensor factor. Tracing it out
gives this exact finite collection of physical (unnormalized) pure slices. -/
theorem kron_activeTrace_eq_slices (W : Matrix (Fin 3 × d) n ℂ)
    (L : Matrix (Fin 3) (Fin 3) ℂ) :
    activeTrace W (L ⊗ₖ (1 : Matrix d d ℂ)) = ∑ e : d × n, quad L (siteSlice W e) := by
  change (∑ c : n, ((Wᴴ * (L ⊗ₖ (1 : Matrix d d ℂ))) * W) c c).re =
    ∑ e : d × n, quad L (siteSlice W e)
  have hE (c : n) (j : Fin 3) (v : d) :
      (Wᴴ * (L ⊗ₖ (1 : Matrix d d ℂ))) c (j,v) =
        ∑ i : Fin 3, star (W (i,v) c)* L i j := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    simp
  have hCol (c : n) : ((Wᴴ * (L ⊗ₖ (1 : Matrix d d ℂ))) * W) c c =
      ∑ v : d, star (siteSlice W (v,c)) ⬝ᵥ (L *ᵥ siteSlice W (v,c)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hE, Matrix.mulVec, dotProduct, siteSlice, Pi.star_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
  simp only [hCol, Complex.re_sum, Fintype.sum_prod_type, quad]
  rw [Finset.sum_comm]

noncomputable def sliceMass (ψ : Fin 3 → ℂ) : ℝ := ∑ j, Complex.normSq (ψ j)

theorem quad_one_eq_mass (ψ : Fin 3 → ℂ) :
    quad (1 : Matrix (Fin 3) (Fin 3) ℂ) ψ = sliceMass ψ := by
  unfold quad sliceMass
  simp only [one_mulVec, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem sliceMass_smul (a : ℂ) (ψ : Fin 3 → ℂ) :
    sliceMass (a • ψ) = Complex.normSq a * sliceMass ψ := by
  simp only [sliceMass, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

theorem quad_smul_real (a : ℝ) (L : Matrix (Fin 3) (Fin 3) ℂ) (ψ : Fin 3 → ℂ) :
    quad L ((a : ℂ) • ψ) = a^2 * quad L ψ := by
  simp only [quad, Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  ring

theorem normalize_slice (ψ : Fin 3 → ℂ) :
    ∃ y : Fin 3 → ℂ, sliceMass y = 1 ∧ ψ = (Real.sqrt (sliceMass ψ) : ℂ) • y := by
  classical
  have hr : 0 ≤ sliceMass ψ := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  by_cases h0 : sliceMass ψ = 0
  · have hp (i : Fin 3) : Complex.normSq (ψ i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (ψ j))).mp h0 i
        (Finset.mem_univ i)
    have hz : ψ = 0 := funext (fun i => Complex.normSq_eq_zero.mp (hp i))
    refine ⟨Pi.single 0 1, ?_, ?_⟩
    · simp [sliceMass, Pi.single_apply]
    · simpa only [h0, Real.sqrt_zero, Complex.ofReal_zero, zero_smul] using hz
  · have hp := lt_of_le_of_ne hr (Ne.symm h0)
    have hs : Real.sqrt (sliceMass ψ) ≠ 0 := Real.sqrt_ne_zero'.mpr hp
    have hcs : (Real.sqrt (sliceMass ψ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    refine ⟨((Real.sqrt (sliceMass ψ) : ℂ)⁻¹) • ψ, ?_, ?_⟩
    · rw [sliceMass_smul, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt hr,
        inv_mul_cancel₀ h0]
    · rw [smul_smul, mul_inv_cancel₀ hcs, one_smul]

/-- The likelihood of a literal projective design effect on an arbitrary
trace-one active rectangular complex Gram, with the complementary factor
allowed to be correlated or entangled, incurs the checked entropy cost. -/
theorem actual_kron_likelihood_cost (W : Matrix (Fin 3 × d) n ℂ)
    (hW : activeTrace W (1 : Matrix (Fin 3 × d) (Fin 3 × d) ℂ) = 1) :
    (∑ x, sampleWeight x * M4FiniteDesign.phi
      (activeTrace W (sampleEffect x ⊗ₖ (1 : Matrix d d ℂ)))) ≤ Real.log (3/2) - 55/168 := by
  choose y hy hscale using fun e : d × n => normalize_slice (siteSlice W e)
  let mass (e : d × n) := sliceMass (siteSlice W e)
  have hm (e : d × n) : 0 ≤ mass e :=
    Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _)
  have hm1 : (∑ e, mass e) = 1 := by
    simpa only [← Matrix.one_kronecker_one, kron_activeTrace_eq_slices, quad_one_eq_mass, mass] using hW
  have H (x : PhysicalSample) :
      activeTrace W (sampleEffect x ⊗ₖ (1 : Matrix d d ℂ)) =
        ∑ e, mass e * quad (sampleEffect x) (y e) := by
    rw [kron_activeTrace_eq_slices]
    apply Finset.sum_congr rfl
    intro e _
    rw [hscale e, quad_smul_real, Real.sq_sqrt (hm e)]
  simp_rw [H]
  exact actual_mixed_likelihood_cost mass y hm hm1 hy

#print axioms kron_activeTrace_eq_slices
#print axioms actual_kron_likelihood_cost
end PlatypusV2.M4FiniteDesignPhase
