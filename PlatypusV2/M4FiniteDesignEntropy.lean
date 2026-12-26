module
public import PlatypusV2.M4FiniteDesignPhase

@[expose] public section

/-! Literal normalized sample space for the degree-six design, with the pure
rank-two tilted entropy estimate applied to actual complex overlaps. -/
namespace PlatypusV2.M4FiniteDesignPhase
open scoped BigOperators

abbrev PhysicalSample := Fin 7 × Fin 7 × Fin 7 × Fin 7

noncomputable def sampleWeight (x : PhysicalSample) : ℝ :=
  radialWeight x.1 x.2.1 / 49

noncomputable def sampleOverlap (ψ : Fin 3 → ℂ) (x : PhysicalSample) : ℂ :=
  ∑ d : Fin 3, star (projectiveVector x.1 x.2.1 x.2.2.1 x.2.2.2 d) * ψ d

noncomputable def sampleP (ψ : Fin 3 → ℂ) (x : PhysicalSample) : ℝ :=
  Complex.normSq (sampleOverlap ψ x)

theorem sampleWeight_nonneg (x : PhysicalSample) : 0 ≤ sampleWeight x :=
  div_nonneg (radialWeight_nonneg _ _) (by norm_num)

theorem sampleP_le_one (ψ : Fin 3 → ℂ) (hψ : (∑ d, Complex.normSq (ψ d)) = 1)
    (x : PhysicalSample) : sampleP ψ x ≤ 1 := by
  let v := projectiveVector x.1 x.2.1 x.2.2.1 x.2.2.2
  have hv : (∑ d : Fin 3, Complex.normSq (v d)) = 1 :=
    projectiveVector_unit x.1 x.2.1 x.2.2.1 x.2.2.2
  have hnorm : ‖sampleOverlap ψ x‖ ≤ ∑ d : Fin 3, ‖v d‖ * ‖ψ d‖ := by
    unfold sampleOverlap
    simpa only [norm_mul, norm_star] using
      (norm_sum_le Finset.univ (fun d : Fin 3 => star (v d) * ψ d))
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun d : Fin 3 => ‖v d‖) (fun d => ‖ψ d‖)
  simp only [← Complex.normSq_eq_norm_sq, hv, hψ, one_mul] at hCS
  rw [sampleP, Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hCS

theorem sampleMoment_eq_physical (ψ : Fin 3 → ℂ) (m : ℕ) :
    (∑ x : PhysicalSample, sampleWeight x * (sampleP ψ x)^m) =
      physicalMoment m ψ := by
  unfold physicalMoment
  simp only [Fintype.sum_prod_type, sampleWeight, sampleP, sampleOverlap]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv, ← Finset.mul_sum]
  rw [mul_right_comm]
  congr 1

theorem sampleWeight_total : (∑ x : PhysicalSample, sampleWeight x) = 1 := by
  have H := (sampleMoment_eq_physical (fun _ => 0) 0).trans
    (finite_design_physical_moment (fun _ => 0) (m := 0) (by omega))
  norm_num at H
  exact H

/-- The true physical finite sampling law controls the scalar entropy cost
of every pure rank-two support plane in the complex qutrit. -/
theorem literal_finite_design_rank_two_cost (ψ : Fin 3 → ℂ)
    (hψ : (∑ d, Complex.normSq (ψ d)) = 1) :
    (∑ x, sampleWeight x * M4FiniteDesign.phi ((3/2)*(1-sampleP ψ x))) ≤
      Real.log (3/2) - 55/168 := by
  apply M4FiniteDesign.finite_sixth_moment_cost sampleWeight (sampleP ψ)
     sampleWeight_nonneg (fun x => Complex.normSq_nonneg _) (sampleP_le_one ψ hψ)
     sampleWeight_total
  intro j _ hj
  rw [sampleMoment_eq_physical, finite_design_physical_moment ψ hj, hψ, one_pow, mul_one]

#print axioms sampleP_le_one
#print axioms sampleMoment_eq_physical
#print axioms sampleWeight_total
#print axioms literal_finite_design_rank_two_cost
end PlatypusV2.M4FiniteDesignPhase
