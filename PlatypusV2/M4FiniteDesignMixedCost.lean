module
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PlatypusV2.M4FiniteDesignEffect

@[expose] public section

/-! Finite pure-mixture likelihood cost for the actual complex qutrit design. -/
namespace PlatypusV2.M4FiniteDesignPhase
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

noncomputable def quad (L : Matrix (Fin 3) (Fin 3) ℂ) (ψ : Fin 3 → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (L *ᵥ ψ)).re

theorem unit_quad_eq (x : PhysicalSample) (ψ : Fin 3 → ℂ)
    (hψ : (∑ d, Complex.normSq (ψ d)) = 1) :
    quad (sampleEffect x) ψ = (3/2:ℝ)*(1-sampleP ψ x) := by
  unfold quad
  rw [sampleEffect_pure_test x ψ hψ]
  simp [Complex.mul_re, Complex.sub_re]

theorem normalized_first_tilt (ψ : Fin 3 → ℂ)
    (hψ : (∑ d, Complex.normSq (ψ d)) = 1) :
    (∑ x, sampleWeight x * quad (sampleEffect x) ψ) = 1 := by
  have H := (sampleMoment_eq_physical ψ 1).trans (finite_design_physical_moment ψ (m := 1) (by omega))
  have H' : (∑ x : PhysicalSample, sampleWeight x * sampleP ψ x) = 1/3 := by
    simp only [hψ, mul_one, Nat.cast_one, pow_one] at H
    norm_num at H ⊢
    exact H
  simp_rw [unit_quad_eq _ ψ hψ, ← mul_left_comm (3/2 : ℝ)]
  rw [← Finset.mul_sum]
  simp_rw [mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, sampleWeight_total, H']
  norm_num

theorem actual_mixed_likelihood_cost {C : Type*} [Fintype C]
    (mass : C → ℝ) (ψ : C → Fin 3 → ℂ) (hMass : ∀ j, 0 ≤ mass j)
    (hMass1 : ∑ j, mass j = 1)
    (hUnit : ∀ j, (∑ d, Complex.normSq (ψ j d)) = 1) :
    (∑ x, sampleWeight x * M4FiniteDesign.phi
      (∑ j, mass j * quad (sampleEffect x) (ψ j))) ≤ Real.log (3/2) - 55/168 := by
  have hQ (x : PhysicalSample) (j : C) : 0 ≤ quad (sampleEffect x) (ψ j) :=
    ((sampleEffect_psd x).dotProduct_mulVec_nonneg (ψ j)).1
  have hJ (x : PhysicalSample) :
      M4FiniteDesign.phi (∑ j, mass j * quad (sampleEffect x) (ψ j)) ≤
        ∑ j, mass j * M4FiniteDesign.phi (quad (sampleEffect x) (ψ j)) :=
    Real.convexOn_mul_log.map_sum_le (fun j _ => hMass j) hMass1 (fun j _ => hQ x j)
  calc
    _ ≤ ∑ x, sampleWeight x * ∑ j, mass j * M4FiniteDesign.phi
        (quad (sampleEffect x) (ψ j)) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hJ x) (sampleWeight_nonneg x))
    _ = ∑ j, mass j * ∑ x, sampleWeight x * M4FiniteDesign.phi
        (quad (sampleEffect x) (ψ j)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ j, mass j * (Real.log (3/2) - 55/168) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hMass j)
      simp_rw [unit_quad_eq _ (ψ j) (hUnit j)]
      exact literal_finite_design_rank_two_cost (ψ j) (hUnit j)
    _ = _ := by rw [← Finset.sum_mul, hMass1, one_mul]

#print axioms normalized_first_tilt
#print axioms actual_mixed_likelihood_cost
end PlatypusV2.M4FiniteDesignPhase
