module
public import FourUseUnitaryExtension
public import M4NativePlaneFiltration

@[expose] public section

open scoped Matrix
namespace PlatypusV2.FourUse
open PlatypusV2.M4HalfDamping PlatypusV2.M4FiniteDesignPhase

theorem native_sample_normal_rotation (x : PhysicalSample) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ∀ a, U 2 a = star (sampleVector x a) := by
  let v : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (sampleVector x)
  have hv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp_rw [← Complex.normSq_eq_norm_sq]
    change Real.sqrt (∑ a, Complex.normSq (sampleVector x a)) = 1
    rw [show (∑ a, Complex.normSq (sampleVector x a)) = 1 from projectiveVector_unit _ _ _ _,
      Real.sqrt_one]
  obtain ⟨V, h1, h2, hcol⟩ := unitary_with_chosen_column (I := Fin 3) (J := Fin 3)
    rfl 2 v hv
  refine ⟨Vᴴ, ?_, ?_, ?_⟩
  · simpa only [Matrix.conjTranspose_conjTranspose] using h1
  · simpa only [Matrix.conjTranspose_conjTranspose] using h2
  · intro a
    rw [Matrix.conjTranspose_apply, hcol]

theorem native_all_planes_choose_sample_rotation {k : ℕ} (s : NativePlaneState k)
    (hs : s.hasAllPlanes) :
    ∃ (C : Fin k → PhysicalSample) (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ),
      s.tracks Finset.univ C ∧ (∀ i, U i * (U i)ᴴ = 1) ∧
      (∀ i, (U i)ᴴ * U i = 1) ∧ ∀ i a, U i 2 a = star (sampleVector (C i) a) := by
  obtain ⟨C, hC⟩ := hs
  choose U hU hU' hrow using fun i => native_sample_normal_rotation (C i)
  exact ⟨C, U, hC, hU, hU', hrow⟩

#print axioms PlatypusV2.FourUse.native_all_planes_choose_sample_rotation
end PlatypusV2.FourUse
