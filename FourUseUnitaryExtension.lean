module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open scoped Matrix InnerProductSpace
namespace PlatypusV2.FourUse

theorem extend_orthonormal_columns {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (hc : Fintype.card I = Fintype.card J) (v : J → EuclideanSpace ℂ I)
    (s : Set J) (h : Orthonormal ℂ (s.domRestrict v)) :
    ∃ U : Matrix I J ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ j ∈ s, ∀ i, U i j = v j i := by
  classical
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq
    ((finrank_euclideanSpace (𝕜 := ℂ) (ι := I)).trans hc)
  let a := EuclideanSpace.basisFun I ℂ
  refine ⟨a.toBasis.toMatrix b, a.toMatrix_orthonormalBasis_conjTranspose_mul_self b,
    a.toMatrix_orthonormalBasis_self_mul_conjTranspose b, ?_⟩
  intro j hj i
  change a.repr (b j) i = v j i
  rw [hb j hj]
  rfl

theorem unitary_with_chosen_column {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (hc : Fintype.card I = Fintype.card J) (j : J)
    (v : EuclideanSpace ℂ I) (hv : ‖v‖ = 1) :
    ∃ U : Matrix I J ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ i, U i j = v i := by
  classical
  have hv₀ : Orthonormal ℂ (({j} : Set J).domRestrict (fun _ => v)) := by
    rw [orthonormal_iff_ite]
    intro x y
    have he : x = y := Subtype.ext (x.property.trans y.property.symm)
    subst y
    change inner ℂ v v = _
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  obtain ⟨U, hU, hU', h⟩ := extend_orthonormal_columns hc (fun _ => v) {j} hv₀
  exact ⟨U, hU, hU', h j (Set.mem_singleton j)⟩

theorem chosen_column_normal_coordinates {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] (U : Matrix I J ℂ)
    (hU : Uᴴ * U = 1) (j : J) (v : I → ℂ) (h : ∀ i, U i j = v i) :
    Uᴴ *ᵥ v = Pi.single j 1 := by
  have hv : U *ᵥ Pi.single j 1 = v := by
    funext i
    simp [Matrix.mulVec_single, h]
  rw [← hv, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

#print axioms PlatypusV2.FourUse.chosen_column_normal_coordinates
#print axioms PlatypusV2.FourUse.extend_orthonormal_columns
#print axioms PlatypusV2.FourUse.unitary_with_chosen_column
end PlatypusV2.FourUse
