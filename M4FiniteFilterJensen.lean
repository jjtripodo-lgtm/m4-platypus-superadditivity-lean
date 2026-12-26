module
public import M4FilteredEntropy
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public section

/-! Finite Jensen for literal square-root filter outputs. Only the unshifted
commutation of the PSD Gram matrices with the common reference is required. -/
namespace PlatypusV2.M4Logdet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

private theorem shift_inv_commute (B K : Matrix m m ℂ) (hB : B.PosSemidef)
    (h : Commute K B) (u : ℝ) (hu : 0 < u) : Commute K (u • (1 : Matrix m m ℂ) + B)⁻¹ := by
  let C : Matrix m m ℂ := u • (1 : Matrix m m ℂ) + B
  have hc : (u • (1 : Matrix m m ℂ) + B).PosDef :=
    (Matrix.PosDef.one.smul hu).add_posSemidef hB
  have hC : IsUnit C.det := isUnit_iff_ne_zero.mpr (ne_of_gt hc.det_pos)
  have hc' : Commute K C := by
    show K * (u • (1 : Matrix m m ℂ) + B) = (u • (1 : Matrix m m ℂ) + B) * K
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, h.eq]
  show K * C⁻¹ = C⁻¹ * K
  calc
    K * C⁻¹ = C⁻¹ * (C * K) * C⁻¹ := by rw [C.nonsing_inv_mul_cancel_left _ hC]
    _ = C⁻¹ * (K * C) * C⁻¹ := by rw [← hc'.eq]
    _ = C⁻¹ * K := by simp only [Matrix.mul_assoc, C.mul_nonsing_inv hC, Matrix.mul_one]

private theorem sqrt_selfadjoint (L : Matrix m m ℂ) : (CFC.sqrt L)ᴴ = CFC.sqrt L :=
  (CFC.sqrt_nonneg L).isSelfAdjoint.star_eq

private theorem sqrt_gram (L : Matrix m m ℂ) (hL : L.PosSemidef) :
    (CFC.sqrt L)ᴴ * CFC.sqrt L = L := by
  rw [sqrt_selfadjoint, CFC.sqrt_mul_sqrt_self L hL.nonneg]

noncomputable def effectEntropy (B : Matrix m m ℂ) (W : Matrix m n ℂ)
    (hB : B.PosSemidef) (L : Matrix m m ℂ) : ℝ :=
  filteredEntropy B (CFC.sqrt L) W hB

theorem effectEntropy_concaveOn (B : Matrix m m ℂ) (W : Matrix m n ℂ)
    (hB : B.PosSemidef) :
    ConcaveOn ℝ {L : Matrix m m ℂ | L.PosSemidef ∧ Commute L B}
      (effectEntropy B W hB) := by
  have hConv : Convex ℝ {L : Matrix m m ℂ | L.PosSemidef ∧ Commute L B} := by
    intro A hA D hD a b ha hb _
    change A.PosSemidef ∧ Commute A B at hA
    change D.PosSemidef ∧ Commute D B at hD
    refine ⟨((hA.1.smul ha).add (hD.1.smul hb)), ?_⟩
    show (a • A + b • D)*B = B*(a • A + b • D)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, hA.2.eq, hD.2.eq]
  refine ⟨hConv, ?_⟩
  intro A hA D hD a b ha hb hab
  have hq : a ≤ 1 := by linarith
  have hba : b = 1-a := by linarith
  subst b
  change A.PosSemidef ∧ Commute A B at hA
  change D.PosSemidef ∧ Commute D B at hD
  let L : Matrix m m ℂ := a • A + (1-a) • D
  have hL : L.PosSemidef ∧ Commute L B := hConv hA hD ha hb hab
  have hg : (CFC.sqrt L)ᴴ * CFC.sqrt L =
      a • ((CFC.sqrt A)ᴴ * CFC.sqrt A) +
        (1-a) • ((CFC.sqrt D)ᴴ * CFC.sqrt D) := by
    rw [sqrt_gram _ hL.1, sqrt_gram _ hA.1, sqrt_gram _ hD.1]
  have hshift (G : Matrix m m ℂ) (hh : Commute G B) (u : ℝ) (hu : 0 < u) :
      (CFC.sqrt G)ᴴ * (u • (1 : Matrix m m ℂ) + B)⁻¹ =
        (u • (1 : Matrix m m ℂ) + B)⁻¹ * (CFC.sqrt G)ᴴ := by
    rw [sqrt_selfadjoint]
    apply (shift_inv_commute B _ hB _ u hu).eq
    exact hh.cfcₙ_nnreal NNReal.sqrt
  exact filteredEntropy_concave B _ _ _ W hB a ha hq hg
      (hshift L hL.2) (hshift A hA.2) (hshift D hD.2)

theorem finite_filter_entropy_jensen {ι : Type*} [Fintype ι]
    (B : Matrix m m ℂ) (W : Matrix m n ℂ) (hB : B.PosSemidef)
    (w : ι → ℝ) (L : ι → Matrix m m ℂ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hL : ∀ i, (L i).PosSemidef ∧ Commute (L i) B) :
    (∑ i, w i * effectEntropy B W hB (L i)) ≤
      effectEntropy B W hB (∑ i, w i • L i) :=
  (effectEntropy_concaveOn B W hB).le_map_sum (fun i _ => hw i) hw1 (fun i _ => hL i)

set_option maxHeartbeats 1000000 in
/-- Square root of an effect on one tensor factor agrees literally with the
tensored local square root, including singular and zero effects. -/
theorem sqrt_sector_effect {r d : Type*} [Fintype r] [Fintype d]
    [DecidableEq r] [DecidableEq d] (L : Matrix r r ℂ) (hL : L.PosSemidef) :
    CFC.sqrt (L ⊗ₖ (1 : Matrix d d ℂ)) = CFC.sqrt L ⊗ₖ (1 : Matrix d d ℂ) := by
  have hn : (CFC.sqrt L ⊗ₖ (1 : Matrix d d ℂ)).PosSemidef :=
    (CFC.sqrt_nonneg L).posSemidef.kronecker Matrix.PosSemidef.one
  apply CFC.sqrt_unique _ hn.nonneg
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, CFC.sqrt_mul_sqrt_self L hL.nonneg]

/-- Averaging a finite collection of normalized sector effects cannot raise the
literal filtered Gram entropy when the unfiltered contribution has identity
on the target factor. The other factor and Gram columns are unrestricted. -/
theorem finite_kron_filter_entropy_jensen {ι r d : Type*} [Fintype ι]
    [Fintype r] [Fintype d] [DecidableEq r] [DecidableEq d]
    (T : Matrix d d ℂ) (hT : T.PosSemidef) (W : Matrix (r × d) n ℂ)
    (w : ι → ℝ) (L : ι → Matrix r r ℂ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hL : ∀ i, (L i).PosSemidef)
    (havg : (∑ i, w i • L i) = 1) :
    (∑ i, w i * filteredEntropy ((1 : Matrix r r ℂ) ⊗ₖ T)
      (CFC.sqrt (L i) ⊗ₖ (1 : Matrix d d ℂ)) W (Matrix.PosSemidef.one.kronecker hT)) ≤
    filteredEntropy ((1 : Matrix r r ℂ) ⊗ₖ T)
      (1 : Matrix (r × d) (r × d) ℂ) W (Matrix.PosSemidef.one.kronecker hT) := by
  let D : Matrix d d ℂ := 1
  let L' (i : ι) : Matrix (r × d) (r × d) ℂ := L i ⊗ₖ D
  have hC (i : ι) : Commute (L' i) ((1 : Matrix r r ℂ) ⊗ₖ T) := by
    show (L i ⊗ₖ D) * ((1 : Matrix r r ℂ) ⊗ₖ T) =
      ((1 : Matrix r r ℂ) ⊗ₖ T) * (L i ⊗ₖ D)
    simp only [← Matrix.mul_kronecker_mul, D, Matrix.mul_one, Matrix.one_mul]
  have H := finite_filter_entropy_jensen ((1 : Matrix r r ℂ) ⊗ₖ T) W
    (Matrix.PosSemidef.one.kronecker hT) w L' hw hw1
    (fun i => ⟨(hL i).kronecker Matrix.PosSemidef.one, hC i⟩)
  have hs : (∑ i, w i • L' i) = 1 := by
    rw [← Matrix.one_kronecker_one, ← havg]
    ext i j
    simp only [Matrix.sum_apply, L', D, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      ← smul_mul_assoc, Finset.sum_mul]
  rw [hs] at H
  simpa only [effectEntropy, L', D, sqrt_sector_effect _ (hL _), CFC.sqrt_one] using H

#print axioms sqrt_sector_effect
#print axioms finite_kron_filter_entropy_jensen
#print axioms effectEntropy_concaveOn
#print axioms finite_filter_entropy_jensen
end PlatypusV2.M4Logdet
