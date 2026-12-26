module
public import PlatypusV2.PlaneActualUpper
public import PlatypusV2.PlaneM4Marginal

@[expose] public section
open BigOperators Matrix
open scoped ComplexOrder
namespace PlatypusV2.PlaneActualUpper
open PlanePhysicalFlags PlaneSectorDensity PlaneFlagMass PlaneReceiverEntropy PlaneResetEntropy
open HeterogeneousPlatypus PlaneM4Specialization PlanePhysicalPinch PlaneConcavity

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

theorem fixed_plane_mixed_M4_marginal_upper (q : ∀ i, P i ≃ Bool)
    (r t : ∀ i, Env (P i) (Q i) → ℂ) (lam β : I → ℝ)
    (hl : ∀ i, 0 < lam i) (hl' : ∀ i, lam i ≤ 1) (hb : ∀ i, β i ∈ Set.Icc (1/2:ℝ) 1)
    (hr : ∀ i e, r i e * (starRingEnd ℂ) (r i e) =
      ((localWeight (lam i) false (!outside e) : ℝ) : ℂ)*t i e)
    (hrs : ∀ i, (∑ e : Env (P i) (Q i), resetProb r i e) = 1)
    (ht : ∀ i (a : P i), t i (Sum.inl a) = spinProb β i (q i a))
    (hn : ∀ i (a : Q i), 0 ≤ t i (Sum.inr a))
    (ho : ∀ i, 0 < 1-lam i → (∑ a : Q i, outProb t i a)=1)
    (flat : I → Bool) (hf : ∀ i, flat i = true → lam i = 2/3 ∧ β i = 1/2)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace=1) :
    let p0 := inactive (fun z => sectorMass z ρ) (fun z => z)
    coherent r ρ hρ ≤ ∑ i, if flat i then M4ScalarMaximum.pureCoherent (1-p0 i)
      else (1-(1-lam i)*p0 i) * J (1-β i) (Real.binEntropy (β i))
        (lam i*p0 i/(1-(1-lam i)*p0 i)) := by
  let p0 := inactive (fun z => sectorMass z ρ) (fun z => z)
  have hp0 (i : I) : 0 ≤ p0 i :=
    Finset.sum_nonneg (fun z _ => by split <;> simp [sectorMass_nonneg z hρ])
  have hp1 (i : I) : p0 i ≤ 1 := by
    rw [← sectorMass_sum hρ hρ1]
    exact Finset.sum_le_sum (fun z _ => by split <;> simp [sectorMass_nonneg z hρ])
  apply (fixed_plane_coherent_upper q r t lam β hl hl' hb hr hrs ht hn ho ρ hρ hρ1).trans_eq
  apply Finset.sum_congr rfl
  intro i _
  cases hi : flat i
  · simp
  · have hh := hf i hi
    simpa only [hi, hh.1, hh.2, ite_true] using
      (flat_plane_perspective_eq_M4 (p0 i) (hp0 i) (hp1 i))

#print axioms fixed_plane_mixed_M4_marginal_upper
end PlatypusV2.PlaneActualUpper
