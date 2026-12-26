module
public import PlatypusV2.PlaneFlagMatrices
@[expose] public section
open BigOperators Matrix
open scoped ComplexOrder
namespace PlatypusV2.PlaneJoinedJensen
open PlanePhysicalFlags PlaneSectorDensity PlanePhysicalPosterior PlaneQubitCoordinate PlaneFlagJoin
open PlaneFlagMatrices PlaneFlagMass PlaneConcavity HeterogeneousPlatypus
set_option linter.unusedSectionVars false
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P : I → Type*} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

theorem inactive_matches_posterior {y : I → Bool} (i : ActiveSite y)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (lam : I → ℝ) :
    inactiveMass (posteriorQubitMass ρ lam y) i =
      PlanePosterior.alpha (fun z => sectorMass z ρ) lam (fun z => z) i.1 y := by
  classical
  let F (z : I → Bool) := if z i.1 then 0 else postMass ρ lam z y
  have hsum := sum_feasible y (fun z => (F z : ℂ)) (fun z hz => by
    simp [F,infeasible_post_zero ρ lam y z hz])
  have hr₀ := congrArg Complex.re hsum
  have hr : (∑ z, F z) = ∑ S : Finset (ActiveSite y), F (liftActivity y S) := by
    simpa [map_sum Complex.reAddGroupHom] using hr₀
  have hm (S : Finset (ActiveSite y)) :
      F (liftActivity y S) = if i ∈ S then 0 else posteriorQubitMass ρ lam y S := by
    by_cases h : i ∈ S <;> simp [F,liftActivity,i.2,h,posteriorQubitMass]
  simp_rw [hm] at hr
  unfold inactiveMass
  rw [←hr]
  unfold F PlanePosterior.alpha PlanePosterior.num PlanePosterior.q
  have hh : ∀ z : I → Bool, (if z i.1 then 0 else postMass ρ lam z y) =
      (if y i.1 && !z i.1 then joint (fun z => sectorMass z ρ) lam (fun z => z) z y else 0) /
        flagMass ρ lam y := by
    intro z
    cases hz : z i.1 <;> simp [i.2,postMass,jointMass,joint]
  simp_rw [hh,← Finset.sum_div]
  rfl

noncomputable def flagConditionalValue (q : ∀ i, P i ≃ Bool)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (lam β : I → ℝ) (y : I → Bool) : ℝ :=
  (∑ S : Finset (ActiveSite y), posteriorQubitMass ρ lam y S *
    ((∑ i ∈ Finset.univ \ S, Real.binEntropy (β i.1)) - Real.log (posteriorQubitMass ρ lam y S))) -
    entropyCFC (insideDensity q ρ lam y (fun i => β i.1))

theorem physical_flagwise_bound (q : ∀ i, P i ≃ Bool)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef)
    (lam β : I → ℝ) (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1)
    (hb : ∀ i, β i ∈ Set.Icc (1/2) 1) (y : I → Bool)
    (hy : 0 < flagMass ρ lam y) :
    flagConditionalValue q ρ lam β y ≤
      ∑ i : ActiveSite y, J (1-β i.1) (Real.binEntropy (β i.1))
        (PlanePosterior.alpha (fun z => sectorMass z ρ) lam (fun z => z) i.1 y) := by
  have h := plane_actual_qubit_mixture_closed (fun i : ActiveSite y => β i.1) (fun i => hb i.1)
    (posteriorQubitMass ρ lam y) (fun S => postMass_nonneg hρ hl hl' _ _)
    (posteriorQubitMass_normalizes ρ lam y hy.ne') (posteriorQubitState q ρ lam y)
    (fun S => (posteriorQubitState_psd_trace q ρ hρ lam y S).1)
    (fun S => (posteriorQubitState_psd_trace q ρ hρ lam y S).2)
  simp_rw [inactive_matches_posterior] at h
  exact h

/-- Actual flag-conditional qubit values satisfy the final Jensen upper.
In particular there is no abstract hupper over individual qubit flags. -/
theorem joined_plane_Jensen_upper (q : ∀ i, P i ≃ Bool)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace=1)
    (lam β : I → ℝ) (hl : ∀ i, 0 < lam i) (hl' : ∀ i, lam i ≤ 1)
    (hb : ∀ i, β i ∈ Set.Icc (1/2) 1) :
    let m := fun z => sectorMass z ρ
    let p := inactive m (fun z => z)
    (∑ y : I → Bool, flagMass ρ lam y * flagConditionalValue q ρ lam β y) ≤
      ∑ i, (1-(1-lam i)*p i) * J (1-β i) (Real.binEntropy (β i))
        (lam i*p i/(1-(1-lam i)*p i)) := by
  let m := fun z => sectorMass z ρ
  apply PlanePosterior.physical_flag_sum_bound m (fun z => sectorMass_nonneg z hρ)
    (sectorMass_sum hρ hρ1) lam (fun i => 1-β i) (fun i => Real.binEntropy (β i))
    hl hl' (fun i => sub_nonneg.mpr (hb i).2) (fun i => by linarith [(hb i).1]) (fun z => z)
  apply Finset.sum_le_sum
  intro y _
  have hsum : (∑ i, (PlanePosterior.q m lam (fun z => z) y * PlanePosterior.mark i y) *
      J (1-β i) (Real.binEntropy (β i)) (PlanePosterior.alpha m lam (fun z => z) i y)) =
      flagMass ρ lam y * ∑ i : ActiveSite y, J (1-β i.1) (Real.binEntropy (β i.1))
        (PlanePosterior.alpha m lam (fun z => z) i.1 y) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_subtype (p := fun i : I => y i=true) (Finset.univ.filter (fun i : I => y i=true))
      (fun i => Finset.mem_filter_univ i) (fun i : I => flagMass ρ lam y *
        J (1-β i) (Real.binEntropy (β i)) (PlanePosterior.alpha m lam (fun z => z) i y))]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases hy : y i <;> simp [PlanePosterior.mark,hy,PlanePosterior.q,flagMass,jointMass,joint,m]
  rw [hsum]
  have hq : 0 ≤ flagMass ρ lam y :=
    Finset.sum_nonneg (fun z _ => jointMass_nonneg hρ (fun i => (hl i).le) hl' z y)
  rcases hq.eq_or_lt with hy | hy
  · simp [←hy]
  · exact mul_le_mul_of_nonneg_left
      (physical_flagwise_bound q ρ hρ lam β (fun i => (hl i).le) hl' hb y hy) hq

#print axioms physical_flagwise_bound
#print axioms joined_plane_Jensen_upper
end PlatypusV2.PlaneJoinedJensen
