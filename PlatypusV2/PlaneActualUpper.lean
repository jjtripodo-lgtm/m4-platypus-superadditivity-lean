module
public import PlatypusV2.PlaneFlagCancellation
public import PlatypusV2.PlaneResetEntropy

@[expose] public section
open BigOperators Matrix
open scoped ComplexOrder
namespace PlatypusV2.PlaneActualUpper
open PlanePhysicalFlags PlaneFlagIdentification PlaneFlagMass PlanePhysicalPosterior
open PlanePhysicalPinch PlanePhysicalEntropy PlaneReceiverEntropy PlaneResetEntropy
open PlaneFlagIndex PlaneFlagJoin PlaneFlagMatrices PlaneJoinedJensen PlaneFlagCancellation
open PlaneSectorDensity PlaneEntropyChain PlaneConcavity HeterogeneousPlatypus TriangleMatrixEntropy
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

theorem posterior_label_shannon (ρ : Matrix (Inputs P) (Inputs P) ℂ) (lam : I → ℝ)
    (y : I → Bool) :
    shannon (posteriorQubitMass ρ lam y) = shannon (fun z => postMass ρ lam z y) := by
  have h := sum_feasible y (fun z => (Real.negMulLog (postMass ρ lam z y) : ℂ))
    (fun z hz => by simp [infeasible_post_zero ρ lam y z hz])
  have h' := congrArg Complex.re h
  unfold shannon posteriorQubitMass
  simpa [map_sum Complex.reAddGroupHom] using h'.symm

theorem flagConditionalValue_expand (q : ∀ i, P i ≃ Bool)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (lam β : I → ℝ) (y : I → Bool) :
    flagConditionalValue q ρ lam β y =
      shannon (fun z => postMass ρ lam z y) +
        (∑ i : ActiveSite y, PlanePosterior.alpha (fun z => sectorMass z ρ) lam (fun z => z) i.1 y *
          Real.binEntropy (β i.1)) - entropyCFC (insideDensity q ρ lam y (fun i => β i.1)) := by
  unfold flagConditionalValue
  simp_rw [mul_sub,Finset.sum_sub_distrib,inactive_linear,inactive_matches_posterior]
  rw [←posterior_label_shannon]
  unfold shannon
  simp only [Real.negMulLog_eq_neg,Finset.sum_neg_distrib]
  ring

/-- Exact conditional-entropy cancellation for the actual pinched input.
Only the declared physical reset data and normalization are assumed. -/
theorem physical_coherent_flag_identity (q : ∀ i, P i ≃ Bool)
    (r t : ∀ i, Env (P i) (Q i) → ℂ) (lam β : I → ℝ)
    (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1)
    (hb : ∀ i, β i ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i e, r i e * (starRingEnd ℂ) (r i e) =
      ((localWeight (lam i) false (!outside e) : ℝ) : ℂ)*t i e)
    (hrs : ∀ i, (∑ e : Env (P i) (Q i), resetProb r i e) = 1)
    (ht : ∀ i (a : P i), t i (Sum.inl a) = spinProb β i (q i a))
    (hn : ∀ i (a : Q i), 0 ≤ t i (Sum.inr a))
    (ho : ∀ i, 0 < 1-lam i → (∑ a : Q i, outProb t i a)=1)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace=1) :
    coherent r (activityPinch ρ) (activityPinch_psd hρ) =
      ∑ y : I → Bool, flagMass ρ lam y * flagConditionalValue q ρ lam β y := by
  let m := fun z => sectorMass z ρ
  let v := fun i => Real.binEntropy (β i)
  let w := fun i => shannon (outProb t i)
  let p0 := inactive m (fun z => z)
  let q0 := flagMass ρ lam
  let s := fun y => shannon (fun z => postMass ρ lam z y)
  let e := fun y => entropyCFC (insideDensity q ρ lam y (fun i => β i.1))
  let inTerm := fun y => ∑ i : ActiveSite y, PlanePosterior.alpha m lam (fun z => z) i.1 y*v i.1
  let outTerm := fun y => ∑ i : OutsideSite y, w i.1
  have hhot y (hy : 0 < q0 y) (i : OutsideSite y) :
      (∑ a : Q i.1, t i.1 (Sum.inr a)) = 1 := by
    have hReal := ho i.1 (flag_positive_implies_outside_mass hl' hy i)
    have hcast (a : Q i.1) : (outProb t i.1 a : ℂ)=t i.1 (Sum.inr a) :=
      Complex.ext rfl (Complex.nonneg_iff.mp (hn i.1 a)).2
    simp_rw [←hcast,←Complex.ofReal_sum,hReal,Complex.ofReal_one]
  have hR : entropy _ (tensorRecv_psd r (activityPinch_psd hρ)) =
      shannon m + ∑ i, p0 i *
        (Real.binEntropy (lam i)+lam i*v i+(1-lam i)*w i) := by
    rw [receiver_entropy_formula r hrs ρ hρ]
    congr 1
    have he (z : I → Bool) :
        (∑ i : OutsideSite z, shannon (resetProb r i.1)) =
          ∑ i, if z i then 0 else shannon (resetProb r i) := by
      rw [← Finset.sum_subtype (p := fun i : I => z i=false)
        (Finset.univ.filter (fun i : I => z i=false)) (fun i => Finset.mem_filter_univ i)
        (fun i => shannon (resetProb r i)), Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      cases z i <;> simp
    simp_rw [he]
    rw [idle_weight_linear]
    apply Finset.sum_congr rfl
    intro i _
    rw [reset_entropy_split q r t lam β hl' hr ht ho]
  have hEnv : entropy _ (tensorEnv_psd r (activityPinch_psd hρ)) =
      shannon q0 + (∑ y, q0 y*e y) + ∑ y, q0 y*outTerm y := by
    have hen : tensorEnv r (activityPinch ρ) = tensorEnv r ρ :=
      funext (fun i => funext (fun j => tensorEnv_activity_pinch r ρ i j))
    have hS : entropy _ (tensorEnv_psd r (activityPinch_psd hρ)) =
        entropy _ (tensorEnv_psd r hρ) := by
      have aux (M N : Matrix (Envs P Q) (Envs P Q) ℂ)
          (hM : M.PosSemidef) (hN : N.PosSemidef) (h : M=N) : entropy M hM=entropy N hN := by
        subst N; rfl
      exact aux _ _ _ _ hen
    rw [hS,physical_complement_entropy q r t lam hl hl' hr ρ hρ
      (fun _ i => β i.1) (fun _ i a => ht i.1 a) (fun _ i => hb i.1) (fun _ i a => hn i.1 a) hhot]
    have he y : flagMass ρ lam y * (entropyCFC (insideDensity q ρ lam y (fun i => β i.1)) +
        entropy _ (PlaneFlagMatrices.outsideDensity_psd t y (fun i a => hn i.1 a))) =
        q0 y*e y + q0 y*outTerm y := by
      have hqn : 0 ≤ q0 y := Finset.sum_nonneg (fun z _ => jointMass_nonneg hρ hl hl' z y)
      rcases hqn.eq_or_lt with hz | hz
      · change q0 y * _ = _
        simp [←hz]
      · rw [outside_entropy_sum t y (fun i a => hn i.1 a)
          (fun i => ho i.1 (flag_positive_implies_outside_mass hl' hz i))]
        change q0 y*(e y+outTerm y)=_
        ring
    simp_rw [he,Finset.sum_add_distrib]
    unfold shannon q0
    ring
  have hchain : shannon m + (∑ i, p0 i * Real.binEntropy (lam i)) - shannon q0 =
      ∑ y, q0 y*s y := by
    have h := classical_flag_chain m lam (fun z => sectorMass_nonneg z hρ) hl hl'
    simp_rw [kernel_entropy_by_idle,idle_weight_linear] at h
    exact h
  have hi : (∑ y, q0 y*inTerm y) = ∑ i, p0 i*(lam i*v i) := by
    have h := expected_inside_inactive m lam (fun z => sectorMass_nonneg z hρ) hl hl' v
    refine h.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hout : (∑ y, q0 y*outTerm y) = ∑ i, p0 i*((1-lam i)*w i) := by
    have h := expected_outside m lam (sectorMass_sum hρ hρ1) w
    refine h.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hval (y : I → Bool) : flagConditionalValue q ρ lam β y = s y+inTerm y-e y :=
    flagConditionalValue_expand q ρ lam β y
  unfold coherent
  rw [hR,hEnv]
  simp_rw [hval,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  change _ = (∑ y, q0 y*s y) + (∑ y, q0 y*inTerm y) - (∑ y, q0 y*e y)
  linarith only [hchain,hi,hout]

/-- Unconditional physical fixed-plane bound by the sum of aligned singleton
perspectives, for arbitrary entangled/mixed trace-one input. -/
theorem fixed_plane_coherent_upper (q : ∀ i, P i ≃ Bool)
    (r t : ∀ i, Env (P i) (Q i) → ℂ) (lam β : I → ℝ)
    (hl : ∀ i, 0 < lam i) (hl' : ∀ i, lam i ≤ 1) (hb : ∀ i, β i ∈ Set.Icc (1/2:ℝ) 1)
    (hr : ∀ i e, r i e * (starRingEnd ℂ) (r i e) =
      ((localWeight (lam i) false (!outside e) : ℝ) : ℂ)*t i e)
    (hrs : ∀ i, (∑ e : Env (P i) (Q i), resetProb r i e) = 1)
    (ht : ∀ i (a : P i), t i (Sum.inl a) = spinProb β i (q i a))
    (hn : ∀ i (a : Q i), 0 ≤ t i (Sum.inr a))
    (ho : ∀ i, 0 < 1-lam i → (∑ a : Q i, outProb t i a)=1)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace=1) :
    let p0 := inactive (fun z => sectorMass z ρ) (fun z => z)
    coherent r ρ hρ ≤ ∑ i, (1-(1-lam i)*p0 i) * J (1-β i) (Real.binEntropy (β i))
      (lam i*p0 i/(1-(1-lam i)*p0 i)) := by
  calc
    _ ≤ coherent r (activityPinch ρ) (activityPinch_psd hρ) :=
      generalized_plane_pinch_monotone r ρ hρ
    _ = ∑ y, flagMass ρ lam y*flagConditionalValue q ρ lam β y :=
      physical_coherent_flag_identity q r t lam β (fun i => (hl i).le) hl'
        (fun i => ⟨by linarith [(hb i).1],(hb i).2⟩) hr hrs ht hn ho ρ hρ hρ1
    _ ≤ _ := joined_plane_Jensen_upper q ρ hρ hρ1 lam β hl hl' hb

#print axioms physical_coherent_flag_identity
#print axioms fixed_plane_coherent_upper
end PlatypusV2.PlaneActualUpper
