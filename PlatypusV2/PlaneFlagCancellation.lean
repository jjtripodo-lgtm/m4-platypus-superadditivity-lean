module
public import PlatypusV2.PlaneJoinedJensen
public import PlatypusV2.PlaneClassicalProduct

@[expose] public section
open BigOperators
namespace PlatypusV2.PlaneFlagCancellation
open PlaneFlagMass PlanePosterior PlaneEntropyChain PlaneClassicalProduct PlaneSectorDensity
open PlaneJoinedJensen PlaneFlagJoin HeterogeneousPlatypus PlanePhysicalFlags
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem kernel_entropy_by_idle (lam : I → ℝ) (z : I → Bool) :
    shannon (kernel lam z) =
      ∑ i, if z i then 0 else Real.binEntropy (lam i) := by
  change shannon (compound (fun i => localWeight (lam i) (z i))) = _
  rw [shannon_compound _ (fun i => local_normalizes _ _)]
  apply Finset.sum_congr rfl
  intro i _
  cases h : z i <;> simp [shannon,localWeight,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

theorem flag_probability_normalizes (m : (I → Bool) → ℝ) (lam : I → ℝ)
    (hm1 : ∑ z, m z=1) : (∑ y, q m lam (fun z => z) y) = 1 := by
  unfold q joint
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,kernel_normalizes,mul_one]
  exact hm1

theorem classical_flag_chain (m : (I → Bool) → ℝ) (lam : I → ℝ)
    (hm : ∀ z, 0 ≤ m z) (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1) :
    shannon m + (∑ z, m z * shannon (kernel lam z)) -
      shannon (q m lam (fun z => z)) =
      ∑ y, q m lam (fun z => z) y *
         shannon (fun z => joint m lam (fun z => z) z y / q m lam (fun z => z) y) := by
  have hj z y : 0 ≤ joint m lam (fun z => z) z y :=
    mul_nonneg (hm z) (kernel_nonneg hl hl' z y)
  have h := swap_flag_costs (joint m lam (fun z => z)) hj
  dsimp only at h
  have hrow z : (∑ y, joint m lam (fun z => z) z y) = m z := by
    unfold joint
    rw [←Finset.mul_sum,kernel_normalizes,mul_one]
  simp_rw [hrow] at h
  have heq z : m z * shannon (fun y => joint m lam (fun z => z) z y / m z) =
      m z * shannon (kernel lam z) := by
    by_cases hz : m z=0
    · simp [hz]
    · simp [joint,hz,mul_div_cancel_left₀]
  simp_rw [heq] at h
  exact h

theorem idle_weight_linear (m : (I → Bool) → ℝ) (v : I → ℝ) :
    (∑ z, m z * ∑ i, if z i then 0 else v i) =
      ∑ i, inactive m (fun z => z) i * v i := by
  simp_rw [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [inactive,Finset.sum_mul,ite_mul,zero_mul]

theorem posterior_event_mass (m : (I → Bool) → ℝ) (lam : I → ℝ)
    (hm : ∀ z, 0 ≤ m z) (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1)
    (i : I) (y : I → Bool) :
    q m lam (fun z => z) y * alpha m lam (fun z => z) i y = num m lam (fun z => z) i y := by
  unfold alpha
  by_cases hq : q m lam (fun z => z) y = 0
  · have hb := posterior_bounds m lam (fun z => z) hm hl hl' i y
    have h0 : num m lam (fun z => z) i y=0 := le_antisymm (hb.2.trans_eq hq) hb.1
    simp [h0,hq]
  · field_simp

theorem expected_inside_inactive (m : (I → Bool) → ℝ) (lam : I → ℝ)
    (hm : ∀ z, 0 ≤ m z) (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1)
    (v : I → ℝ) :
    (∑ y, q m lam (fun z => z) y * ∑ i : ActiveSite y,
      alpha m lam (fun z => z) i.1 y * v i.1) = ∑ i, lam i*inactive m (fun z => z) i*v i := by
  have hs (y : I → Bool) :
      q m lam (fun z => z) y * (∑ i : ActiveSite y, alpha m lam (fun z => z) i.1 y*v i.1) =
        ∑ i, num m lam (fun z => z) i y*v i := by
    rw [Finset.mul_sum]
    simp_rw [←mul_assoc,posterior_event_mass m lam hm hl hl']
    rw [← Finset.sum_subtype (p := fun i : I => y i=true)
      (Finset.univ.filter (fun i : I => y i=true)) (fun i => Finset.mem_filter_univ i)
      (fun i => num m lam (fun z => z) i y*v i)]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases hy : y i <;> simp [hy,num]
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul]
  unfold num
  rw [Finset.sum_comm]
  rw [joint_inactive_inside]

theorem expected_outside (m : (I → Bool) → ℝ) (lam : I → ℝ) (hm1 : ∑ z, m z=1)
    (v : I → ℝ) :
    (∑ y, q m lam (fun z => z) y * ∑ i : PlaneFlagIndex.OutsideSite y, v i.1) =
      ∑ i, (1-lam i)*inactive m (fun z => z) i*v i := by
  have hs (y : I → Bool) : (∑ i : PlaneFlagIndex.OutsideSite y, v i.1) =
      ∑ i, if y i then 0 else v i := by
    rw [← Finset.sum_subtype (p := fun i : I => y i=false)
      (Finset.univ.filter (fun i : I => y i=false)) (fun i => Finset.mem_filter_univ i) v]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases hy : y i <;> simp
  simp_rw [hs,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hout : (∑ y, if y i then 0 else q m lam (fun z => z) y) =
      (1-lam i)*inactive m (fun z => z) i := by
    have hin : (∑ y, if y i then q m lam (fun z => z) y else 0) =
        1-(1-lam i)*inactive m (fun z => z) i := by
      have he (y : I → Bool) :
          (if y i then q m lam (fun z => z) y else 0) =
          ∑ z, if y i then joint m lam (fun z => z) z y else 0 := by
        cases hy : y i <;> simp [q]
      simp_rw [he]
      rw [Finset.sum_comm,joint_inside m hm1]
    have hpartition (y : I → Bool) :
        (if y i then 0 else q m lam (fun z => z) y) +
          (if y i then q m lam (fun z => z) y else 0) = q m lam (fun z => z) y := by
      cases hy : y i <;> simp
    have h := congrArg (fun f : (I → Bool) → ℝ => ∑ y, f y) (funext hpartition)
    simp only [Finset.sum_add_distrib,hin,flag_probability_normalizes m lam hm1] at h
    linarith only [h]
  rw [←hout,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  cases hy : y i <;> simp

#print axioms classical_flag_chain
#print axioms expected_inside_inactive
#print axioms expected_outside
end PlatypusV2.PlaneFlagCancellation
