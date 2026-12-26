module
public import M4NativeOneSiteObjective
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-! Actual finite-horizon rotor recurrence over physically valid native
sector states. The concluding terminal inequality is explicit, and no
independence of intermediate sector labels is imposed. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open PlatypusV2.M4FiniteDesignPhase
open scoped BigOperators MatrixOrder ComplexOrder

structure NativePlaneState (k : ℕ) where
  mass : Finset (Fin k) → ℝ
  mass_nonneg : ∀ A, 0 ≤ mass A
  mass_total : ∑ A, mass A = 1
  σ : NativeSectorStates k
  σ_psd : ∀ A, (σ A).PosSemidef
  σ_trace : ∀ A, (σ A).trace = 1

noncomputable def NativePlaneState.value {k : ℕ} (s : NativePlaneState k) : ℝ :=
  nativeSectorObjective s.mass s.mass_nonneg s.σ s.σ_psd

noncomputable def NativePlaneState.active {k : ℕ} (s : NativePlaneState k) (j : Fin k) : ℝ :=
  nativeSiteActiveMass j s.mass

theorem NativePlaneState.active_nonneg {k : ℕ} (s : NativePlaneState k) (j : Fin k) :
    0 ≤ s.active j := by
  unfold NativePlaneState.active nativeSiteActiveMass
  exact Finset.sum_nonneg fun A _ => s.mass_nonneg A

theorem NativePlaneState.active_le_one {k : ℕ} (s : NativePlaneState k) (j : Fin k) :
    s.active j ≤ 1 := by
  unfold NativePlaneState.active nativeSiteActiveMass
  rw [← s.mass_total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun A _ _ => s.mass_nonneg A)

noncomputable def NativePlaneState.t {k : ℕ} (s : NativePlaneState k) (j : Fin k)
    (x : PhysicalSample) : ℝ :=
  nativeSiteTick j s.mass s.σ x

noncomputable def NativePlaneState.prob {k : ℕ} (s : NativePlaneState k) (j : Fin k)
    (x : PhysicalSample) : ℝ :=
  if s.active j=0 then sampleWeight x else sampleWeight x * s.t j x

noncomputable def NativePlaneState.advance {k : ℕ} (s : NativePlaneState k) (j : Fin k)
    (x : PhysicalSample) : NativePlaneState k :=
  if h : s.active j ≠ 0 ∧ 0 < s.t j x then
    { mass := nativeSiteNextMass j s.mass s.σ x (s.t j x)
      mass_nonneg := nativeSiteNextMass_nonneg j s.mass s.mass_nonneg s.σ x _ h.2.le
      mass_total := nativeSiteNextMass_normalized j s.mass s.mass_nonneg s.mass_total s.σ x h.2
      σ := nativeSiteNextBlocks j s.σ x
      σ_psd := fun A => (native_site_next_blocks_valid j s.σ x s.σ_psd s.σ_trace A).1
      σ_trace := fun A => (native_site_next_blocks_valid j s.σ x s.σ_psd s.σ_trace A).2 }
  else s

noncomputable def finitePlaneCost : ℝ := Real.log (3/2)-55/168

set_option maxHeartbeats 1500000 in
theorem NativePlaneState.one_step {k : ℕ} (s : NativePlaneState k) (j : Fin k) :
    (∀ x, 0 ≤ s.prob j x) ∧ (∑ x, s.prob j x=1) ∧
    (∀ A, (∑ x, s.prob j x*(s.advance j x).mass A)=s.mass A) ∧
    s.value ≤ finitePlaneCost*s.active j + ∑ x, s.prob j x*(s.advance j x).value := by
  by_cases hz : s.active j=0
  · simp only [NativePlaneState.prob, NativePlaneState.advance, hz, ne_eq, not_true_eq_false, false_and,
      dite_false, ite_true, sampleWeight_nonneg, sampleWeight_total, true_and, mul_zero, zero_add]
    simp_rw [← Finset.sum_mul, sampleWeight_total, one_mul]
    exact ⟨fun _ => trivial, fun _ => trivial, le_rfl⟩
  · have ha : 0 < s.active j := lt_of_le_of_ne (s.active_nonneg j) (Ne.symm hz)
    have H := native_one_site_objective_step j s.mass s.mass_nonneg s.mass_total s.σ
      s.σ_psd s.σ_trace ha
    dsimp only at H
    obtain ⟨hP,hP1,_,hMart,hValue⟩ := H
    have hprob (x : PhysicalSample) : s.prob j x = sampleWeight x*s.t j x := ite_eq_right hz
    have hM (x : PhysicalSample) (A : Finset (Fin k)) :
        s.prob j x*(s.advance j x).mass A =
          sampleWeight x*s.t j x*nativeSiteNextMass j s.mass s.σ x (s.t j x) A := by
      rw [hprob]
      unfold NativePlaneState.advance
      by_cases ht : 0 < s.t j x
      · rw [dite_eq_left ⟨hz,ht⟩]
      · have h0 := le_antisymm (le_of_not_gt ht)
          (nativeSiteTick_nonneg j s.mass s.mass_nonneg s.σ x)
        have H : ¬(s.active j ≠ 0 ∧ 0 < s.t j x) := fun h => ht h.2
        rw [dite_eq_right H]
        simp only [h0,mul_zero,zero_mul]
    have hV (x : PhysicalSample) :
        s.prob j x*(s.advance j x).value =
          sampleWeight x*s.t j x*nativeSectorObjective (nativeSiteNextMass j s.mass s.σ x (s.t j x))
            (nativeSiteNextMass_nonneg j s.mass s.mass_nonneg s.σ x _
              (nativeSiteTick_nonneg j s.mass s.mass_nonneg s.σ x))
            (nativeSiteNextBlocks j s.σ x)
            (fun A => (native_site_next_blocks_valid j s.σ x s.σ_psd s.σ_trace A).1) := by
      rw [hprob]
      unfold NativePlaneState.advance
      by_cases ht : 0 < s.t j x
      · rw [dite_eq_left ⟨hz,ht⟩]
        rfl
      · have h0 := le_antisymm (le_of_not_gt ht)
          (nativeSiteTick_nonneg j s.mass s.mass_nonneg s.σ x)
        have H : ¬(s.active j ≠ 0 ∧ 0 < s.t j x) := fun h => ht h.2
        rw [dite_eq_right H]
        -- Only the scalar coefficient vanishes; retain the unused proof arguments.
        have hW : sampleWeight x*s.t j x=0 := by rw [h0,mul_zero]
        simp only [hW,zero_mul]
    refine ⟨fun x => by rw [hprob]; exact hP x, ?_, fun A => ?_, ?_⟩
    · simpa only [hprob, NativePlaneState.t] using hP1
    · simpa only [hM, NativePlaneState.t] using hMart A
    · have hSum := Finset.sum_congr rfl (fun x (_ : x∈Finset.univ) => hV x)
      rw [hSum]
      simpa only [NativePlaneState.value, finitePlaneCost, NativePlaneState.active,
        NativePlaneState.t, mul_comm (Real.log (3/2)-55/168)] using hValue

theorem NativePlaneState.active_martingale {k : ℕ} (s : NativePlaneState k) (i j : Fin k) :
    (∑ x, s.prob j x*(s.advance j x).active i) = s.active i := by
  unfold NativePlaneState.active nativeSiteActiveMass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [(s.one_step j).2.2.1]

def NativePlaneState.reaches {k : ℕ} (P : NativePlaneState k → Prop) :
    List (Fin k) → NativePlaneState k → Prop
  | [], s => P s
  | j :: js, s => ∀ x, 0 < s.prob j x → reaches P js (s.advance j x)

noncomputable def NativePlaneState.marginalPotential {k : ℕ} (V : ℝ→ℝ)
    (s : NativePlaneState k) : ℝ := ∑ i, V (s.active i)

noncomputable def NativePlaneState.activeBudget {k : ℕ} (sites : List (Fin k))
    (s : NativePlaneState k) : ℝ := (sites.map s.active).sum

private theorem budget_martingale {k : ℕ} (sites : List (Fin k))
    (s : NativePlaneState k) (j : Fin k) :
    (∑ x, s.prob j x*(s.advance j x).activeBudget sites) = s.activeBudget sites := by
  induction sites with
  | nil => simp [NativePlaneState.activeBudget]
  | cons i is ih =>
    change (∑ x, s.prob j x*((s.advance j x).active i+(s.advance j x).activeBudget is)) =
      s.active i+s.activeBudget is
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, s.active_martingale i j, ih]

private theorem potential_supermartingale {k : ℕ} (V : ℝ→ℝ)
    (hV : ConcaveOn ℝ (Set.Icc 0 1) V) (s : NativePlaneState k) (j : Fin k) :
    (∑ x, s.prob j x*(s.advance j x).marginalPotential V) ≤ s.marginalPotential V := by
  unfold NativePlaneState.marginalPotential
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  have H := hV.le_map_sum (fun x _ => (s.one_step j).1 x) (s.one_step j).2.1
    (fun x _ => ⟨(s.advance j x).active_nonneg i, (s.advance j x).active_le_one i⟩)
  simpa only [smul_eq_mul, s.active_martingale i j] using H

/-- Sum of one-site entropy costs along any actual finite sequence.
Only positive-probability terminal states need the terminal marginal
estimate. At zero active mass the step is the identity. -/
theorem native_all_site_marginal_iteration {k : ℕ}
    (V : ℝ→ℝ) (hV : ConcaveOn ℝ (Set.Icc 0 1) V)
    (P : NativePlaneState k → Prop)
    (hTerminal : ∀ s, P s → s.value ≤ s.marginalPotential V)
    (sites : List (Fin k)) (s : NativePlaneState k) (hReach : s.reaches P sites) :
    s.value ≤ s.marginalPotential V + finitePlaneCost*s.activeBudget sites := by
  induction sites generalizing s with
  | nil =>
    have H := hTerminal s hReach
    simpa [NativePlaneState.activeBudget] using H
  | cons j js ih =>
    have hPoint (x : PhysicalSample) :
        s.prob j x*(s.advance j x).value ≤
          s.prob j x*((s.advance j x).marginalPotential V +
            finitePlaneCost*(s.advance j x).activeBudget js) := by
      by_cases h : s.prob j x=0
      · simp [h]
      have hp := lt_of_le_of_ne ((s.one_step j).1 x) (Ne.symm h)
      exact mul_le_mul_of_nonneg_left (ih (s.advance j x) (hReach x hp)) hp.le
    have hS := Finset.sum_le_sum (fun x (_ : x∈Finset.univ) => hPoint x)
    simp_rw [mul_add, mul_left_comm _ finitePlaneCost] at hS
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, budget_martingale js s j] at hS
    have hQ := potential_supermartingale V hV s j
    have hStep := (s.one_step j).2.2.2
    change _ ≤ s.marginalPotential V + finitePlaneCost*(s.active j+s.activeBudget js)
    linarith

#print axioms NativePlaneState.one_step
#print axioms NativePlaneState.active_martingale
#print axioms native_all_site_marginal_iteration
end PlatypusV2.M4HalfDamping
