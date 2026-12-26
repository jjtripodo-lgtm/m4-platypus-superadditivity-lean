module
public import M4NativePlaneIteration
public import M4NativeLocalSupport

@[expose] public section

/-! Actual finite filtration: every surviving native sector is jointly
supported in dynamically selected local planes, with one plane per site
shared across all active sectors of that branch. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open PlatypusV2.M4Logdet PlatypusV2.M4FiniteDesignPhase
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

def NativePlaneState.tracks {k : ℕ} (s : NativePlaneState k) (done : Finset (Fin k))
    (C : Fin k → PhysicalSample) : Prop :=
  ∀ A : Finset (Fin k), 0 < s.mass A → ∀ i ∈ done, i∈A → nativePosteriorTest A (s.σ A) i (C i)

def NativePlaneState.hasAllPlanes {k : ℕ} (s : NativePlaneState k) : Prop :=
  ∃ C : Fin k → PhysicalSample, s.tracks Finset.univ C

private theorem mass_zero_at_idle {k : ℕ} (s : NativePlaneState k) (j : Fin k)
    (hz : s.active j=0) (A : Finset (Fin k)) (hj : j∈A) : s.mass A=0 := by
  have hsum : (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin k) => j∈B), s.mass B)=0 := hz
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun B _ => s.mass_nonneg B)).mp hsum A
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)

set_option maxHeartbeats 1700000 in
theorem NativePlaneState.tracks_advance {k : ℕ} (s : NativePlaneState k)
    (done : Finset (Fin k)) (C : Fin k → PhysicalSample) (hC : s.tracks done C)
    (j : Fin k) (hj : j∉done) (x : PhysicalSample) (hp : 0 < s.prob j x) :
    (s.advance j x).tracks (insert j done) (Function.update C j x) := by
  by_cases ha : s.active j=0
  · have hS : s.advance j x=s := by simp [NativePlaneState.advance,ha]
    rw [hS]
    intro A hm i hIn hiA
    rcases Finset.mem_insert.mp hIn with hNew | hOld
    · subst i
      exact (not_lt_of_ge (mass_zero_at_idle s j ha A hiA).le hm).elim
    · have hij : i≠j := fun h => hj (h ▸ hOld)
      rw [Function.update_of_ne hij]
      exact hC A hm i hOld hiA
  · have hP : 0 < sampleWeight x*s.t j x := by simpa [NativePlaneState.prob,ha] using hp
    have ht : 0 < s.t j x := (mul_pos_iff.mp hP).resolve_right
      (fun H => (not_lt_of_ge (sampleWeight_nonneg x)) H.1) |>.2
    have hTrue : s.active j ≠ 0 ∧ 0 < s.t j x := ⟨ha,ht⟩
    intro A hM i hIn hiA
    have hOldMass : 0 < s.mass A := by
      by_contra h
      have h0 : s.mass A=0 := le_antisymm (le_of_not_gt h) (s.mass_nonneg A)
      unfold NativePlaneState.advance at hM
      rw [dite_eq_left hTrue] at hM
      simp only [nativeSiteNextMass, h0, zero_mul, zero_div, lt_self_iff_false] at hM
    by_cases hJA : j∈A
    · have hZ : nativeSiteZ j s.σ x A ≠ 0 := by
        intro h0
        unfold NativePlaneState.advance at hM
        rw [dite_eq_left hTrue] at hM
        simp only [nativeSiteNextMass, hJA, ite_true, h0, mul_zero, zero_div, lt_self_iff_false] at hM
      have hz : (actualActiveFiltered j A hJA x (s.σ A)).trace.re ≠ 0 := by
        rw [actual_active_filtered_trace j A hJA x _ (s.σ_psd A)]
        exact hZ
      have hBlk : (s.advance j x).σ A = actualActivePosterior j A hJA x (s.σ A) := by
        unfold NativePlaneState.advance
        rw [dite_eq_left hTrue]
        exact dite_eq_left hJA
      rw [hBlk]
      rcases Finset.mem_insert.mp hIn with hNew | hOld
      · subst i
        rw [Function.update_self]
        exact native_active_posterior_support_selected j A hJA x _ hz
      · have hij : i≠j := fun h => hj (h ▸ hOld)
        rw [Function.update_of_ne hij]
        exact native_active_posterior_support_other i j hij A hJA x (C i) _ hz
          (hC A hOldMass i hOld hiA)
    · have hBlk : (s.advance j x).σ A = s.σ A := by
        unfold NativePlaneState.advance
        rw [dite_eq_left hTrue]
        exact dite_eq_right hJA
      rw [hBlk]
      rcases Finset.mem_insert.mp hIn with hNew | hOld
      · subst i
        exact (hJA hiA).elim
      · have hij : i≠j := fun h => hj (h ▸ hOld)
        rw [Function.update_of_ne hij]
        exact hC A hOldMass i hOld hiA

/-- Process any list of distinct sites covering the remainder. Every
positive-probability terminal native state has one shared physical plane at
each site, not a plane allowed to depend on the sector label. -/
theorem native_site_filtration_support {k : ℕ} (sites : List (Fin k))
    (s : NativePlaneState k) (done : Finset (Fin k)) (C : Fin k → PhysicalSample)
    (hC : s.tracks done C) (hn : sites.Nodup)
    (hDis : ∀ i∈sites, i∉done) (hCov : ∀ i, i∈done ∨ i∈sites) :
    s.reaches NativePlaneState.hasAllPlanes sites := by
  induction sites generalizing s done C with
  | nil =>
    change s.hasAllPlanes
    have H : done=Finset.univ := by
      ext i
      have hi : i∈done := (hCov i).resolve_right (List.not_mem_nil)
      simp [hi]
    exact ⟨C,H ▸ hC⟩
  | cons j js ih =>
    intro x hx
    have hj : j∉done := hDis j (List.mem_cons_self)
    have hs := s.tracks_advance done C hC j hj x hx
    rw [List.nodup_cons] at hn
    apply ih (s.advance j x) (insert j done) (Function.update C j x) hs hn.2
    · intro i hi
      rw [Finset.mem_insert]
      exact fun hh => hh.elim (fun h => hn.1 (h ▸ hi)) (hDis i (List.mem_cons_of_mem _ hi))
    · intro i
      rcases hCov i with hOld | hList
      · exact Or.inl (Finset.mem_insert_of_mem hOld)
      · rcases List.mem_cons.mp hList with hHead | hTail
        · exact Or.inl (Finset.mem_insert.mpr (Or.inl hHead))
        · exact Or.inr hTail

theorem native_all_sites_physical_filtration {k : ℕ} (s : NativePlaneState k) :
    s.reaches NativePlaneState.hasAllPlanes (Finset.univ.toList : List (Fin k)) := by
  let C (i : Fin k) : PhysicalSample := (0,0,0,0)
  apply native_site_filtration_support _ s ∅ C
  · intro A hm i hi
    exact (Finset.notMem_empty i hi).elim
  · exact Finset.nodup_toList _
  · simp
  · simp

#print axioms NativePlaneState.tracks_advance
#print axioms native_all_sites_physical_filtration
end PlatypusV2.M4HalfDamping
