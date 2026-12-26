module
public import M4NativeCanonicalEffectRotation
public import M4NativeUpperAssembly
public import PlatypusV2.M4ArbitraryEffectOneSite

@[expose] public section

/-! Reuse the exact canonical successor state of the original native M4
instrument after rotating just the newly sampled physical site. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Kronecker
open PlatypusV2.M4Logdet PlatypusV2.M4FiniteDesignPhase PlatypusV2.M4ProjectiveEffectLaw

noncomputable def nativeCalibratedState {k : ℕ} (s : NativePlaneState k) (j : Fin k)
    (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U*Uᴴ=1) (hU' : Uᴴ*U=1) : NativePlaneState k where
  mass := s.mass
  mass_nonneg := s.mass_nonneg
  mass_total := s.mass_total
  σ := nativeOneSiteRotate s.σ j U
  σ_psd A := (native_one_site_rotation_valid s.σ j U hU hU' A (s.σ_psd A)).1
  σ_trace A := (native_one_site_rotation_valid s.σ j U hU hU' A (s.σ_psd A)).2.trans (s.σ_trace A)

private theorem canonical_weight_pos : 0 < sampleWeight (0,0,0,0) := by
  norm_num [sampleWeight, radialWeight, PlatypusV2.M4FiniteDesign.nodes,
    PlatypusV2.M4FiniteDesign.weights]

noncomputable def nativePlaneLikelihood {k : ℕ} (s : NativePlaneState k) (j : Fin k)
    (v : Fin 3 → ℂ) : ℝ :=
  activeTrace (nativeSitePacked j s.mass s.σ)
    (planeEffect v ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)) / s.active j

set_option maxHeartbeats 850000 in
theorem nativeCalibratedState_tick {k : ℕ} (s : NativePlaneState k) (j : Fin k)
    (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U*Uᴴ=1) (hU' : Uᴴ*U=1)
    (v : Fin 3 → ℂ) (hrow : ∀ a, U 2 a=star (v a)) :
    (nativeCalibratedState s j U hU hU').t j (0,0,0,0) = nativePlaneLikelihood s j v := by
  let r := nativeCalibratedState s j U hU hU'
  let D : Matrix (OtherWords j) (OtherWords j) ℂ := 1
  change activeTrace (nativeSitePacked j s.mass r.σ)
      (nativeSiteEffect j (0,0,0,0)) / s.active j =
    activeTrace (nativeSitePacked j s.mass s.σ) (planeEffect v ⊗ₖ D) / s.active j
  apply congrArg (fun x : ℝ => x / s.active j)
  have hM (A : Finset (Fin k)) : 0 ≤ (if j∈A then s.mass A else 0) := by
    split
    · exact s.mass_nonneg A
    · exact le_rfl
  unfold nativeSitePacked
  rw [packed_activeTrace _ _ hM, packed_activeTrace _ _ hM]
  apply Finset.sum_congr rfl
  intro A _
  rw [show activeTrace (nativeSectorColumns j A (r.σ A)) (nativeSiteEffect j (0,0,0,0)) =
      nativeSiteZ j (nativeOneSiteRotate s.σ j U) (0,0,0,0) A from rfl,
    nativeSiteZ_rotate_to_canonical s.σ j U hU hU' v hrow A (s.σ_psd A)]

noncomputable def nativeCalibratedBranch {k : ℕ} (s : NativePlaneState k) (j : Fin k)
    (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U*Uᴴ=1) (hU' : Uᴴ*U=1) : NativePlaneState k :=
  if s.active j = 0 then s else (nativeCalibratedState s j U hU hU').advance j (0,0,0,0)

theorem nativeCalibratedBranch_tracks {k : ℕ} (s : NativePlaneState k) (j : Fin k)
    (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U*Uᴴ=1) (hU' : Uᴴ*U=1)
    (v : Fin 3 → ℂ) (hrow : ∀ a, U 2 a=star (v a))
    (done : Finset (Fin k)) (hj : j∉done)
    (hs : s.tracks done (fun _ => (0,0,0,0)))
    (ht : s.active j≠0 → 0<nativePlaneLikelihood s j v) :
    (nativeCalibratedBranch s j U hU hU').tracks (insert j done) (fun _ => (0,0,0,0)) := by
  unfold nativeCalibratedBranch
  by_cases hz : s.active j=0
  · rw [ite_eq_left hz]
    intro A hA i hi hiA
    rcases Finset.mem_insert.mp hi with hji | hOld
    · subst i
      have H : (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin k) => j∈B), s.mass B)=0 := hz
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun B _ => s.mass_nonneg B)).mp H A
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiA⟩)
      exact (ne_of_gt hA hzero).elim
    · exact hs A hA i hOld hiA
  · rw [ite_eq_right hz]
    let r := nativeCalibratedState s j U hU hU'
    let C (i : Fin k) : PhysicalSample := (0,0,0,0)
    have hC : r.tracks done C := by
      intro A hA i hi hiA
      have hij : i≠j := fun h => hj (h ▸ hi)
      exact native_one_site_rotation_preserves_other s.σ i j hij U _ A (hs A hA i hi hiA)
    have hp : 0<r.prob j (0,0,0,0) := by
      unfold NativePlaneState.prob
      rw [ite_eq_right (show r.active j≠0 from hz)]
      exact mul_pos canonical_weight_pos ((nativeCalibratedState_tick s j U hU hU' v hrow).symm ▸ ht hz)
    have H := NativePlaneState.tracks_advance r done C hC j hj (0,0,0,0) hp
    have hSame : Function.update C j (0,0,0,0)=C := by
      funext i
      by_cases hi : i=j <;> simp [hi,C]
    rw [hSame] at H
    exact H

#print axioms nativeCalibratedState_tick
#print axioms nativeCalibratedBranch_tracks
end PlatypusV2.M4HalfDamping
