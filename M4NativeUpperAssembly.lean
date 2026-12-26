module
public import M4NativePlaneFiltration
public import M4NativePlaneInitial
public import PlatypusV2.M4AlignedScalar

@[expose] public section

/-! Kernel-checked all-site assembly; the one remaining terminal plane
comparison is deliberately stated as an explicit theorem argument. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open PlatypusV2.M4Logdet PlatypusV2.M4AlignedScalar
open scoped BigOperators MatrixOrder ComplexOrder

theorem whole_site_active_budget {k : ℕ} (s : NativePlaneState k) :
    s.activeBudget (Finset.univ.toList : List (Fin k)) = ∑ i, s.active i := by
  unfold NativePlaneState.activeBudget
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- All finite processing, native matrix identities, endpoint costs and
spectra are proved in the kernel. The only supplied bound is the terminal
fixed-plane marginal comparison on states that actually have shared planes. -/
theorem native_finite_design_upper_from_terminal {k : ℕ} (hk : 0<k)
    (hTerminal : ∀ s : NativePlaneState k, s.hasAllPlanes →
      s.value ≤ ∑ i, alignedValue (s.active i))
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace=1) :
    spectralEntropy (m4NativeReceiver ρ) (native_receiver_psd ρ hρ) -
      spectralEntropy (m4NativeEnvironment ρ) (native_environment_psd ρ hρ) <
        (k:ℝ)*(6005/10000:ℝ)*Real.log 2 := by
  let s := nativeInitialPlaneState ρ hρ htr
  have H := native_all_site_marginal_iteration alignedValue alignedValue_concave
    (fun s : NativePlaneState k => s.hasAllPlanes) hTerminal
    (Finset.univ.toList : List (Fin k)) s (native_all_sites_physical_filtration s)
  rw [whole_site_active_budget] at H
  unfold NativePlaneState.marginalPotential at H
  have hSum : (∑ i, alignedValue (s.active i)) + finitePlaneCost * ∑ i, s.active i =
      ∑ i, (alignedValue (s.active i)+planeCost*s.active i) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, finitePlaneCost, planeCost]
  rw [hSum] at H
  let c : ℝ := (6005/10000:ℝ)*Real.log 2
  have hin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  have hStrict : (∑ i, (alignedValue (s.active i)+planeCost*s.active i)) < ∑ _ : Fin k, c :=
    Finset.sum_lt_sum_of_nonempty hin
      (fun i _ => aligned_plus_planeCost_nats_lt ⟨s.active_nonneg i,s.active_le_one i⟩)
  have hOut := (native_actual_input_le_plane_initial ρ hρ htr).trans_lt (H.trans_lt hStrict)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c, ← mul_assoc] using hOut

#print axioms native_finite_design_upper_from_terminal
end PlatypusV2.M4HalfDamping
