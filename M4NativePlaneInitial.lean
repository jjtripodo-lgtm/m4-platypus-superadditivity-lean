module
public import M4NativePlaneIteration
public import PlatypusV2.M4NativeInputBlocks

@[expose] public section

/-! Any normalized physical native input starts the actual finite
random-plane recurrence at its canonical normalized pinched sector state. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open PlatypusV2.M4Logdet PlatypusV2.M4FiniteDesignPhase
open scoped BigOperators MatrixOrder ComplexOrder

noncomputable def nativeInitialPlaneState {k : ℕ}
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace=1) :
    NativePlaneState k where
  mass := realSectorMass ρ
  mass_nonneg A := (normalizedInputSector_properties ρ hρ A).1
  mass_total := (realSectorMass_total ρ).trans (by rw [ht, Complex.one_re])
  σ := normalizedInputSector ρ
  σ_psd A := (normalizedInputSector_properties ρ hρ A).2.1
  σ_trace A := (normalizedInputSector_properties ρ hρ A).2.2.1

private theorem same_spectral_entropy {D : Type*} [Fintype D] [DecidableEq D]
    (U V : Matrix D D ℂ) (hU : U.PosSemidef) (hV : V.PosSemidef) (heq : U=V) :
    spectralEntropy U hU = spectralEntropy V hV := by subst V; rfl

/-- Initial original physical coherent information is bounded by its actual
native sector objective; no pinching or spectrum comparison is a premise. -/
theorem native_actual_input_le_plane_initial {k : ℕ}
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace=1) :
    spectralEntropy (m4NativeReceiver ρ) (native_receiver_psd ρ hρ) -
        spectralEntropy (m4NativeEnvironment ρ) (native_environment_psd ρ hρ) ≤
      (nativeInitialPlaneState ρ hρ ht).value := by
  have H := native_coherent_info_le_pinched ρ hρ
  have hR := native_pinched_receiver_entropy_exact ρ hρ
  let s := nativeInitialPlaneState ρ hρ ht
  have hE : m4NativeEnvironment (pinchSectorInput ρ) =
      m4NativeEnvironment (sectorMixture s.mass s.σ) :=
    congrArg m4NativeEnvironment (pinchSectorInput_as_normalized_mixture ρ hρ)
  change _ ≤ s.value
  unfold NativePlaneState.value nativeSectorObjective
  rw [hR, same_spectral_entropy _ _ _ _ hE] at H
  exact H

#print axioms native_actual_input_le_plane_initial
end PlatypusV2.M4HalfDamping
