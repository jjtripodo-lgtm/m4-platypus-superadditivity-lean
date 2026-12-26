module
public import FourUseNativeInputUnitary
public import FourUseNativeUnitaryChoice
public import FourUseNativeTerminalRotation
public import M4NativeCanonicalBlocks
public import M4HalfDampingComplexWitness

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
namespace PlatypusV2.M4HalfDamping
open PlatypusV2.FourUse PlatypusV2.M4Logdet PlatypusV2.M4AlignedScalar

theorem native_all_planes_terminal {k : ℕ} (s : NativePlaneState k) (hs : s.hasAllPlanes) :
    s.value ≤ ∑ i, alignedValue (s.active i) := by
  obtain ⟨C, U, hC, hU, hU', hrow⟩ := native_all_planes_choose_sample_rotation s hs
  refine native_terminal_from_rotated_plane_input s (canonicalRotatedBlocks s U)
    (canonicalRotatedBlocks_psd s U) ?_ U hU hU' ?_ ?_
  · intro z hz
    have hm : 0 < planeMassOf s z := lt_of_le_of_ne (s.mass_nonneg _) (Ne.symm hz)
    rw [canonicalRotatedBlocks_trace_eq_full s C hC U hrow z hm]
    exact (rotated_sector_columns_trace U hU' _ _).trans (s.σ_trace _)
  · exact canonicalRotatedBlocks_hin s U
  · exact rotated_native_mixture_zero_outside_canonical s C hC U hrow

theorem actual_native_M4_all_use_upper {k : ℕ} (hk : 0 < k)
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    spectralEntropy (m4NativeReceiver ρ) (native_receiver_psd ρ hρ) -
      spectralEntropy (m4NativeEnvironment ρ) (native_environment_psd ρ hρ) <
        (k : ℝ) * (6005/10000 : ℝ) * Real.log 2 :=
  native_finite_design_upper_from_terminal hk native_all_planes_terminal ρ hρ htr

theorem actual_M4_half_damping_coherent_gap {k : ℕ} (hk : 0 < k)
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (34/10000 : ℝ) * Real.log 2 <
      (spectralEntropy (actualJointComplexReceiver actualJointComplexInput) joint_complex_receiver_psd -
       spectralEntropy (actualJointComplexEnvironment actualJointComplexInput) joint_complex_environment_psd) -
      (spectralEntropy (m4NativeReceiver ρ) (native_receiver_psd ρ hρ) -
       spectralEntropy (m4NativeEnvironment ρ) (native_environment_psd ρ hρ)) / (k : ℝ) := by
  have hb := actual_native_M4_all_use_upper hk ρ hρ htr
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hs := (div_lt_iff₀ hkR).mpr (show _ < ((6005/10000 : ℝ) * Real.log 2) * (k : ℝ) by
    convert hb using 1; ring)
  linarith only [hs, actual_joint_complex_coherent_gt]

#print axioms PlatypusV2.M4HalfDamping.native_all_planes_terminal
#print axioms PlatypusV2.M4HalfDamping.actual_native_M4_all_use_upper
#print axioms PlatypusV2.M4HalfDamping.actual_M4_half_damping_coherent_gap
end PlatypusV2.M4HalfDamping
