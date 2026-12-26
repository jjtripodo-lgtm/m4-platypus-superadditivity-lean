module
public import PlatypusV2.M4NativeReceiverEntropy
public import PlatypusV2.M4DiagonalEntropy

@[expose] public section

namespace PlatypusV2.M4HalfDamping
open Matrix
open PlatypusV2.M4Logdet
open scoped BigOperators MatrixOrder ComplexOrder

theorem native_pinched_receiver_psd {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ)
    (hρ : ρ.PosSemidef) : (m4NativeReceiver (pinchSectorInput ρ)).PosSemidef := by
  rw [native_receiver_sector_pinch_diagonal]
  exact Matrix.posSemidef_diagonal_iff.mpr (fun i => (native_receiver_psd ρ hρ).diag_nonneg)

theorem native_pinched_environment_psd {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ)
    (hρ : ρ.PosSemidef) : (m4NativeEnvironment (pinchSectorInput ρ)).PosSemidef := by
  rw [native_environment_sector_pinch]
  exact native_environment_psd ρ hρ

private theorem spectral_entropy_congr {D : Type*} [Fintype D] [DecidableEq D]
    (A B : Matrix D D ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) (h : A=B) :
    spectralEntropy A hA = spectralEntropy B hB := by subst B; rfl

set_option maxHeartbeats 1600000 in
/-- Exact pinched physical receiver von Neumann entropy: sector Shannon
entropy plus the known linear reset contribution. -/
theorem native_pinched_receiver_entropy_exact {k : ℕ}
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) (hρ : ρ.PosSemidef) :
    let m (A : Finset (Fin k)) := (inputSectorMass ρ A).re
    spectralEntropy (m4NativeReceiver (pinchSectorInput ρ)) (native_pinched_receiver_psd ρ hρ) =
      (∑ A, Real.negMulLog (m A)) + ∑ A, m A * ((numResets A : ℝ)*Real.log 3) := by
  let d (b : InputWords k) := (m4NativeReceiver ρ b b).re
  have hd (b : InputWords k) : 0 ≤ d b := ((native_receiver_psd ρ hρ).diag_nonneg (i := b)).1
  have hDiag : m4NativeReceiver (pinchSectorInput ρ) = Matrix.diagonal (fun b => (d b : ℂ)) := by
    rw [native_receiver_sector_pinch_diagonal]
    congr 1
    funext b
    apply Complex.ext
    · simp [d]
    · simpa only [Complex.ofReal_im, Complex.zero_im] using
        ((native_receiver_psd ρ hρ).diag_nonneg (i := b)).2.symm
  have hP : (Matrix.diagonal (fun b => (d b : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun b => by simpa using hd b)
  rw [spectral_entropy_congr _ _ _ hP hDiag, spectralEntropy_of_diagonal d hd]
  have hDr (b : InputWords k) :
      d b = (inputSectorMass ρ (receiverMask b)).re * receiverResetWeight b := by
    unfold d
    rw [native_receiver_diagonal_sector_law, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  simp_rw [hDr]
  exact sector_receiver_shannon_entropy (k := k) (fun A => (inputSectorMass ρ A).re)

set_option maxHeartbeats 1600000 in
/-- Activation pinching cannot reduce the actual coherent information of M4
in any block: the complementary matrix is unchanged, while the receiver
undergoes complete dephasing, proved via unistochastic Jensen. -/
theorem native_coherent_info_le_pinched {k : ℕ}
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) (hρ : ρ.PosSemidef) :
    spectralEntropy (m4NativeReceiver ρ) (native_receiver_psd ρ hρ) -
      spectralEntropy (m4NativeEnvironment ρ) (native_environment_psd ρ hρ) ≤
    spectralEntropy (m4NativeReceiver (pinchSectorInput ρ)) (native_pinched_receiver_psd ρ hρ) -
      spectralEntropy (m4NativeEnvironment (pinchSectorInput ρ))
        (native_pinched_environment_psd ρ hρ) := by
  rw [spectral_entropy_congr _ _ _ (native_environment_psd ρ hρ)
    (native_environment_sector_pinch ρ)]
  have H := entropy_le_diagonal_shannon (m4NativeReceiver ρ) (native_receiver_psd ρ hρ)
  let m (A : Finset (Fin k)) := (inputSectorMass ρ A).re
  have hShannon := sector_receiver_shannon_entropy m
  have hD (b : InputWords k) :
      (m4NativeReceiver ρ b b).re = m (receiverMask b) * receiverResetWeight b := by
    rw [native_receiver_diagonal_sector_law, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  simp_rw [hD] at H
  rw [hShannon, ← native_pinched_receiver_entropy_exact ρ hρ] at H
  exact sub_le_sub_right H _

#print axioms native_pinched_receiver_entropy_exact
#print axioms native_coherent_info_le_pinched
end PlatypusV2.M4HalfDamping
