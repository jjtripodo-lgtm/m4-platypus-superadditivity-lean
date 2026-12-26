module
public import FourUseFlatEnvRotation
public import FourUseNativePlaneEnv
public import M4NativeFlatPlaneTerminal

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
namespace PlatypusV2.FourUse
open PlatypusV2.M4HalfDamping PlatypusV2.PlanePhysicalFlags

noncomputable def nativePlaneRotatedInput {k : ℕ} (s : NativePlaneState k)
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) : Matrix (InputWords k) (InputWords k) ℂ :=
  nativeFlatInputProduct U * sectorMixture s.mass s.σ * (nativeFlatInputProduct U)ᴴ

/-- The native terminal bound from the literal rotated-input support and
compressed entries.  Complement covariance and output entropy equivalence
are derived, not supplied as hypotheses. -/
theorem native_terminal_from_rotated_plane_input {k : ℕ} (s : NativePlaneState k)
    (σ : ∀ z, Matrix (PlaneSector k z) (PlaneSector k z) ℂ)
    (hσ : ∀ z, (σ z).PosSemidef) (ht : ∀ z, planeMassOf s z ≠ 0 → (σ z).trace = 1)
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ)
    (hU : ∀ i, U i * (U i)ᴴ = 1) (hU' : ∀ i, (U i)ᴴ * U i = 1)
    (hin : ∀ a b, nativePlaneRotatedInput s U (m4CanonicalInputWord a) (m4CanonicalInputWord b) =
      planeInput (planeMassOf s) σ a b)
    (hout : ∀ a b, (a ∉ Set.range (@m4CanonicalInputWord k) ∨ b ∉ Set.range (@m4CanonicalInputWord k)) →
      nativePlaneRotatedInput s U a b = 0) :
    s.value ≤ ∑ i, PlatypusV2.M4AlignedScalar.alignedValue (s.active i) := by
  apply native_terminal_from_flat_plane_conjugate s σ hσ ht m4CanonicalEnvWord
    (nativeFlatEnvProduct U) (nativeFlatEnvProduct_conjTranspose_mul U hU')
  have hnat : m4NativeEnvironment (nativePlaneRotatedInput s U) =
      nativeFlatEnvProduct U * m4NativeEnvironment (sectorMixture s.mass s.σ) *
        (nativeFlatEnvProduct U)ᴴ :=
    m4NativeEnvironment_product_rotation U hU _
  apply Matrix.ext
  intro e f
  have h := m4CanonicalPlane_tensorEnv (nativePlaneRotatedInput s U)
    (planeInput (planeMassOf s) σ) hin hout e f
  rw [hnat] at h
  exact h.symm

#print axioms PlatypusV2.FourUse.native_terminal_from_rotated_plane_input
end PlatypusV2.FourUse
