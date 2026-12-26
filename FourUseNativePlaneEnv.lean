module
public import PlatypusV2.M4NativeSectors
public import PlatypusV2.PlanePhysicalFlags
public import Mathlib.Tactic.FinCases

@[expose] public section

open scoped Matrix BigOperators
namespace PlatypusV2.FourUse
open PlatypusV2.M4HalfDamping PlatypusV2.PlanePhysicalFlags

def m4CanonicalPlaneEnv : Bool ⊕ Unit → Fin 3
  | Sum.inl false => 0
  | Sum.inl true => 1
  | Sum.inr _ => 2

def m4CanonicalPlaneInput : Unit ⊕ Bool → Fin 4
  | Sum.inl _ => 0
  | Sum.inr false => 1
  | Sum.inr true => 2

noncomputable def m4CanonicalPlaneReset (_ : Bool ⊕ Unit) : ℂ := resetAmp0

theorem m4CanonicalPlane_localEnv (a a' : Unit ⊕ Bool) (e f : Bool ⊕ Unit) :
    localEnv m4CanonicalPlaneReset e f a a' =
      (m4EnvKernel (m4CanonicalPlaneInput a) (m4CanonicalPlaneInput a')
        (m4CanonicalPlaneEnv e) (m4CanonicalPlaneEnv f) : ℂ) := by
  classical
  have hSq : (resetAmp0 : ℂ) * (starRingEnd ℂ) (resetAmp0 : ℂ) = (1/3 : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul,
      show resetAmp0 * resetAmp0 = (1/3 : ℝ) from Real.mul_self_sqrt (by norm_num)]
    norm_num
  rcases a with (_ | a) <;> rcases a' with (_ | a')
  · rw [env_idle_idle]
    simp only [m4CanonicalPlaneReset, hSq]
    fin_cases e <;> fin_cases f <;>
      norm_num [m4EnvKernel, m4CanonicalPlaneInput, m4CanonicalPlaneEnv]
  · rw [env_idle_active]
    cases a' <;> norm_num [m4EnvKernel, m4CanonicalPlaneInput]
  · rw [env_active_idle]
    cases a <;> norm_num [m4EnvKernel, m4CanonicalPlaneInput]
  · rw [env_active_active]
    cases a <;> cases a' <;> fin_cases e <;> fin_cases f <;>
      norm_num [m4EnvKernel, m4CanonicalPlaneInput, m4CanonicalPlaneEnv]

noncomputable def m4CanonicalPlaneEnvEquiv : (Bool ⊕ Unit) ≃ Fin 3 :=
  Equiv.ofBijective m4CanonicalPlaneEnv (by decide)

def m4CanonicalInputWord {k : ℕ} (x : Inputs (fun _ : Fin k => Bool)) : InputWords k :=
  fun i => m4CanonicalPlaneInput (x i)

noncomputable def m4CanonicalEnvWord {k : ℕ} : Envs (fun _ : Fin k => Bool) (fun _ => Unit) ≃ EnvironmentWords k :=
  Equiv.piCongrRight (fun _ => m4CanonicalPlaneEnvEquiv)

private theorem sum_over_embedding {A B : Type*} [Fintype A] [Fintype B]
    (emb : A → B) (hi : Function.Injective emb) (f : B → ℂ)
    (hz : ∀ b, b ∉ Set.range emb → f b = 0) :
    (∑ b, f b) = ∑ a, f (emb a) := by
  classical
  rw [← Finset.sum_image hi.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  exact hz b (fun h => by
    obtain ⟨a, rfl⟩ := h
    exact hb (Finset.mem_image_of_mem _ (Finset.mem_univ a)))

/-- Actual all-flat tensor complement equality for an input supported on the
standard common coordinate planes.  No product-state assumption. -/
theorem m4CanonicalPlane_tensorEnv {k : ℕ}
    (ρ : Matrix (InputWords k) (InputWords k) ℂ)
    (σ : Matrix (Inputs (fun _ : Fin k => Bool)) (Inputs (fun _ : Fin k => Bool)) ℂ)
    (hin : ∀ a b, ρ (m4CanonicalInputWord a) (m4CanonicalInputWord b) = σ a b)
    (hout : ∀ a b, (a ∉ Set.range (@m4CanonicalInputWord k) ∨
        b ∉ Set.range (@m4CanonicalInputWord k)) → ρ a b = 0)
    (e f : Envs (fun _ : Fin k => Bool) (fun _ => Unit)) :
    m4NativeEnvironment ρ (m4CanonicalEnvWord e) (m4CanonicalEnvWord f) =
      tensorEnv (fun _ => m4CanonicalPlaneReset) σ e f := by
  classical
  have hi₀ : Function.Injective m4CanonicalPlaneInput := by decide
  have hi : Function.Injective (@m4CanonicalInputWord k) := by
    intro a b h
    funext i
    exact hi₀ (congrFun h i)
  rw [m4NativeEnvironment_exact, tensorEnv_factorization]
  rw [sum_over_embedding m4CanonicalInputWord hi _ (fun a ha => by
    exact Finset.sum_eq_zero (fun b _ => by rw [hout a b (Or.inl ha), zero_mul]))]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_over_embedding m4CanonicalInputWord hi _ (fun b hb => by
    rw [hout _ b (Or.inr hb), zero_mul])]
  apply Finset.sum_congr rfl
  intro b _
  rw [hin, mul_comm (σ a b)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact (m4CanonicalPlane_localEnv (a i) (b i) (e i) (f i)).symm

#print axioms PlatypusV2.FourUse.m4CanonicalPlane_tensorEnv
#print axioms PlatypusV2.FourUse.m4CanonicalPlane_localEnv
end PlatypusV2.FourUse
