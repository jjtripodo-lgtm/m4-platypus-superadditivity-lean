module
public import FourUseNativeFinAssembly
public import PlatypusV2.M4NativeSectors
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped Matrix BigOperators
namespace PlatypusV2.FourUse

/-- Native flat environment coefficient after reindexing the idle input as none. -/
def flatLocalEnvCoeff {I : Type*} [DecidableEq I] (c : ℂ)
    (a b : Option I) (x y : I) : ℂ :=
  match a,b with
  | none, none => if x = y then c else 0
  | some a, some b => if a = x ∧ b = y then 1 else 0
  | _, _ => 0

def flatInputChange {I J : Type*} (U : Matrix I J ℂ) (a : Option I) (b : Option J) : ℂ :=
  match a,b with
  | none, none => 1
  | some a, some b => U a b
  | _, _ => 0

theorem flatLocalEnvCoeff_covariance {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (c : ℂ) (U : Matrix I J ℂ) (hU : U * Uᴴ = 1)
    (a b : Option J) (x y : I) :
    (∑ i : Option I, ∑ j : Option I, flatInputChange U i a * star (flatInputChange U j b) *
      flatLocalEnvCoeff c i j x y) =
    ∑ i : J, ∑ j : J, U x i * star (U y j) * flatLocalEnvCoeff c a b i j := by
  classical
  cases a with
  | none =>
    cases b with
    | none =>
      simp [Fintype.sum_option, flatInputChange, flatLocalEnvCoeff, mul_ite]
      have hh := congrArg (fun M : Matrix I I ℂ => M x y) hU
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hh
      rw [← Finset.sum_mul]
      change (if x = y then c else 0) = (∑ i, U x i * star (U y i)) * c
      rw [hh]
      split <;> simp_all
    | some b => simp [Fintype.sum_option, flatInputChange, flatLocalEnvCoeff]
  | some a =>
    cases b with
    | none => simp [Fintype.sum_option, flatInputChange, flatLocalEnvCoeff]
    | some b =>
      simp [Fintype.sum_option, flatInputChange, flatLocalEnvCoeff, mul_ite, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

private theorem switchKernelSums {A B : Type*} [Fintype A] [Fintype B]
    (ρ : A → ℂ) (M : B → A → ℂ) (N : B → ℂ) :
    (∑ b, (∑ a, ρ a * M b a) * N b) =
      ∑ a, ρ a * ∑ b, M b a * N b := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Entangled input entries are arbitrary as a function of paired words.
This is full finite tensor complement covariance, not just product inputs. -/
theorem flatTensorEnvCoeff_covariance {S : Type*} [Fintype S] [DecidableEq S]
    {I J : S → Type*} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
    [∀ s, DecidableEq (I s)] [∀ s, DecidableEq (J s)]
    (c : S → ℂ) (U : ∀ s, Matrix (I s) (J s) ℂ)
    (hU : ∀ s, U s * (U s)ᴴ = 1)
    (ρ : (∀ s, Option (J s) × Option (J s)) → ℂ)
    (x y : ∀ s, I s) :
    (∑ v : ∀ s, Option (I s) × Option (I s),
      (∑ a : ∀ s, Option (J s) × Option (J s), ρ a *
        ∏ s, flatInputChange (U s) (v s).1 (a s).1 *
          star (flatInputChange (U s) (v s).2 (a s).2)) *
      ∏ s, flatLocalEnvCoeff (c s) (v s).1 (v s).2 (x s) (y s)) =
    ∑ w : ∀ s, J s × J s,
      (∑ a : ∀ s, Option (J s) × Option (J s), ρ a *
        ∏ s, flatLocalEnvCoeff (c s) (a s).1 (a s).2 (w s).1 (w s).2) *
      ∏ s, U s (x s) (w s).1 * star (U s (y s) (w s).2) := by
  classical
  rw [switchKernelSums, switchKernelSums]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s (p : Option (I s) × Option (I s)) =>
    flatInputChange (U s) p.1 (a s).1 * star (flatInputChange (U s) p.2 (a s).2) *
      flatLocalEnvCoeff (c s) p.1 p.2 (x s) (y s))]
  rw [← Fintype.prod_sum (fun s (p : J s × J s) =>
    flatLocalEnvCoeff (c s) (a s).1 (a s).2 p.1 p.2 *
      (U s (x s) p.1 * star (U s (y s) p.2)))]
  apply Finset.prod_congr rfl
  intro s _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [mul_comm
    (flatLocalEnvCoeff (c s) (a s).1 (a s).2 _ _)]
  exact flatLocalEnvCoeff_covariance (c s) (U s) (hU s) (a s).1 (a s).2 (x s) (y s)

open PlatypusV2.M4HalfDamping

private def pairWordsEquiv {S A B : Type*} (e : A ≃ B) :
    (S → A × A) ≃ (S → B) × (S → B) where
  toFun p := (fun s => e (p s).1, fun s => e (p s).2)
  invFun p s := (e.symm (p.1 s), e.symm (p.2 s))
  left_inv p := by funext s; simp
  right_inv p := by simp

private theorem sum_pairWords {S A B : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [Fintype B] (e : A ≃ B) (f : (S → B) → (S → B) → ℂ) :
    (∑ p : S → A × A, f (fun s => e (p s).1) (fun s => e (p s).2)) =
    ∑ a : S → B, ∑ b : S → B, f a b := by
  calc
    _ = ∑ p : (S → B) × (S → B), f p.1 p.2 :=
      Equiv.sum_comp (pairWordsEquiv e) (fun p => f p.1 p.2)
    _ = _ := Fintype.sum_prod_type (fun p : (S → B) × (S → B) => f p.1 p.2)

private theorem sandwich_entry {A B : Type*} [Fintype A]
    (T : Matrix B A ℂ) (ρ : Matrix A A ℂ) (x y : B) :
    (T * ρ * Tᴴ) x y = ∑ a, ∑ b, ρ a b * (T x a * star (T y b)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem m4EnvKernel_option (a b : Option (Fin 3)) (x y : Fin 3) :
    (m4EnvKernel (m4NativeInputEquiv a) (m4NativeInputEquiv b) x y : ℂ) =
      flatLocalEnvCoeff (1/3) a b x y := by
  have hx (i : Fin 3) : i.val = x.val ↔ i = x := ⟨Fin.ext, congrArg Fin.val⟩
  have hy (i : Fin 3) : i.val = y.val ↔ i = y := ⟨Fin.ext, congrArg Fin.val⟩
  cases a <;> cases b <;>
    simp [m4NativeInputEquiv, m4NativeInputIndex, m4EnvKernel, flatLocalEnvCoeff, hx, hy] <;> split <;> simp

noncomputable def nativeFlatInputProduct {k : ℕ} (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (InputWords k) (InputWords k) ℂ := fun x y =>
  ∏ s, flatInputChange (U s) (m4NativeInputEquiv.symm (x s)) (m4NativeInputEquiv.symm (y s))

noncomputable def nativeFlatEnvProduct {k : ℕ} (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (EnvironmentWords k) (EnvironmentWords k) ℂ := fun x y =>
  ∏ s, U s (x s) (y s)

/-- Matrix-level covariance for the original native M4 tensor complement, on
an arbitrary (potentially entangled) complex matrix, without normalization hypotheses. -/
theorem m4NativeEnvironment_product_rotation {k : ℕ} (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ)
    (hU : ∀ s, U s * (U s)ᴴ = 1) (ρ : Matrix (InputWords k) (InputWords k) ℂ) :
    m4NativeEnvironment (nativeFlatInputProduct U * ρ * (nativeFlatInputProduct U)ᴴ) =
    nativeFlatEnvProduct U * m4NativeEnvironment ρ * (nativeFlatEnvProduct U)ᴴ := by
  classical
  apply Matrix.ext
  intro x y
  rw [m4NativeEnvironment_exact, sandwich_entry]
  rw [← sum_pairWords m4NativeInputEquiv, ← sum_pairWords (Equiv.refl (Fin 3))]
  simp_rw [sandwich_entry (nativeFlatInputProduct U), m4NativeEnvironment_exact ρ]
  simp_rw [← sum_pairWords m4NativeInputEquiv]
  simp only [nativeFlatInputProduct, nativeFlatEnvProduct, Equiv.symm_apply_apply,
    Equiv.refl_apply, m4EnvKernel_option, star_prod, ← Finset.prod_mul_distrib]
  have h := flatTensorEnvCoeff_covariance (fun _ : Fin k => (1/3 : ℂ)) U hU
    (fun p => ρ (fun s => m4NativeInputEquiv (p s).1) (fun s => m4NativeInputEquiv (p s).2)) x y
  simpa only [← Finset.prod_mul_distrib] using h

theorem nativeFlatEnvProduct_conjTranspose {k : ℕ} (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) :
    (nativeFlatEnvProduct U)ᴴ = nativeFlatEnvProduct (fun s => (U s)ᴴ) := by
  apply Matrix.ext
  intro i j
  simp only [nativeFlatEnvProduct, Matrix.conjTranspose_apply, star_prod]

theorem nativeFlatEnvProduct_mul_conjTranspose {k : ℕ}
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) (hU : ∀ s, U s * (U s)ᴴ = 1) :
    nativeFlatEnvProduct U * (nativeFlatEnvProduct U)ᴴ = 1 := by
  classical
  apply Matrix.ext
  intro x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, nativeFlatEnvProduct,
    star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s t => U s (x s) t * star (U s (y s) t))]
  have h (s : Fin k) :
      (∑ t, U s (x s) t * star (U s (y s) t)) = if x s = y s then 1 else 0 := by
    have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M (x s) (y s)) (hU s)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using he
  simp only [h, Matrix.one_apply]
  by_cases he : x = y
  · subst y; simp
  · have hs : ∃ s, x s ≠ y s := by
      by_contra! hh
      exact he (funext hh)
    obtain ⟨s, hs⟩ := hs
    rw [ite_eq_right he]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)

theorem nativeFlatEnvProduct_conjTranspose_mul {k : ℕ}
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) (hU : ∀ s, (U s)ᴴ * U s = 1) :
    (nativeFlatEnvProduct U)ᴴ * nativeFlatEnvProduct U = 1 := by
  have h := nativeFlatEnvProduct_mul_conjTranspose (fun s => (U s)ᴴ)
    (fun s => by simpa only [Matrix.conjTranspose_conjTranspose] using hU s)
  simpa only [nativeFlatEnvProduct_conjTranspose, Matrix.conjTranspose_conjTranspose] using h

#print axioms PlatypusV2.FourUse.nativeFlatEnvProduct_conjTranspose_mul
#print axioms PlatypusV2.FourUse.m4NativeEnvironment_product_rotation
#print axioms PlatypusV2.FourUse.flatTensorEnvCoeff_covariance
#print axioms PlatypusV2.FourUse.flatLocalEnvCoeff_covariance
end PlatypusV2.FourUse
