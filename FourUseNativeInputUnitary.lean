module
public import FourUseFlatEnvRotation
public import FourUseNativeFinAssembly
public import PlatypusV2.M4NativeInputBlocks

@[expose] public section

open scoped Matrix BigOperators
namespace PlatypusV2.FourUse
open PlatypusV2.M4HalfDamping

private theorem sum_flatInputChange_gram (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : Uᴴ * U = 1) (a b : Fin 4) :
    (∑ t : Fin 4, star (flatInputChange U (m4NativeInputEquiv.symm t) (m4NativeInputEquiv.symm a)) *
      flatInputChange U (m4NativeInputEquiv.symm t) (m4NativeInputEquiv.symm b)) =
    if a = b then 1 else 0 := by
  classical
  rw [← Equiv.sum_comp m4NativeInputEquiv]
  obtain ⟨a, rfl⟩ := m4NativeInputEquiv.surjective a
  obtain ⟨b, rfl⟩ := m4NativeInputEquiv.surjective b
  simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
  cases a with
  | none => cases b <;> simp [Fintype.sum_option, flatInputChange]
  | some a =>
    cases b with
    | none => simp [Fintype.sum_option, flatInputChange]
    | some b =>
      have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M a b) hU
      simpa [Fintype.sum_option, flatInputChange, Matrix.mul_apply, Matrix.conjTranspose_apply,
       Matrix.one_apply] using hh

theorem nativeFlatInputProduct_conjTranspose_mul {k : ℕ}
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) (hU : ∀ s, (U s)ᴴ * U s = 1) :
    (nativeFlatInputProduct U)ᴴ * nativeFlatInputProduct U = 1 := by
  classical
  apply Matrix.ext
  intro x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, nativeFlatInputProduct,
    star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s t =>
    star (flatInputChange (U s) (m4NativeInputEquiv.symm t) (m4NativeInputEquiv.symm (x s))) *
      flatInputChange (U s) (m4NativeInputEquiv.symm t) (m4NativeInputEquiv.symm (y s)))]
  simp only [sum_flatInputChange_gram _ (hU _), Matrix.one_apply]
  by_cases he : x = y
  · subst y; simp
  · have hn : ∃ s, x s ≠ y s := by
      by_contra! hh
      exact he (funext hh)
    obtain ⟨s, hs⟩ := hn
    rw [ite_eq_right he]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)

theorem rotated_sector_columns_gram {k : ℕ}
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) (hU : ∀ s, (U s)ᴴ * U s = 1)
    (A : Finset (Fin k)) :
    let R := (nativeFlatInputProduct U).submatrix id (sectorWord A)
    Rᴴ * R = 1 := by
  classical
  dsimp only
  rw [Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul (nativeFlatInputProduct U)ᴴ (nativeFlatInputProduct U)
      (sectorWord A) id (sectorWord A) Function.bijective_id,
    nativeFlatInputProduct_conjTranspose_mul U hU, Matrix.submatrix_one _ (sectorWord_injective A)]

theorem rotated_sector_columns_trace {k : ℕ}
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) (hU : ∀ s, (U s)ᴴ * U s = 1)
    (A : Finset (Fin k)) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    let R := (nativeFlatInputProduct U).submatrix id (sectorWord A)
    (R * σ * Rᴴ).trace = σ.trace := by
  dsimp only
  rw [Matrix.trace_mul_cycle, rotated_sector_columns_gram U hU A, Matrix.one_mul]

#print axioms PlatypusV2.FourUse.rotated_sector_columns_trace
#print axioms PlatypusV2.FourUse.nativeFlatInputProduct_conjTranspose_mul
end PlatypusV2.FourUse
