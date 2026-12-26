module
public import PlatypusV2.M4NativeSectors

@[expose] public section

/-! Entrywise intertwining of the native tensor complement with a local
active-sector conjugation. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open scoped BigOperators Kronecker

private theorem kron_left_entry {d : Type*} [Fintype d] [DecidableEq d]
    (K : Matrix (Fin 3) (Fin 3) ℂ) (X : Matrix (Fin 3 × d) (Fin 3 × d) ℂ)
    (x y : Fin 3 × d) :
    ((K ⊗ₖ (1 : Matrix d d ℂ))*X) x y = ∑ a : Fin 3, K x.1 a * X (a,x.2) y := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  simp

private theorem kron_right_entry {d : Type*} [Fintype d] [DecidableEq d]
    (K : Matrix (Fin 3) (Fin 3) ℂ) (X : Matrix (Fin 3 × d) (Fin 3 × d) ℂ)
    (x y : Fin 3 × d) :
    (X*(K ⊗ₖ (1 : Matrix d d ℂ))ᴴ) x y = ∑ b : Fin 3, X x (b,y.2) * star (K y.1 b) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Matrix.conjTranspose_apply]
  simp

private theorem active_resetFactor_independent {k : ℕ} (j : Fin k)
    (A : Finset (Fin k)) (hj : j∈A) (a b a' b' : Fin 3) (u v : OtherWords j) :
    sectorResetFactor A (joinSite j (a,u)) (joinSite j (b,v)) =
      sectorResetFactor A (joinSite j (a',u)) (joinSite j (b',v)) := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i=j
  · subst i; simp [hj]
  · simp [joinSite,hi]

private theorem restrict_joinSite_update {k : ℕ} (j : Fin k)
    (A : Finset (Fin k)) (hj : j∈A) (x : Fin 3 × OtherWords j) (a : Fin 3) :
    Function.update (restrictWord A (joinSite j x)) ⟨j,hj⟩ a =
      restrictWord A (joinSite j (a,x.2)) := by
  funext i
  by_cases hi : i.val=j
  · have H : i = ⟨j,hj⟩ := Subtype.ext hi
    subst i
    simp [Function.update_self, restrictWord,joinSite]
  · have H : i ≠ ⟨j,hj⟩ := fun h => hi (congrArg Subtype.val h)
    simp [Function.update_of_ne, H, restrictWord,joinSite,hi]

noncomputable def activeSiteConjugation {k : ℕ} (A : Finset (Fin k)) (j : {i : Fin k // i ∈ A})
    (K : Matrix (Fin 3) (Fin 3) ℂ) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    Matrix (ActiveWords A) (ActiveWords A) ℂ :=
  fun u v => ∑ a : Fin 3, ∑ b : Fin 3, K (u j) a *
    σ (Function.update u j a) (Function.update v j b) * star (K (v j) b)

/-- Filtering the actual selected active qutrit of the native embedded-sector
output is exactly the image of filtering that active digit in its input.
All other reset factors and all active quantum correlations are preserved. -/
theorem native_active_sector_filter_covariance {k : ℕ} (j : Fin k)
    (A : Finset (Fin k)) (hj : j∈A) (K : Matrix (Fin 3) (Fin 3) ℂ)
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    let R (M : Matrix (EnvironmentWords k) (EnvironmentWords k) ℂ) :=
    Matrix.reindex (splitSite j) (splitSite j) M
    let K' := K ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)
    K' * R (m4NativeEnvironment (embedSector A σ)) * K'ᴴ =
      R (m4NativeEnvironment (embedSector A (activeSiteConjugation A ⟨j,hj⟩ K σ))) := by
  dsimp only
  let R (M : Matrix (EnvironmentWords k) (EnvironmentWords k) ℂ) :=
    Matrix.reindex (splitSite j) (splitSite j) M
  let X := R (m4NativeEnvironment (embedSector A σ))
  have hX (u v : Fin 3 × OtherWords j) :
      X u v = σ (restrictWord A (joinSite j u)) (restrictWord A (joinSite j v)) *
        sectorResetFactor A (joinSite j u) (joinSite j v) :=
    native_environment_embedded_sector A σ _ _
  ext x y
  change (((K ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)) * X) *
      (K ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ))ᴴ) x y =
    m4NativeEnvironment (embedSector A (activeSiteConjugation A ⟨j,hj⟩ K σ))
      (joinSite j x) (joinSite j y)
  rw [kron_right_entry, native_environment_embedded_sector]
  simp_rw [kron_left_entry, hX]
  unfold activeSiteConjugation
  simp only [restrictWord, joinSite]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  -- Re-associate the common reset factor after replacing the selected digit.
  rw [active_resetFactor_independent j A hj a b x.1 y.1 x.2 y.2]
  change _ = K x.1 a *
      σ (Function.update (restrictWord A (joinSite j x)) ⟨j,hj⟩ a)
        (Function.update (restrictWord A (joinSite j y)) ⟨j,hj⟩ b) * star (K y.1 b) * _
  rw [restrict_joinSite_update j A hj x a, restrict_joinSite_update j A hj y b]
  ring

#print axioms native_active_sector_filter_covariance
end PlatypusV2.M4HalfDamping
