module
public import M4NativeSitePosterior
public import M4NativeWholeSite
public import M4FinitePlaneSupport
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Local qutrit operations at distinct physical sites commute on the actual
full environment word space. The selected-site reindex is literal. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open scoped BigOperators Kronecker

noncomputable def siteTensor {k : ℕ} (A : Fin k → Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (EnvironmentWords k) (EnvironmentWords k) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem siteTensor_mul {k : ℕ} (A D : Fin k → Matrix (Fin 3) (Fin 3) ℂ) :
    siteTensor A * siteTensor D = siteTensor (fun i => A i * D i) := by
  ext x y
  change (∑ z : EnvironmentWords k, (∏ i, A i (x i) (z i)) * (∏ i, D i (z i) (y i))) =
    ∏ i, (A i * D i) (x i) (y i)
  simp only [← Finset.prod_mul_distrib, Matrix.mul_apply]
  exact (Fintype.prod_sum (fun i : Fin k => fun z : Fin 3 => A i (x i) z * D i z (y i))).symm

noncomputable def localSite {k : ℕ} (i : Fin k) (K : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (EnvironmentWords k) (EnvironmentWords k) ℂ :=
  siteTensor (fun j => if j=i then K else 1)

theorem localSite_commute {k : ℕ} {i j : Fin k} (h : i≠j) (K J : Matrix (Fin 3) (Fin 3) ℂ) :
    Commute (localSite i K) (localSite j J) := by
  show localSite i K * localSite j J = localSite j J * localSite i K
  unfold localSite
  rw [siteTensor_mul, siteTensor_mul]
  congr 1
  funext s
  by_cases hi : s=i
  · subst s; simp [h]
  · by_cases hj : s=j
    · subst s; simp [hi]
    · simp [hi,hj]

private theorem prod_digit_delta {k : ℕ} (j : Fin k) (u v : OtherWords j) :
    (∏ i ∈ Finset.univ.erase j, if joinSite j (0,u) i=joinSite j (0,v) i then (1:ℂ) else 0) =
      if u=v then 1 else 0 := by
  by_cases h : u=v
  · subst v; simp
  · rw [ite_eq_right h]
    have H : ∃ i : {x : Fin k // x≠j}, u i ≠ v i := by
      by_contra HH
      apply h
      funext i
      by_contra Hi
      exact HH ⟨i,Hi⟩
    obtain ⟨i,hi⟩ := H
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨i.property,Finset.mem_univ _⟩)
    simp only [joinSite, dite_eq_right i.property, ite_eq_right hi]

theorem reindex_localSite {k : ℕ} (j : Fin k) (K : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.reindex (splitSite j) (splitSite j) (localSite j K) =
      K ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ) := by
  ext x y
  change (∏ i : Fin k, (if i=j then K else 1) (joinSite j x i) (joinSite j y i)) =
    K x.1 y.1 * (1 : Matrix (OtherWords j) (OtherWords j) ℂ) x.2 y.2
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [ite_true, joinSite]
  congr 1
  rw [Matrix.one_apply, ← prod_digit_delta j x.2 y.2]
  apply Finset.prod_congr rfl
  intro i hi
  have hij := (Finset.mem_erase.mp hi).1
  simp [joinSite,hij, Matrix.one_apply]

/-- Row support at a previously selected physical site is unchanged by
operators at a different site. No assumption on the rest of the block. -/
theorem localSite_support_preserved {k : ℕ} {i j : Fin k} (h : i≠j) (P K : Matrix (Fin 3) (Fin 3) ℂ)
    (X : Matrix (EnvironmentWords k) (EnvironmentWords k) ℂ)
    (hSupport : localSite i P * X = 0) :
    localSite i P * (localSite j K * X * (localSite j K)ᴴ) = 0 := by
  rw [← Matrix.mul_assoc (localSite i P), ← Matrix.mul_assoc (localSite i P),
    (localSite_commute h P K).eq, Matrix.mul_assoc (localSite j K), hSupport, Matrix.mul_zero,
    Matrix.zero_mul]

open PlatypusV2.M4FiniteDesignPhase
open scoped MatrixOrder ComplexOrder

theorem sampleProjector_sqrt_kill (x : PhysicalSample) :
    sampleProjector x * CFC.sqrt (sampleEffect x) = 0 := by
  rw [sampleProjector, Matrix.vecMulVec_mul]
  have H := scaled_sample_sqrt_left_kills x 1 (by norm_num)
  rw [one_smul] at H
  rw [H]
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- Native physical active state conjugation at a selected site, now in
the common full environment basis (no varying reindex in the statement). -/
theorem native_active_filter_common_basis {k : ℕ} (j : Fin k)
    (A : Finset (Fin k)) (hj : j∈A) (K : Matrix (Fin 3) (Fin 3) ℂ)
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    m4NativeEnvironment (embedSector A (activeSiteConjugation A ⟨j,hj⟩ K σ)) =
      localSite j K * m4NativeEnvironment (embedSector A σ) * (localSite j K)ᴴ := by
  let R := Matrix.reindexRingEquiv ℂ (splitSite j)
  apply R.injective
  rw [map_mul, map_mul]
  have hL : R (localSite j K) = K ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ) :=
    reindex_localSite j K
  have hTr : R (localSite j K)ᴴ = (R (localSite j K))ᴴ := by
    change ((localSite j K)ᴴ).submatrix (splitSite j).symm (splitSite j).symm =
      ((localSite j K).submatrix (splitSite j).symm (splitSite j).symm)ᴴ
    rw [Matrix.conjTranspose_submatrix]
  rw [hTr, hL]
  exact (native_active_sector_filter_covariance j A hj K σ).symm

noncomputable def nativePosteriorTest {k : ℕ} (A : Finset (Fin k))
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) (i : Fin k) (x : PhysicalSample) : Prop :=
  localSite i (sampleProjector x) * m4NativeEnvironment (embedSector A σ) = 0

theorem native_active_posterior_support_selected {k : ℕ} (j : Fin k)
    (A : Finset (Fin k)) (hj : j∈A) (x : PhysicalSample)
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ)
    (hz : (actualActiveFiltered j A hj x σ).trace.re ≠ 0) :
    nativePosteriorTest A (actualActivePosterior j A hj x σ) j x := by
  let R := actualActiveFiltered j A hj x σ
  let a := R.trace.re⁻¹
  let K := CFC.sqrt (sampleEffect x)
  let X := m4NativeEnvironment (embedSector A σ)
  have hX : m4NativeEnvironment (embedSector A R) = localSite j K * X * (localSite j K)ᴴ :=
    native_active_filter_common_basis j A hj K σ
  have hS : m4NativeEnvironment (embedSector A (a • R)) =
      a • m4NativeEnvironment (embedSector A R) := by
    ext e e'
    simp only [native_environment_embedded_sector, Matrix.smul_apply, smul_mul_assoc]
  have hPK : localSite j (sampleProjector x) * localSite j K = 0 := by
    let E := Matrix.reindexRingEquiv ℂ (splitSite j)
    apply E.injective
    rw [map_mul, map_zero]
    change (Matrix.reindex (splitSite j) (splitSite j) (localSite j (sampleProjector x))) *
      (Matrix.reindex (splitSite j) (splitSite j) (localSite j K)) = _
    rw [reindex_localSite, reindex_localSite, ← Matrix.mul_kronecker_mul,
       show sampleProjector x*K=0 from sampleProjector_sqrt_kill x, Matrix.zero_kronecker]
  unfold nativePosteriorTest
  have H : actualActivePosterior j A hj x σ = a • R := by
    unfold actualActivePosterior; exact ite_eq_right hz
  rw [H,hS,hX,Matrix.mul_smul, ← Matrix.mul_assoc (localSite j (sampleProjector x)),
    ← Matrix.mul_assoc (localSite j (sampleProjector x)), hPK, Matrix.zero_mul,
    Matrix.zero_mul, smul_zero]

/-- At a distinct already-processed site, a selected physical plane remains
the support of the posterior sector; the argument is in the actual full
environment and applies to entangled active sectors. -/
theorem native_active_posterior_support_other {k : ℕ} (i j : Fin k) (hij : i≠j)
    (A : Finset (Fin k)) (hj : j∈A) (x y : PhysicalSample)
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ)
    (hz : (actualActiveFiltered j A hj x σ).trace.re ≠ 0)
    (hSupp : nativePosteriorTest A σ i y) :
    nativePosteriorTest A (actualActivePosterior j A hj x σ) i y := by
  let R := actualActiveFiltered j A hj x σ
  let a := R.trace.re⁻¹
  let K := CFC.sqrt (sampleEffect x)
  let X := m4NativeEnvironment (embedSector A σ)
  have hX : m4NativeEnvironment (embedSector A R) = localSite j K * X * (localSite j K)ᴴ :=
    native_active_filter_common_basis j A hj K σ
  have hS : m4NativeEnvironment (embedSector A (a • R)) =
      a • m4NativeEnvironment (embedSector A R) := by
    ext e e'
    simp only [native_environment_embedded_sector, Matrix.smul_apply, smul_mul_assoc]
  unfold nativePosteriorTest
  have H : actualActivePosterior j A hj x σ = a • R := by
    unfold actualActivePosterior; exact ite_eq_right hz
  rw [H,hS,hX,Matrix.mul_smul,
    localSite_support_preserved hij (sampleProjector y) K X hSupp, smul_zero]

#print axioms native_active_filter_common_basis
#print axioms native_active_posterior_support_selected
#print axioms native_active_posterior_support_other
#print axioms reindex_localSite
#print axioms localSite_support_preserved
end PlatypusV2.M4HalfDamping
