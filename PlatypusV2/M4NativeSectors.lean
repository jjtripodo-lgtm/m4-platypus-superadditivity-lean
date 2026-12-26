module
public import PlatypusV2.M4HalfDampingWitness
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace PlatypusV2.M4HalfDamping
open Matrix
open scoped BigOperators Kronecker

/-- Literal environment coefficient of the M4 Stinespring isometry. -/
noncomputable def m4LocalEnv (a a' : Fin 4) (e e' : Fin 3) : ℝ :=
  ∑ b : Fin 4, m4Amp a b e * m4Amp a' b e'

noncomputable def m4EnvKernel (a a' : Fin 4) (e e' : Fin 3) : ℝ :=
  if a = 0 then (if a' = 0 ∧ e = e' then 1/3 else 0)
  else if a' ≠ 0 ∧ a.val = e.val+1 ∧ a'.val = e'.val+1 then 1 else 0

set_option maxHeartbeats 2000000 in
theorem m4LocalEnv_exact (a a' : Fin 4) (e e' : Fin 3) :
    m4LocalEnv a a' e e' = m4EnvKernel a a' e e' := by
  have hSq : resetAmp0 * resetAmp0 = (1/3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  fin_cases a <;> fin_cases a' <;> fin_cases e <;> fin_cases e' <;>
    norm_num [m4LocalEnv, m4EnvKernel, m4Amp, Fin.sum_univ_succ, hSq]

abbrev InputWords (k : ℕ) := Fin k → Fin 4
abbrev EnvironmentWords (k : ℕ) := Fin k → Fin 3

noncomputable def m4TensorAmp {k : ℕ} (a b : InputWords k) (e : EnvironmentWords k) : ℝ :=
  ∏ i : Fin k, m4Amp (a i) (b i) (e i)

noncomputable def m4NativeEnvironment {k : ℕ}
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) :
    Matrix (EnvironmentWords k) (EnvironmentWords k) ℂ :=
  fun e e' => ∑ b : InputWords k, ∑ a : InputWords k, ∑ a' : InputWords k,
    ρ a a' * (m4TensorAmp a b e : ℂ) * (m4TensorAmp a' b e' : ℂ)

/-- Factor the literal tensor dilation's environment trace over receiver words.
This is valid on arbitrary complex inputs, not just product or positive ones. -/
theorem m4NativeEnvironment_exact {k : ℕ}
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) (e e' : EnvironmentWords k) :
    m4NativeEnvironment ρ e e' =
      ∑ a : InputWords k, ∑ a' : InputWords k, ρ a a' * ∏ i : Fin k, ((m4EnvKernel (a i) (a' i) (e i) (e' i)) : ℂ) := by
  have hFactor (a a' : InputWords k) :
      (∑ b : InputWords k, (m4TensorAmp a b e : ℂ) * (m4TensorAmp a' b e' : ℂ)) =
        ∏ i : Fin k, (m4EnvKernel (a i) (a' i) (e i) (e' i) : ℂ) := by
    unfold m4TensorAmp
    push_cast
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i : Fin k => fun b : Fin 4 =>
      (m4Amp (a i) b (e i) : ℂ) * (m4Amp (a' i) b (e' i) : ℂ))]
    apply Finset.prod_congr rfl
    intro i _
    rw [← m4LocalEnv_exact]
    unfold m4LocalEnv
    push_cast
    rfl
  unfold m4NativeEnvironment
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a' _
  simp_rw [mul_assoc, ← Finset.mul_sum, hFactor]

abbrev ActiveWords {k : ℕ} (A : Finset (Fin k)) := {i : Fin k // i ∈ A} → Fin 3

def sectorWord {k : ℕ} (A : Finset (Fin k)) (x : ActiveWords A) : InputWords k :=
  fun i => if hi : i ∈ A then (x ⟨i,hi⟩).succ else 0

def restrictWord {k : ℕ} (A : Finset (Fin k)) (e : EnvironmentWords k) : ActiveWords A :=
  fun i => e i

noncomputable def sectorResetFactor {k : ℕ} (A : Finset (Fin k)) (e e' : EnvironmentWords k) : ℂ :=
  ∏ i : Fin k, if i ∈ A then 1 else if e i = e' i then (1/3 : ℂ) else 0

private theorem m4EnvKernel_active (a a' e e' : Fin 3) :
    m4EnvKernel a.succ a'.succ e e' = if a=e ∧ a'=e' then 1 else 0 := by
  have ha : a.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero _
  have ha' : a'.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero _
  have hc : (a'.succ ≠ 0 ∧ a=e ∧ a'=e') ↔ (a=e ∧ a'=e') :=
    ⟨And.right, fun h => ⟨ha',h⟩⟩
  simp only [m4EnvKernel, ha, ite_false, Fin.val_succ, Nat.add_right_cancel_iff, Fin.val_inj, hc]

private theorem m4EnvKernel_reset (e e' : Fin 3) :
    m4EnvKernel 0 0 e e' = if e=e' then 1/3 else 0 := by
  simp [m4EnvKernel]

private theorem sector_Kernel_exact {k : ℕ} (A : Finset (Fin k))
    (x x' : ActiveWords A) (e e' : EnvironmentWords k) :
    (∏ i : Fin k, (m4EnvKernel (sectorWord A x i) (sectorWord A x' i) (e i) (e' i) : ℂ)) =
      if x = restrictWord A e ∧ x' = restrictWord A e' then sectorResetFactor A e e' else 0 := by
  by_cases h : x = restrictWord A e ∧ x' = restrictWord A e'
  · rcases h with ⟨rfl,rfl⟩
    simp only [and_self, ite_true]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ A
    · simp [sectorWord, hi, m4EnvKernel_active, restrictWord]
    · by_cases hh : e i = e' i <;> norm_num [sectorWord, hi, m4EnvKernel_reset, hh]
  · rw [ite_eq_right_iff.mpr (fun hh => (h hh).elim)]
    have hBad : ∃ j : {i : Fin k // i ∈ A}, x j ≠ e j ∨ x' j ≠ e' j := by
      by_contra H
      push Not at H
      exact h ⟨funext fun j => (H j).1, funext fun j => (H j).2⟩
    obtain ⟨j,hj⟩ := hBad
    apply Finset.prod_eq_zero (Finset.mem_univ j.val)
    have hh : ¬ (x j = e j ∧ x' j = e' j) := by aesop
    simp [sectorWord, j.property, m4EnvKernel_active, hh] 

noncomputable def embedSector {k : ℕ} (A : Finset (Fin k))
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    Matrix (InputWords k) (InputWords k) ℂ :=
  fun u v => ∑ xx : ActiveWords A × ActiveWords A,
    if sectorWord A xx.1 = u ∧ sectorWord A xx.2 = v then σ xx.1 xx.2 else 0

/-- Applying the literal Stinespring complement to an actual embedded active
sector gives the active joint matrix, and maximally mixed reset on all other
coordinates. The sector state can have arbitrary complex correlations. -/
theorem native_environment_embedded_sector {k : ℕ} (A : Finset (Fin k))
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) (e e' : EnvironmentWords k) :
    m4NativeEnvironment (embedSector A σ) e e' =
      σ (restrictWord A e) (restrictWord A e') * sectorResetFactor A e e' := by
  classical
  rw [m4NativeEnvironment_exact, ← Fintype.sum_prod_type (fun uv : InputWords k × InputWords k =>
    embedSector A σ uv.1 uv.2 * ∏ i : Fin k, (m4EnvKernel (uv.1 i) (uv.2 i) (e i) (e' i) : ℂ))]
  unfold embedSector
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ xx : ActiveWords A × ActiveWords A,
        σ xx.1 xx.2 * (∏ i : Fin k, (m4EnvKernel (sectorWord A xx.1 i)
          (sectorWord A xx.2 i) (e i) (e' i) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro xx _
      rw [Finset.sum_eq_single (sectorWord A xx.1, sectorWord A xx.2)]
      · simp only [and_self, ite_true]
      · intro uv _ hne
        have hh : ¬ (sectorWord A xx.1 = uv.1 ∧ sectorWord A xx.2 = uv.2) := by
          intro h
          exact hne (Prod.ext h.1.symm h.2.symm)
        simp only [hh, ite_false, zero_mul]
      · simp
    _ = _ := by
      simp_rw [sector_Kernel_exact, mul_ite, mul_zero]
      classical
      rw [Finset.sum_eq_single (restrictWord A e,restrictWord A e')]
      · simp only [and_self, ite_true]
      · intro xx _ hne
        have hh : ¬ (xx.1 = restrictWord A e ∧ xx.2 = restrictWord A e') := by
          intro h
          exact hne (Prod.ext h.1 h.2)
        simp only [hh, ite_false]
      · simp

def activeMask {k : ℕ} (u : InputWords k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => u i ≠ 0)

noncomputable def pinchSectorInput {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ) :
    Matrix (InputWords k) (InputWords k) ℂ :=
  fun a a' => if activeMask a = activeMask a' then ρ a a' else 0

private theorem different_masks_kill {k : ℕ} (a a' : InputWords k)
    (hne : activeMask a ≠ activeMask a') (e e' : EnvironmentWords k) :
    (∏ i : Fin k, (m4EnvKernel (a i) (a' i) (e i) (e' i) : ℂ)) = 0 := by
  have H : ∃ i : Fin k, (a i = 0 ∧ a' i ≠ 0) ∨ (a i ≠ 0 ∧ a' i = 0) := by
    by_contra h
    apply hne
    ext i
    simp only [activeMask, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi hz
      exact h ⟨i,Or.inr ⟨hi,hz⟩⟩
    · intro hi hz
      exact h ⟨i,Or.inl ⟨hz,hi⟩⟩
  obtain ⟨i,hi⟩ := H
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hi with ⟨h0,hn⟩ | ⟨hn,h0⟩ <;> simp [m4EnvKernel, h0, hn]

/-- Physical activation-sector pinching leaves the exact native complementary
channel unchanged, for every block and arbitrary complex input. -/
theorem native_environment_sector_pinch {k : ℕ}
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) :
    m4NativeEnvironment (pinchSectorInput ρ) = m4NativeEnvironment ρ := by
  ext e e'
  simp only [m4NativeEnvironment_exact]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  by_cases h : activeMask a = activeMask a'
  · simp only [pinchSectorInput, h, ite_true]
  · simp only [different_masks_kill a a' h e e', mul_zero]

noncomputable def m4EnvironmentLinear (k : ℕ) :
    Matrix (InputWords k) (InputWords k) ℂ →ₗ[ℝ]
      Matrix (EnvironmentWords k) (EnvironmentWords k) ℂ where
  toFun := m4NativeEnvironment
  map_add' A D := by
    ext e e'
    simp only [m4NativeEnvironment_exact, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r A := by
    ext e e'
    simp only [RingHom.id_apply, m4NativeEnvironment_exact, Matrix.smul_apply, smul_mul_assoc,
      ← Finset.smul_sum]

noncomputable def sectorMixture {k : ℕ} (m : Finset (Fin k) → ℝ)
    (σ : ∀ A : Finset (Fin k), Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    Matrix (InputWords k) (InputWords k) ℂ :=
  ∑ A, m A • embedSector A (σ A)

/-- Full exact environment formula for a mixture of arbitrary, potentially
entangled active blocks. In particular no independence of the sector law is
assumed. The right-hand side has literal coordinate-wise maximally mixed resets. -/
theorem native_environment_sector_mixture {k : ℕ} (m : Finset (Fin k) → ℝ)
    (σ : ∀ A : Finset (Fin k), Matrix (ActiveWords A) (ActiveWords A) ℂ)
    (e e' : EnvironmentWords k) :
    m4NativeEnvironment (sectorMixture m σ) e e' =
      ∑ A, m A • (σ A (restrictWord A e) (restrictWord A e') * sectorResetFactor A e e') := by
  change (m4EnvironmentLinear k (∑ A, m A • embedSector A (σ A))) e e' = _
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro A _
  rw [show (m4EnvironmentLinear k (embedSector A (σ A))) e e' =
      m4NativeEnvironment (embedSector A (σ A)) e e' from rfl, native_environment_embedded_sector]

abbrev OtherWords {k : ℕ} (j : Fin k) := {i : Fin k // i ≠ j} → Fin 3

def joinSite {k : ℕ} (j : Fin k) (x : Fin 3 × OtherWords j) (i : Fin k) : Fin 3 :=
  if hi : i = j then x.1 else x.2 ⟨i,hi⟩

def splitSite {k : ℕ} (j : Fin k) : EnvironmentWords k ≃ Fin 3 × OtherWords j where
  toFun w := (w j, fun i => w i)
  invFun := joinSite j
  left_inv w := by
    funext i
    by_cases hi : i = j
    · subst i; simp [joinSite]
    · simp [joinSite, hi]
  right_inv x := by
    apply Prod.ext
    · simp [joinSite]
    · funext i; simp [joinSite, i.property]

private theorem restrict_joinSite_independent {k : ℕ} (j : Fin k)
    (A : Finset (Fin k)) (hj : j ∉ A) (b : Fin 3) (u : OtherWords j) :
    restrictWord A (joinSite j (b,u)) = restrictWord A (joinSite j (0,u)) := by
  funext i
  have hi : i.val ≠ j := fun h => hj (h ▸ i.property)
  simp [restrictWord, joinSite, hi]

noncomputable def restResetFactor {k : ℕ} (j : Fin k) (A : Finset (Fin k))
    (u v : OtherWords j) : ℂ :=
  ∏ i ∈ Finset.univ.erase j, if i∈A then 1 else
    if joinSite j (0,u) i = joinSite j (0,v) i then (1/3 : ℂ) else 0

theorem resetFactor_split_inactive {k : ℕ} (j : Fin k)
    (A : Finset (Fin k)) (hj : j ∉ A) (x y : Fin 3 × OtherWords j) :
    sectorResetFactor A (joinSite j x) (joinSite j y) =
      (if x.1=y.1 then (1/3 : ℂ) else 0) * restResetFactor j A x.2 y.2 := by
  unfold sectorResetFactor restResetFactor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [hj, ite_false, joinSite]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  simp [hij]

/-- Concrete complementary matrix for just the inactive sector's other sites.
The coefficient 1/3 of the selected reset is inside T, so the selected
physical reset has the exact form I ⊗ T required by the finite-plane step. -/
noncomputable def sectorRestReference {k : ℕ} (j : Fin k) (A : Finset (Fin k))
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) : Matrix (OtherWords j) (OtherWords j) ℂ :=
  fun u v => (1/3 : ℂ) * (σ (restrictWord A (joinSite j (0,u)))
    (restrictWord A (joinSite j (0,v))) * restResetFactor j A u v)

theorem native_inactive_site_kronecker {k : ℕ} (j : Fin k)
    (A : Finset (Fin k)) (hj : j ∉ A) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    Matrix.reindex (splitSite j) (splitSite j) (m4NativeEnvironment (embedSector A σ)) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ sectorRestReference j A σ := by
  ext x y
  change m4NativeEnvironment (embedSector A σ) (joinSite j x) (joinSite j y) = _
  rw [native_environment_embedded_sector, resetFactor_split_inactive j A hj,
    restrict_joinSite_independent j A hj x.1 x.2, restrict_joinSite_independent j A hj y.1 y.2,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hxy : x.1=y.1 <;> simp [hxy, sectorRestReference]; ring

open scoped MatrixOrder ComplexOrder

theorem native_environment_psd {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ)
    (hρ : ρ.PosSemidef) : (m4NativeEnvironment ρ).PosSemidef := by
  let V (b : InputWords k) : Matrix (EnvironmentWords k) (InputWords k) ℂ :=
    fun e a => (m4TensorAmp a b e : ℂ)
  have H : m4NativeEnvironment ρ = ∑ b : InputWords k, V b * ρ * (V b)ᴴ := by
    ext e e'
    simp only [m4NativeEnvironment, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    have hAdj (a : InputWords k) (u : EnvironmentWords k) :
        (V b)ᴴ a u = (m4TensorAmp a b u : ℂ) := by
      change star (m4TensorAmp a b u : ℂ) = _
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.mul_apply (M := V b * ρ)]
    simp only [hAdj, Matrix.mul_apply (M := V b)]
    simp_rw [V, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro a' _
    ring
  rw [H]
  exact (Finset.sum_nonneg (fun b _ => (hρ.mul_mul_conjTranspose_same (V b)).nonneg)).posSemidef

theorem embedSector_psd {k : ℕ} (A : Finset (Fin k))
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) (hσ : σ.PosSemidef) :
    (embedSector A σ).PosSemidef := by
  let E : Matrix (InputWords k) (ActiveWords A) ℂ :=
    fun u v => if sectorWord A v=u then 1 else 0
  have H : embedSector A σ = E * σ * Eᴴ := by
    ext u v
    have hAdj (a : ActiveWords A) (v : InputWords k) :
        Eᴴ a v = if sectorWord A a = v then 1 else 0 := by
      change star (if sectorWord A a = v then (1:ℂ) else 0) = _
      split <;> simp
    simp only [embedSector, Fintype.sum_prod_type, Matrix.mul_apply (M := E * σ),
      Matrix.mul_apply (M := E), hAdj]
    simp_rw [E, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro a' _
    by_cases h : sectorWord A a'=u <;> by_cases h' : sectorWord A a=v <;> simp [h,h']
  rw [H]
  exact hσ.mul_mul_conjTranspose_same E

theorem sectorRestReference_psd {k : ℕ} (j : Fin k) (A : Finset (Fin k)) (hj : j ∉ A)
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) (hσ : σ.PosSemidef) :
    (sectorRestReference j A σ).PosSemidef := by
  let f (x : OtherWords j) := joinSite j (0,x)
  have hR : sectorRestReference j A σ = (m4NativeEnvironment (embedSector A σ)).submatrix f f := by
    ext u v
    have H := congrArg (fun M : Matrix (Fin 3 × OtherWords j) (Fin 3 × OtherWords j) ℂ =>
        M (0,u) (0,v)) (native_inactive_site_kronecker j A hj σ)
    change _ = m4NativeEnvironment (embedSector A σ) (f u) (f v)
    symm
    change m4NativeEnvironment (embedSector A σ) (f u) (f v) =
      ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ sectorRestReference j A σ) (0,u) (0,v) at H
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul] at H
    exact H
  rw [hR]
  exact (native_environment_psd _ (embedSector_psd _ _ hσ)).submatrix f

noncomputable def inactiveSiteReference {k : ℕ} (j : Fin k)
    (m : Finset (Fin k) → ℝ)
    (σ : ∀ A : Finset (Fin k), Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    Matrix (OtherWords j) (OtherWords j) ℂ :=
  ∑ A, if j∈A then 0 else m A • sectorRestReference j A (σ A)

theorem inactiveSiteReference_psd {k : ℕ} (j : Fin k)
    (m : Finset (Fin k) → ℝ) (hm : ∀ A, 0 ≤ m A)
    (σ : ∀ A : Finset (Fin k), Matrix (ActiveWords A) (ActiveWords A) ℂ)
    (hσ : ∀ A, (σ A).PosSemidef) : (inactiveSiteReference j m σ).PosSemidef := by
  unfold inactiveSiteReference
  apply Matrix.nonneg_iff_posSemidef.mp
  apply Finset.sum_nonneg
  intro A _
  by_cases hj : j∈A
  · simp [hj]
  · rw [ite_eq_right hj]
    exact ((sectorRestReference_psd j A hj _ (hσ A)).smul (hm A)).nonneg

theorem native_inactive_site_mixture_kronecker {k : ℕ} (j : Fin k)
    (m : Finset (Fin k) → ℝ)
    (σ : ∀ A : Finset (Fin k), Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    Matrix.reindex (splitSite j) (splitSite j)
      (m4NativeEnvironment (sectorMixture (fun A => if j∈A then 0 else m A) σ)) =
    (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ inactiveSiteReference j m σ := by
  ext x y
  change m4NativeEnvironment (sectorMixture (fun A => if j∈A then 0 else m A) σ)
    (joinSite j x) (joinSite j y) = _
  rw [native_environment_sector_mixture, Matrix.kroneckerMap_apply]
  simp only [inactiveSiteReference, Matrix.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : j∈A
  · simp [h]
  · have HE := congrArg (fun M : Matrix (Fin 3 × OtherWords j) (Fin 3 × OtherWords j) ℂ =>
        M x y) (native_inactive_site_kronecker j A h (σ A))
    have H : σ A (restrictWord A (joinSite j x)) (restrictWord A (joinSite j y)) *
          sectorResetFactor A (joinSite j x) (joinSite j y) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) x.1 y.1 * sectorRestReference j A (σ A) x.2 y.2 := by
      change m4NativeEnvironment (embedSector A (σ A)) (joinSite j x) (joinSite j y) =
         ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ sectorRestReference j A (σ A)) x y at HE
      rw [native_environment_embedded_sector, Matrix.kroneckerMap_apply] at HE
      exact HE
    simp only [h, ite_false, H, Matrix.smul_apply, Complex.real_smul]
    ring

/-- At the selected site, a positive-likelihood posterior keeps exactly the
same inactive reference, independent of the new active weights and matrices.
Changing the selected site changes the inactive sector set, and this theorem
does not claim that the reference is shared across different sites. -/
theorem selected_site_reference_posterior {k : ℕ} (j : Fin k) (t : ℝ)
    (ht : t ≠ 0) (m z : Finset (Fin k) → ℝ)
    (σ σ' : ∀ A : Finset (Fin k), Matrix (ActiveWords A) (ActiveWords A) ℂ)
    (hσ : ∀ A, j ∉ A → σ' A = σ A) :
    inactiveSiteReference j (fun A => m A * (if j∈A then z A else t)/t) σ' =
      inactiveSiteReference j m σ := by
  unfold inactiveSiteReference
  apply Finset.sum_congr rfl
  intro A _
  by_cases hi : j∈A
  · simp [hi]
  · simp only [hi, ite_false, hσ A hi, mul_div_cancel_right₀ _ ht]

#print axioms m4LocalEnv_exact
#print axioms native_inactive_site_mixture_kronecker
#print axioms selected_site_reference_posterior
#print axioms sectorRestReference_psd
#print axioms native_inactive_site_kronecker
#print axioms native_environment_sector_pinch
#print axioms native_environment_sector_mixture
#print axioms native_environment_embedded_sector
#print axioms m4NativeEnvironment_exact
end PlatypusV2.M4HalfDamping
