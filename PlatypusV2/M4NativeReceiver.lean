module
public import PlatypusV2.M4NativeSectors

@[expose] public section

namespace PlatypusV2.M4HalfDamping
open Matrix
open scoped BigOperators

noncomputable def m4LocalRec (a a' b b' : Fin 4) : ℝ :=
  ∑ e : Fin 3, m4Amp a b e * m4Amp a' b' e

noncomputable def m4RecKernel (a a' b b' : Fin 4) : ℝ :=
  if a = 0 then
    if a' = 0 then (if b=b' ∧ b≠3 then 1/3 else 0)
    else if b.val+1=a'.val ∧ b'=3 then resetAmp0 else 0
  else
    if a' = 0 then (if b=3 ∧ b'.val+1=a.val then resetAmp0 else 0)
    else if a=a' ∧ b=3 ∧ b'=3 then 1 else 0

set_option maxHeartbeats 3000000 in
theorem m4LocalRec_exact (a a' b b' : Fin 4) :
    m4LocalRec a a' b b' = m4RecKernel a a' b b' := by
  have hSq : resetAmp0 * resetAmp0 = (1/3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [m4LocalRec, m4RecKernel, m4Amp, Fin.sum_univ_succ, hSq]

noncomputable def m4NativeReceiver {k : ℕ}
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) : Matrix (InputWords k) (InputWords k) ℂ :=
  fun b b' => ∑ e : EnvironmentWords k, ∑ a : InputWords k, ∑ a' : InputWords k,
    ρ a a' * (m4TensorAmp a b e : ℂ) * (m4TensorAmp a' b' e : ℂ)

/-- Actual tensor contraction of the receiver's environmental output. -/
theorem m4NativeReceiver_exact {k : ℕ}
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) (b b' : InputWords k) :
    m4NativeReceiver ρ b b' =
      ∑ a : InputWords k, ∑ a' : InputWords k, ρ a a' *
        ∏ i : Fin k, ((m4RecKernel (a i) (a' i) (b i) (b' i)) : ℂ) := by
  have hFactor (a a' : InputWords k) :
      (∑ e : EnvironmentWords k, (m4TensorAmp a b e : ℂ) * (m4TensorAmp a' b' e : ℂ)) =
        ∏ i : Fin k, (m4RecKernel (a i) (a' i) (b i) (b' i) : ℂ) := by
    unfold m4TensorAmp
    push_cast
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i : Fin k => fun e : Fin 3 =>
      (m4Amp (a i) (b i) e : ℂ) * (m4Amp (a' i) (b' i) e : ℂ))]
    apply Finset.prod_congr rfl
    intro i _
    rw [← m4LocalRec_exact]
    unfold m4LocalRec
    push_cast
    rfl
  unfold m4NativeReceiver
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a' _
  simp_rw [mul_assoc, ← Finset.mul_sum, hFactor]

private theorem m4RecKernel_mask (a a' b b' : Fin 4)
    (hn : m4RecKernel a a' b b' ≠ 0) :
    (a ≠ 0 ↔ b = 3) ∧ (a' ≠ 0 ↔ b' = 3) := by
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [m4RecKernel] at *

private theorem m4RecKernel_diag_on_mask (a a' b b' : Fin 4)
    (hn : m4RecKernel a a' b b' ≠ 0) (hmask : (a ≠ 0 ↔ a' ≠ 0)) : b=b' := by
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [m4RecKernel] at *

/-- Native input activation-sector pinching gives exactly the completely
dephased receiver matrix. Its diagonal is retained entrywise, for every
complex input and every block length. -/
theorem native_receiver_sector_pinch_diagonal {k : ℕ}
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) :
    m4NativeReceiver (pinchSectorInput ρ) =
      Matrix.diagonal (fun b => m4NativeReceiver ρ b b) := by
  ext b b'
  by_cases hb : b=b'
  · subst b'
    rw [Matrix.diagonal_apply_eq, m4NativeReceiver_exact, m4NativeReceiver_exact]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro a' _
    let c : ℂ := ∏ i : Fin k, (m4RecKernel (a i) (a' i) (b i) (b i) : ℂ)
    by_cases h0 : c=0
    · change _ * c = _ * c
      simp [h0]
    have hn (i : Fin k) : m4RecKernel (a i) (a' i) (b i) (b i) ≠ 0 := by
      intro hz
      apply h0
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hz, Complex.ofReal_zero]
    have hEq : activeMask a = activeMask a' := by
      ext i
      simp only [activeMask, Finset.mem_filter, Finset.mem_univ, true_and]
      have H := m4RecKernel_mask (a i) (a' i) (b i) (b i) (hn i)
      exact H.1.trans H.2.symm
    simp only [pinchSectorInput, hEq, ite_true]
  · rw [Matrix.diagonal_apply_ne _ hb, m4NativeReceiver_exact]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro a' _
    by_cases ha : activeMask a = activeMask a'
    · have hi : ∃ i : Fin k, b i ≠ b' i := by
        by_contra H
        apply hb
        funext i
        by_contra hi
        exact H ⟨i,hi⟩
      obtain ⟨i,hi⟩ := hi
      have hc : m4RecKernel (a i) (a' i) (b i) (b' i)=0 := by
        by_contra H
        apply hi
        apply m4RecKernel_diag_on_mask _ _ _ _ H
        have ht := Finset.ext_iff.mp ha i
        simpa only [activeMask, Finset.mem_filter, Finset.mem_univ, true_and] using ht
      have hProd : (∏ i : Fin k, (m4RecKernel (a i) (a' i) (b i) (b' i) : ℂ)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [hc, Complex.ofReal_zero]
      rw [hProd, mul_zero]
    · simp only [pinchSectorInput, ha, ite_false, zero_mul]

def receiverMask {k : ℕ} (b : InputWords k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => b i = 3)

noncomputable def receiverResetWeight {k : ℕ} (b : InputWords k) : ℝ :=
  ∏ i : Fin k, if b i = 3 then 1 else 1/3

noncomputable def inputSectorMass {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ)
    (A : Finset (Fin k)) : ℂ :=
  ∑ a : InputWords k, if activeMask a=A then ρ a a else 0

private theorem diagonal_kernel_nonzero (a a' b : Fin 4)
    (h : m4RecKernel a a' b b ≠ 0) : a=a' := by
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> norm_num [m4RecKernel] at *

private theorem diag_kernel_matched (a b : Fin 4) (h : (a≠0 ↔ b=3)) :
    m4RecKernel a a b b = if b=3 then 1 else 1/3 := by
  fin_cases a <;> fin_cases b <;> norm_num [m4RecKernel] at *

private theorem diagonal_mask_product {k : ℕ} (a b : InputWords k) :
    (∏ i : Fin k, (m4RecKernel (a i) (a i) (b i) (b i) : ℂ)) =
      if activeMask a=receiverMask b then (receiverResetWeight b : ℂ) else 0 := by
  by_cases h : activeMask a=receiverMask b
  · rw [ite_eq_left h]
    unfold receiverResetWeight
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    have H := Finset.ext_iff.mp h i
    have H' : a i≠0 ↔ b i=3 := by
      simpa only [activeMask, receiverMask, Finset.mem_filter, Finset.mem_univ, true_and] using H
    rw [diag_kernel_matched _ _ H']

  · rw [ite_eq_right h]
    have H : ∃ i : Fin k, m4RecKernel (a i) (a i) (b i) (b i)=0 := by
      by_contra HH
      apply h
      ext i
      simp only [activeMask, receiverMask, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (m4RecKernel_mask (a i) (a i) (b i) (b i) (fun hz => HH ⟨i,hz⟩)).1
    obtain ⟨i,hi⟩ := H
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hi, Complex.ofReal_zero]

/-- Exact diagonal receiver law: a sector mass times the conditional uniform
reset-word probability. This diagonal law holds on every complex input;
the full output after input-sector pinching is diagonal. -/
theorem native_receiver_diagonal_sector_law {k : ℕ}
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) (b : InputWords k) :
    m4NativeReceiver ρ b b =
      inputSectorMass ρ (receiverMask b) * (receiverResetWeight b : ℂ) := by
  rw [m4NativeReceiver_exact]
  have hD (a : InputWords k) :
      (∑ a' : InputWords k, ρ a a' *
        ∏ i : Fin k, (m4RecKernel (a i) (a' i) (b i) (b i) : ℂ)) =
      ρ a a * ∏ i : Fin k, (m4RecKernel (a i) (a i) (b i) (b i) : ℂ) := by
    rw [Finset.sum_eq_single a]
    · intro a' _ ha'
      have hZ : ∃ i : Fin k, m4RecKernel (a i) (a' i) (b i) (b i)=0 := by
        by_contra HH
        apply ha'
        funext i
        exact (diagonal_kernel_nonzero (a i) (a' i) (b i) (fun h => HH ⟨i,h⟩)).symm
      obtain ⟨i,hi⟩ := hZ
      have hProd : (∏ i : Fin k, (m4RecKernel (a i) (a' i) (b i) (b i) : ℂ))=0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [hi, Complex.ofReal_zero]
      rw [hProd, mul_zero]
    · simp
  simp_rw [hD, diagonal_mask_product]
  unfold inputSectorMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : activeMask a=receiverMask b <;> simp [ha]

open scoped MatrixOrder ComplexOrder

theorem native_receiver_psd {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ)
    (hρ : ρ.PosSemidef) : (m4NativeReceiver ρ).PosSemidef := by
  let V (e : EnvironmentWords k) : Matrix (InputWords k) (InputWords k) ℂ :=
    fun b a => (m4TensorAmp a b e : ℂ)
  have H : m4NativeReceiver ρ = ∑ e : EnvironmentWords k, V e * ρ * (V e)ᴴ := by
    ext b b'
    simp only [m4NativeReceiver, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro e _
    have hAdj (a : InputWords k) (c : InputWords k) :
        (V e)ᴴ a c = (m4TensorAmp a c e : ℂ) := by
      change star (m4TensorAmp a c e : ℂ) = _
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.mul_apply (M := V e * ρ)]
    simp only [hAdj, Matrix.mul_apply (M := V e)]
    simp_rw [V, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro a' _
    ring
  rw [H]
  exact (Finset.sum_nonneg (fun e _ => (hρ.mul_mul_conjTranspose_same (V e)).nonneg)).posSemidef

private theorem m4_env_kernel_trace (a a' : Fin 4) :
    (∑ e : Fin 3, (m4EnvKernel a a' e e : ℂ)) = if a=a' then 1 else 0 := by
  fin_cases a <;> fin_cases a' <;> norm_num [m4EnvKernel, Fin.sum_univ_succ]

theorem m4_native_environment_trace {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ) :
    (m4NativeEnvironment ρ).trace = ρ.trace := by
  have hContract (a a' : InputWords k) :
      (∑ e : EnvironmentWords k, ∏ i : Fin k, (m4EnvKernel (a i) (a' i) (e i) (e i) : ℂ)) =
       if a=a' then 1 else 0 := by
    rw [← Fintype.prod_sum (fun i : Fin k => fun e : Fin 3 =>
      (m4EnvKernel (a i) (a' i) e e : ℂ))]
    simp_rw [m4_env_kernel_trace]
    by_cases h : a=a'
    · subst a'; simp
    · rw [ite_eq_right h]
      have H : ∃ i : Fin k, a i≠a' i := by
        by_contra HH
        apply h
        funext i
        by_contra H
        exact HH ⟨i,H⟩
      obtain ⟨i,hi⟩ := H
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [ite_eq_right hi]
  change (∑ e, m4NativeEnvironment ρ e e) = ∑ a, ρ a a
  simp_rw [m4NativeEnvironment_exact]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hContract, mul_ite, mul_one, mul_zero]
  simp

#print axioms native_receiver_psd
#print axioms m4_native_environment_trace
#print axioms native_receiver_diagonal_sector_law
#print axioms m4LocalRec_exact
#print axioms m4NativeReceiver_exact
#print axioms native_receiver_sector_pinch_diagonal
end PlatypusV2.M4HalfDamping
