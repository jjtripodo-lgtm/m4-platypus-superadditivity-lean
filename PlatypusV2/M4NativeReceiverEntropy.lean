module
public import PlatypusV2.M4NativeReceiver
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-! Closed receiver Shannon entropy of the actual activation-sector reset law. -/
namespace PlatypusV2.M4HalfDamping
open scoped BigOperators

/-- Conditional reset-word law for the receiver given one active set. -/
noncomputable def conditionalReceiver {k : ℕ} (A : Finset (Fin k)) (b : InputWords k) : ℝ :=
  ∏ i : Fin k, if i∈A then (if b i=3 then 1 else 0) else (if b i=3 then 0 else 1/3)

theorem conditionalReceiver_total {k : ℕ} (A : Finset (Fin k)) :
    (∑ b : InputWords k, conditionalReceiver A b) = 1 := by
  unfold conditionalReceiver
  rw [← Fintype.prod_sum (fun i : Fin k => fun b : Fin 4 =>
    if i∈A then (if b=3 then (1:ℝ) else 0) else (if b=3 then 0 else 1/3))]
  have H (i : Fin k) : (∑ b : Fin 4, if i∈A then (if b=3 then (1:ℝ) else 0) else
      (if b=3 then 0 else 1/3)) = 1 := by
    by_cases h : i∈A <;> norm_num [h,Fin.sum_univ_succ]
  simp only [H, Finset.prod_const_one]

theorem conditionalReceiver_matching {k : ℕ} (A : Finset (Fin k)) (b : InputWords k) :
    conditionalReceiver A b =
       if receiverMask b=A then receiverResetWeight b else 0 := by
  by_cases h : receiverMask b=A
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i _
    have hi := Finset.ext_iff.mp h i
    have hB : b i=3 ↔ i∈A := by simpa [receiverMask] using hi
    by_cases h1 : b i=3
    · simp [h1, hB.mp h1]
    · have hiA : i ∉ A := fun hh => h1 (hB.mpr hh)
      simp [h1, hiA]
  · rw [ite_eq_right h]
    have H : ∃ i : Fin k, (i∈A ∧ b i≠3) ∨ (i∉A ∧ b i=3) := by
      by_contra HH
      apply h
      ext i
      simp only [receiverMask, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        by_contra hz
        exact HH ⟨i,Or.inr ⟨hz,hi⟩⟩
      · intro hi
        by_contra hz
        exact HH ⟨i,Or.inl ⟨hi,hz⟩⟩
    obtain ⟨i,hi⟩ := H
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases hi with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb]

def numResets {k : ℕ} (A : Finset (Fin k)) : ℕ :=
  (Finset.univ.filter (fun i => i∉A)).card

private theorem receiverResetWeight_pow {k : ℕ} (b : InputWords k) :
    receiverResetWeight b = (1/3:ℝ) ^ numResets (receiverMask b) := by
  symm
  unfold numResets receiverResetWeight
  rw [← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : b i=3 <;> simp [receiverMask,hi]

theorem conditionalReceiver_entropy {k : ℕ} (A : Finset (Fin k)) :
    (∑ b : InputWords k, Real.negMulLog (conditionalReceiver A b)) =
      (numResets A : ℝ) * Real.log 3 := by
  have H (b : InputWords k) :
      Real.negMulLog (conditionalReceiver A b) =
        conditionalReceiver A b * ((numResets A : ℝ)*Real.log 3) := by
    by_cases h : receiverMask b=A
    · rw [conditionalReceiver_matching, ite_eq_left h, receiverResetWeight_pow, h]
      unfold Real.negMulLog
      rw [Real.log_pow, Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (3:ℝ)≠0),
        Real.log_one]
      ring
    · rw [conditionalReceiver_matching, ite_eq_right h, Real.negMulLog_zero, zero_mul]
  simp_rw [H]
  rw [← Finset.sum_mul, conditionalReceiver_total, one_mul]

/-- For any sector mass function, the physically induced receiver's Shannon
entropy is sector entropy plus its exact linear reset contribution. -/
theorem sector_receiver_shannon_entropy {k : ℕ} (m : Finset (Fin k) → ℝ) :
    (∑ b : InputWords k, Real.negMulLog (m (receiverMask b) * receiverResetWeight b)) =
      (∑ A, Real.negMulLog (m A)) +
        ∑ A, m A * ((numResets A : ℝ)*Real.log 3) := by
  have H (b : InputWords k) :
      Real.negMulLog (m (receiverMask b) * receiverResetWeight b) =
        ∑ A, Real.negMulLog (m A * conditionalReceiver A b) := by
    simp_rw [conditionalReceiver_matching]
    symm
    rw [Finset.sum_eq_single (receiverMask b)]
    · simp only [ite_true]
    · intro A _ ha
      rw [ite_eq_right (Ne.symm ha), mul_zero, Real.negMulLog_zero]
    · simp
  simp_rw [H]
  rw [Finset.sum_comm]
  simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, conditionalReceiver_total,
    one_mul, ← Finset.mul_sum, conditionalReceiver_entropy]

#print axioms conditionalReceiver_total
#print axioms sector_receiver_shannon_entropy
end PlatypusV2.M4HalfDamping
