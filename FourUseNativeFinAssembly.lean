module
public import PlatypusV2.M4HalfDampingWitness
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace PlatypusV2.FourUse
open PlatypusV2.M4HalfDamping

def m4NativeInputIndex : Option (Fin 3) → Fin 4
  | none => 0
  | some t => t.succ

def m4NativeReceiverIndex : Fin 3 ⊕ Unit → Fin 4
  | .inl t => t.castSucc
  | .inr _ => 3

theorem m4Amp_sum_index (x : Option (Fin 3)) (r : Fin 3 ⊕ Unit) (e : Fin 3) :
    m4Amp (m4NativeInputIndex x) (m4NativeReceiverIndex r) e =
      match x, r with
      | none, .inl i => if i = e then resetAmp0 else 0
      | some i, .inr _ => if i = e then 1 else 0
      | _, _ => 0 := by
  cases x with
  | none =>
    cases r with
    | inl i =>
      have h : i.val = e.val ↔ i = e := ⟨Fin.ext, congrArg Fin.val⟩
      simp [m4Amp, m4NativeInputIndex, m4NativeReceiverIndex, h]
    | inr u =>
      have he : (3 : ℕ) ≠ e.val := by omega
      simp [m4Amp, m4NativeInputIndex, m4NativeReceiverIndex, he]
  | some i =>
    cases r with
    | inl t =>
      have ht : (t.castSucc : Fin 4) ≠ 3 := by
        intro h
        have hh := congrArg Fin.val h
        simp at hh
        omega
      simp [m4Amp, m4NativeInputIndex, m4NativeReceiverIndex, ht]
    | inr u =>
      have h : i.val = e.val ↔ i = e := ⟨Fin.ext, congrArg Fin.val⟩
      simp [m4Amp, m4NativeInputIndex, m4NativeReceiverIndex, h]

def m4NativeInputEquiv : Option (Fin 3) ≃ Fin 4 where
  toFun := m4NativeInputIndex
  invFun := Fin.cases none some
  left_inv x := by cases x <;> simp [m4NativeInputIndex]
  right_inv a := by refine Fin.cases ?_ (fun i => ?_) a <;> simp [m4NativeInputIndex]

def m4NativeReceiverEquiv : Fin 3 ⊕ Unit ≃ Fin 4 where
  toFun := m4NativeReceiverIndex
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by
    cases x with
    | inl i => simp [m4NativeReceiverIndex]
    | inr u => cases u; rfl
  right_inv a := by
    refine Fin.lastCases ?_ (fun i => ?_) a
    · rfl
    · simp [m4NativeReceiverIndex]

open scoped BigOperators

theorem tensorize_stinespring_entries {I : Type*} [Fintype I] [DecidableEq I]
    {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (f : ∀ i, A i → B i → ℂ) (g : I → ℂ)
    (h : ∀ i, (∑ a, ∑ b, f i a b) = g i) :
    (∑ x : ∀ i, A i, ∑ y : ∀ i, B i, ∏ i, f i (x i) (y i)) = ∏ i, g i := by
  simp_rw [← Fintype.prod_sum]
  rw [← Fintype.prod_sum (fun i a => ∑ b : B i, f i a b)]
  simp_rw [h]

#print axioms PlatypusV2.FourUse.tensorize_stinespring_entries
#print axioms PlatypusV2.FourUse.m4NativeInputEquiv
#print axioms PlatypusV2.FourUse.m4NativeReceiverEquiv
#print axioms PlatypusV2.FourUse.m4Amp_sum_index
end PlatypusV2.FourUse
