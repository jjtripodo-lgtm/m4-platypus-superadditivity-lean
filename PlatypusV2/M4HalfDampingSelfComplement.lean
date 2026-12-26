module
public import PlatypusV2.M4HalfDampingWitness

@[expose] public section

/-! At damping 1/2 the actual local amplitude is unchanged by switching the
receiver and environment. The finite checked statement below preserves that
identity at every tensor power and on arbitrary complex inputs. -/

namespace PlatypusV2.M4HalfDamping

theorem dampingAmp_swap (a b e : Fin 2) : dampingAmp a b e = dampingAmp a e b := by
  fin_cases a <;> fin_cases b <;> fin_cases e <;> rfl

abbrev HalfDampingWords (n : ℕ) := Fin n → Fin 2

noncomputable def halfTensorAmp {n : ℕ}
    (a b e : HalfDampingWords n) : ℝ :=
  ∏ i : Fin n, dampingAmp (a i) (b i) (e i)

theorem halfTensorAmp_swap {n : ℕ}
    (a b e : HalfDampingWords n) : halfTensorAmp a b e = halfTensorAmp a e b := by
  unfold halfTensorAmp
  exact Finset.prod_congr rfl (fun i _ => dampingAmp_swap (a i) (b i) (e i))

noncomputable def halfReceiver {n : ℕ}
    (ρ : Matrix (HalfDampingWords n) (HalfDampingWords n) ℂ) :
    Matrix (HalfDampingWords n) (HalfDampingWords n) ℂ :=
  fun b b' => ∑ e, ∑ a, ∑ a', ρ a a' * (halfTensorAmp a b e : ℂ) * (halfTensorAmp a' b' e : ℂ)

noncomputable def halfEnvironment {n : ℕ}
    (ρ : Matrix (HalfDampingWords n) (HalfDampingWords n) ℂ) :
    Matrix (HalfDampingWords n) (HalfDampingWords n) ℂ :=
  fun e e' => ∑ b, ∑ a, ∑ a', ρ a a' * (halfTensorAmp a b e : ℂ) * (halfTensorAmp a' b e' : ℂ)

theorem halfDamping_all_block_receiver_eq_environment {n : ℕ}
    (ρ : Matrix (HalfDampingWords n) (HalfDampingWords n) ℂ) :
    halfReceiver ρ = halfEnvironment ρ := by
  unfold halfReceiver halfEnvironment
  ext b b'
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  rw [halfTensorAmp_swap a e b, halfTensorAmp_swap a' e b']

/-- Exact zero entropy difference for any common entropy convention on these
outputs, for every block, even on a complex input with joint coherences. -/
theorem halfDamping_all_block_entropy_difference_zero {n : ℕ}
    (ρ : Matrix (HalfDampingWords n) (HalfDampingWords n) ℂ)
    (S : Matrix (HalfDampingWords n) (HalfDampingWords n) ℂ → ℝ) :
    S (halfReceiver ρ) - S (halfEnvironment ρ) = 0 := by
  rw [halfDamping_all_block_receiver_eq_environment, sub_self]

#print axioms halfDamping_all_block_receiver_eq_environment
#print axioms halfDamping_all_block_entropy_difference_zero

end PlatypusV2.M4HalfDamping
