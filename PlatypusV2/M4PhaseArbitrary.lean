module
public import PlatypusV2.M4FiniteDesignPhase

@[expose] public section

namespace PlatypusV2.M4PhaseArbitrary
open scoped BigOperators

noncomputable def ζ (P : ℕ) : ℂ := Complex.exp (((2*Real.pi/P : ℝ) : ℂ) * Complex.I)

theorem phase_pow_eq_one_iff (P : ℕ) (hP : 0<P) (n : ℕ) : ζ P ^ n = 1 ↔ P ∣ n := by
  have hP0 : (P:ℝ) ≠ 0 := (Nat.cast_pos.mpr hP).ne'
  unfold ζ
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z,hz⟩
    have hm := congrArg Complex.im hz
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_one, mul_zero,
      zero_mul, add_zero, zero_add] at hm
    norm_num [Complex.mul_re, Complex.mul_im] at hm
    have hh : (n : ℝ) * (2*Real.pi) / (P:ℝ) = (z:ℝ)*(2*Real.pi) := by
      linear_combination hm
    have hc := (div_eq_iff hP0).mp hh
    have he : (n : ℝ) = (P:ℝ) * (z : ℝ) := by
      apply (mul_right_cancel₀ Real.pi_ne_zero)
      linear_combination (1/2) * hc
    exact Int.natCast_dvd_natCast.mp ⟨z, by exact_mod_cast he⟩
  · rintro ⟨q,rfl⟩
    refine ⟨(q : ℤ), ?_⟩
    push_cast
    have hPC : (P:ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    field_simp [hP0,hPC]

theorem phase_star (P : ℕ) (hP : 0<P) : star (ζ P) = ζ P^(P-1) := by
  have hN : ‖ζ P‖ = 1 := by unfold ζ; exact Complex.norm_exp_ofReal_mul_I _
  have hs : Complex.normSq (ζ P) = 1 := by rw [Complex.normSq_eq_norm_sq,hN,one_pow]
  have h1 : ζ P * star (ζ P) = 1 := by
    simpa only [Complex.star_def, hs, Complex.ofReal_one] using Complex.mul_conj (ζ P)
  have hPow : ζ P^P = 1 := (phase_pow_eq_one_iff P hP P).2 (dvd_refl _)
  have hn : ζ P ≠ 0 := by unfold ζ; exact Complex.exp_ne_zero _
  apply mul_left_cancel₀ hn
  rw [h1, ← pow_succ', Nat.sub_add_cancel (show 1≤P by omega),hPow]

theorem phase_character_orthogonality {P a b : ℕ} (ha : a<P) (hb : b<P) :
    (∑ k ∈ Finset.range P, (ζ P ^ (a+(P-1)*b)) ^ k) = if a=b then (P:ℂ) else 0 := by
  have hP : 0<P := by omega
  have hh : a+(P-1)*b+b = a+P*b := by
    calc
      _ = a+((P-1)+1)*b := by ring
      _ = _ := by rw [Nat.sub_add_cancel (show 1≤P by omega)]
  have hd : (P ∣ a+(P-1)*b) ↔ a=b := by
    constructor
    · intro h
      have hL : (a+(P-1)*b+b)%P=b := by
        simp only [Nat.add_mod (a+(P-1)*b) b P, Nat.mod_eq_zero_of_dvd h,
          zero_add,Nat.mod_eq_of_lt hb]
      have hOne : (P*b)%P=0 := by exact Nat.mod_eq_zero_of_dvd (dvd_mul_right P b)
      have hR : (a+P*b)%P=a := by
        rw [Nat.add_mod, hOne,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt ha]
      rw [hh,hR] at hL
      exact hL
    · intro h
      subst a
      have h0 : b+(P-1)*b=P*b := by
        calc
          _ = ((P-1)+1)*b := by ring
          _ = _ := by rw [Nat.sub_add_cancel (show 1≤P by omega)]
      rw [h0]
      exact dvd_mul_right _ _
  by_cases hab : a=b
  · have hz := (phase_pow_eq_one_iff P hP _).2 (hd.2 hab)
    rw [hz, ite_eq_left hab]
    simp
  · have hz : ζ P^(a+(P-1)*b) ≠ 1 := fun h => hab (hd.1 ((phase_pow_eq_one_iff P hP _).1 h))
    rw [ite_eq_right hab, geom_sum_eq hz]
    have hpow : (ζ P^(a+(P-1)*b))^P = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, (phase_pow_eq_one_iff P hP P).2 (dvd_refl _), one_pow]
    rw [hpow, sub_self, zero_div]


theorem phase_two_coordinate_orthogonality {P m : ℕ} (hm : m<P) (a b : Fin 3 → ℕ)
    (ha : a 0+a 1+a 2=m) (hb : b 0+b 1+b 2=m) :
    (∑ k ∈ Finset.range P, ∑ l ∈ Finset.range P,
      (ζ P^(a 0+(P-1)*b 0))^k * (ζ P^(a 1+(P-1)*b 1))^l) =
      if a=b then (P:ℂ)^2 else 0 := by
  classical
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [phase_character_orthogonality (by omega) (by omega),
    phase_character_orthogonality (by omega) (by omega)]
  have h : a=b ↔ a 0=b 0 ∧ a 1=b 1 := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨h0,h1⟩
      funext j
      fin_cases j
      · exact h0
      · exact h1
      · norm_num at *; omega
  rw [ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)]
  by_cases h0 : a 0=b 0 <;> by_cases h1 : a 1=b 1 <;> simp [h0,h1,pow_two]

#print axioms phase_character_orthogonality
#print axioms phase_two_coordinate_orthogonality
end PlatypusV2.M4PhaseArbitrary
