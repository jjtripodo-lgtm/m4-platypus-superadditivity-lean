module
public import PlatypusV2.M4PhaseArbitrary
public import PlatypusV2.M4FiniteQuadrature

@[expose] public section

namespace PlatypusV2.M4AnyProjectiveMoment
open scoped BigOperators
open PlatypusV2.M4FiniteDesignPhase (Counts countSet coeff)
open PlatypusV2.M4FiniteQuadrature (exists_finite_dirichlet3_quadrature)
open PlatypusV2.M4PhaseArbitrary (ζ phase_star phase_two_coordinate_orthogonality)

private theorem count_sum {m : ℕ} {a : Counts} (ha : a ∈ countSet m) :
    a 0+a 1+a 2=m := by
  simpa only [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 ha).1

noncomputable def phaseVec (P k l : ℕ) (i : Fin 3) : ℂ :=
  if i=0 then ζ P^k else if i=1 then ζ P^l else 1

noncomputable def phaseMon (P : ℕ) (a : Counts) (k l : ℕ) : ℂ :=
  ζ P^(k*a 0) * ζ P^(l*a 1)

private theorem phaseMon_pair {P : ℕ} (hP : 0<P) (a b : Counts) (k l : ℕ) :
    phaseMon P a k l * star (phaseMon P b k l) =
      (ζ P^(a 0+(P-1)*b 0))^k * (ζ P^(a 1+(P-1)*b 1))^l := by
  unfold phaseMon
  simp only [star_mul,star_pow,phase_star P hP, ← pow_mul]
  calc
    _ = ζ P^(k*a 0 + (P-1)*(k*b 0)) * ζ P^(l*a 1+(P-1)*(l*b 1)) := by
      rw [pow_add,pow_add]
      ring
    _ = _ := by congr 1 <;> congr 1 <;> ring

private theorem phase_expand (P : ℕ) (x : Fin 3 → ℂ) (m k l : ℕ) :
    (∑ i : Fin 3, x i * phaseVec P k l i)^m =
      ∑ a ∈ countSet m, coeff x a * phaseMon P a k l := by
  unfold countSet
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  apply Finset.sum_congr rfl
  intro a _
  simp [coeff,phaseMon,phaseVec,Fin.prod_univ_three,mul_pow,← pow_mul]
  ring

private theorem sum_swap_four {L R A B C : Type*} [AddCommMonoid C]
    (l : Finset L) (r : Finset R) (a : Finset A) (b : Finset B) (f : L → R → A → B → C) :
    (∑ k ∈ l, ∑ j ∈ r, ∑ x ∈ a, ∑ y ∈ b, f k j x y) =
    ∑ x ∈ a, ∑ y ∈ b, ∑ k ∈ l, ∑ j ∈ r, f k j x y := by
  calc
    _ = ∑ k ∈ l, ∑ x ∈ a, ∑ y ∈ b, ∑ j ∈ r, f k j x y := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ x ∈ a, ∑ k ∈ l, ∑ y ∈ b, ∑ j ∈ r, f k j x y := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm

private theorem coefficient_norm_sq (x : Fin 3 → ℂ) (a : Counts) :
    coeff x a * star (coeff x a) =
      (((Nat.multinomial Finset.univ a : ℝ)^2 *
        ∏ i : Fin 3, (Complex.normSq (x i))^(a i) : ℝ) : ℂ) := by
  unfold coeff
  push_cast
  have h (i : Fin 3) :
      ((Complex.normSq (x i) : ℝ) : ℂ) = x i * star (x i) := by
    simpa only [Complex.star_def] using (Complex.mul_conj (x i)).symm
  have hs (n : ℕ) : star (n:ℂ)=(n:ℂ) := map_natCast (starRingEnd ℂ) n
  simp_rw [h,mul_pow, Finset.prod_mul_distrib,star_mul,star_prod,star_pow,hs]
  ring

noncomputable def phaseNormSum (P m : ℕ) (x : Fin 3 → ℂ) : ℝ :=
  ∑ k ∈ Finset.range P, ∑ l ∈ Finset.range P,
    (Complex.normSq (∑ i : Fin 3, x i * phaseVec P k l i))^m

/-- Exact arbitrary-order phase aggregation of literal complex amplitudes. -/
theorem actual_phase_norm_moment (P : ℕ) (x : Fin 3 → ℂ) {m : ℕ} (hm : m<P) :
    phaseNormSum P m x =
      (P:ℝ)^2 * ∑ a ∈ countSet m, (Nat.multinomial Finset.univ a : ℝ)^2 *
        ∏ i : Fin 3, (Complex.normSq (x i))^(a i) := by
  classical
  apply Complex.ofReal_injective
  unfold phaseNormSum
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast]
  have h (z : ℂ) : ((Complex.normSq z : ℝ) : ℂ) = z * star z := by
    simpa only [Complex.star_def] using (Complex.mul_conj z).symm
  simp_rw [h,mul_pow,← star_pow,phase_expand,star_sum,star_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_swap_four]
  apply Finset.sum_congr rfl
  intro a ha
  have hterm (b : Counts) (hb : b ∈ countSet m) :
      (∑ k ∈ Finset.range P, ∑ l ∈ Finset.range P,
        coeff x a * phaseMon P a k l * (star (phaseMon P b k l) * star (coeff x b))) =
      if b=a then (P:ℂ)^2 * (coeff x a * star (coeff x b)) else 0 := by
    calc
      _ = (coeff x a * star (coeff x b)) * ∑ k ∈ Finset.range P, ∑ l ∈ Finset.range P,
          phaseMon P a k l * star (phaseMon P b k l) := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = _ := by
        simp_rw [phaseMon_pair (show 0<P by omega)]
        rw [phase_two_coordinate_orthogonality hm a b (count_sum ha) (count_sum hb)]
        by_cases h0 : b=a
        · subst b
          simp only [ite_true]
          ring
        · simp [h0,Ne.symm h0]
  rw [Finset.sum_congr rfl hterm,Finset.sum_ite_eq',ite_eq_left ha]
  rw [coefficient_norm_sq]
  push_cast
  ring

#print axioms actual_phase_norm_moment

private theorem phaseVec_normSq (P k l : ℕ) (d : Fin 3) :
    Complex.normSq (phaseVec P k l d) = 1 := by
  have hζ : Complex.normSq (ζ P) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    unfold ζ
    rw [Complex.norm_exp_ofReal_mul_I, one_pow]
  fin_cases d <;> simp [phaseVec,map_pow,hζ]

noncomputable def physical_vector (P : ℕ) (r : Fin 3 → ℝ) (k l : ℕ) (d : Fin 3) : ℂ :=
  (Real.sqrt (r d):ℂ)*star (phaseVec P k l d)

private theorem physical_vector_unit (P : ℕ) (r : Fin 3 → ℝ) (k l : ℕ)
    (hr : ∀ i, 0≤r i) (hs : ∑ i, r i=1) :
    ∑ d, Complex.normSq (physical_vector P r k l d)=1 := by
  unfold physical_vector
  simp only [Complex.normSq_mul,Complex.normSq_ofReal,Complex.star_def,Complex.normSq_conj,
    phaseVec_normSq,mul_one,Real.mul_self_sqrt (hr _)]
  exact hs

private theorem physical_overlap (P : ℕ) (r : Fin 3 → ℝ) (k l : ℕ) (ψ : Fin 3 → ℂ) :
    (∑ d, star (physical_vector P r k l d)*ψ d) =
      ∑ d, ((Real.sqrt (r d):ℂ)*ψ d) * phaseVec P k l d := by
  apply Finset.sum_congr rfl
  intro d _
  unfold physical_vector
  rw [star_mul,star_star]
  simp only [Complex.star_def,Complex.conj_ofReal]
  ring

private theorem radial_count_coefficient {I : Type} [Fintype I] {D m : ℕ}
    (r : I → Fin 3 → ℝ) (w : I → ℝ)
    (hMom : ∀ a b c : ℕ, a+b+c≤D →
      (∑ i, w i*(r i 0)^a*(r i 1)^b*(r i 2)^c) =
        2*(a.factorial:ℝ)*b.factorial*c.factorial/(a+b+c+2).factorial)
    (hm : m≤D) (a : Counts) (ha : a ∈ countSet m) :
    (Nat.multinomial Finset.univ a : ℝ)^2 * (∑ i, w i * ∏ d : Fin 3,(r i d)^(a d)) =
      (2/((m+1:ℝ)*(m+2:ℝ))) * (Nat.multinomial Finset.univ a : ℝ) := by
  have hc := count_sum ha
  have hN : ((Nat.factorial (a 0) : ℝ) * Nat.factorial (a 1) * Nat.factorial (a 2)) *
      (Nat.multinomial Finset.univ a : ℝ) = Nat.factorial m := by
    have h := Nat.multinomial_spec (Finset.univ : Finset (Fin 3)) a
    rw [Fin.prod_univ_three,Fin.sum_univ_three,hc] at h
    exact_mod_cast h
  have hEq : (∑ i, w i * ∏ d : Fin 3,(r i d)^(a d)) =
      (∑ i, w i*(r i 0)^(a 0)*(r i 1)^(a 1)*(r i 2)^(a 2)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.prod_univ_three]
    ring
  rw [hEq,hMom _ _ _ (hc.symm ▸ hm),hc]
  calc
    _ = 2 * (Nat.multinomial Finset.univ a : ℝ) *
        (((Nat.factorial (a 0) : ℝ) * Nat.factorial (a 1) * Nat.factorial (a 2)) *
          (Nat.multinomial Finset.univ a : ℝ)) / Nat.factorial (m+2) := by ring
    _ = _ := by
      rw [hN]
      simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      field_simp; ring

/-- Exact normalized finite complex projective moments of every degree at
most D. No massive enumeration is involved: positive radial cubature and
literal cyclic phase cancellation provide all coefficients. -/
theorem exists_finite_complex_projective_moments (D : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (v : I → Fin 3 → ℂ) (w : I → ℝ),
      (∀ i, ∑ d, Complex.normSq (v i d)=1) ∧ (∀ i, 0≤w i) ∧ (∑ i, w i)=1 ∧
      ∀ (ψ : Fin 3 → ℂ) (m : ℕ), m≤D →
        (∑ i, w i * (Complex.normSq (∑ d, star (v i d)*ψ d))^m) =
          (2/((m+1:ℝ)*(m+2:ℝ))) * (∑ d, Complex.normSq (ψ d))^m := by
  classical
  obtain ⟨I,hI,r,w,hr,hs,hw,ht,hMom⟩ := exists_finite_dirichlet3_quadrature D
  let P := D+1
  have hP : (P:ℝ) ≠ 0 := by
    exact_mod_cast (show P≠0 from Nat.succ_ne_zero D)
  let V (x : I × Fin P × Fin P) := physical_vector P (r x.1) x.2.1.val x.2.2.val
  let W (x : I × Fin P × Fin P) := w x.1 / (P:ℝ)^2
  have hV (x) : ∑ d, Complex.normSq (V x d)=1 :=
    physical_vector_unit _ _ _ _ (hr x.1) (hs x.1)
  have hW (x) : 0≤W x := div_nonneg (hw x.1) (sq_nonneg _)
  have hSum : ∑ x, W x=1 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i, w i := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [W, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
        field_simp [hP]
      _ = _ := ht
  refine ⟨I×Fin P×Fin P,inferInstance,V,W,hV,hW,hSum,?_⟩
  intro ψ m hm
  let x (i : I) (d : Fin 3) := (Real.sqrt (r i d):ℂ) * ψ d
  have hx (i : I) (d : Fin 3) :
      Complex.normSq (x i d)=r i d*Complex.normSq (ψ d) := by
    unfold x
    rw [Complex.normSq_mul,Complex.normSq_ofReal,Real.mul_self_sqrt (hr i d)]
  have hInner (i : I) :
      (∑ k : Fin P, ∑ l : Fin P, (Complex.normSq (∑ d, star (V (i,k,l) d)*ψ d))^m) =
        phaseNormSum P m (x i) := by
    unfold V phaseNormSum
    simp_rw [physical_overlap]
    change (∑ k : Fin P, ∑ l : Fin P,
      (Complex.normSq (∑ d, x i d * phaseVec P k.val l.val d))^m) = _
    calc
      _ = ∑ k : Fin P, ∑ l ∈ Finset.range P,
          (Complex.normSq (∑ d, x i d * phaseVec P k.val l d))^m := by
        apply Finset.sum_congr rfl
        intro k _
        exact Fin.sum_univ_eq_sum_range (fun l : ℕ =>
          (Complex.normSq (∑ d, x i d * phaseVec P k.val l d))^m) P
      _ = _ := Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑ l ∈ Finset.range P,
        (Complex.normSq (∑ d, x i d * phaseVec P k l d))^m) P
  have hExpand :
      (∑ j, W j*(Complex.normSq (∑ d,star (V j d)*ψ d))^m) =
      ∑ a ∈ countSet m, (Nat.multinomial Finset.univ a : ℝ)^2 *
        (∑ i, w i * ∏ d : Fin 3,(r i d)^(a d)) *
        (∏ d : Fin 3,(Complex.normSq (ψ d))^(a d)) := by
    have hMP : m<P := by dsimp [P]; omega
    simp only [Fintype.sum_prod_type]
    change (∑ i, ∑ k : Fin P, ∑ l : Fin P, (w i/(P:ℝ)^2)*
        (Complex.normSq (∑ d, star (V (i,k,l) d)*ψ d))^m) = _
    simp_rw [← Finset.mul_sum,hInner,actual_phase_norm_moment P _ hMP]
    have hterm (i : I) :
        (w i/(P:ℝ)^2) * ((P:ℝ)^2 *
          ∑ a ∈ countSet m,(Nat.multinomial Finset.univ a : ℝ)^2 *
            ∏ d : Fin 3,(Complex.normSq (x i d))^(a d)) =
        ∑ a ∈ countSet m,w i*(Nat.multinomial Finset.univ a : ℝ)^2 *
          (∏ d : Fin 3,(r i d)^(a d))*(∏ d : Fin 3,(Complex.normSq (ψ d))^(a d)) := by
      rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hP),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [hx,mul_pow,Finset.prod_mul_distrib]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hExpand,Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [radial_count_coefficient r w hMom hm a ha]
  ring

#print axioms exists_finite_complex_projective_moments

end PlatypusV2.M4AnyProjectiveMoment
