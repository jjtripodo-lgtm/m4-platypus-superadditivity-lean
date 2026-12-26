module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Finite fourth-root phase and sampling identities for disjoint code bins.
Only the purely finite second moments are checked here. -/
namespace PlatypusV2.PhaseBins
open scoped BigOperators

def fourthPhase (p : Fin 4) : ℂ := Complex.I ^ p.val

private theorem phaseOneCoordinate {a b : ℕ} (ha : a≤2) (hb : b≤2) :
    (∑ q : Fin 4, fourthPhase q ^ a * star (fourthPhase q) ^ b) =
      if a=b then (4:ℂ) else 0 := by
  interval_cases a <;> interval_cases b <;>
    apply Complex.ext <;>
    norm_num [Fin.sum_univ_succ,fourthPhase,pow_succ,Complex.star_def,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
 
variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem power_indicator_product (f : A→ℂ) (a : A) :
    (∏ x, f x ^ (if x=a then 1 else 0 : ℕ))=f a := by
  have H : ∀ x, f x ^ (if x=a then (1:ℕ) else 0) =
      if x=a then f a else 1 := by
    intro x
    by_cases h : x=a
    · simp [h]
    · simp [h]
  simp only [H,Finset.prod_ite_eq',Finset.mem_univ,ite_true]

/-- Exact unnormalized fourth moment, including all overlapping-index cases.
Only one pair is required off diagonal; the right side tests ordered, not
unordered, equality. -/
theorem fourth_phase_ordered_pair (x y u v : A) (hxy : x≠y) :
    (∑ f : A→Fin 4, fourthPhase (f x) * star (fourthPhase (f y)) *
      star (fourthPhase (f u)) * fourthPhase (f v)) =
      if x=u ∧ y=v then (4:ℂ)^Fintype.card A else 0 := by
  let p (i : A) := (if i=x then (1:ℕ) else 0)+(if i=v then 1 else 0)
  let m (i : A) := (if i=y then (1:ℕ) else 0)+(if i=u then 1 else 0)
  have hpb (i : A) : p i≤2 := by
    unfold p
    split <;> split <;> omega
  have hmb (i : A) : m i≤2 := by
    unfold m
    split <;> split <;> omega
  have hF (f : A→Fin 4) :
      fourthPhase (f x) * star (fourthPhase (f y)) * star (fourthPhase (f u)) * fourthPhase (f v) =
      ∏ i, (fourthPhase (f i))^(p i) * star (fourthPhase (f i))^(m i) := by
    simp only [p,m,pow_add,Finset.prod_mul_distrib,power_indicator_product]
    ring
  simp only [hF]
  rw [← Fintype.prod_sum (fun i q => fourthPhase q ^ p i * star (fourthPhase q) ^ m i)]
  simp_rw [phaseOneCoordinate (hpb _) (hmb _)]
  have hPM : (∀ i, p i=m i) ↔ x=u ∧ y=v := by
    constructor
    · intro H
      have hx : x=u := by
        by_contra h
        have Hx := H x
        simp only [p,m,hxy,h,ite_false,ite_true,add_zero] at Hx
        omega
      refine ⟨hx,?_⟩
      have Hy := H y
      by_contra hy
      simp [p,m,← hx,Ne.symm hxy,hy] at Hy
    · rintro ⟨rfl,rfl⟩ i
      simp [p,m,add_comm]
  by_cases H : x=u ∧ y=v
  · simp [(hPM.2 H),H]
  · obtain ⟨i,hi⟩ := not_forall.mp (fun h => H (hPM.1 h))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi),ite_eq_right H]

#print axioms fourth_phase_ordered_pair

/-- Uniform arithmetic average over all permutations. A bin is just a set
of selected positions; no partition or coverage premise appears. -/
noncomputable def permMean (f : Equiv.Perm A → ℝ) : ℝ :=
  (∑ σ, f σ)/(Fintype.card (Equiv.Perm A):ℝ)

private theorem perm_card_cast_pos : 0 < (Fintype.card (Equiv.Perm A):ℝ) := by
  let _ : Nonempty (Equiv.Perm A) := ⟨Equiv.refl _⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

private theorem permMean_const (c : ℝ) : permMean (fun _ : Equiv.Perm A => c)=c := by
  unfold permMean
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ perm_card_cast_pos.ne']

private theorem permMean_sum {I : Type*} (S : Finset I) (F : I → Equiv.Perm A → ℝ) :
    permMean (fun σ => ∑ x ∈ S,F x σ) = ∑ x ∈ S,permMean (F x) := by
  unfold permMean
  rw [Finset.sum_comm,Finset.sum_div]

private theorem permMean_mul_const (f : Equiv.Perm A → ℝ) (c : ℝ) :
    permMean (fun σ => c*f σ)=c*permMean f := by
  unfold permMean
  rw [← Finset.mul_sum,mul_div_assoc]

private def permAfter (τ : Equiv.Perm A) : Equiv.Perm A ≃ Equiv.Perm A where
  toFun σ := σ.trans τ
  invFun σ := σ.trans τ.symm
  left_inv σ := by ext x; exact τ.symm_apply_apply (σ x)
  right_inv σ := by ext x; exact τ.apply_symm_apply (σ x)

private theorem permMean_reindex_after (τ : Equiv.Perm A) (f : Equiv.Perm A → ℝ) :
    permMean (fun σ => f (σ.trans τ))=permMean f := by
  unfold permMean
  exact congrArg (fun z : ℝ => z/(Fintype.card (Equiv.Perm A):ℝ))
    (Equiv.sum_comp (permAfter τ) f)

def binOcc (S : Finset A) (σ : Equiv.Perm A) (x : A) : ℝ :=
  if σ.symm x∈S then 1 else 0

omit [Fintype A] in
private theorem binOcc_after (S : Finset A) (σ τ : Equiv.Perm A) (x : A) :
    binOcc S (σ.trans τ) (τ x)=binOcc S σ x := by
  simp [binOcc]

private theorem binOcc_total (S : Finset A) (σ : Equiv.Perm A) :
    (∑ x, binOcc S σ x)=(S.card:ℝ) := by
  rw [← Equiv.sum_comp σ]
  simp only [binOcc,Equiv.symm_apply_apply]
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun x => x∈S)=S := by
    ext x
    simp
  rw [h]
  simp

omit [Fintype A] in
private theorem binOcc_square (S : Finset A) (σ : Equiv.Perm A) (x : A) :
    binOcc S σ x * binOcc S σ x=binOcc S σ x := by
  unfold binOcc
  split <;> norm_num

/-- Uniform inclusion of a single value in a bin; other positions are irrelevant. -/
theorem perm_bin_single (S : Finset A) (x : A) :
    permMean (fun σ => binOcc S σ x)=(S.card:ℝ)/(Fintype.card A:ℝ) := by
  have hc : 0<(Fintype.card A:ℝ) := by
    let _ : Nonempty A := ⟨x⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hSym (y : A) : permMean (fun σ => binOcc S σ y)=permMean (fun σ => binOcc S σ x) := by
    let τ := Equiv.swap x y
    calc
      _ = permMean (fun σ => binOcc S (σ.trans τ) y) := (permMean_reindex_after τ _).symm
      _ = _ := by
        congr 1
        funext σ
        rw [← Equiv.swap_apply_left x y]
        exact binOcc_after S σ τ x
  have H : (Fintype.card A:ℝ) * permMean (fun σ => binOcc S σ x)=(S.card:ℝ) := by
    calc
      _ = ∑ y,permMean (fun σ => binOcc S σ y) := by
        simp only [hSym,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ = permMean (fun σ => ∑ y,binOcc S σ y) := (permMean_sum Finset.univ _).symm
      _ = _ := by simp only [binOcc_total,permMean_const]
  exact (eq_div_iff hc.ne').2 (by simpa only [mul_comm] using H)

private theorem perm_bin_pair_erase_total (S : Finset A) (x : A) (σ : Equiv.Perm A) :
    (∑ y ∈ Finset.univ.erase x, binOcc S σ x * binOcc S σ y)=
      ((S.card:ℝ)-1)*binOcc S σ x := by
  rw [← Finset.mul_sum]
  have H := Finset.sum_erase_add Finset.univ (fun y => binOcc S σ y) (Finset.mem_univ x)
  rw [binOcc_total] at H
  have hSub := eq_sub_iff_add_eq.mpr H
  rw [hSub,mul_sub,binOcc_square]
  ring

/-- Uniform ordered two-value inclusion, also when the bin leaves some
positions unused. -/
theorem perm_bin_distinct_pair (S : Finset A) (x y : A) (hxy : x≠y) :
    permMean (fun σ => binOcc S σ x * binOcc S σ y)=
      (S.card:ℝ)*((S.card:ℝ)-1)/((Fintype.card A:ℝ)*((Fintype.card A:ℝ)-1)) := by
  have hA : 1<Fintype.card A := Fintype.one_lt_card_iff_nontrivial.mpr ⟨x,y,hxy⟩
  have hA' : 1<(Fintype.card A:ℝ) := by exact_mod_cast hA
  have hS (z : A) (hz : z≠x) :
      permMean (fun σ => binOcc S σ x * binOcc S σ z) =
        permMean (fun σ => binOcc S σ x * binOcc S σ y) := by
    let τ := Equiv.swap y z
    have hx : τ x=x := Equiv.swap_apply_of_ne_of_ne hxy (Ne.symm hz)
    have hz' : τ y=z := Equiv.swap_apply_left y z
    calc
      _ = permMean (fun σ => binOcc S (σ.trans τ) x * binOcc S (σ.trans τ) z) :=
          (permMean_reindex_after τ _).symm
      _ = _ := by
        congr 1
        funext σ
        have h1 := binOcc_after S σ τ x
        have h2 := binOcc_after S σ τ y
        rw [hx] at h1
        rw [hz'] at h2
        rw [h1,h2]
  let p := permMean (fun σ => binOcc S σ x * binOcc S σ y)
  have H : ((Fintype.card A:ℝ)-1)*p =
        ((S.card:ℝ)-1)*((S.card:ℝ)/(Fintype.card A:ℝ)) := by
    calc
      _ = ∑ z ∈ Finset.univ.erase x, permMean (fun σ => binOcc S σ x * binOcc S σ z) := by
        rw [Finset.sum_congr rfl (fun z hz => hS z (Finset.ne_of_mem_erase hz))]
        simp [p,Finset.card_erase_of_mem (Finset.mem_univ x),
          Nat.cast_sub (show 1≤Fintype.card A by omega),nsmul_eq_mul]
      _ = permMean (fun σ =>∑ z ∈ Finset.univ.erase x, binOcc S σ x * binOcc S σ z) :=
          (permMean_sum _ _).symm
      _ = _ := by simp only [perm_bin_pair_erase_total,permMean_mul_const,perm_bin_single]
  change p=_
  apply (eq_div_iff (mul_ne_zero (by linarith) (by linarith))).2
  calc
    _ = (Fintype.card A:ℝ)*(((Fintype.card A:ℝ)-1)*p) := by ring
    _ = _ := by rw [H]; field_simp

#print axioms perm_bin_single
#print axioms perm_bin_distinct_pair

/-- Exact variance for a centered real population sampled in a fixed bin
of a uniform random permutation. No requirement that other bins exist or
that the bin covers all positions is imposed. -/
theorem perm_bin_variance_centered (S : Finset A) (hL : 0<S.card)
    (hD : 1<Fintype.card A) (g : A→ℝ) (hg : ∑ x, g x=0) :
    permMean (fun σ => ((∑ x, binOcc S σ x*g x)/(S.card:ℝ))^2) =
      ((Fintype.card A:ℝ)-(S.card:ℝ))/
      ((S.card:ℝ)*(Fintype.card A:ℝ)*((Fintype.card A:ℝ)-1)) * ∑ x,(g x)^2 := by
  let a := (S.card:ℝ)/(Fintype.card A:ℝ)
  let b := (S.card:ℝ)*((S.card:ℝ)-1)/((Fintype.card A:ℝ)*((Fintype.card A:ℝ)-1))
  have he (x y : A) :
      permMean (fun σ => (binOcc S σ x*g x)*(binOcc S σ y*g y)) =
        g x*g y*(if x=y then a else b) := by
    have H : (fun σ => (binOcc S σ x*g x)*(binOcc S σ y*g y)) =
        fun σ => (g x*g y)*(binOcc S σ x*binOcc S σ y) := by
      funext σ
      ring
    rw [H,permMean_mul_const]
    by_cases h : x=y
    · subst y
      simp only [binOcc_square,perm_bin_single,ite_true,a]
    · simp only [h,ite_false,perm_bin_distinct_pair S x y h,b]
  have hf (σ : Equiv.Perm A) :
      (∑ x,binOcc S σ x*g x)^2 =
      ∑ x, ∑ y,(binOcc S σ x*g x)*(binOcc S σ y*g y) := by
    rw [pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hInner (x : A) : (∑ y,g x*g y*(if x=y then a else b))=(a-b)*(g x)^2 := by
    rw [← Finset.sum_erase_add Finset.univ (fun y => g x*g y*(if x=y then a else b)) (Finset.mem_univ x)]
    have hE : (∑ y ∈ Finset.univ.erase x,g x*g y*(if x=y then a else b)) =
        ∑ y ∈ Finset.univ.erase x,g x*g y*b := by
      exact Finset.sum_congr rfl fun y hy => by
        rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hy))]
    have hG : (∑ y ∈ Finset.univ.erase x,g y)= -g x :=
      by linarith only [(Finset.sum_erase_add Finset.univ g (Finset.mem_univ x)).trans hg]
    rw [hE,← Finset.sum_mul,← Finset.mul_sum,hG,ite_eq_left rfl]
    ring
  have hRaw : permMean (fun σ => (∑ x,binOcc S σ x*g x)^2)=(a-b)*∑ x,(g x)^2 := by
    simp_rw [hf,permMean_sum,he,hInner,← Finset.mul_sum]
  have hl : 0<(S.card:ℝ) := Nat.cast_pos.mpr hL
  have hd : 1<(Fintype.card A:ℝ) := by exact_mod_cast hD
  have hscale : (fun σ => ((∑ x, binOcc S σ x*g x)/(S.card:ℝ))^2) =
      fun σ => ((S.card:ℝ)^2)⁻¹*((∑ x,binOcc S σ x*g x)^2) := by
    funext σ
    rw [div_pow,div_eq_mul_inv,mul_comm]
  rw [hscale,permMean_mul_const,hRaw]
  dsimp [a,b]
  field_simp
  ring

/-- Arbitrary population variance, centered at its true uniform mean. -/
theorem perm_bin_variance (S : Finset A) (hL : 0<S.card) (hD : 1<Fintype.card A)
    (f : A→ℝ) :
    let μ := (∑ x,f x)/(Fintype.card A:ℝ)
    permMean (fun σ => ((∑ x,binOcc S σ x*f x)/(S.card:ℝ) - μ)^2) =
      ((Fintype.card A:ℝ)-(S.card:ℝ))/
      ((S.card:ℝ)*(Fintype.card A:ℝ)*((Fintype.card A:ℝ)-1)) * ∑ x,(f x-μ)^2 := by
  let μ := (∑ x,f x)/(Fintype.card A:ℝ)
  have hl : 0<(S.card:ℝ) := Nat.cast_pos.mpr hL
  have hd : 1<(Fintype.card A:ℝ) := by exact_mod_cast hD
  have hcenter : (∑ x,(f x-μ))=0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    dsimp [μ]
    field_simp
    ring
  have hc (σ : Equiv.Perm A) :
      (∑ x,binOcc S σ x * (f x-μ))/(S.card:ℝ) =
        (∑ x,binOcc S σ x*f x)/(S.card:ℝ) - μ := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,binOcc_total]
    field_simp
  simpa only [hc] using perm_bin_variance_centered S hL hD (fun x => f x-μ) hcenter

/-- The rounded assignment of L=floor(D/K) words to each bin retains at
least half of the D positions, so the unused words do not change exponent. -/
theorem full_equal_bins_at_least_half {D K : ℕ} (hK : 0<K) (hKD : K≤D) :
    K*(D/K)≤D ∧ D≤2*(K*(D/K)) := by
  have hmod := Nat.mod_add_div D K
  have hR := Nat.mod_lt D hK
  have hKL : K ≤ K*(D/K) := Nat.le_mul_of_pos_right K (Nat.div_pos hKD hK)
  omega

#print axioms perm_bin_variance_centered
#print axioms perm_bin_variance
#print axioms full_equal_bins_at_least_half

/-- Sum the exact sampling variance over any finite coordinate family.
Taking real and imaginary coordinates gives the Frobenius contribution
used by the block-diagonal part of the phase-bin argument. -/
theorem perm_bin_variance_sum_coordinates {J : Type*} [Fintype J]
    (S : Finset A) (hL : 0<S.card) (hD : 1<Fintype.card A) (f : A→J→ℝ) :
    let μ (j : J) := (∑ x,f x j)/(Fintype.card A:ℝ)
    permMean (fun σ => ∑ j, ((∑ x,binOcc S σ x*f x j)/(S.card:ℝ) - μ j)^2) =
      ((Fintype.card A:ℝ)-(S.card:ℝ))/
      ((S.card:ℝ)*(Fintype.card A:ℝ)*((Fintype.card A:ℝ)-1)) * ∑ x,∑ j,(f x j-μ j)^2 := by
  simp only [permMean_sum,perm_bin_variance S hL hD,← Finset.mul_sum]
  rw [Finset.sum_comm]

#print axioms perm_bin_variance_sum_coordinates

abbrev OffDiagPair (A : Type*) := {p : A×A // p.1≠p.2}

def offDiagCharacter (f : A→Fin 4) (i : OffDiagPair A) : ℂ :=
  fourthPhase (f i.1.1)*star (fourthPhase (f i.1.2))

theorem offDiagCharacter_orthogonality (i j : OffDiagPair A) :
    (∑ f : A→Fin 4, offDiagCharacter f i * star (offDiagCharacter f j)) =
      if i=j then (4:ℂ)^Fintype.card A else 0 := by
  have hEq : (i.1.1=j.1.1 ∧ i.1.2=j.1.2) ↔ i=j := by
    constructor
    · rintro ⟨h₁,h₂⟩
      exact Subtype.ext (Prod.ext h₁ h₂)
    · rintro rfl
      exact ⟨rfl,rfl⟩
  calc
    _ = ∑ f : A→Fin 4, fourthPhase (f i.1.1)*star (fourthPhase (f i.1.2))*
        star (fourthPhase (f j.1.1))*fourthPhase (f j.1.2) := by
      refine Finset.sum_congr rfl (fun f _ => ?_)
      simp only [offDiagCharacter,star_mul,star_star]
      ring
    _ = _ := by simp only [fourth_phase_ordered_pair _ _ _ _ i.2,hEq]

/-- Exact quadratic cross-pair cancellation off the input diagonal. This is
the finite phase component of the decoupling identity; no Gaussian or Haar
phase model is used. -/
theorem offDiagCharacter_parseval (c : OffDiagPair A→ℂ) :
    (∑ f : A→Fin 4, Complex.normSq (∑ i,c i*offDiagCharacter f i)) =
      (4:ℝ)^Fintype.card A * ∑ i, Complex.normSq (c i) := by
  let Y (f : A→Fin 4) := ∑ i,c i*offDiagCharacter f i
  have hF (f : A→Fin 4) : Y f * star (Y f) =
      ∑ i,∑ j,(c i*star (c j))*(offDiagCharacter f i * star (offDiagCharacter f j)) := by
    unfold Y
    rw [star_sum,Finset.sum_mul]
    simp only [Finset.mul_sum,star_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have H : (∑ f : A→Fin 4,Y f * star (Y f)) =
      (4:ℂ)^Fintype.card A * ∑ i,c i*star (c i) := by
    simp only [hF]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i,∑ j,(c i*star (c j))*(∑ f : A→Fin 4,offDiagCharacter f i * star (offDiagCharacter f j)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = _ := by
        simp only [offDiagCharacter_orthogonality,Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
  have h := congrArg Complex.re H
  simp only [Complex.star_def, Complex.mul_conj,Complex.re_sum] at h
  have h4 : (4:ℂ)=((4:ℝ):ℂ) := by norm_num
  rw [h4,← Complex.ofReal_sum,← Complex.ofReal_pow,← Complex.ofReal_mul] at h
  simpa only [Y,Complex.ofReal_re] using h

#print axioms offDiagCharacter_orthogonality
#print axioms offDiagCharacter_parseval

end PlatypusV2.PhaseBins
