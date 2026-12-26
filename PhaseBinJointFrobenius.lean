module
public import PhaseBinFiniteMoments
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Full finite phase-bin variance in coordinate form.
No typicality, quantum decoding, or rate theorem occurs in this file. -/
namespace PlatypusV2.PhaseBins
open scoped BigOperators
open Finset

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private theorem fourthPhase_normSq (q : Fin 4) : Complex.normSq (fourthPhase q)=1 := by
  rw [fourthPhase,map_pow,Complex.normSq_I,one_pow]

private theorem fourthPhase_unit (q : Fin 4) : fourthPhase q * star (fourthPhase q)=1 := by
  rw [Complex.star_def,Complex.mul_conj,fourthPhase_normSq,Complex.ofReal_one]

private theorem offDiagCharacter_sum_zero (i : OffDiagPair A) :
    (∑ f : A→Fin 4,offDiagCharacter f i)=0 := by
  have H := fourth_phase_ordered_pair i.1.1 i.1.2 i.1.1 i.1.1 i.2
  have hL (f : A→Fin 4) :
      fourthPhase (f i.1.1)*star (fourthPhase (f i.1.2))*
        star (fourthPhase (f i.1.1))*fourthPhase (f i.1.1) =
        offDiagCharacter f i := by
    unfold offDiagCharacter
    calc
      _ = (fourthPhase (f i.1.1)*star (fourthPhase (f i.1.2))) *
        (fourthPhase (f i.1.1)*star (fourthPhase (f i.1.1))) := by ring
      _ = _ := by rw [fourthPhase_unit,mul_one]
  simpa only [hL,true_and,ite_eq_right (Ne.symm i.2)] using H

noncomputable def phaseMean (F : (A→Fin 4)→ℝ) : ℝ :=
  (∑ f,F f)/(4:ℝ)^Fintype.card A

private theorem phaseMean_sum {I : Type*} (s : Finset I) (f : I→(A→Fin 4)→ℝ) :
    phaseMean (fun w => ∑ i∈s,f i w)=∑ i∈s,phaseMean (f i) := by
  unfold phaseMean
  rw [Finset.sum_comm,Finset.sum_div]

private theorem phaseMean_add (f g : (A→Fin 4)→ℝ) :
    phaseMean (fun w=>f w+g w)=phaseMean f+phaseMean g := by
  simp [phaseMean,Finset.sum_add_distrib,add_div]

private theorem phaseMean_const (c : ℝ) :
    phaseMean (fun _ : A→Fin 4 => c)=c := by
  unfold phaseMean
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp

private theorem permMean_add (f g : Equiv.Perm A→ℝ) :
    permMean (fun w=>f w+g w)=permMean f+permMean g := by
  simp [permMean,Finset.sum_add_distrib,add_div]

private theorem permMean_sum {I : Type*} (s : Finset I) (f : I→Equiv.Perm A→ℝ) :
    permMean (fun w => ∑ i∈s,f i w)=∑ i∈s,permMean (f i) := by
  unfold permMean
  rw [Finset.sum_comm,Finset.sum_div]

private theorem permMean_mul (f : Equiv.Perm A→ℝ) (c : ℝ) :
    permMean (fun w=>c*f w)=c*permMean f := by
  unfold permMean
  rw [← Finset.mul_sum,mul_div_assoc]

/-- Exact phase expectation of the squared magnitude with a deterministic
diagonal term. Both the cross term and mismatched ordered pairs vanish. -/
theorem phaseMean_normSq_add_offDiag (z : ℂ) (c : OffDiagPair A→ℂ) :
    phaseMean (fun f=> Complex.normSq (z + ∑ i,c i*offDiagCharacter f i)) =
      Complex.normSq z+∑ i,Complex.normSq (c i) := by
  let Y (f : A→Fin 4) := ∑ i,c i*offDiagCharacter f i
  have hY : (∑ f,Y f)=0 := by
    unfold Y
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,offDiagCharacter_sum_zero,mul_zero,Finset.sum_const_zero]
  have hC : phaseMean (fun f=>2*(z*(starRingEnd ℂ) (Y f)).re)=0 := by
    unfold phaseMean
    rw [← Finset.mul_sum,← Complex.re_sum,← Finset.mul_sum,← map_sum,hY]
    simp
  have hP : phaseMean (fun f=>Complex.normSq (Y f))=∑ i,Complex.normSq (c i) := by
    unfold phaseMean
    rw [offDiagCharacter_parseval]
    field_simp
  change phaseMean (fun f=>Complex.normSq (z+Y f))=_
  simp only [Complex.normSq_add,phaseMean_add,phaseMean_const,hC,hP,add_zero]

noncomputable def diagonalPopulationMean (g : A→A→ℂ) : ℂ :=
  ((Fintype.card A:ℝ)⁻¹:ℝ) • (∑ x,g x x)

noncomputable def binDiagonalDifference (S : Finset A) (g : A→A→ℂ) (σ : Equiv.Perm A) : ℂ :=
  ((S.card:ℝ)⁻¹:ℝ) • (∑ x,binOcc S σ x • g x x) - diagonalPopulationMean g

/-- Coordinate-wise complex sampling variance. Summing this identity over
the environment matrix entries gives the diagonal Frobenius contribution. -/
theorem perm_bin_variance_complex (S : Finset A) (hS : 0<S.card) (hA : 1<Fintype.card A)
    (g : A→A→ℂ) :
    permMean (fun σ=>Complex.normSq (binDiagonalDifference S g σ)) =
      ((Fintype.card A:ℝ)-(S.card:ℝ))/((S.card:ℝ)*(Fintype.card A:ℝ)*((Fintype.card A:ℝ)-1)) *
      ∑ x,Complex.normSq (g x x-diagonalPopulationMean g) := by
  have hre (σ : Equiv.Perm A) : (binDiagonalDifference S g σ).re =
      (∑ x,binOcc S σ x * (g x x).re)/(S.card:ℝ) -
      (∑ x,(g x x).re)/(Fintype.card A:ℝ) := by
    simp only [binDiagonalDifference,diagonalPopulationMean,Complex.sub_re,Complex.smul_re,
      smul_eq_mul,Complex.re_sum,div_eq_mul_inv]
    ring
  have him (σ : Equiv.Perm A) : (binDiagonalDifference S g σ).im =
      (∑ x,binOcc S σ x * (g x x).im)/(S.card:ℝ) -
      (∑ x,(g x x).im)/(Fintype.card A:ℝ) := by
    simp only [binDiagonalDifference,diagonalPopulationMean,Complex.sub_im,Complex.smul_im,
      smul_eq_mul,Complex.im_sum,div_eq_mul_inv]
    ring
  simp only [Complex.normSq_apply,← pow_two,hre,him,permMean_add]
  rw [perm_bin_variance S hS hA,perm_bin_variance S hS hA,← mul_add,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [diagonalPopulationMean,Complex.sub_re,Complex.sub_im,Complex.smul_re,
    Complex.smul_im,Complex.re_sum,Complex.im_sum,smul_eq_mul,div_eq_mul_inv]
  ring

private theorem normSq_real_smul (t : ℝ) (z : ℂ) :
    Complex.normSq (t • z)=t^2*Complex.normSq z := by
  simp only [Complex.normSq_apply,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

omit [Fintype A] in
private theorem binOcc_pow_two (S : Finset A) (σ : Equiv.Perm A) (x : A) :
    (binOcc S σ x)^2=binOcc S σ x := by
  unfold binOcc
  split <;> norm_num

def usedBins (S : B→Finset A) : Finset A := Finset.univ.biUnion S

omit [Fintype A] [DecidableEq B] in
private theorem usedBins_card (S : B→Finset A) (L : ℕ)
    (hS : ∀ b, (S b).card=L) (hd : Pairwise (fun a b => Disjoint (S a) (S b))) :
    (usedBins S).card=Fintype.card B*L := by
  unfold usedBins
  rw [Finset.card_biUnion (fun i _ j _ hij => hd hij)]
  simp [hS]

omit [Fintype A] [DecidableEq B] in
private theorem binOcc_sum_biUnion (S : B→Finset A) (hd : Pairwise (fun a b => Disjoint (S a) (S b)))
    (σ : Equiv.Perm A) (x : A) :
    (∑ b,binOcc (S b) σ x)=binOcc (usedBins S) σ x := by
  classical
  unfold binOcc usedBins
  by_cases h : σ.symm x∈Finset.univ.biUnion S
  · obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp h
    rw [ite_eq_left h,Finset.sum_eq_single b]
    · rw [ite_eq_left hb]
    · intro j hj hjb
      exact ite_eq_right (Finset.disjoint_left.mp (hd (Ne.symm hjb)) hb)
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b hb
    exact ite_eq_right (fun he => h (Finset.mem_biUnion.mpr ⟨b,hb,he⟩))

noncomputable def binConstant (S : B→Finset A) (g : A→A→ℂ)
    (σ : Equiv.Perm A) (a b : B) : ℂ :=
  if a=b then ((Fintype.card B:ℝ)⁻¹:ℝ) • binDiagonalDifference (S a) g σ else 0

noncomputable def binOffCoeff (S : B→Finset A) (L : ℕ) (g : A→A→ℂ)
    (σ : Equiv.Perm A) (a b : B) (i : OffDiagPair A) : ℂ :=
  (((Fintype.card B:ℝ)*(L:ℝ))⁻¹ * (binOcc (S a) σ i.1.1*binOcc (S b) σ i.1.2)) • g i.1.1 i.1.2

noncomputable def binBlockDifference (S : B→Finset A) (L : ℕ) (g : A→A→ℂ)
    (σ : Equiv.Perm A) (f : A→Fin 4) (a b : B) : ℂ :=
  binConstant S g σ a b + ∑ i,binOffCoeff S L g σ a b i * offDiagCharacter f i

private theorem binConstant_normSq_row (S : B→Finset A) (g : A→A→ℂ)
    (σ : Equiv.Perm A) (a : B) :
    (∑ b,Complex.normSq (binConstant S g σ a b)) =
      ((Fintype.card B:ℝ)⁻¹)^2*Complex.normSq (binDiagonalDifference (S a) g σ) := by
  rw [Finset.sum_eq_single a]
  · simp only [binConstant,ite_true,normSq_real_smul]
  · intro j _ hj
    simp [binConstant,Ne.symm hj]
  · simp

private theorem binDiagonal_mean_sum (S : B→Finset A) (L : ℕ) (g : A→A→ℂ)
    (hS : ∀ b,(S b).card=L) (hB : 0<Fintype.card B) (hL : 0<L) (hA : 1<Fintype.card A) :
    permMean (fun σ=>∑ a,∑ b,Complex.normSq (binConstant S g σ a b)) =
      ((Fintype.card A:ℝ)-(L:ℝ))/
      ((Fintype.card B:ℝ)*(L:ℝ)*(Fintype.card A:ℝ)*((Fintype.card A:ℝ)-1)) *
      ∑ x,Complex.normSq (g x x-diagonalPopulationMean g) := by
  simp_rw [binConstant_normSq_row,permMean_sum,permMean_mul]
  have h (b : B) :
      permMean (fun σ=>Complex.normSq (binDiagonalDifference (S b) g σ)) =
        ((Fintype.card A:ℝ)-(L:ℝ))/((L:ℝ)*(Fintype.card A:ℝ)*((Fintype.card A:ℝ)-1)) *
        ∑ x,Complex.normSq (g x x-diagonalPopulationMean g) := by
    simpa only [hS] using perm_bin_variance_complex (S b) (by rw [hS]; exact hL) hA g
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hB' : 0<(Fintype.card B:ℝ) := Nat.cast_pos.mpr hB
  have hA' : 1<(Fintype.card A:ℝ) := by exact_mod_cast hA
  have hL' : 0<(L:ℝ) := Nat.cast_pos.mpr hL
  field_simp

omit [Fintype A] [DecidableEq B] in
private theorem binOffCoeff_normSq (S : B→Finset A) (L : ℕ) (g : A→A→ℂ)
    (σ : Equiv.Perm A) (a b : B) (i : OffDiagPair A) :
    Complex.normSq (binOffCoeff S L g σ a b i)=
      (((Fintype.card B:ℝ)*(L:ℝ))⁻¹)^2*
      (binOcc (S a) σ i.1.1*binOcc (S b) σ i.1.2*Complex.normSq (g i.1.1 i.1.2)) := by
  rw [binOffCoeff,normSq_real_smul,mul_pow,mul_pow,binOcc_pow_two,binOcc_pow_two]
  ring

omit [DecidableEq B] in
private theorem binOff_normSq_sum (S : B→Finset A) (L : ℕ) (g : A→A→ℂ)
    (σ : Equiv.Perm A) (hD : Pairwise (fun a b => Disjoint (S a) (S b))) :
    (∑ a,∑ b,∑ i,Complex.normSq (binOffCoeff S L g σ a b i)) =
      (((Fintype.card B:ℝ)*(L:ℝ))⁻¹)^2*
      ∑ i : OffDiagPair A,
        (binOcc (usedBins S) σ i.1.1*binOcc (usedBins S) σ i.1.2*Complex.normSq (g i.1.1 i.1.2)) := by
  simp only [binOffCoeff_normSq,← Finset.mul_sum]
  congr 1
  let f (a b : B) (i : OffDiagPair A) :=
    binOcc (S a) σ i.1.1*binOcc (S b) σ i.1.2*Complex.normSq (g i.1.1 i.1.2)
  change (∑ a,∑ b,∑ i,f a b i) = _
  calc
    _ = ∑ i,∑ a,∑ b,f a b i := by
      have he (a : B) : (∑ b,∑ i,f a b i) = ∑ i,∑ b,f a b i := Finset.sum_comm
      simp_rw [he]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [f,← Finset.sum_mul,← Finset.mul_sum]
      rw [binOcc_sum_biUnion _ hD,binOcc_sum_biUnion _ hD]

omit [DecidableEq B] in
private theorem binOff_mean_sum (S : B→Finset A) (L : ℕ) (g : A→A→ℂ)
    (hS : ∀ b,(S b).card=L) (hB : 0<Fintype.card B) (hL : 0<L) (hA : 1<Fintype.card A)
    (hd : Pairwise (fun a b => Disjoint (S a) (S b))) :
    permMean (fun σ=>∑ a,∑ b,∑ i,Complex.normSq (binOffCoeff S L g σ a b i)) =
      (((Fintype.card B:ℝ)*(L:ℝ))-1)/
      ((Fintype.card B:ℝ)*(L:ℝ)*(Fintype.card A:ℝ)*((Fintype.card A:ℝ)-1)) *
      ∑ i : OffDiagPair A,Complex.normSq (g i.1.1 i.1.2) := by
  simp only [binOff_normSq_sum S L g _ hd,permMean_mul,permMean_sum]
  have H (i : OffDiagPair A) :
      permMean (fun σ => binOcc (usedBins S) σ i.1.1 * binOcc (usedBins S) σ i.1.2 *
          Complex.normSq (g i.1.1 i.1.2)) =
          ((Fintype.card B:ℝ)*(L:ℝ)*((Fintype.card B:ℝ)*(L:ℝ)-1)/
            ((Fintype.card A:ℝ)*((Fintype.card A:ℝ)-1))) * Complex.normSq (g i.1.1 i.1.2) := by
    simp only [mul_comm _ (Complex.normSq _),permMean_mul,
      perm_bin_distinct_pair (usedBins S) _ _ i.2,usedBins_card S L hS hd,Nat.cast_mul]
  simp only [H,← Finset.mul_sum]
  have hB' : 0<(Fintype.card B:ℝ) := Nat.cast_pos.mpr hB
  have hA' : 1<(Fintype.card A:ℝ) := by exact_mod_cast hA
  have hL' : 0<(L:ℝ) := Nat.cast_pos.mpr hL
  field_simp

/-- Exact joint permutation and phase expectation of the Frobenius error
for a single output-matrix coordinate. All unused positions remain in
the permutation population. -/
theorem phase_bin_joint_second_moment (S : B→Finset A) (L : ℕ) (g : A→A→ℂ)
    (hS : ∀ b,(S b).card=L) (hB : 0<Fintype.card B) (hL : 0<L) (hA : 1<Fintype.card A)
    (hd : Pairwise (fun a b => Disjoint (S a) (S b))) :
    permMean (fun σ=>phaseMean (fun f=>∑ a,∑ b,Complex.normSq (binBlockDifference S L g σ f a b))) =
      ((Fintype.card A:ℝ)-(L:ℝ))/
        ((Fintype.card B:ℝ)*(L:ℝ)*(Fintype.card A:ℝ)*((Fintype.card A:ℝ)-1)) *
        (∑ x,Complex.normSq (g x x-diagonalPopulationMean g)) +
      (((Fintype.card B:ℝ)*(L:ℝ))-1)/
        ((Fintype.card B:ℝ)*(L:ℝ)*(Fintype.card A:ℝ)*((Fintype.card A:ℝ)-1)) *
        (∑ i : OffDiagPair A,Complex.normSq (g i.1.1 i.1.2)) := by
  simp only [phaseMean_sum,binBlockDifference,phaseMean_normSq_add_offDiag,Finset.sum_add_distrib,
    permMean_add,binDiagonal_mean_sum S L g hS hB hL hA,binOff_mean_sum S L g hS hB hL hA hd]
 
#print axioms phaseMean_normSq_add_offDiag
#print axioms perm_bin_variance_complex
#print axioms phase_bin_joint_second_moment

omit [DecidableEq A] in
private theorem real_centered_square_le (f : A→ℝ) (hA : 0<Fintype.card A) :
    (∑ x,(f x-(∑ y,f y)/(Fintype.card A:ℝ))^2) ≤ ∑ x,(f x)^2 := by
  let D := (Fintype.card A:ℝ)
  let μ := (∑ y,f y)/D
  have hD : 0<D := Nat.cast_pos.mpr hA
  have H : (∑ y,f y)=D*μ := by
    dsimp [μ]
    field_simp
  have he (x : A) : (f x-μ)^2 = (f x)^2-(2*μ)*f x+μ^2 := by ring
  change (∑ x,(f x-μ)^2) ≤ _
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  change _ - (2*μ)*(∑ x,f x) + D*μ^2 ≤ _
  rw [H]
  nlinarith only [mul_nonneg hD.le (sq_nonneg μ)]

omit [DecidableEq A] in
private theorem centered_diagonal_normSq_le (g : A→A→ℂ) (hA : 0<Fintype.card A) :
    (∑ x,Complex.normSq (g x x-diagonalPopulationMean g)) ≤ ∑ x,Complex.normSq (g x x) := by
  simp only [Complex.normSq_apply,← pow_two,diagonalPopulationMean,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,Complex.re_sum,Complex.im_sum,smul_eq_mul,Finset.sum_add_distrib]
  have he (f : A→ℝ) :
      ((Fintype.card A:ℝ)⁻¹)*(∑ x,f x)=(∑ x,f x)/(Fintype.card A:ℝ) := by
    rw [div_eq_mul_inv,mul_comm]
  simp only [he]
  exact add_le_add (real_centered_square_le (fun x=>(g x x).re) hA)
    (real_centered_square_le (fun x=>(g x x).im) hA)

private theorem sum_split_pairs {C : Type*} [AddCommMonoid C] (g : A→A→C) :
    (∑ x,g x x)+(∑ i : OffDiagPair A,g i.1.1 i.1.2) =
      ∑ x,∑ y,g x y := by
  have h : (∑ i : OffDiagPair A,g i.1.1 i.1.2) =
      ∑ i ∈ Finset.univ.filter (fun i : A×A => i.1≠i.2),g i.1 i.2 :=
    (Finset.sum_subtype (p:=fun i : A×A => i.1≠i.2) (F:=inferInstanceAs (Fintype (OffDiagPair A)))
      _ (fun _ => Finset.mem_filter_univ _) (fun i : A×A => g i.1 i.2)).symm
  rw [h,Finset.sum_filter,Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.sum_erase_add Finset.univ (fun y=>g x y) (Finset.mem_univ x)]
  rw [add_comm]
  congr 1
  rw [← Finset.sum_erase_add Finset.univ (fun y=>if x≠y then g x y else 0)
    (Finset.mem_univ x)]
  rw [ite_eq_right (show ¬ x≠x from fun h => h rfl),add_zero]
  exact Finset.sum_congr rfl (fun y hy=>ite_eq_left (Ne.symm (Finset.ne_of_mem_erase hy)))

/-- Factor-two mean Frobenius-square decoupling at a single matrix
coordinate. Here the total number K*L of actually used words may be
strictly smaller than D, but is at least D/2. -/
theorem phase_bin_joint_point_bound (S : B→Finset A) (L : ℕ) (g : A→A→ℂ)
    (hS : ∀ b,(S b).card=L) (hB : 0<Fintype.card B) (hL : 0<L) (hA : 1<Fintype.card A)
    (hd : Pairwise (fun a b => Disjoint (S a) (S b)))
    (hHalf : Fintype.card A≤2*(Fintype.card B*L)) :
    permMean (fun σ=>phaseMean (fun f=>∑ a,∑ b,Complex.normSq (binBlockDifference S L g σ f a b))) ≤
      (2/(Fintype.card A:ℝ)^2)*∑ x,∑ y,Complex.normSq (g x y) := by
  rw [phase_bin_joint_second_moment S L g hS hB hL hA hd]
  let D := (Fintype.card A:ℝ)
  let N := (Fintype.card B:ℝ)*(L:ℝ)
  have hD : 1<D := by dsimp [D]; exact_mod_cast hA
  have hL' : 1≤(L:ℝ) := by exact_mod_cast hL
  have hB' : 0<(Fintype.card B:ℝ) := Nat.cast_pos.mpr hB
  have hN : 0<N := mul_pos hB' (by linarith)
  have hND : N≤D := by
    have H : Fintype.card B*L≤Fintype.card A := by
      rw [← usedBins_card S L hS hd]
      exact Finset.card_le_univ _
    dsimp [N,D]
    exact_mod_cast H
  have hN2 : D≤2*N := by dsimp [N,D]; exact_mod_cast hHalf
  have hlD : (L:ℝ)≤D := by
    obtain ⟨b⟩ := Fintype.card_pos_iff.mp hB
    have h : L≤Fintype.card A := by rw [← hS b]; exact Finset.card_le_univ _
    dsimp [D]
    exact_mod_cast h
  have h0 : 0≤(D-(L:ℝ))/(N*D*(D-1)) :=
    div_nonneg (sub_nonneg.mpr hlD) (by positivity)
  have hNDpos : 0<N*D := mul_pos hN (by linarith)
  have hDpos : 0<D := by linarith
  have hDmpos : 0<D-1 := by linarith
  have hm : 1/(N*D) ≤ 2/D^2 := by
    apply (div_le_div_iff₀ hNDpos (sq_pos_of_pos hDpos)).2
    nlinarith only [mul_le_mul_of_nonneg_right hN2 hDpos.le]
  have hC (x : ℝ) (hx : x≤D-1) : x/(N*D*(D-1)) ≤ 2/D^2 := by
    calc
      _ = (x/(D-1))*(1/(N*D)) := by field_simp
      _ ≤ 1*(1/(N*D)) := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hDmpos).2 (by simpa only [one_mul] using hx)) (by positivity)
      _ ≤ _ := by rw [one_mul]; exact hm
  have hA2 := hC (D-L) (by linarith)
  have hB2 := hC (N-1) (by linarith)
  have hDiag := centered_diagonal_normSq_le g (by omega : 0<Fintype.card A)
  have hDiag0 : 0≤(∑ x,Complex.normSq (g x x)) :=
    Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
  have hOff0 : 0≤(∑ i : OffDiagPair A,Complex.normSq (g i.1.1 i.1.2)) :=
    Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
  change (D-L)/(N*D*(D-1))*(∑ x,Complex.normSq (g x x-diagonalPopulationMean g))+
      (N-1)/(N*D*(D-1))*(∑ i : OffDiagPair A,Complex.normSq (g i.1.1 i.1.2)) ≤
      (2/D^2)*∑ x,∑ y,Complex.normSq (g x y)
  rw [← sum_split_pairs (fun x y=>Complex.normSq (g x y)),mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left hDiag h0).trans (mul_le_mul_of_nonneg_right hA2 hDiag0))
    (mul_le_mul_of_nonneg_right hB2 hOff0)

/-- Matrix-entry Frobenius-square form, with arbitrary environment
coordinate family. Instantiating that family with the environment row
and column index pairs gives the complete joint finite-bin bound. -/
theorem phase_bin_joint_frobenius_le {E : Type*} [Fintype E] (S : B→Finset A) (L : ℕ)
    (g : A→A→E→ℂ)
    (hS : ∀ b,(S b).card=L) (hB : 0<Fintype.card B) (hL : 0<L) (hA : 1<Fintype.card A)
    (hd : Pairwise (fun a b => Disjoint (S a) (S b)))
    (hHalf : Fintype.card A≤2*(Fintype.card B*L)) :
    permMean (fun σ=>phaseMean (fun f=>∑ e,∑ a,∑ b,
      Complex.normSq (binBlockDifference S L (fun x y=>g x y e) σ f a b))) ≤
      (2/(Fintype.card A:ℝ)^2)*∑ e,∑ x,∑ y,Complex.normSq (g x y e) := by
  have hstep (σ : Equiv.Perm A) :
      phaseMean (fun f=>∑ e,∑ a,∑ b, Complex.normSq (binBlockDifference S L (fun x y=>g x y e) σ f a b)) =
        ∑ e,phaseMean (fun f=>∑ a,∑ b,Complex.normSq (binBlockDifference S L (fun x y=>g x y e) σ f a b)) :=
    phaseMean_sum Finset.univ _
  simp_rw [hstep]
  rw [permMean_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ =>
    phase_bin_joint_point_bound S L (fun x y=>g x y e) hS hB hL hA hd hHalf

#print axioms phase_bin_joint_point_bound
#print axioms phase_bin_joint_frobenius_le

/-- Entries of the actual code-column matrix, before applying the channel.
An unused word has zero entry in every code column. -/
noncomputable def phaseBinAmplitude (S : B→Finset A) (L : ℕ) (σ : Equiv.Perm A)
    (f : A→Fin 4) (x : A) (a : B) : ℂ :=
  (((Real.sqrt (L:ℝ))⁻¹:ℝ)*binOcc (S a) σ x) • fourthPhase (f x)

private theorem binOcc_total_any (S : Finset A) (σ : Equiv.Perm A) :
    (∑ x,binOcc S σ x)=(S.card:ℝ) := by
  rw [← Equiv.sum_comp σ]
  simp only [binOcc,Equiv.symm_apply_apply]
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun x => x∈S)=S := by ext x; simp
  simp [h]

omit [Fintype A] in
private theorem binOcc_disjoint_zero (S T : Finset A) (h : Disjoint S T)
    (σ : Equiv.Perm A) (x : A) : binOcc S σ x * binOcc T σ x=0 := by
  by_cases hx : σ.symm x∈S
  · simp [binOcc,hx,Finset.disjoint_left.mp h hx]
  · simp [binOcc,hx]

omit [Fintype A] [Fintype B] [DecidableEq B] in
private theorem phaseBinAmplitude_pair_raw (S : B→Finset A) (L : ℕ)
    (σ : Equiv.Perm A) (f : A→Fin 4) (x y : A) (a b : B) :
    phaseBinAmplitude S L σ f x a * star (phaseBinAmplitude S L σ f y b) =
      (((L:ℝ)⁻¹)*(binOcc (S a) σ x*binOcc (S b) σ y)) •
        (fourthPhase (f x)*star (fourthPhase (f y))) := by
  let l := (Real.sqrt (L:ℝ))⁻¹
  have hl : l*l=(L:ℝ)⁻¹ := by
    dsimp [l]
    rw [← _root_.mul_inv_rev,Real.mul_self_sqrt (Nat.cast_nonneg L)]
  simp only [phaseBinAmplitude,Complex.real_smul,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]
  change (((l:ℂ)*(binOcc (S a) σ x:ℂ))*fourthPhase (f x)) *
    ((starRingEnd ℂ) (fourthPhase (f y))*((binOcc (S b) σ y:ℂ)*(l:ℂ))) = _
  rw [← hl,Complex.ofReal_mul]
  ring

omit [Fintype B] in
/-- Orthogonality of the literal code columns; the height counts every
input word, including positions outside every chosen bin. -/
theorem phaseBinAmplitude_columns (S : B→Finset A) (L : ℕ) (σ : Equiv.Perm A) (f : A→Fin 4)
    (a b : B) (hS : ∀ b,(S b).card=L) (hL : 0<L)
    (hd : Pairwise (fun a b => Disjoint (S a) (S b))) :
    (∑ x, star (phaseBinAmplitude S L σ f x a)*phaseBinAmplitude S L σ f x b) =
      if a=b then 1 else 0 := by
  simp_rw [mul_comm (star (phaseBinAmplitude S L σ f _ _)),
    phaseBinAmplitude_pair_raw, fourthPhase_unit]
  by_cases hab : a=b
  · subst b
    simp only [ite_true,Complex.real_smul,mul_one,← Complex.ofReal_sum,← pow_two,binOcc_pow_two]
    rw [← Finset.mul_sum,binOcc_total_any,hS,inv_mul_cancel₀ (Nat.cast_pos.mpr hL).ne',Complex.ofReal_one]
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun x _=>?_ 
    simp [binOcc_disjoint_zero (S b) (S a) (hd (Ne.symm hab)) σ x]

/-- Literal Bell-normalized linear output block of a code, less the
comparison product marginal.  The input coefficients can be arbitrary
output matrix coordinates of a linear environment map. -/
noncomputable def phaseBinLiteralDifference (S : B→Finset A) (L : ℕ) (g : A→A→ℂ)
    (σ : Equiv.Perm A) (f : A→Fin 4) (a b : B) : ℂ :=
  ((Fintype.card B:ℝ)⁻¹:ℝ) • (∑ x,∑ y,
    phaseBinAmplitude S L σ f x a * star (phaseBinAmplitude S L σ f y b) * g x y) -
      (if a=b then ((Fintype.card B:ℝ)⁻¹:ℝ) • diagonalPopulationMean g else 0)

/-- Exact join from the linear Bell-input environment coordinate to the
two pieces used in the Frobenius identity. -/
theorem phaseBinLiteralDifference_eq (S : B→Finset A) (L : ℕ) (g : A→A→ℂ)
    (σ : Equiv.Perm A) (f : A→Fin 4) (a b : B) (hS : ∀ b,(S b).card=L)
    (hd : Pairwise (fun a b => Disjoint (S a) (S b))) :
    phaseBinLiteralDifference S L g σ f a b=binBlockDifference S L g σ f a b := by
  let w (x : A) (a : B) := phaseBinAmplitude S L σ f x a
  let T (x y : A) := w x a * star (w y b) * g x y
  let κ := (Fintype.card B:ℝ)⁻¹
  change κ • (∑ x,∑ y,T x y) - (if a=b then κ • diagonalPopulationMean g else 0) = _
  rw [← sum_split_pairs T,smul_add]
  have hoff :
      κ • (∑ i : OffDiagPair A,T i.1.1 i.1.2) =
        ∑ i,binOffCoeff S L g σ a b i * offDiagCharacter f i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [T,w,phaseBinAmplitude_pair_raw,binOffCoeff,offDiagCharacter,
      Complex.real_smul,Complex.ofReal_mul,κ,mul_inv_rev,Complex.ofReal_inv]
    ring
  rw [hoff]
  unfold binBlockDifference binConstant
  by_cases hab : a=b
  · subst b
    simp only [ite_true]
    have hDiag : (∑ x,T x x)=((L:ℝ)⁻¹:ℝ) • ∑ x,binOcc (S a) σ x • g x x := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      change phaseBinAmplitude S L σ f x a * star (phaseBinAmplitude S L σ f x a) * g x x = _
      rw [phaseBinAmplitude_pair_raw,fourthPhase_unit,← pow_two,binOcc_pow_two]
      simp only [Complex.real_smul,Complex.ofReal_mul,mul_one]
      ring
    rw [hDiag,binDiagonalDifference,hS,smul_sub]
    abel
  · rw [ite_eq_right hab,ite_eq_right hab,sub_zero,zero_add]
    have hDiag : (∑ x,T x x)=0 := Finset.sum_eq_zero fun x _ => by
      change phaseBinAmplitude S L σ f x a * star (phaseBinAmplitude S L σ f x b) * g x x = 0
      rw [phaseBinAmplitude_pair_raw,binOcc_disjoint_zero (S a) (S b) (hd hab) σ x,
        mul_zero,zero_smul,zero_mul]
    rw [hDiag,smul_zero,zero_add]

#print axioms phaseBinAmplitude_columns
#print axioms phaseBinLiteralDifference_eq

/-- Actual Bell-normalized code-block Frobenius-square bound. This packages
the exact coefficient identity with the independently checked code-column
normalization, but still makes no typicality or recovery claim. -/
theorem phase_bin_literal_frobenius_le {E : Type*} [Fintype E] (S : B→Finset A) (L : ℕ)
    (g : A→A→E→ℂ)
    (hS : ∀ b,(S b).card=L) (hB : 0<Fintype.card B) (hL : 0<L) (hA : 1<Fintype.card A)
    (hd : Pairwise (fun a b => Disjoint (S a) (S b)))
    (hHalf : Fintype.card A≤2*(Fintype.card B*L)) :
    permMean (fun σ=>phaseMean (fun f=>∑ e,∑ a,∑ b,
      Complex.normSq (phaseBinLiteralDifference S L (fun x y=>g x y e) σ f a b))) ≤
      (2/(Fintype.card A:ℝ)^2)*∑ e,∑ x,∑ y,Complex.normSq (g x y e) := by
  simp_rw [phaseBinLiteralDifference_eq S L _ _ _ _ _ hS hd]
  exact phase_bin_joint_frobenius_le S L g hS hB hL hA hd hHalf

/-- Support-sensitive scalar Cauchy--Schwarz, suitable for the nonzero
singular values in the later trace-norm estimate. No matrix norm
identification is used or asserted here. -/
theorem abs_sum_sq_le_support_mul_sum_sq {J : Type*} [Fintype J]
    (s : Finset J) (x : J→ℝ) (hz : ∀ j, j∉s → x j=0) :
    (∑ j,|x j|)^2 ≤ (s.card:ℝ) * ∑ j,(x j)^2 := by
  have h1 : (∑ j ∈ s, |x j|) = ∑ j, |x j| :=
    Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by simp [hz j hj])
  have h2 : (∑ j ∈ s, (x j)^2) = ∑ j,(x j)^2 :=
    Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by simp [hz j hj])
  have H := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun j => |x j|)
  simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,sq_abs,h1,h2] using H

#print axioms phase_bin_literal_frobenius_le
#print axioms abs_sum_sq_le_support_mul_sum_sq

end PlatypusV2.PhaseBins
