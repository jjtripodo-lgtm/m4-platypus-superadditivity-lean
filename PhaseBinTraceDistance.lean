module
public import PhaseBinJointFrobenius
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-! Rank-sensitive spectral trace norm for finite Hermitian phase-bin
differences; the support is the same retained environment for both terms. -/
namespace PlatypusV2.PhaseBins
open Matrix
open scoped BigOperators

section Norm
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def frobeniusSq (X : Matrix I I ℂ) : ℝ :=
  ∑ i,∑ j,Complex.normSq (X i j)

/-- For a Hermitian matrix this is the trace norm, in its spectral
singular-value form. No scalar sqrt of a trace is substituted for it. -/
noncomputable def hermitianTraceNorm (X : Matrix I I ℂ) (hX : X.IsHermitian) : ℝ :=
  ∑ i, |hX.eigenvalues i|

omit [DecidableEq I] in
theorem frobeniusSq_nonneg (X : Matrix I I ℂ) : 0≤frobeniusSq X :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))

omit [DecidableEq I] in
private theorem frobeniusSq_gram_trace (X : Matrix I I ℂ) :
    frobeniusSq X=(Xᴴ*X).trace.re := by
  simp only [frobeniusSq,Matrix.trace,Matrix.diag,Complex.re_sum,Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]

theorem hermitian_frobeniusSq_eigenvalues (X : Matrix I I ℂ) (hX : X.IsHermitian) :
    frobeniusSq X=∑ i,(hX.eigenvalues i)^2 := by
  let U : Matrix I I ℂ := hX.eigenvectorUnitary.val
  let D : Matrix I I ℂ := diagonal (fun i => (hX.eigenvalues i : ℂ))
  have hU : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  have hd : X=U*D*Uᴴ := hX.spectral_theorem
  have hh : Xᴴ=X := hX.eq
  have ht : (X*X).trace=(D*D).trace := by
    rw [hd]
    calc
      _ = (U*(D*D)*Uᴴ).trace := by
        simp only [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hU,one_mul]
      _ = _ := by rw [Matrix.trace_mul_cycle,← Matrix.mul_assoc,hU,one_mul]
  rw [frobeniusSq_gram_trace,hh,ht]
  simp only [D,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum,
    ← Complex.ofReal_mul,Complex.ofReal_re,pow_two]

/-- Exact trace norm versus Frobenius norm with the *actual* Hermitian
rank, rather than the ambient matrix dimension. -/
theorem hermitian_trace_norm_sq_le_rank_frobeniusSq (X : Matrix I I ℂ) (hX : X.IsHermitian) :
    hermitianTraceNorm X hX ^ 2 ≤ (X.rank:ℝ)*frobeniusSq X := by
  classical
  let s : Finset I := Finset.univ.filter (fun i=>hX.eigenvalues i≠0)
  have hs : s.card=X.rank := by
    rw [hX.rank_eq_card_non_zero_eigs]
    exact (Fintype.card_subtype _).symm
  have hz (i : I) (hi : i∉s) : hX.eigenvalues i=0 := by simpa [s] using hi
  rw [hermitianTraceNorm,hermitian_frobeniusSq_eigenvalues,← hs]
  exact abs_sum_sq_le_support_mul_sum_sq s hX.eigenvalues hz

#print axioms hermitian_frobeniusSq_eigenvalues
#print axioms hermitian_trace_norm_sq_le_rank_frobeniusSq

omit [DecidableEq I] in
/-- The two reduced Gram matrices of the *same* possibly unnormalized
pure state have equal Frobenius squares. -/
theorem pure_gram_frobeniusSq_agrees {J : Type*} [Fintype J] (W : Matrix I J ℂ) :
    frobeniusSq (W*Wᴴ)=frobeniusSq (Wᴴ*W) := by
  rw [frobeniusSq_gram_trace,frobeniusSq_gram_trace]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have ht : ((W*Wᴴ)*(W*Wᴴ)).trace=((Wᴴ*W)*(Wᴴ*W)).trace := by
    calc
      _ = (W*(Wᴴ*W*Wᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Wᴴ*W*Wᴴ)*W).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [ht]

#print axioms pure_gram_frobeniusSq_agrees

end Norm

section Output
variable {A B E : Type*} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

noncomputable def phaseBinDifferenceMatrix (S : B→Finset A) (L : ℕ)
    (g : A→A→Matrix E E ℂ) (σ : Equiv.Perm A) (f : A→Fin 4) : Matrix (B×E) (B×E) ℂ :=
  fun i j => phaseBinLiteralDifference S L (fun x y=>g x y i.2 j.2) σ f i.1 j.1

omit [Fintype E] [DecidableEq E] in
/-- Hermiticity of the exact R,E output difference for a Hermitian-
preserving environment block family. -/
theorem phaseBinDifferenceMatrix_hermitian (S : B→Finset A) (L : ℕ)
    (g : A→A→Matrix E E ℂ)
    (hg : ∀ x y i j, star (g x y i j)=g y x j i)
    (σ : Equiv.Perm A) (f : A→Fin 4) :
    (phaseBinDifferenceMatrix S L g σ f).IsHermitian := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [phaseBinDifferenceMatrix,Matrix.conjTranspose_apply,phaseBinLiteralDifference]
  let κ := (Fintype.card B:ℝ)⁻¹
  let w (x : A) (b : B) := phaseBinAmplitude S L σ f x b
  have hS : star (∑ x,∑ y,w x b*star (w y a)*g x y j i) =
      ∑ x,∑ y,w x a*star (w y b)*g x y i j := by
    simp only [star_sum,star_mul,star_star,hg]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _=>Finset.sum_congr rfl (fun y _=>by ring))
  have hDiag : star (diagonalPopulationMean (fun x y=>g x y j i)) =
      diagonalPopulationMean (fun x y=>g x y i j) := by
    unfold diagonalPopulationMean
    simp only [Complex.real_smul,star_mul,star_sum,hg]
    rw [Complex.star_def,Complex.conj_ofReal,mul_comm]
  change star (κ • (∑ x,∑ y,w x b*star (w y a)*g x y j i) -
      (if b=a then κ • diagonalPopulationMean (fun x y=>g x y j i) else 0)) = _
  have hScale (z : ℂ) : star (κ • z)=κ • star z := by
    simp only [Complex.real_smul,star_mul]
    rw [Complex.star_def,Complex.conj_ofReal,mul_comm]
  rw [star_sub,hScale,hS]
  by_cases h : a=b
  · subst b
    simp only [ite_true,hScale,hDiag]
    rfl
  · simp [h,Ne.symm h,κ,w]

omit [DecidableEq E] in
/-- Both the output and the comparison term use the same selected
environment support. Therefore the rank of their difference is at most
the reference dimension times that support size. -/
theorem phaseBinDifferenceMatrix_rank_le (S : B→Finset A) (L : ℕ)
    (g : A→A→Matrix E E ℂ) (T : Finset E)
    (hT : ∀ x y e f, e∉T → g x y e f=0)
    (σ : Equiv.Perm A) (f : A→Fin 4) :
    (phaseBinDifferenceMatrix S L g σ f).rank ≤ Fintype.card B*T.card := by
  let V := phaseBinDifferenceMatrix S L g σ f
  let U : Finset (B×E) := (Finset.univ : Finset B).product T
  have H : Function.support V.row ⊆ U := by
    rw [Function.support_subset_iff']
    rintro ⟨a,e⟩ he
    have he' : e∉T := by simpa [U] using he
    funext j
    change phaseBinLiteralDifference S L (fun x y=>g x y e j.2) σ f a j.1 = 0
    have hf : (fun x y=>g x y e j.2) = (fun _ _=>0) := funext (fun x => funext fun y=>hT x y e j.2 he')
    rw [hf]
    simp [phaseBinLiteralDifference,diagonalPopulationMean]
  have h := rank_le_card_of_support_subset V U H
  simpa [U] using h

private theorem phaseMean_mono {X : Type*} [Fintype X] [DecidableEq X] {g h : (X→Fin 4)→ℝ}
    (hle : ∀ f,g f≤h f) : phaseMean g≤phaseMean h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun f _=>hle f)) (by positivity)

private theorem permMean_mono {X : Type*} [Fintype X] [DecidableEq X] {g h : Equiv.Perm X→ℝ}
    (hle : ∀ f,g f≤h f) : permMean g≤permMean h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun f _=>hle f)) (Nat.cast_nonneg _)

private theorem phaseMean_mul_const_trace (c : ℝ) (F : (A→Fin 4)→ℝ) :
    phaseMean (fun f=>c*F f)=c*phaseMean F := by
  unfold phaseMean
  rw [← Finset.mul_sum,mul_div_assoc]

private theorem permMean_mul_const_trace (c : ℝ) (F : Equiv.Perm A→ℝ) :
    permMean (fun f=>c*F f)=c*permMean F := by
  unfold permMean
  rw [← Finset.mul_sum,mul_div_assoc]

omit [DecidableEq E] in
/-- Exact matrix Frobenius expectation in the RE indexing. The coordinate
calculation uses the same literal Bell-normalized code, not an abstract
substitute for the matrix difference. -/
theorem phaseBinDifferenceMatrix_frobenius_mean_le (S : B→Finset A) (L : ℕ)
    (g : A→A→Matrix E E ℂ)
    (hS : ∀ b,(S b).card=L) (hB : 0<Fintype.card B) (hL : 0<L) (hA : 1<Fintype.card A)
    (hd : Pairwise (fun a b => Disjoint (S a) (S b)))
    (hHalf : Fintype.card A≤2*(Fintype.card B*L)) :
    permMean (fun σ=>phaseMean (fun f=>frobeniusSq (phaseBinDifferenceMatrix S L g σ f))) ≤
      (2/(Fintype.card A:ℝ)^2)*∑ i : E×E,∑ x,∑ y,Complex.normSq (g x y i.1 i.2) := by
  have he (σ : Equiv.Perm A) (f : A→Fin 4) : frobeniusSq (phaseBinDifferenceMatrix S L g σ f) =
      ∑ i : E×E,∑ a,∑ b,Complex.normSq (phaseBinLiteralDifference S L (fun x y=>g x y i.1 i.2) σ f a b) := by
    unfold frobeniusSq phaseBinDifferenceMatrix
    simp only [Fintype.sum_prod_type]
    let F (a : B) (i : E) (b : B) (j : E) :=
      Complex.normSq (phaseBinLiteralDifference S L (fun x y=>g x y i j) σ f a b)
    change (∑ a,∑ i,∑ b,∑ j,F a i b j)=∑ i,∑ j,∑ a,∑ b,F a i b j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _=>?_ )
    have hk (a : B) : (∑ b,∑ j,F a i b j)=∑ j,∑ b,F a i b j := Finset.sum_comm
    simp_rw [hk]
    exact Finset.sum_comm
  simp_rw [he]
  exact phase_bin_literal_frobenius_le S L (fun x y (i : E×E)=>g x y i.1 i.2) hS hB hL hA hd hHalf

/-- The expected square of the *actual Hermitian trace norm* of the
finite-code RE discrepancy. The rank penalty uses only the support of
the selected environment, shared with the product comparator. -/
theorem phaseBinDifferenceMatrix_traceNorm_sq_mean_le (S : B→Finset A) (L : ℕ)
    (g : A→A→Matrix E E ℂ) (T : Finset E)
    (hg : ∀ x y i j, star (g x y i j)=g y x j i)
    (hT : ∀ x y e f, e∉T → g x y e f=0)
    (hS : ∀ b,(S b).card=L) (hB : 0<Fintype.card B) (hL : 0<L) (hA : 1<Fintype.card A)
    (hd : Pairwise (fun a b => Disjoint (S a) (S b)))
    (hHalf : Fintype.card A≤2*(Fintype.card B*L)) :
    permMean (fun σ=>phaseMean (fun f=>
      hermitianTraceNorm (phaseBinDifferenceMatrix S L g σ f)
        (phaseBinDifferenceMatrix_hermitian S L g hg σ f)^2)) ≤
      ((Fintype.card B:ℝ)*(T.card:ℝ))*((2/(Fintype.card A:ℝ)^2)*
        ∑ i : E×E,∑ x,∑ y,Complex.normSq (g x y i.1 i.2)) := by
  let C := (Fintype.card B:ℝ)*(T.card:ℝ)
  have hC : 0≤C := by positivity
  have hp (σ : Equiv.Perm A) (f : A→Fin 4) :
      hermitianTraceNorm (phaseBinDifferenceMatrix S L g σ f)
        (phaseBinDifferenceMatrix_hermitian S L g hg σ f)^2≤
      C*frobeniusSq (phaseBinDifferenceMatrix S L g σ f) := by
    apply (hermitian_trace_norm_sq_le_rank_frobeniusSq _ _).trans
    refine mul_le_mul_of_nonneg_right ?_ (frobeniusSq_nonneg _)
    have hR := phaseBinDifferenceMatrix_rank_le S L g T hT σ f
    dsimp [C]
    exact_mod_cast hR
  refine (permMean_mono fun σ=>phaseMean_mono (hp σ)).trans ?_
  simp only [phaseMean_mul_const_trace,permMean_mul_const_trace]
  exact mul_le_mul_of_nonneg_left
    (phaseBinDifferenceMatrix_frobenius_mean_le S L g hS hB hL hA hd hHalf) hC

#print axioms phaseBinDifferenceMatrix_hermitian
#print axioms phaseBinDifferenceMatrix_rank_le
#print axioms phaseBinDifferenceMatrix_frobenius_mean_le
#print axioms phaseBinDifferenceMatrix_traceNorm_sq_mean_le

private theorem mean_square_le_mean_sq {J : Type*} [Fintype J] (F : J→ℝ)
    (hJ : 0<Fintype.card J) :
    ((∑ j,F j)/(Fintype.card J:ℝ))^2≤(∑ j,F j^2)/(Fintype.card J:ℝ) := by
  have hn : 0<(Fintype.card J:ℝ) := Nat.cast_pos.mpr hJ
  rw [div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hn) hn).2
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1:ℝ)) F
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at H
  nlinarith only [mul_le_mul_of_nonneg_right H hn.le]

private theorem phaseMean_square_le (F : (A→Fin 4)→ℝ) :
    phaseMean F^2≤phaseMean (fun f=>F f^2) := by
  have h : 0<Fintype.card (A→Fin 4) := by rw [Fintype.card_fun]; positivity
  simpa only [phaseMean,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using
    mean_square_le_mean_sq F h

private theorem permMean_square_le (F : Equiv.Perm A→ℝ) :
    permMean F^2≤permMean (fun f=>F f^2) := by
  let _ : Nonempty (Equiv.Perm A) := ⟨Equiv.refl _⟩
  exact mean_square_le_mean_sq F Fintype.card_pos

omit [DecidableEq E] in
noncomputable def phaseBinUniformParent (g : A→A→Matrix E E ℂ) : Matrix (A×E) (A×E) ℂ :=
  fun i j => ((Fintype.card A:ℝ)⁻¹:ℝ) • g i.1 j.1 i.2 j.2

omit [DecidableEq A] [DecidableEq E] in
private theorem phaseBinUniformParent_frobeniusSq (g : A→A→Matrix E E ℂ) :
    frobeniusSq (phaseBinUniformParent g) =
      ((Fintype.card A:ℝ)⁻¹)^2*∑ i : E×E,∑ x,∑ y,Complex.normSq (g x y i.1 i.2) := by
  have H (t : ℝ) (z : ℂ) : Complex.normSq (t • z)=t^2*Complex.normSq z := by
    simp only [Complex.normSq_apply,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  simp only [frobeniusSq,phaseBinUniformParent,H,Fintype.sum_prod_type,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _=>?_ )
  have he (x : A) : (∑ y,∑ e' : E,Complex.normSq (g x y e e')) =
      ∑ e' : E,∑ y,Complex.normSq (g x y e e') := Finset.sum_comm
  simp_rw [he]
  exact Finset.sum_comm

/-- Finite decoupling in spectral trace norm, using the complementary Gram
matrix of the same parent (possibly subnormalized) pure state. The
conclusion is squared mean trace norm, so its square root bounds the
mean trace norm. No decoded channel or cutoff law is assumed. -/
theorem phase_bin_same_parent_trace_distance {J : Type*} [Fintype J]
    (S : B→Finset A) (L : ℕ) (g : A→A→Matrix E E ℂ) (T : Finset E)
    (W : Matrix (A×E) J ℂ) (hW : phaseBinUniformParent g=W*Wᴴ)
    (hg : ∀ x y i j, star (g x y i j)=g y x j i)
    (hT : ∀ x y e f, e∉T → g x y e f=0)
    (hS : ∀ b,(S b).card=L) (hB : 0<Fintype.card B) (hL : 0<L) (hA : 1<Fintype.card A)
    (hd : Pairwise (fun a b => Disjoint (S a) (S b)))
    (hHalf : Fintype.card A≤2*(Fintype.card B*L)) :
    (permMean (fun σ=>phaseMean (fun f=>
      hermitianTraceNorm (phaseBinDifferenceMatrix S L g σ f)
        (phaseBinDifferenceMatrix_hermitian S L g hg σ f))))^2 ≤
      2*(Fintype.card B:ℝ)*(T.card:ℝ)*frobeniusSq (Wᴴ*W) := by
  let F (σ : Equiv.Perm A) (f : A→Fin 4) :=
    hermitianTraceNorm (phaseBinDifferenceMatrix S L g σ f)
      (phaseBinDifferenceMatrix_hermitian S L g hg σ f)
  change (permMean (fun σ=>phaseMean (F σ)))^2≤_
  have h1 := permMean_square_le (fun σ=>phaseMean (F σ))
  have h2 := permMean_mono (fun σ=>phaseMean_square_le (F σ))
  have h3 := phaseBinDifferenceMatrix_traceNorm_sq_mean_le S L g T hg hT hS hB hL hA hd hHalf
  refine h1.trans (h2.trans (h3.trans_eq ?_))
  rw [← pure_gram_frobeniusSq_agrees,← hW,phaseBinUniformParent_frobeniusSq]
  simp only [inv_pow,div_eq_mul_inv]
  ring

#print axioms phase_bin_same_parent_trace_distance

end Output

end PlatypusV2.PhaseBins
