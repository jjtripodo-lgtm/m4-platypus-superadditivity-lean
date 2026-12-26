module
public import PhaseBinPhysicalCutParent

@[expose] public section

/-! Exact expectation of literal phase-bin input populations; used to
select a single code with both small decoupling error and small mass loss. -/
namespace PlatypusV2.PhaseBins
open Matrix Finset
open scoped BigOperators Classical

section FiniteMeans
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private theorem phaseMean_sum' {I : Type*} (s : Finset I) (f : I→(A→Fin 4)→ℝ) :
    phaseMean (fun w => ∑ i∈s,f i w)=∑ i∈s,phaseMean (f i) := by
  unfold phaseMean
  rw [Finset.sum_comm,Finset.sum_div]

private theorem phaseMean_mul' (F : (A→Fin 4)→ℝ) (c : ℝ) :
    phaseMean (fun f => c*F f)=c*phaseMean F := by
  unfold phaseMean
  rw [← Finset.mul_sum,mul_div_assoc]

private theorem phaseMean_const' (c : ℝ) :
    phaseMean (fun _ : A→Fin 4 => c)=c := by
  unfold phaseMean
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat]
  field_simp

private theorem permMean_sum' {I : Type*} (s : Finset I) (f : I→Equiv.Perm A→ℝ) :
    permMean (fun w => ∑ i∈s,f i w)=∑ i∈s,permMean (f i) := by
  unfold permMean
  rw [Finset.sum_comm,Finset.sum_div]

private theorem permMean_mul' (f : Equiv.Perm A→ℝ) (c : ℝ) :
    permMean (fun w => c*f w)=c*permMean f := by
  unfold permMean
  rw [← Finset.mul_sum,mul_div_assoc]

private theorem fourthPhase_unit' (q : Fin 4) : fourthPhase q * star (fourthPhase q)=1 := by
  rw [Complex.star_def,Complex.mul_conj,fourthPhase,map_pow,Complex.normSq_I,one_pow,Complex.ofReal_one]

private theorem phasePair_sum_offdiag' (x y : A) (hxy : x≠y) :
    (∑ f : A→Fin 4, fourthPhase (f x) * star (fourthPhase (f y))) = 0 := by
  have H := fourth_phase_ordered_pair x y x x hxy
  have ht (f : A→Fin 4) :
      fourthPhase (f x)*star (fourthPhase (f y))*star (fourthPhase (f x))*fourthPhase (f x) =
        fourthPhase (f x)*star (fourthPhase (f y)) := by
    calc
      _ = (fourthPhase (f x)*star (fourthPhase (f y))) *
        (fourthPhase (f x)*star (fourthPhase (f x))) := by ring
      _ = _ := by rw [fourthPhase_unit',mul_one]
  simpa only [ht,true_and,ite_eq_right (Ne.symm hxy)] using H

private theorem phaseMean_pair' (x y : A) (u : ℂ) :
    phaseMean (fun f => (u*(fourthPhase (f x)*star (fourthPhase (f y)))).re) =
      if x=y then u.re else 0 := by
  by_cases h : x=y
  · subst y
    simp only [fourthPhase_unit',mul_one,ite_true]
    exact phaseMean_const' _
  · rw [ite_eq_right h,phaseMean,← Complex.re_sum,← Finset.mul_sum,phasePair_sum_offdiag' x y h]
    simp

theorem phaseMean_normSq_linear (c : A→ℂ) :
    phaseMean (fun f => Complex.normSq (∑ x, c x*fourthPhase (f x))) =
      ∑ x,Complex.normSq (c x) := by
  have hN (f : A → Fin 4) :
      Complex.normSq (∑ x, c x*fourthPhase (f x)) =
        ∑ x, ∑ y, ((c x*star (c y))*(fourthPhase (f x)*star (fourthPhase (f y)))).re := by
    have h := (Complex.mul_conj (∑ x, c x*fourthPhase (f x)))
    have hh := congrArg Complex.re h
    rw [Complex.ofReal_re] at hh
    rw [← hh]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul, Complex.re_sum, map_mul, Complex.star_def]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply congrArg Complex.re
    ring
  simp_rw [hN,phaseMean_sum',phaseMean_pair']
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single x]
  · simp only [ite_true,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

omit [Fintype B] [DecidableEq B] in
theorem phaseMean_codeColumn_normSq (S : B→Finset A) (L : ℕ) (σ : Equiv.Perm A)
    (c : A→ℂ) (b : B) :
    phaseMean (fun f => Complex.normSq (∑ x, c x*phaseBinAmplitude S L σ f x b)) =
      ((L:ℝ)⁻¹)*∑ x, binOcc (S b) σ x*Complex.normSq (c x) := by
  let s := (Real.sqrt (L:ℝ))⁻¹
  have hS : s*s = (L:ℝ)⁻¹ := by
    dsimp [s]
    rw [← _root_.mul_inv_rev,Real.mul_self_sqrt (Nat.cast_nonneg L)]
  have hsplit (f : A→Fin 4) :
      (∑ x,c x*phaseBinAmplitude S L σ f x b) =
      ∑ x,(c x*((s*binOcc (S b) σ x : ℝ):ℂ))*fourthPhase (f x) := by
    simp only [phaseBinAmplitude,s,Complex.real_smul,mul_assoc]
  simp_rw [hsplit]
  rw [phaseMean_normSq_linear, Finset.mul_sum]
  simp_rw [Complex.normSq_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Complex.normSq_ofReal]
  by_cases hx : σ.symm x ∈ S b <;> simp [binOcc,hx,← hS,mul_comm]

omit [Fintype B] [DecidableEq B] in
theorem phasePermMean_codeColumn_normSq (S : B→Finset A) (L : ℕ) (c : A→ℂ) (b : B)
    (hS : (S b).card=L) (hL : 0<L) :
    permMean (fun σ => phaseMean (fun f =>
      Complex.normSq (∑ x, c x*phaseBinAmplitude S L σ f x b))) =
      ((Fintype.card A:ℝ)⁻¹)*∑ x, Complex.normSq (c x) := by
  simp_rw [phaseMean_codeColumn_normSq,permMean_mul',permMean_sum']
  have hsplit (x : A) : permMean (fun σ => binOcc (S b) σ x*Complex.normSq (c x)) =
      Complex.normSq (c x) * ((L:ℝ)/(Fintype.card A:ℝ)) := by
    simp_rw [mul_comm (binOcc _ _ _),permMean_mul',perm_bin_single,hS]
  simp_rw [hsplit]
  rw [← Finset.sum_mul]
  field_simp

private theorem phaseMean_add' (F H : (A→Fin 4)→ℝ) :
    phaseMean (fun f => F f+H f)=phaseMean F+phaseMean H := by
  simp [phaseMean,Finset.sum_add_distrib,add_div]

private theorem permMean_add' (F H : Equiv.Perm A→ℝ) :
    permMean (fun f => F f+H f)=permMean F+permMean H := by
  simp [permMean,Finset.sum_add_distrib,add_div]

private theorem phaseMean_strict_bound (F : (A→Fin 4)→ℝ) (m : ℝ) (h : ∀ f,m<F f) :
    m < phaseMean F := by
  rw [← phaseMean_const' (A := A) m]
  unfold phaseMean
  apply div_lt_div_of_pos_right _ (by positivity)
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun _ _ => h _)

private theorem permMean_strict_bound (F : Equiv.Perm A→ℝ) (m : ℝ) (h : ∀ σ,m<F σ) :
    m < permMean F := by
  have hD : (0:ℝ) < Fintype.card (Equiv.Perm A) := Nat.cast_pos.mpr Fintype.card_pos
  unfold permMean
  apply (lt_div_iff₀ hD).2
  have hh : ∑ _σ : Equiv.Perm A,m < ∑ σ,F σ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun _ _ => h _)
  simpa [Finset.sum_const,nsmul_eq_mul,mul_comm] using hh

theorem exists_phase_perm_below_joint_mean (F : Equiv.Perm A→(A→Fin 4)→ℝ) :
    ∃ σ f, F σ f ≤ permMean (fun σ => phaseMean (F σ)) := by
  by_contra! h
  let m := permMean (fun σ => phaseMean (F σ))
  exact (not_lt_of_ge le_rfl) (permMean_strict_bound (fun σ => phaseMean (F σ)) m
    (fun σ => phaseMean_strict_bound (F σ) m (h σ)))

end FiniteMeans

section PhysicalProjection
variable {G K B E : Type*} [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

noncomputable def phaseCodeMatrix (S : K→Finset G) (L : ℕ)
    (σ : Equiv.Perm G) (f : G→Fin 4) : Matrix G K ℂ :=
  phaseBinAmplitude S L σ f

omit [Fintype K] in
theorem phaseCodeMatrix_gram (S : K→Finset G) (L : ℕ)
    (σ : Equiv.Perm G) (f : G→Fin 4) (hS : ∀ b,(S b).card=L) (hL : 0<L)
    (hd : Pairwise (fun a b => Disjoint (S a) (S b))) :
    (phaseCodeMatrix S L σ f)ᴴ * phaseCodeMatrix S L σ f = 1 := by
  ext a b
  exact (phaseBinAmplitude_columns S L σ f a b hS hL hd).trans Matrix.one_apply.symm

noncomputable def assistedCodeAmp (V : Matrix (B×E) G ℂ) (S : K→Finset G) (L : ℕ)
    (σ : Equiv.Perm G) (f : G→Fin 4) : Matrix (K×E) B ℂ :=
  uniformIsometryParentAmp (V * phaseCodeMatrix S L σ f)

noncomputable def rectSq {I J : Type*} [Fintype I] [Fintype J] (X : Matrix I J ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (X i j)

noncomputable def phaseCodeProjectionLoss (V : Matrix (B×E) G ℂ)
    (TB : Finset B) (TE : Finset E) (S : K→Finset G) (L : ℕ)
    (σ : Equiv.Perm G) (f : G→Fin 4) : ℝ :=
  rectSq (assistedCodeAmp V S L σ f -
    assistedCodeAmp (cutOutputRows TB TE V) S L σ f)

omit [DecidableEq K] in
theorem phaseCodeProjectionLoss_nonneg (V : Matrix (B×E) G ℂ)
    (TB : Finset B) (TE : Finset E) (S : K→Finset G) (L : ℕ)
    (σ : Equiv.Perm G) (f : G→Fin 4) : 0≤phaseCodeProjectionLoss V TB TE S L σ f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [DecidableEq K] in
private theorem phaseCodeProjectionLoss_coordinates (V : Matrix (B×E) G ℂ)
    (TB : Finset B) (TE : Finset E) (S : K→Finset G) (L : ℕ)
    (σ : Equiv.Perm G) (f : G→Fin 4) :
    phaseCodeProjectionLoss V TB TE S L σ f =
      ((Fintype.card K:ℝ)⁻¹) * ∑ k, ∑ e, ∑ b, Complex.normSq
        (∑ x, (V (b,e) x - cutOutputRows TB TE V (b,e) x)*phaseBinAmplitude S L σ f x k) := by
  simp only [phaseCodeProjectionLoss,rectSq,Matrix.sub_apply,assistedCodeAmp,
    uniformIsometryParentAmp,Fintype.sum_prod_type]
  simp_rw [Matrix.mul_apply]
  simp only [phaseCodeMatrix]
  simp only [← mul_sub,← Finset.sum_sub_distrib,← sub_mul,Complex.normSq_mul,Complex.normSq_ofReal,
    ← Finset.mul_sum]
  rw [Real.mul_self_sqrt (by positivity : 0≤((Fintype.card K:ℝ)⁻¹))]

omit [DecidableEq K] in
theorem phaseCodeProjectionLoss_mean (V : Matrix (B×E) G ℂ)
    (TB : Finset B) (TE : Finset E) (S : K→Finset G) (L : ℕ)
    (hS : ∀ b,(S b).card=L) (hL : 0<L) (hK : 0<Fintype.card K) :
    permMean (fun σ => phaseMean (fun f => phaseCodeProjectionLoss V TB TE S L σ f)) =
      (uniformIsometryOutput V).trace.re - (uniformIsometryOutput (cutOutputRows TB TE V)).trace.re := by
  simp_rw [phaseCodeProjectionLoss_coordinates,phaseMean_mul',phaseMean_sum',permMean_mul',
    permMean_sum',phasePermMean_codeColumn_normSq S L _ _ (hS _) hL]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_pos.mpr hK).ne']
  simp only [uniformIsometryOutput_trace_real,← mul_sub,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset E))]
  simp only [← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro x _
  by_cases hb : b∈TB <;> by_cases he : e∈TE <;> simp [cutOutputRows,hb,he]

noncomputable def phaseCodeEnvTarget (V : Matrix (B×E) G ℂ) : Matrix (K×E) (K×E) ℂ :=
  fun i j => if i.1=j.1 then ((Fintype.card K : ℝ)⁻¹:ℝ) •
    environmentMarginalOf (uniformIsometryOutput V) i.2 j.2 else 0

omit [DecidableEq G] [Fintype K] [DecidableEq K] [DecidableEq B] [Fintype E] [DecidableEq E] in
private theorem isometryEnvBlocks_mul
    (V : Matrix (B×E) G ℂ) (C : Matrix G K ℂ) (a b : K) (e f : E) :
    isometryEnvBlocks (V*C) a b e f =
      ∑ x, ∑ y, C x a * star (C y b) * isometryEnvBlocks V x y e f := by
  simp only [isometryEnvBlocks, Matrix.mul_apply, star_sum,star_mul]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq G] [DecidableEq B] [Fintype E] [DecidableEq E] in
private theorem environmentMarginalOf_uniform_diagMean
    (V : Matrix (B×E) G ℂ) (e f : E) :
    environmentMarginalOf (uniformIsometryOutput V) e f =
      diagonalPopulationMean (fun x y => isometryEnvBlocks V x y e f) := by
  simp only [environmentMarginalOf,uniformIsometryOutput,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.conjTranspose_apply, diagonalPopulationMean, isometryEnvBlocks, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast,← Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem phaseCode_env_difference
    (V : Matrix (B×E) G ℂ) (S : K→Finset G) (L : ℕ)
    (σ : Equiv.Perm G) (f : G→Fin 4) :
    assistedCodeAmp V S L σ f * (assistedCodeAmp V S L σ f)ᴴ - phaseCodeEnvTarget V =
      phaseBinDifferenceMatrix S L (isometryEnvBlocks V) σ f := by
  rw [assistedCodeAmp,← uniformIsometryParentAmp_environment]
  ext a b
  simp only [Matrix.sub_apply,phaseBinUniformParent,phaseCodeEnvTarget,phaseBinDifferenceMatrix,
    phaseBinLiteralDifference,environmentMarginalOf_uniform_diagMean]
  rw [isometryEnvBlocks_mul]
  rfl

noncomputable def phaseCodeCutDiscrepancy (V : Matrix (B×E) G ℂ)
    (S : K→Finset G) (L : ℕ) (σ : Equiv.Perm G) (f : G→Fin 4) : ℝ :=
  hermitianTraceNorm (phaseBinDifferenceMatrix S L (isometryEnvBlocks V) σ f)
    (phaseBinDifferenceMatrix_hermitian S L (isometryEnvBlocks V)
      (isometryEnvBlocks_hermitian V) σ f)

omit [DecidableEq B] in
theorem phaseCodeCutDiscrepancy_nonneg (V : Matrix (B×E) G ℂ)
    (S : K→Finset G) (L : ℕ) (σ : Equiv.Perm G) (f : G→Fin 4) :
    0≤phaseCodeCutDiscrepancy V S L σ f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- One actual phase/bin realization controls *both* the literal cut
environment discrepancy and the raw-to-cut squared vector loss. -/
theorem exists_phaseCode_joint_score
    (V : Matrix (B×E) G ℂ) (TB : Finset B) (TE : Finset E)
    (S : K→Finset G) (L : ℕ) (a l : ℝ)
    (hS : ∀ b,(S b).card=L) (hK : 0<Fintype.card K) (hL : 0<L)
    (hD : 1<Fintype.card G) (hd : Pairwise (fun a b => Disjoint (S a) (S b)))
    (hHalf : Fintype.card G≤2*(Fintype.card K*L))
    (ha : frobeniusSq ((uniformIsometryParentAmp (cutOutputRows TB TE V))ᴴ*
      uniformIsometryParentAmp (cutOutputRows TB TE V)) ≤ a)
    (hl : (uniformIsometryOutput V).trace.re -
      (uniformIsometryOutput (cutOutputRows TB TE V)).trace.re ≤ l) :
    ∃ σ f, phaseCodeCutDiscrepancy (cutOutputRows TB TE V) S L σ f +
      phaseCodeProjectionLoss V TB TE S L σ f ≤
      Real.sqrt (2*(Fintype.card K:ℝ)*(TE.card:ℝ)*a)+l := by
  let V' := cutOutputRows TB TE V
  let loss := phaseCodeProjectionLoss V TB TE S L
  let norm := phaseCodeCutDiscrepancy V' S L
  have hm := phase_bin_same_parent_trace_distance S L (isometryEnvBlocks V') TE
    (uniformIsometryParentAmp V') (uniformIsometryParentAmp_environment V')
    (isometryEnvBlocks_hermitian V') (cutOutputRows_environment_support TB TE V)
    hS hK hL hD hd hHalf
  have hn : permMean (fun σ => phaseMean (norm σ)) ≤
      Real.sqrt (2*(Fintype.card K:ℝ)*(TE.card:ℝ)*a) := by
    apply Real.le_sqrt_of_sq_le
    exact hm.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  have hl' : permMean (fun σ => phaseMean (loss σ)) ≤ l := by
    simpa only [loss,phaseCodeProjectionLoss_mean V TB TE S L hS hL hK] using hl
  obtain ⟨σ,f,hsel⟩ := exists_phase_perm_below_joint_mean (fun σ f => norm σ f + loss σ f)
  refine ⟨σ,f,hsel.trans ?_⟩
  simp only [phaseMean_add',permMean_add']
  exact add_le_add hn hl'

end PhysicalProjection

section BinPacking
variable {G : Type*} [Fintype G]

theorem equal_phase_bins_exist (K : ℕ) (hK : 0<K) (hKD : K≤Fintype.card G) :
    ∃ L : ℕ, ∃ S : Fin K→Finset G,
      0<L ∧ (∀ b,(S b).card=L) ∧ Pairwise (fun a b => Disjoint (S a) (S b)) ∧
        Fintype.card G≤2*(K*L) := by
  classical
  let L := Fintype.card G/K
  have hL : 0<L := Nat.div_pos hKD hK
  have hp := full_equal_bins_at_least_half hK hKD
  let g : Fin K × Fin L ↪ G := (finProdFinEquiv.toEmbedding.trans
    (Fin.castLEEmb hp.1)).trans (Fintype.equivFin G).symm.toEmbedding
  let col (b : Fin K) : Fin L ↪ G := ⟨fun j => g (b,j),
    fun i j h => congrArg Prod.snd (g.injective h)⟩
  let S := fun b => Finset.univ.map (col b)
  refine ⟨L,S,hL,fun b => by simp [S],?_,hp.2⟩
  intro a b hab
  apply Finset.disjoint_left.mpr
  intro z hzA hzB
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hzA
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hzB
  exact hab (congrArg Prod.fst (g.injective (hi.trans hj.symm)))

end BinPacking



section Actual
open PlatypusV2.M4HalfDamping

private theorem gram_bipartiteColumn {G B E : Type*} [Fintype B] [Fintype E]
    (V : Matrix (B×E) G ℂ) (x y : G) :
    (Vᴴ*V) x y = ((bipartiteColumn V x)ᴴ*bipartiteColumn V y).trace := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Matrix.trace,
    Matrix.diag,bipartiteColumn]
  rw [Finset.sum_comm]

theorem rotateOutputBasis_gram {G B E : Type*} [Fintype B] [Fintype E]
    [DecidableEq B] [DecidableEq E] (V : Matrix (B×E) G ℂ)
    (U : Matrix B B ℂ) (Z : Matrix E E ℂ) (hU : U*Uᴴ=1) (hZ : Z*Zᴴ=1) :
    (rotateOutputBasis U Z V)ᴴ * rotateOutputBasis U Z V = Vᴴ * V := by
  have hZ' : Zᴴᵀ * Zᵀ = 1 := by rw [← Matrix.transpose_mul,hZ,Matrix.transpose_one]
  ext x y
  rw [gram_bipartiteColumn,gram_bipartiteColumn]
  let X := bipartiteColumn V x
  let Y := bipartiteColumn V y
  change ((Uᴴ*X*Zᴴᵀ)ᴴ*(Uᴴ*Y*Zᴴᵀ)).trace = (Xᴴ*Y).trace
  have hZs : Zᴴᵀᴴ = Zᵀ := by
    rw [Matrix.transpose_conjTranspose,← Matrix.conjTranspose_transpose,
      Matrix.conjTranspose_conjTranspose]
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul, hZs,
    Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc _ _ Zᴴᵀ,
    Matrix.mul_assoc Zᵀ, ← Matrix.mul_assoc (Xᴴ*U) Uᴴ Y, Matrix.mul_assoc Xᴴ U Uᴴ,
    hU,Matrix.mul_one, Matrix.trace_mul_cycle Zᵀ (Xᴴ*Y) Zᴴᵀ,hZ',Matrix.one_mul]

theorem assistedRotatedType_gram (n : ℕ) (c : Fin 3 → Fin (n+1)) :
    (assistedRotatedType n c)ᴴ * assistedRotatedType n c = 1 := by
  rw [assistedRotatedType, rotateOutputBasis_gram _ _ _
    (eigenWordUnitary_cogram _ _) (eigenWordUnitary_cogram _ _),assistedTypeStinespring_gram]

theorem assistedCodeAmp_normalized {G B E K : Type*}
    [Fintype G] [DecidableEq G] [Fintype B] [Fintype E] [Fintype K] [DecidableEq K]
    (V : Matrix (B×E) G ℂ) (hV : Vᴴ*V = 1)
    (S : K→Finset G) (L : ℕ) (σ : Equiv.Perm G) (f : G→Fin 4)
    (hS : ∀ b, (S b).card=L) (hL : 0<L) (hK : 0<Fintype.card K)
    (hd : Pairwise (fun a b => Disjoint (S a) (S b))) :
    (assistedCodeAmp V S L σ f * (assistedCodeAmp V S L σ f)ᴴ).trace=1 := by
  have hIso : (V*phaseCodeMatrix S L σ f)ᴴ*(V*phaseCodeMatrix S L σ f)=1 := by
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc _ _ (phaseCodeMatrix S L σ f),
      Matrix.mul_assoc (phaseCodeMatrix S L σ f)ᴴ,hV,Matrix.mul_one,
      phaseCodeMatrix_gram S L σ f hS hL hd]
  rw [assistedCodeAmp,Matrix.trace_mul_comm,
    uniformIsometryParentAmp_receiver,Matrix.trace_transpose,receiverMarginalOf_trace,
    uniformIsometryOutput,Matrix.trace_smul,Matrix.trace_mul_comm,hIso, Matrix.trace_one,smul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne')

/-- Given a code size K that fits the certified heavy type, an actual
deterministic encoder has a trace-one uncut Bell-output purification.
The nonphysical cut is used only as a comparison object in the bound. -/
theorem assistedPhysicalCodes_joint_score {η : ℝ} (hη : 0<η) :
    ∃ q : ℝ, 0≤q ∧ q<1 ∧ ∀ (n K : ℕ), 0<K →
      (max K 2 : ℝ) ≤ 2^n/(n+1:ℝ)^3 →
      ∃ (c : Fin 3 → Fin (n+1)) (L : ℕ) (S : Fin K→Finset (AssistedTypeBasis n c))
        (σ : Equiv.Perm (AssistedTypeBasis n c)) (f : AssistedTypeBasis n c→Fin 4),
        (∀ b,(S b).card=L) ∧ 0<L ∧ Pairwise (fun a b => Disjoint (S a) (S b)) ∧
        let Ψ := assistedCodeAmp (assistedRotatedType n c) S L σ f
        (Ψ*Ψᴴ).trace=1 ∧
        phaseCodeCutDiscrepancy (assistedCutType n c η) S L σ f +
          phaseCodeProjectionLoss (assistedRotatedType n c)
            (assistedTypicalReceiverWords n η) (assistedTypicalEnvironmentWords n η) S L σ f
        ≤ Real.sqrt (2*(K:ℝ)*(n+1:ℝ)^3 *
          Real.exp (-(n*(assistedReceiverEntropy-assistedEnvironmentEntropy-2*η)))) +
          4*(n+1:ℝ)^3*q^n := by
  obtain ⟨q,hq,hq1,h⟩ := assistedCutType_same_parent hη
  refine ⟨q,hq,hq1,fun n K hK hsize => ?_⟩
  obtain ⟨c,hCount,hE,_,_,hB,hTr,hLoss⟩ := h n
  have hc : (max K 2) ≤ Fintype.card (AssistedTypeBasis n c) := by
    rw [Fintype.card_coe]
    exact_mod_cast hsize.trans hCount
  obtain ⟨L,S,hL,hS,hd,hHalf⟩ := equal_phase_bins_exist K hK ((le_max_left _ _).trans hc)
  have hk : 0<Fintype.card (Fin K) := by simpa using hK
  have hD : 1<Fintype.card (AssistedTypeBasis n c) := lt_of_lt_of_le (by decide : 1<2)
    ((le_max_right _ _).trans hc)
  have hHalf' : Fintype.card (AssistedTypeBasis n c) ≤ 2*(Fintype.card (Fin K)*L) := by
    simpa using hHalf
  let a := (n+1:ℝ)^3 * Real.exp (-(n*(assistedReceiverEntropy-η)))
  let l := 4*(n+1:ℝ)^3*q^n
  obtain ⟨σ,f,hscore⟩ := exists_phaseCode_joint_score (assistedRotatedType n c)
    (assistedTypicalReceiverWords n η) (assistedTypicalEnvironmentWords n η)
    S L a l hS hk hL hD hd hHalf' hB (by rw [hTr]; exact hLoss)
  refine ⟨c,L,S,σ,f,hS,hL,hd,
    assistedCodeAmp_normalized _ (assistedRotatedType_gram n c) S L σ f hS hL hk hd, hscore.trans ?_⟩
  apply add_le_add_left
  apply Real.sqrt_le_sqrt
  have hMul : 0 ≤ 2*(K:ℝ)*a := by dsimp [a]; positivity
  calc
    _ = (2*(K:ℝ)*a) * ((assistedTypicalEnvironmentWords n η).card:ℝ) := by
      rw [Fintype.card_fin]
      ring
    _ ≤ (2*(K:ℝ)*a) * Real.exp (n*(assistedEnvironmentEntropy+η)) :=
      mul_le_mul_of_nonneg_left hE hMul
    _ = _ := by
      have he : Real.exp (-(n*(assistedReceiverEntropy-η))) *
          Real.exp (n*(assistedEnvironmentEntropy+η)) =
          Real.exp (-(n*(assistedReceiverEntropy-assistedEnvironmentEntropy-2*η))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← he]
      dsimp [a]
      ring

end Actual

#print axioms assistedPhysicalCodes_joint_score
#print axioms assistedCodeAmp_normalized
#print axioms phaseMean_normSq_linear
#print axioms phasePermMean_codeColumn_normSq
#print axioms phaseCodeProjectionLoss_mean
#print axioms exists_phase_perm_below_joint_mean
#print axioms phaseCode_env_difference
#print axioms exists_phaseCode_joint_score
#print axioms equal_phase_bins_exist
end PlatypusV2.PhaseBins
