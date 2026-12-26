module
public import PhaseBinPhysicalDeterministic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Finite-dimensional Hermitian trace-norm duality and pure Gram perturbation.
All statements use the spectral norm convention in PhaseBinTraceDistance. -/
namespace PlatypusV2.PhaseBins
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Classical

section Duality
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem trace_pair_eigenBasis {X : Matrix I I ℂ} (hX : X.IsHermitian) (H : Matrix I I ℂ) :
    (H*X).trace.re =
      ∑ i, (hX.eigenvalues i) *
        (((hX.eigenvectorUnitary : Matrix I I ℂ)ᴴ * H *
          (hX.eigenvectorUnitary : Matrix I I ℂ)) i i).re := by
  let U : Matrix I I ℂ := hX.eigenvectorUnitary
  let D := diagonal (fun i => (hX.eigenvalues i : ℂ))
  have hs := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] at hs
  change X = U*D*Uᴴ at hs
  nth_rw 1 [hs]
  rw [← Matrix.mul_assoc H (U*D) Uᴴ, ← Matrix.mul_assoc H U D,
    Matrix.trace_mul_cycle (H*U) D Uᴴ, ← Matrix.mul_assoc Uᴴ H U]
  simp only [Matrix.trace,Matrix.diag,D,Matrix.mul_diagonal,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]
  rfl

theorem hermitianTraceNorm_trace_pair_abs_le
    {X : Matrix I I ℂ} (hX : X.IsHermitian) {H : Matrix I I ℂ}
    (hp : (1+H).PosSemidef) (hm : (1-H).PosSemidef) :
    |(H*X).trace.re| ≤ hermitianTraceNorm X hX := by
  let U : Matrix I I ℂ := hX.eigenvectorUnitary
  have hU : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  have hp' := hp.conjTranspose_mul_mul_same U
  have hm' := hm.conjTranspose_mul_mul_same U
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hU] at hp'
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hU] at hm'
  have hAbs (i : I) : |((Uᴴ*H*U) i i).re| ≤ 1 := by
    have ha := (Complex.le_def.mp (hp'.diag_nonneg (i:=i))).1
    have hb := (Complex.le_def.mp (hm'.diag_nonneg (i:=i))).1
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply_eq,Complex.zero_re,
      Complex.add_re, Complex.sub_re,Complex.one_re] at ha hb
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [trace_pair_eigenBasis hX H,hermitianTraceNorm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hAbs i)

theorem hermitianTraceNorm_has_sign
    {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    ∃ H : Matrix I I ℂ, (1+H).PosSemidef ∧ (1-H).PosSemidef ∧
      (H*X).trace.re = hermitianTraceNorm X hX := by
  let U : Matrix I I ℂ := hX.eigenvectorUnitary
  have hU : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  have hUc : U*Uᴴ=1 := Unitary.coe_mul_star_self _
  let s : I→ℂ := fun i => if 0≤hX.eigenvalues i then 1 else -1
  let D := diagonal s
  let H := U*D*Uᴴ
  have hDplus : (1+D).PosSemidef := by
    dsimp only [D]
    rw [← Matrix.diagonal_one,Matrix.diagonal_add]
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0:ℂ) ≤ 1 + (if 0≤hX.eigenvalues i then 1 else -1)
    by_cases hi : 0≤hX.eigenvalues i
    · simpa [hi] using (add_nonneg (show 0 ≤ (1:ℂ) by norm_num) (show 0≤(1:ℂ) by norm_num))
    · simp [hi]
  have hDminus : (1-D).PosSemidef := by
    dsimp only [D]
    rw [← Matrix.diagonal_one,Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0:ℂ) ≤ 1 - (if 0≤hX.eigenvalues i then 1 else -1)
    by_cases hi : 0≤hX.eigenvalues i
    · simp [hi]
    · simpa [hi] using (add_nonneg (show 0 ≤ (1:ℂ) by norm_num) (show 0≤(1:ℂ) by norm_num))
  have he : Uᴴ*H*U = D := by
    dsimp only [H]
    rw [← Matrix.mul_assoc Uᴴ (U*D) Uᴴ,← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul,
      Matrix.mul_assoc D,hU,Matrix.mul_one]
  refine ⟨H, ?_, ?_, ?_⟩
  · have hp := hDplus.mul_mul_conjTranspose_same U
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hUc] at hp
    exact hp
  · have hm := hDminus.mul_mul_conjTranspose_same U
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hUc] at hm
    exact hm
  · rw [trace_pair_eigenBasis hX H]
    change ∑ i, hX.eigenvalues i * ((Uᴴ*H*U) i i).re = _
    rw [he]
    unfold hermitianTraceNorm
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [D]
    rw [Matrix.diagonal_apply_eq]
    by_cases hi : 0≤hX.eigenvalues i
    · simp [s,hi,abs_of_nonneg hi]
    · simp [s,hi,abs_of_neg (lt_of_not_ge hi)]

theorem hermitianTraceNorm_triangle {X Y : Matrix I I ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) :
    hermitianTraceNorm (X+Y) (hX.add hY) ≤ hermitianTraceNorm X hX + hermitianTraceNorm Y hY := by
  obtain ⟨H,hp,hm,h⟩ := hermitianTraceNorm_has_sign (hX.add hY)
  rw [← h,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  exact add_le_add ((le_abs_self _).trans (hermitianTraceNorm_trace_pair_abs_le hX hp hm))
    ((le_abs_self _).trans (hermitianTraceNorm_trace_pair_abs_le hY hp hm))

theorem hermitianTraceNorm_psd_trace {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    hermitianTraceNorm X hX.isHermitian = X.trace.re := by
  have h := congrArg Complex.reLm hX.isHermitian.trace_eq_sum_eigenvalues
  rw [map_sum] at h
  change X.trace.re = ∑ i, ((hX.isHermitian.eigenvalues i:ℂ)).re at h
  simpa [hermitianTraceNorm,Complex.ofReal_re,abs_of_nonneg,hX.eigenvalues_nonneg] using h.symm

end Duality

section Gentle
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

noncomputable def pureRectNormSq (X : Matrix I J ℂ) : ℝ :=
  ∑ i, ∑ j,Complex.normSq (X i j)

omit [DecidableEq I] in
theorem pureRectNormSq_nonneg (X : Matrix I J ℂ) : 0≤pureRectNormSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [Fintype I] [DecidableEq I] in
private theorem gram_diagonal_real (X : Matrix I J ℂ) (i : I) :
    ((X*Xᴴ) i i).re = ∑ j,Complex.normSq (X i j) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,
    Complex.star_def,Complex.mul_conj,Complex.ofReal_re]

omit [DecidableEq I] in
theorem pureRectNormSq_trace (X : Matrix I J ℂ) :
    pureRectNormSq X = (X*Xᴴ).trace.re := by
  simp only [Matrix.trace,Matrix.diag,Complex.re_sum,gram_diagonal_real,pureRectNormSq]

theorem pureRectNormSq_left_unitary (X : Matrix I J ℂ) (U : Matrix I I ℂ) (hU : U*Uᴴ=1) :
    pureRectNormSq (Uᴴ*X) = pureRectNormSq X := by
  rw [pureRectNormSq_trace,pureRectNormSq_trace,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_cycle Uᴴ X (Xᴴ*U)]
  rw [Matrix.mul_assoc Xᴴ U Uᴴ,hU,Matrix.mul_one, Matrix.trace_mul_comm]

private theorem normSq_difference_le (z w : ℂ) :
    |Complex.normSq z - Complex.normSq w| ≤ (‖z‖+‖w‖) * ‖z-w‖ := by
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  have h : ‖z‖^2-‖w‖^2 = (‖z‖+‖w‖)*(‖z‖-‖w‖) := by ring
  rw [h,abs_mul,abs_of_nonneg (by positivity : 0≤‖z‖+‖w‖)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z w) (by positivity)

theorem hermitianTraceNorm_pure_Gram_diff (X Y : Matrix I J ℂ)
    (hx : pureRectNormSq X ≤ 1) (hy : pureRectNormSq Y ≤ 1) :
    hermitianTraceNorm (X*Xᴴ-Y*Yᴴ)
      ((Matrix.posSemidef_self_mul_conjTranspose X).isHermitian.sub
        (Matrix.posSemidef_self_mul_conjTranspose Y).isHermitian) ≤
      2 * Real.sqrt (pureRectNormSq (X-Y)) := by
  let H := X*Xᴴ-Y*Yᴴ
  let hH : H.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose X).isHermitian.sub
    (Matrix.posSemidef_self_mul_conjTranspose Y).isHermitian
  let U : Matrix I I ℂ := hH.eigenvectorUnitary
  let X' := Uᴴ*X
  let Y' := Uᴴ*Y
  have hU : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  have hUc : U*Uᴴ=1 := Unitary.coe_mul_star_self _
  have hd := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] at hd
  change H = U * diagonal (fun i => (hH.eigenvalues i:ℂ)) * Uᴴ at hd
  have hDiag : Uᴴ*H*U = diagonal (fun i => (hH.eigenvalues i:ℂ)) := by
    nth_rw 1 [hd]
    rw [← Matrix.mul_assoc Uᴴ (U*_) Uᴴ,← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul,
      Matrix.mul_assoc _ Uᴴ U,hU,Matrix.mul_one]
  have hGram : X'*X'ᴴ - Y'*Y'ᴴ = Uᴴ*H*U := by
    simp only [H,X',Y',Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  have hEig (i : I) : hH.eigenvalues i =
      ∑ j, (Complex.normSq (X' i j) - Complex.normSq (Y' i j)) := by
    have h := congrArg (fun A : Matrix I I ℂ => (A i i).re) (hGram.trans hDiag)
    simpa only [Matrix.sub_apply,Complex.sub_re,gram_diagonal_real,Matrix.diagonal_apply_eq,
      Complex.ofReal_re,Finset.sum_sub_distrib] using h.symm
  have hXY : pureRectNormSq (X'-Y') = pureRectNormSq (X-Y) := by
    dsimp [X',Y']
    rw [← Matrix.mul_sub, pureRectNormSq_left_unitary _ _ hUc]
  let r (x : I×J) := ‖X' x.1 x.2‖ + ‖Y' x.1 x.2‖
  let d (x : I×J) := ‖(X'-Y') x.1 x.2‖
  have hr : ∑ x,r x^2 ≤ 4 := by
    calc
      _ ≤ ∑ x : I×J, (2*Complex.normSq (X' x.1 x.2) + 2*Complex.normSq (Y' x.1 x.2)) := by
        apply Finset.sum_le_sum
        intro x _
        simp only [r,Complex.normSq_eq_norm_sq]
        nlinarith [sq_nonneg (‖X' x.1 x.2‖ - ‖Y' x.1 x.2‖)]
      _ = 2*pureRectNormSq X' + 2*pureRectNormSq Y' := by
        simp only [Finset.sum_add_distrib,← Finset.mul_sum,Fintype.sum_prod_type,pureRectNormSq]
      _ ≤ 4 := by
        dsimp [X',Y']
        rw [pureRectNormSq_left_unitary _ _ hUc,pureRectNormSq_left_unitary _ _ hUc]
        linarith
  have he : (∑ x,d x^2)=pureRectNormSq (X-Y) := by
    rw [← hXY]
    simp only [d,Fintype.sum_prod_type,pureRectNormSq,Complex.normSq_eq_norm_sq]
  change (∑ i, |hH.eigenvalues i|) ≤ _
  simp only [hEig]
  calc
    _ ≤ ∑ i, ∑ j, |Complex.normSq (X' i j) - Complex.normSq (Y' i j)| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : I×J,r x*d x := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => normSq_difference_le _ _
    _ ≤ Real.sqrt (∑ x,r x^2)*Real.sqrt (∑ x,d x^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := by
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have h := Real.sqrt_le_sqrt hr
      rw [show Real.sqrt (4:ℝ)=2 from by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at h
      exact h

end Gentle

section Normalized
open scoped Kronecker
variable {G K B E : Type*} [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

noncomputable def uncutReferenceProduct (τ : Matrix E E ℂ) : Matrix (K×E) (K×E) ℂ :=
  (((Fintype.card K:ℂ)⁻¹) • (1 : Matrix K K ℂ)) ⊗ₖ τ

omit [Fintype E] [DecidableEq E] in
theorem uncutReferenceProduct_pos {τ : Matrix E E ℂ} (hτ : τ.PosSemidef) :
    (uncutReferenceProduct (K:=K) τ).PosSemidef := by
  have hc : (0:ℂ) ≤ (Fintype.card K:ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
    exact_mod_cast (show 0≤(Fintype.card K:ℝ)⁻¹ by positivity)
  exact (Matrix.PosSemidef.one.smul hc).kronecker hτ

omit [DecidableEq E] in
theorem uncutReferenceProduct_trace (τ : Matrix E E ℂ) (hK : 0<Fintype.card K) :
    (uncutReferenceProduct (K:=K) τ).trace = τ.trace := by
  rw [uncutReferenceProduct,Matrix.trace_kronecker, Matrix.trace_smul, Matrix.trace_one,smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'),one_mul]

omit [DecidableEq G] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem phaseCodeEnvTarget_eq_product (V : Matrix (B×E) G ℂ) :
    phaseCodeEnvTarget (K:=K) V =
      uncutReferenceProduct (K:=K) (environmentMarginalOf (uniformIsometryOutput V)) := by
  ext ⟨i,e⟩ ⟨j,f⟩
  simp only [phaseCodeEnvTarget,uncutReferenceProduct,Matrix.kronecker_apply,
    Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_natCast]
  by_cases h : i=j <;> simp [h]

noncomputable def singleEnvironmentPoint (e₀ : E) : Matrix E E ℂ :=
  diagonal (fun e => if e=e₀ then 1 else 0)

omit [Fintype E] in
private theorem singleEnvironmentPoint_psd (e₀ : E) :
    (singleEnvironmentPoint e₀).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ) ≤ (if i=e₀ then 1 else 0)
  by_cases hi : i=e₀ <;> simp [hi]

private theorem singleEnvironmentPoint_trace (e₀ : E) : (singleEnvironmentPoint e₀).trace=1 := by
  rw [singleEnvironmentPoint,Matrix.trace_diagonal]
  simp

omit [DecidableEq G] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem environmentMarginalOf_uniform_psd (V : Matrix (B×E) G ℂ) :
    (environmentMarginalOf (uniformIsometryOutput V)).PosSemidef := by
  have he : environmentMarginalOf (uniformIsometryOutput V) = ∑ b : B,
      (uniformIsometryOutput V).submatrix (Prod.mk b) (Prod.mk b) := by
    ext e f
    simp only [environmentMarginalOf,Matrix.sum_apply,Matrix.submatrix_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun b _ =>
    (uniformIsometryOutput_psd V).submatrix (Prod.mk b))

noncomputable def completeCutEnvironment (Ecut : Matrix E E ℂ) (e₀ : E) : Matrix E E ℂ :=
  Ecut + ((1-Ecut.trace.re : ℝ):ℂ) • singleEnvironmentPoint e₀

theorem completeCutEnvironment_psd {Ecut : Matrix E E ℂ} (hE : Ecut.PosSemidef)
    (htr : Ecut.trace.re≤1) (e₀ : E) : (completeCutEnvironment Ecut e₀).PosSemidef := by
  have hc : 0≤((1-Ecut.trace.re:ℝ):ℂ) := by exact_mod_cast sub_nonneg.mpr htr
  exact hE.add ((singleEnvironmentPoint_psd e₀).smul hc)

theorem completeCutEnvironment_trace {Ecut : Matrix E E ℂ} (hE : Ecut.PosSemidef) (e₀ : E) :
    (completeCutEnvironment Ecut e₀).trace = 1 := by
  have hh := (Complex.le_def.mp hE.trace_nonneg).2
  have hR : ((Ecut.trace.re:ℝ):ℂ)=Ecut.trace := by
    apply Complex.ext
    · rfl
    · simpa using hh
  rw [completeCutEnvironment,Matrix.trace_add,Matrix.trace_smul,singleEnvironmentPoint_trace,
    smul_eq_mul,mul_one,Complex.ofReal_sub,Complex.ofReal_one,hR]
  ring

omit [DecidableEq K] [Fintype B] [Fintype E] in
theorem assistedCodeAmp_cut_entries (V : Matrix (B×E) G ℂ) (TB : Finset B) (TE : Finset E)
    (S : K→Finset G) (L : ℕ) (σ : Equiv.Perm G) (f : G→Fin 4) (i : K×E) (b : B) :
    assistedCodeAmp (cutOutputRows TB TE V) S L σ f i b =
      if b∈TB ∧ i.2∈TE then assistedCodeAmp V S L σ f i b else 0 := by
  simp only [assistedCodeAmp,uniformIsometryParentAmp,Matrix.mul_apply]
  by_cases h : b∈TB ∧ i.2∈TE <;> simp [cutOutputRows,h]

omit [DecidableEq K] in
theorem assistedCodeAmp_cut_sq_le (V : Matrix (B×E) G ℂ) (TB : Finset B) (TE : Finset E)
    (S : K→Finset G) (L : ℕ) (σ : Equiv.Perm G) (f : G→Fin 4) :
    pureRectNormSq (assistedCodeAmp (cutOutputRows TB TE V) S L σ f) ≤
      pureRectNormSq (assistedCodeAmp V S L σ f) := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro b _
  rw [assistedCodeAmp_cut_entries]
  by_cases h : b∈TB ∧ i.2∈TE <;> simp [h,Complex.normSq_nonneg]

private theorem hermitianTraceNorm_congr_local {I : Type*} [Fintype I] [DecidableEq I]
    {X Y : Matrix I I ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (h : X=Y) :
    hermitianTraceNorm X hX = hermitianTraceNorm Y hY := by
  subst Y
  rfl

theorem phaseCode_actual_raw_trace_norm
    (V : Matrix (B×E) G ℂ) (TB : Finset B) (TE : Finset E)
    (S : K→Finset G) (L : ℕ) (σ : Equiv.Perm G) (f : G→Fin 4) (e₀ : E)
    (hK : 0<Fintype.card K)
    (hTrV : (uniformIsometryOutput V).trace.re=1)
    (hTr : (assistedCodeAmp V S L σ f * (assistedCodeAmp V S L σ f)ᴴ).trace=1) :
    let V' := cutOutputRows TB TE V
    let τ := completeCutEnvironment (environmentMarginalOf (uniformIsometryOutput V')) e₀
    let Ψ := assistedCodeAmp V S L σ f
    let A := Ψ*Ψᴴ
    ∃ h : (A-uncutReferenceProduct τ).IsHermitian,
      τ.PosSemidef ∧ τ.trace=1 ∧
      hermitianTraceNorm _ h ≤ phaseCodeCutDiscrepancy V' S L σ f +
        2*Real.sqrt (phaseCodeProjectionLoss V TB TE S L σ f) +
        (1-(uniformIsometryOutput V').trace.re) := by
  let V' := cutOutputRows TB TE V
  let Ψ := assistedCodeAmp V S L σ f
  let Φ := assistedCodeAmp V' S L σ f
  let Ec := environmentMarginalOf (uniformIsometryOutput V')
  let τ := completeCutEnvironment Ec e₀
  let A := Ψ*Ψᴴ
  let A' := Φ*Φᴴ
  let R := uncutReferenceProduct (K:=K) τ
  let Rcut := uncutReferenceProduct (K:=K) Ec
  have hEc := environmentMarginalOf_uniform_psd V'
  have htraceEc : Ec.trace.re≤1 := by
    change (environmentMarginalOf (uniformIsometryOutput V')).trace.re≤1
    rw [environmentMarginalOf_trace]
    exact (uniformIsometryOutput_cut_trace_le TB TE V).trans hTrV.le
  have hτ := completeCutEnvironment_psd hEc htraceEc e₀
  have hτ1 := completeCutEnvironment_trace hEc e₀
  let Δ := uncutReferenceProduct (K:=K) (((1-Ec.trace.re:ℝ):ℂ) • singleEnvironmentPoint e₀)
  have hΔ : Δ.PosSemidef := uncutReferenceProduct_pos <|
    (singleEnvironmentPoint_psd e₀).smul (by exact_mod_cast sub_nonneg.mpr htraceEc)
  have hΔtr : Δ.trace.re=1-(uniformIsometryOutput V').trace.re := by
    change (uncutReferenceProduct (K:=K) (((1-Ec.trace.re:ℝ):ℂ) • singleEnvironmentPoint e₀)).trace.re = _
    rw [uncutReferenceProduct_trace _ hK,Matrix.trace_smul,singleEnvironmentPoint_trace,
      smul_eq_mul,mul_one,Complex.ofReal_re]
    dsimp [Ec]
    rw [environmentMarginalOf_trace]
  have hR : R=Rcut+Δ := by
    dsimp only [R,Rcut,Δ,τ,completeCutEnvironment,uncutReferenceProduct]
    rw [Matrix.kronecker_add]
  have hA : A.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Ψ
  have hA' : A'.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Φ
  have hAH : (A-R).IsHermitian := hA.isHermitian.sub (uncutReferenceProduct_pos hτ).isHermitian
  have hC : Rcut.PosSemidef := uncutReferenceProduct_pos hEc
  use hAH
  refine ⟨hτ,hτ1,?_⟩
  have hXTr : pureRectNormSq Ψ ≤ 1 := by rw [pureRectNormSq_trace,hTr,Complex.one_re]
  have hYTr := (assistedCodeAmp_cut_sq_le V TB TE S L σ f).trans hXTr
  have hgentle := hermitianTraceNorm_pure_Gram_diff Ψ Φ hXTr hYTr
  have hCut : hermitianTraceNorm (A'-Rcut) (hA'.isHermitian.sub hC.isHermitian) =
      phaseCodeCutDiscrepancy V' S L σ f := by
    apply hermitianTraceNorm_congr_local
    rw [← phaseCode_env_difference,phaseCodeEnvTarget_eq_product]
  obtain ⟨H,hp,hm,h⟩ := hermitianTraceNorm_has_sign hAH
  have hleft : (H*(A-A')).trace.re ≤
      2*Real.sqrt (phaseCodeProjectionLoss V TB TE S L σ f) :=
    ((le_abs_self _).trans (hermitianTraceNorm_trace_pair_abs_le
      (hA.isHermitian.sub hA'.isHermitian) hp hm)).trans hgentle
  have hmid : (H*(A'-Rcut)).trace.re ≤ phaseCodeCutDiscrepancy V' S L σ f := by
    rw [← hCut]
    exact (le_abs_self _).trans (hermitianTraceNorm_trace_pair_abs_le _ hp hm)
  have hright : -(H*Δ).trace.re ≤ 1-(uniformIsometryOutput V').trace.re := by
    rw [← hΔtr,← hermitianTraceNorm_psd_trace hΔ]
    exact (neg_le_abs _).trans (hermitianTraceNorm_trace_pair_abs_le _ hp hm)
  rw [← h]
  have hsplit : A-R=(A-A')+(A'-Rcut)-Δ := by rw [hR]; abel
  rw [hsplit,Matrix.mul_sub,Matrix.mul_add,Matrix.trace_sub,Matrix.trace_add,
    Complex.sub_re,Complex.add_re]
  linarith

omit [DecidableEq K] in
theorem phaseCode_raw_projection_balance
    (V : Matrix (B×E) G ℂ) (TB : Finset B) (TE : Finset E)
    (S : K→Finset G) (L : ℕ) (σ : Equiv.Perm G) (f : G→Fin 4) :
    phaseCodeProjectionLoss V TB TE S L σ f =
      pureRectNormSq (assistedCodeAmp V S L σ f) -
      pureRectNormSq (assistedCodeAmp (cutOutputRows TB TE V) S L σ f) := by
  simp only [phaseCodeProjectionLoss,rectSq,pureRectNormSq,Matrix.sub_apply,
    ← Finset.sum_sub_distrib,assistedCodeAmp_cut_entries]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : b ∈ TB ∧ i.2 ∈ TE <;> simp [h]

theorem phaseCode_completion_mass_le_score
    (V : Matrix (B×E) G ℂ) (TB : Finset B) (TE : Finset E)
    (S : K→Finset G) (L : ℕ) (σ : Equiv.Perm G) (f : G→Fin 4)
    (hK : 0<Fintype.card K)
    (hTr : (assistedCodeAmp V S L σ f * (assistedCodeAmp V S L σ f)ᴴ).trace=1) :
    1-(uniformIsometryOutput (cutOutputRows TB TE V)).trace.re ≤
      phaseCodeCutDiscrepancy (cutOutputRows TB TE V) S L σ f +
      phaseCodeProjectionLoss V TB TE S L σ f := by
  let V' := cutOutputRows TB TE V
  let Φ := assistedCodeAmp V' S L σ f
  let R := phaseCodeEnvTarget (K:=K) V'
  let D := Φ*Φᴴ-R
  have hDH : D.IsHermitian := by
    change (assistedCodeAmp V' S L σ f * (assistedCodeAmp V' S L σ f)ᴴ -
      phaseCodeEnvTarget V').IsHermitian
    rw [phaseCode_env_difference]
    exact phaseBinDifferenceMatrix_hermitian _ _ _ (isometryEnvBlocks_hermitian V') _ _
  have hPos : (1+1 : Matrix (K×E) (K×E) ℂ).PosSemidef :=
    Matrix.PosSemidef.one.add Matrix.PosSemidef.one
  have hZero : (1-1 : Matrix (K×E) (K×E) ℂ).PosSemidef := by simp [Matrix.PosSemidef.zero]
  have hNorm := (le_abs_self _).trans (hermitianTraceNorm_trace_pair_abs_le hDH hPos hZero)
  rw [Matrix.one_mul] at hNorm
  have hC : hermitianTraceNorm D hDH = phaseCodeCutDiscrepancy V' S L σ f := by
    apply hermitianTraceNorm_congr_local
    exact phaseCode_env_difference _ _ _ _ _
  rw [hC] at hNorm
  have hR : R.trace.re=(uniformIsometryOutput V').trace.re := by
    dsimp [R]
    rw [phaseCodeEnvTarget_eq_product, uncutReferenceProduct_trace _ hK,environmentMarginalOf_trace]
  have hMass := phaseCode_raw_projection_balance V TB TE S L σ f
  rw [pureRectNormSq_trace,pureRectNormSq_trace,hTr,Complex.one_re] at hMass
  change (Φ*Φᴴ-R).trace.re ≤ _ at hNorm
  rw [Matrix.trace_sub,Complex.sub_re,hR] at hNorm
  linarith

omit [DecidableEq B] [DecidableEq E] in
theorem uniformIsometryOutput_trace_of_gram (V : Matrix (B×E) G ℂ)
    (hG : 0<Fintype.card G) (hV : Vᴴ*V=1) :
    (uniformIsometryOutput V).trace=1 := by
  rw [uniformIsometryOutput,Matrix.trace_smul,Matrix.trace_mul_comm,hV, Matrix.trace_one,
    smul_eq_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hG.ne')]

end Normalized

section FinalPhysical
open PlatypusV2.M4HalfDamping

noncomputable def assistedLiteralEncoder (n K : ℕ) (c : Fin 3 → Fin (n+1))
    (S : Fin K→Finset (AssistedTypeBasis n c)) (L : ℕ)
    (σ : Equiv.Perm (AssistedTypeBasis n c)) (f : AssistedTypeBasis n c→Fin 4) :
    Matrix (AssistedInputWords n) (Fin K) ℂ :=
  assistedRestrictedFrame n c * phaseCodeMatrix S L σ f

theorem assistedLiteralEncoder_gram (n K : ℕ) (c : Fin 3 → Fin (n+1))
    (S : Fin K→Finset (AssistedTypeBasis n c)) (L : ℕ)
    (σ : Equiv.Perm (AssistedTypeBasis n c)) (f : AssistedTypeBasis n c→Fin 4)
    (hS : ∀ b,(S b).card=L) (hL : 0<L) (hd : Pairwise (fun a b => Disjoint (S a) (S b))) :
    (assistedLiteralEncoder n K c S L σ f)ᴴ * assistedLiteralEncoder n K c S L σ f=1 := by
  rw [assistedLiteralEncoder,Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc _ _ (phaseCodeMatrix S L σ f),
    Matrix.mul_assoc (phaseCodeMatrix S L σ f)ᴴ, assistedRestrictedFrame_gram,Matrix.mul_one,
    phaseCodeMatrix_gram S L σ f hS hL hd]

noncomputable def assistedPhysicalScore (n K : ℕ) (η q : ℝ) : ℝ :=
  Real.sqrt (2*(K:ℝ)*(n+1:ℝ)^3 *
    Real.exp (-(n*(assistedReceiverEntropy-assistedEnvironmentEntropy-2*η)))) +
    4*(n+1:ℝ)^3*q^n

/-- Native deterministic encoder and its genuine uncut R,E output admit a
normalized product approximation. No measurement herald or retained
selection record is used in execution. -/
theorem assistedPhysicalCodes_uncut_decoupling {η : ℝ} (hη : 0<η) :
    ∃ q : ℝ, 0≤q ∧ q<1 ∧ ∀ (n K : ℕ), 0<K →
      (max K 2 : ℝ) ≤ 2^n/(n+1:ℝ)^3 →
      ∃ (c : Fin 3→Fin (n+1)) (L : ℕ) (S : Fin K→Finset (AssistedTypeBasis n c))
        (σ : Equiv.Perm (AssistedTypeBasis n c)) (f : AssistedTypeBasis n c→Fin 4)
        (τ : Matrix (AssistedEnvironmentWords n) (AssistedEnvironmentWords n) ℂ),
      (assistedLiteralEncoder n K c S L σ f)ᴴ * assistedLiteralEncoder n K c S L σ f=1 ∧
      τ.PosSemidef ∧ τ.trace=1 ∧
      let Ψ := assistedCodeAmp (assistedRotatedType n c) S L σ f
      let N := Ψ*Ψᴴ
      N.trace=1 ∧ ∃ h : (N-uncutReferenceProduct τ).IsHermitian,
        hermitianTraceNorm _ h ≤ 2*assistedPhysicalScore n K η q+
          2*Real.sqrt (assistedPhysicalScore n K η q) := by
  obtain ⟨q,hq,hq1,h⟩ := assistedPhysicalCodes_joint_score hη
  refine ⟨q,hq,hq1,fun n K hK hfit => ?_⟩
  obtain ⟨c,L,S,σ,f,hS,hL,hd,hTr,hScore⟩ := h n K hK hfit
  let V := assistedRotatedType n c
  let TB := assistedTypicalReceiverWords n η
  let TE := assistedTypicalEnvironmentWords n η
  let V' := assistedCutType n c η
  let δ := assistedPhysicalScore n K η q
  have hk : 0 < Fintype.card (Fin K) := by simpa using hK
  have hG : 0<Fintype.card (AssistedTypeBasis n c) := by
    let k : Fin K := ⟨0,hK⟩
    exact hL.trans_le ((hS k).symm ▸ Finset.card_le_univ (s := S k))
  have hTrV : (uniformIsometryOutput V).trace.re=1 := by
    rw [uniformIsometryOutput_trace_of_gram _ hG (assistedRotatedType_gram n c), Complex.one_re]
  let e₀ : AssistedEnvironmentWords n := fun _ => 0
  obtain ⟨hRaw,hτ,hτ1,hNorm⟩ :=
    phaseCode_actual_raw_trace_norm V TB TE S L σ f e₀ hk hTrV hTr
  refine ⟨c,L,S,σ,f,_,assistedLiteralEncoder_gram n K c S L σ f hS hL hd,hτ,hτ1,hTr, hRaw,?_⟩
  have hh : phaseCodeCutDiscrepancy V' S L σ f + phaseCodeProjectionLoss V TB TE S L σ f ≤ δ :=
    hScore
  have hh1 : phaseCodeCutDiscrepancy V' S L σ f ≤ δ :=
    (le_add_of_nonneg_right (phaseCodeProjectionLoss_nonneg V TB TE S L σ f)).trans hh
  have hh2 : phaseCodeProjectionLoss V TB TE S L σ f ≤ δ :=
    (le_add_of_nonneg_left (phaseCodeCutDiscrepancy_nonneg V' S L σ f)).trans hh
  have hh3 : 1-(uniformIsometryOutput V').trace.re ≤ δ :=
    (phaseCode_completion_mass_le_score V TB TE S L σ f hk hTr).trans hh
  have hSQ := Real.sqrt_le_sqrt hh2
  apply hNorm.trans
  change phaseCodeCutDiscrepancy V' S L σ f + 2*Real.sqrt (phaseCodeProjectionLoss V TB TE S L σ f) +
      (1-(uniformIsometryOutput V').trace.re) ≤ 2*δ+2*Real.sqrt δ
  linarith

end FinalPhysical

#print axioms assistedPhysicalCodes_uncut_decoupling
#print axioms assistedLiteralEncoder_gram
#print axioms phaseCode_actual_raw_trace_norm
#print axioms phaseCode_completion_mass_le_score
#print axioms hermitianTraceNorm_pure_Gram_diff
#print axioms pureRectNormSq_trace
#print axioms hermitianTraceNorm_has_sign
#print axioms hermitianTraceNorm_trace_pair_abs_le
#print axioms hermitianTraceNorm_triangle
#print axioms hermitianTraceNorm_psd_trace
end PlatypusV2.PhaseBins
