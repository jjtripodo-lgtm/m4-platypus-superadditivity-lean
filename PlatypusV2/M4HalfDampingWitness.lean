module
public import PlatypusV2.M4HalfDampingScalar
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-! Exact coefficient matrices after the two fixed isometries, and factorization
of both reduced operators' characteristic polynomials. -/

namespace PlatypusV2.M4HalfDamping

open Matrix Polynomial
open scoped Matrix

noncomputable def resetAmp0 := Real.sqrt (1/3 : ℝ)
noncomputable def resetAmp1 := Real.sqrt (1/6 : ℝ)
noncomputable def activeAmp0 := Real.sqrt (733/1000 : ℝ)
noncomputable def activeAmp1 := Real.sqrt (267/2000 : ℝ)

/- B order (0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1).
E order (0,0),(1,1),(1,0),(0,1),(2,0),(2,1). -/
noncomputable def amp00 : Matrix (Fin 8) (Fin 6) ℝ :=
  !![resetAmp0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, resetAmp0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, resetAmp0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]
noncomputable def amp01 : Matrix (Fin 8) (Fin 6) ℝ :=
  !![0, 0, 0, resetAmp1, 0, 0;
     resetAmp1, 0, 0, 0, 0, 0;
     0, resetAmp1, 0, 0, 0, 0;
     0, 0, resetAmp1, 0, 0, 0;
     0, 0, 0, 0, 0, resetAmp1;
     0, 0, 0, 0, resetAmp1, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]
noncomputable def ampActive : Matrix (Fin 8) (Fin 6) ℝ :=
  !![0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     activeAmp0, activeAmp1, 0, 0, 0, 0;
     0, 0, activeAmp1, 0, 0, 0]

noncomputable def weight00 : ℝ := (535/1000)*(884/1000)
noncomputable def weight01 : ℝ := (535/1000)*(116/1000)
noncomputable def weightActive : ℝ := 465/1000

noncomputable def receiverOutput : Matrix (Fin 8) (Fin 8) ℝ :=
  weight00 • (amp00 * amp00ᵀ) + weight01 • (amp01 * amp01ᵀ) +
    weightActive • (ampActive * ampActiveᵀ)
noncomputable def environmentOutput : Matrix (Fin 6) (Fin 6) ℝ :=
  weight00 • (amp00ᵀ * amp00) + weight01 • (amp01ᵀ * amp01) +
    weightActive • (ampActiveᵀ * ampActive)

noncomputable def eDiag0 : ℝ := (101767/200000)
noncomputable def eDiag1 : ℝ := (17381/240000)
noncomputable def eOff : ℝ := weightActive * activeAmp0 * activeAmp1

noncomputable def envBlock : Matrix (Fin 2) (Fin 2) ℝ :=
  !![eDiag0, eOff; eOff, eDiag1]
noncomputable def envDiagonal : Fin 4 → ℝ := ![e2, b1, b0, b1]
noncomputable def recvDiagonal : Fin 8 → ℝ := ![b0,b1,b0,b1,b0,b1,b2,b3]
noncomputable def envExplicit : Matrix (Fin 6) (Fin 6) ℝ :=
  !![eDiag0,eOff,0,0,0,0; eOff,eDiag1,0,0,0,0;
     0,0,e2,0,0,0; 0,0,0,b1,0,0; 0,0,0,0,b0,0; 0,0,0,0,0,b1]

private theorem sq00 : resetAmp0 * resetAmp0 = 1 / 3 := by
  exact Real.mul_self_sqrt (by norm_num)
private theorem sq01 : resetAmp1 * resetAmp1 = 1 / 6 := by
  exact Real.mul_self_sqrt (by norm_num)
private theorem sqA0 : activeAmp0 * activeAmp0 = 733 / 1000 := by
  exact Real.mul_self_sqrt (by norm_num)
private theorem sqA1 : activeAmp1 * activeAmp1 = 267 / 2000 := by
  exact Real.mul_self_sqrt (by norm_num)

theorem input_weights_total : weight00 + weight01 + weightActive = 1 := by
  norm_num [weight00,weight01,weightActive]

set_option maxHeartbeats 1200000 in
theorem receiverOutput_diagonal : receiverOutput = diagonal recvDiagonal := by
  ext i j
  simp only [receiverOutput, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [recvDiagonal, diagonal_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ, amp00, amp01, ampActive, sq00, sq01, sqA0, sqA1,
      weight00, weight01, weightActive, b0,b1,b2,b3]

set_option maxHeartbeats 1200000 in
theorem environmentOutput_explicit : environmentOutput = envExplicit := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [environmentOutput, envExplicit, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ, amp00, amp01, ampActive, sq00, sq01, sqA0, sqA1,
      weight00, weight01, weightActive, eDiag0, eDiag1, eOff, e2,b0,b1,b3] <;> ring

theorem off_squared : eOff ^ 2 = (93/200:ℝ)^2 * (733/1000) * (267/2000) := by
  unfold eOff weightActive
  rw [mul_pow, mul_pow]
  simp only [pow_two, sqA0, sqA1]
  norm_num

theorem envBlock_charpoly :
    envBlock.charpoly = (X - C ep) * (X - C em) := by
  have htrace : envBlock.trace = eTrace := by
    norm_num [envBlock, Matrix.trace_fin_two,eTrace,eDiag0,eDiag1]
  have hdet : envBlock.det = ep * em := by
    unfold envBlock
    rw [Matrix.det_fin_two_of, ← pow_two, off_squared]
    unfold ep em
    have hs : (Real.sqrt eDisc)^2 = eDisc := Real.sq_sqrt (by norm_num [eDisc])
    norm_num [eTrace, eDisc, eDiag0, eDiag1] at hs ⊢
    nlinarith only [hs]
  have hsum : eTrace = ep + em := by unfold ep em; ring
  rw [Matrix.charpoly_fin_two, htrace, hdet, hsum, Polynomial.C_add, Polynomial.C_mul]
  ring

theorem receiverOutput_charpoly :
    receiverOutput.charpoly = ∏ i : Fin 8, (X - C (recvDiagonal i)) := by
  rw [receiverOutput_diagonal, Matrix.charpoly_diagonal]

theorem environmentOutput_charpoly :
    environmentOutput.charpoly =
      (X - C ep) * (X - C em) * (∏ i : Fin 4, (X - C (envDiagonal i))) := by
  let e : (Fin 2 ⊕ Fin 4) ≃ Fin 6 := finSumFinEquiv
  have h :
      Matrix.reindex e e (Matrix.fromBlocks envBlock 0 0 (diagonal envDiagonal)) = envExplicit := by
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [Matrix.reindex_apply]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    cases i with
    | inl i =>
      cases j with
      | inl j => fin_cases i <;> fin_cases j <;> rfl
      | inr j => fin_cases i <;> fin_cases j <;> rfl
    | inr i =>
      cases j with
      | inl j => fin_cases i <;> fin_cases j <;> rfl
      | inr j => fin_cases i <;> fin_cases j <;> rfl
  rw [environmentOutput_explicit, ← h, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₁₂, envBlock_charpoly, Matrix.charpoly_diagonal]

#print axioms input_weights_total
#print axioms receiverOutput_diagonal
#print axioms environmentOutput_explicit
#print axioms envBlock_charpoly
#print axioms receiverOutput_charpoly
#print axioms environmentOutput_charpoly

noncomputable def m4Amp (a b : Fin 4) (e : Fin 3) : ℝ :=
  if a = 0 then (if b.val = e.val then resetAmp0 else 0)
  else if b = 3 ∧ a.val = e.val + 1 then 1 else 0

noncomputable def dampingAmp (a b e : Fin 2) : ℝ :=
  if a = 0 then (if b = 0 ∧ e = 0 then 1 else 0)
  else if b.val + e.val = 1 then Real.sqrt (1/2 : ℝ) else 0

def bP : Fin 8 → Fin 4 := ![0,0,1,1,2,2,3,3]
def bD : Fin 8 → Fin 2 := ![0,1,0,1,0,1,0,1]
def eP : Fin 6 → Fin 3 := ![0,1,1,0,2,2]
def eD : Fin 6 → Fin 2 := ![0,1,0,1,0,1]
noncomputable def isometryImage (a : Fin 4) (d : Fin 2) : Matrix (Fin 8) (Fin 6) ℝ :=
  fun i j => m4Amp a (bP i) (eP j) * dampingAmp d (bD i) (eD j)

private theorem sqsqrt_reset :
    resetAmp0 * Real.sqrt (1/2 : ℝ) = resetAmp1 := by
  unfold resetAmp0 resetAmp1
  rw [← Real.sqrt_mul (by norm_num)]
  norm_num

private theorem sqsqrt_active :
    Real.sqrt (267/1000 : ℝ) * Real.sqrt (1/2 : ℝ) = activeAmp1 := by
  unfold activeAmp1
  rw [← Real.sqrt_mul (by norm_num)]
  norm_num

set_option maxHeartbeats 1200000 in
theorem amp00_isometryImage : amp00 = isometryImage 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [amp00, isometryImage, m4Amp, dampingAmp, bP, bD, eP, eD]

set_option maxHeartbeats 1200000 in
theorem amp01_isometryImage : amp01 = isometryImage 0 1 := by
  have hs := sqsqrt_reset.symm
  norm_num at hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [amp01, isometryImage, m4Amp, dampingAmp, bP, bD, eP, eD, sqsqrt_reset] <;> exact hs

set_option maxHeartbeats 1200000 in
theorem ampActive_isometryImage :
    ampActive = activeAmp0 • isometryImage 1 0 +
      Real.sqrt (267/1000 : ℝ) • isometryImage 2 1 := by
  have hs := sqsqrt_active.symm
  norm_num at hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ampActive, isometryImage, m4Amp, dampingAmp, bP, bD, eP, eD,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sqsqrt_active] <;> exact hs

#print axioms amp00_isometryImage
#print axioms amp01_isometryImage
#print axioms ampActive_isometryImage

private theorem gram_receiver_pos {n m : Type*} [Fintype m] (C : Matrix n m ℝ) :
    (C * Cᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose C

private theorem gram_environment_pos {n m : Type*} [Fintype n] (C : Matrix n m ℝ) :
    (Cᵀ * C).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self C

theorem receiverOutput_psd_trace : receiverOutput.PosSemidef ∧ receiverOutput.trace = 1 := by
  constructor
  · unfold receiverOutput
    exact (((gram_receiver_pos amp00).smul (by norm_num [weight00])).add
      ((gram_receiver_pos amp01).smul (by norm_num [weight01]))).add
      ((gram_receiver_pos ampActive).smul (by norm_num [weightActive]))
  · rw [receiverOutput_diagonal, Matrix.trace_diagonal]
    norm_num [recvDiagonal, Fin.sum_univ_succ,b0,b1,b2,b3]

theorem environmentOutput_psd_trace : environmentOutput.PosSemidef ∧
    environmentOutput.trace = 1 := by
  constructor
  · unfold environmentOutput
    exact (((gram_environment_pos amp00).smul (by norm_num [weight00])).add
      ((gram_environment_pos amp01).smul (by norm_num [weight01]))).add
      ((gram_environment_pos ampActive).smul (by norm_num [weightActive]))
  · rw [environmentOutput_explicit]
    norm_num [Matrix.trace, Fin.sum_univ_succ, envExplicit,eDiag0,eDiag1,e2,b0,b1,b3]

private theorem roots_fin_product {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∏ i : ι, (X - C (f i))).roots = Finset.univ.val.map f := by
  rw [Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- The eigenvalue entropy of a finite real Hermitian matrix in nats. -/
noncomputable def spectralNats {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :=
  (M.charpoly.roots.map eta).sum

theorem spectralNats_eq_eig_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (h : M.IsHermitian) :
    spectralNats M = ∑ i, eta (h.eigenvalues i) := by
  unfold spectralNats
  rw [h.roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id, Multiset.map_map]
  rfl

theorem receiverOutput_spectralNats :
    spectralNats receiverOutput = receiverNats := by
  unfold spectralNats
  rw [receiverOutput_charpoly, roots_fin_product, Multiset.map_map]
  change (∑ i : Fin 8, eta (recvDiagonal i)) = receiverNats
  simp [Fin.sum_univ_succ, recvDiagonal, receiverNats]
  ring

theorem environmentOutput_spectralNats :
    spectralNats environmentOutput = environmentNats := by
  unfold spectralNats
  have h₁ : (X - C ep) * (X - C em) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have h₂ : (∏ i : Fin 4, (X - C (envDiagonal i))) ≠ 0 := by
    simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [environmentOutput_charpoly, Polynomial.roots_mul (mul_ne_zero h₁ h₂),
    Polynomial.roots_mul h₁, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    roots_fin_product]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    Multiset.map_map]
  change eta ep + eta em + (∑ i : Fin 4, eta (envDiagonal i)) = environmentNats
  simp [Fin.sum_univ_succ, envDiagonal, environmentNats]
  ring

/-- Numerically certified coherent information of the explicitly computed receiver
and environment outputs, in nats. This is a one-use witness, not a capacity formula. -/
theorem fixed_isometry_witness_nats_gt :
    (6039 / 10000 : ℝ) * Real.log 2 <
      spectralNats receiverOutput - spectralNats environmentOutput := by
  rw [receiverOutput_spectralNats, environmentOutput_spectralNats]
  exact fixed_input_nats_gt

#print axioms receiverOutput_psd_trace
#print axioms environmentOutput_psd_trace
#print axioms spectralNats_eq_eig_sum
#print axioms fixed_isometry_witness_nats_gt

end PlatypusV2.M4HalfDamping
