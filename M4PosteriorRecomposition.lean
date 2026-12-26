module
public import M4OneSitePlaneStep
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Recompose the physical normalized post-measurement matrix from individual
posterior sector columns, including zero-likelihood sectors. -/
namespace PlatypusV2.M4FiniteDesignPhase
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Kronecker
open PlatypusV2.M4Logdet

variable {r d n S : Type*} [Fintype r] [Fintype d] [Fintype n] [Fintype S]
variable [DecidableEq r] [DecidableEq d]

omit [DecidableEq r] [DecidableEq d] [Fintype n] [Fintype S] in
theorem packedSector_mul_apply (K : Matrix (r × d) (r × d) ℂ)
    (m : S → ℝ) (W : S → Matrix (r × d) n ℂ) (i : r × d) (s : S) (j : n) :
    (K * packedSector m W) i (s,j) =
      (K * W s) i j * (Real.sqrt (m s) : ℂ) := by
  simp only [Matrix.mul_apply, packedSector, Finset.sum_mul, mul_assoc]

private theorem sqrt_smul_matrix (a : ℝ) (ha : 0 ≤ a)
    (L : Matrix (r × d) (r × d) ℂ) (hL : L.PosSemidef) :
    CFC.sqrt (a • L) = (Real.sqrt a) • CFC.sqrt L := by
  have hP := (CFC.sqrt_nonneg L).posSemidef.smul (Real.sqrt_nonneg a)
  apply CFC.sqrt_unique _ hP.nonneg
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt ha,
    CFC.sqrt_mul_sqrt_self L hL.nonneg]

theorem activeTrace_sqrt_columns (W : Matrix (r × d) n ℂ)
    (L : Matrix (r × d) (r × d) ℂ) (hL : L.PosSemidef) :
    activeTrace (CFC.sqrt L * W) 1 = activeTrace W L := by
  change (((CFC.sqrt L * W)ᴴ * (1 : Matrix (r × d) (r × d) ℂ) * (CFC.sqrt L * W)).trace.re) =
    ((Wᴴ * L * W).trace.re)
  rw [Matrix.mul_one, Matrix.conjTranspose_mul,
    show (CFC.sqrt L)ᴴ = CFC.sqrt L from (CFC.sqrt_nonneg L).isSelfAdjoint.star_eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt L) (CFC.sqrt L),
    CFC.sqrt_mul_sqrt_self L hL.nonneg, ← Matrix.mul_assoc]

private theorem activeTrace_scale_columns (a : ℝ) (W : Matrix (r × d) n ℂ) :
    activeTrace (a • W) 1 = a^2 * activeTrace W 1 := by
  change (((a • W)ᴴ * (1 : Matrix (r × d) (r × d) ℂ) * (a • W)).trace.re) = a^2 * ((Wᴴ * (1 : Matrix (r × d) (r × d) ℂ) * W).trace.re)
  simp only [Matrix.mul_one, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, pow_two, mul_assoc]

theorem sqrt_active_trace_zero (W : Matrix (r × d) n ℂ) (L : Matrix (r × d) (r × d) ℂ)
    (hL : L.PosSemidef) (hz : activeTrace W L = 0) : CFC.sqrt L * W = 0 := by
  apply (Matrix.conjTranspose_mul_self_mul_eq_zero (CFC.sqrt L) W).mp
  rw [show (CFC.sqrt L)ᴴ = CFC.sqrt L from (CFC.sqrt_nonneg L).isSelfAdjoint.star_eq,
    CFC.sqrt_mul_sqrt_self L hL.nonneg]
  exact activeTrace_zero_kills W L hL hz

noncomputable def posteriorColumns (W : Matrix (r × d) n ℂ) (L : Matrix (r × d) (r × d) ℂ) :=
  (Real.sqrt (activeTrace W L))⁻¹ • (CFC.sqrt L * W)

theorem posterior_columns_normalized (W : Matrix (r × d) n ℂ)
    (L : Matrix (r × d) (r × d) ℂ) (hL : L.PosSemidef) (hz : 0 < activeTrace W L) :
    activeTrace (posteriorColumns W L) 1 = 1 := by
  unfold posteriorColumns
  rw [activeTrace_scale_columns, activeTrace_sqrt_columns _ _ hL, inv_pow,
    Real.sq_sqrt hz.le, inv_mul_cancel₀ hz.ne']

omit [Fintype S] in
/-- The normalized filter applied to the previously concatenated active columns
equals the actual concatenation of normalized conditional sector columns. This
is a matrix equality, not simply equality of trace or entropy. -/
theorem posterior_packed_recomposition
    (m : S → ℝ) (W : S → Matrix (r × d) n ℂ) (hm : ∀ s, 0 ≤ m s)
    (L : Matrix (r × d) (r × d) ℂ) (hL : L.PosSemidef) (t : ℝ) (ht : 0 < t) :
    packedSector (fun s => m s * activeTrace (W s) L / t)
      (fun s => posteriorColumns (W s) L) =
      CFC.sqrt (t⁻¹ • L) * packedSector m W := by
  rw [sqrt_smul_matrix _ (inv_nonneg.mpr ht.le) L hL, Matrix.smul_mul]
  ext i c
  obtain ⟨s,j⟩ := c
  rw [show packedSector (fun s => m s * activeTrace (W s) L / t)
      (fun s => posteriorColumns (W s) L) i (s,j) =
      posteriorColumns (W s) L i j * (Real.sqrt (m s * activeTrace (W s) L / t) : ℂ) from rfl,
    Matrix.smul_apply, packedSector_mul_apply]
  let z := activeTrace (W s) L
  let U := CFC.sqrt L * W s
  change (((Real.sqrt z)⁻¹ : ℝ) • U i j) * (Real.sqrt (m s*z/t) : ℂ) =
    Real.sqrt t⁻¹ • (U i j * (Real.sqrt (m s) : ℂ))
  have hz : 0 ≤ z := activeTrace_nonneg _ _ hL
  by_cases h0 : z = 0
  · have hU : U = 0 := sqrt_active_trace_zero (W s) L hL h0
    simp [hU]
  · have hzs : Real.sqrt z ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hz (Ne.symm h0))
    have hscalar : ((Real.sqrt z)⁻¹ : ℝ) * Real.sqrt (m s*z/t) =
        Real.sqrt t⁻¹ * Real.sqrt (m s) := by
      rw [Real.sqrt_div (mul_nonneg (hm s) hz), Real.sqrt_mul (hm s), Real.sqrt_inv]
      field_simp
    rw [Complex.real_smul, Complex.real_smul]
    have hc : (((Real.sqrt z)⁻¹ : ℝ) : ℂ) * (Real.sqrt (m s*z/t) : ℂ) =
        (Real.sqrt t⁻¹ : ℂ) * (Real.sqrt (m s) : ℂ) := by exact_mod_cast hscalar
    calc
      _ = U i j * ((((Real.sqrt z)⁻¹ : ℝ) : ℂ) * (Real.sqrt (m s*z/t) : ℂ)) := by ring
      _ = _ := by rw [hc]; ring

#print axioms posterior_columns_normalized
#print axioms posterior_packed_recomposition
end PlatypusV2.M4FiniteDesignPhase
