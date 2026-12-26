module
public import M4LiteralKronLikelihood
public import M4FiniteFilterJensen

@[expose] public section

/-! Every actual normalized sample effect lands in one shared qutrit plane,
for every column and complementary index, including singular and zero effects. -/
namespace PlatypusV2.M4FiniteDesignPhase
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Kronecker
open PlatypusV2.M4Logdet

theorem sampleEffect_kills_normal (x : PhysicalSample) :
    sampleEffect x *ᵥ sampleVector x = 0 := by
  let v := sampleVector x
  have hUnit : (∑ i, Complex.normSq (v i)) = 1 := projectiveVector_unit _ _ _ _
  have hv : star v ⬝ᵥ v = 1 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, hUnit,
      Complex.ofReal_one]
  change ((3/2 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℂ) - Matrix.vecMulVec v (star v))) *ᵥ v = 0
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hv]
  simp

theorem scaled_sample_sqrt_left_kills (x : PhysicalSample) (a : ℝ) (ha : 0 ≤ a) :
    star (sampleVector x) ᵥ* CFC.sqrt (a • sampleEffect x) = 0 := by
  let G := a • sampleEffect x
  let K := CFC.sqrt G
  let v := sampleVector x
  have hG : G.PosSemidef := (sampleEffect_psd x).smul ha
  have hK : Kᴴ = K := (CFC.sqrt_nonneg G).isSelfAdjoint.star_eq
  have hSq : Kᴴ*K = G := by rw [hK, CFC.sqrt_mul_sqrt_self _ hG.nonneg]
  have hKv : K *ᵥ v = 0 := by
    apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero K v).mp
    rw [hSq]
    change (a • sampleEffect x) *ᵥ sampleVector x = 0
    rw [Matrix.smul_mulVec, sampleEffect_kills_normal, smul_zero]
  have H := congrArg star hKv
  rwa [Matrix.star_mulVec, hK, star_zero] at H

theorem slice_kron_mul {d n : Type*} [Fintype d] [DecidableEq d]
    (W : Matrix (Fin 3 × d) n ℂ) (K : Matrix (Fin 3) (Fin 3) ℂ) (e : d × n) :
    siteSlice ((K ⊗ₖ (1 : Matrix d d ℂ))*W) e = K *ᵥ siteSlice W e := by
  ext j
  simp only [siteSlice, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  simp

theorem actual_normalized_plane_support {d n : Type*} [Fintype d] [DecidableEq d]
    (W : Matrix (Fin 3 × d) n ℂ) (x : PhysicalSample) (a : ℝ) (ha : 0 ≤ a) (e : d × n) :
    star (sampleVector x) ⬝ᵥ
      siteSlice (CFC.sqrt (a • (sampleEffect x ⊗ₖ (1 : Matrix d d ℂ))) * W) e = 0 := by
  rw [← Matrix.smul_kronecker, sqrt_sector_effect _ ((sampleEffect_psd x).smul ha),
    slice_kron_mul, dotProduct_mulVec, scaled_sample_sqrt_left_kills x a ha, zero_dotProduct]

/-- Any later filter acting through commuting factors preserves the already
imposed support test, for every column rather than just for a density. -/
theorem commuting_filter_preserves_column_support {R N : Type*} [Fintype R]
    (P K : Matrix R R ℂ) (W : Matrix R N ℂ) (hc : Commute P K) (hW : P*W=0) :
    P*(K*W)=0 := by
  rw [← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc, hW, Matrix.mul_zero]

#print axioms actual_normalized_plane_support
#print axioms commuting_filter_preserves_column_support
end PlatypusV2.M4FiniteDesignPhase
