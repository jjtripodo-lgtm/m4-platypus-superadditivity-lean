module
public import PlatypusV2.M4AnyProjectiveMoment
public import PlatypusV2.M4HighDesignCost
public import PlatypusV2.M4FiniteDesignMixedCost

@[expose] public section

namespace PlatypusV2.M4ProjectiveEffectLaw
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder
open PlatypusV2.M4FiniteDesignPhase (quad)

private noncomputable def sesq (A : Matrix (Fin 3) (Fin 3) ℂ) (x y : Fin 3 → ℂ) : ℂ :=
  star x ⬝ᵥ (A *ᵥ y)

private theorem matrix_eq_zero_of_sesq (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hQ : ∀ x, sesq A x x = 0) : A = 0 := by
  have hplus (x y : Fin 3 → ℂ) : sesq A x y + sesq A y x = 0 := by
    have H := hQ (x+y)
    unfold sesq at H ⊢
    rw [star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct] at H
    have hx := hQ x
    have hy := hQ y
    unfold sesq at hx hy
    linear_combination H - hx - hy
  have hI (x y : Fin 3 → ℂ) :
      Complex.I * sesq A x y + (-Complex.I) * sesq A y x = 0 := by
    have H := hplus x (Complex.I • y)
    unfold sesq at H ⊢
    simpa only [Matrix.mulVec_smul, dotProduct_smul, star_smul,
      Complex.star_def, Complex.conj_I, smul_dotProduct, smul_eq_mul] using H
  have hz (x y : Fin 3 → ℂ) : sesq A x y = 0 := by
    have HH : (2 * Complex.I) * sesq A x y = 0 := by
      linear_combination hI x y + Complex.I * hplus x y
    exact (mul_eq_zero.mp HH).resolve_left
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  ext i j
  have H := hz (Pi.single i 1) (Pi.single j 1)
  simpa [sesq, ← Pi.single_star, Matrix.mulVec_single] using H

private theorem sesq_one (ψ : Fin 3 → ℂ) :
    sesq (1 : Matrix (Fin 3) (Fin 3) ℂ) ψ ψ = ((∑ d, Complex.normSq (ψ d) : ℝ) : ℂ) := by
  unfold sesq
  rw [one_mulVec, Complex.ofReal_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro d _
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

noncomputable def normalProjector (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  vecMulVec v (star v)

noncomputable def planeEffect (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (3/2 : ℝ) • (1 - normalProjector v)

noncomputable def overlapSq (v ψ : Fin 3 → ℂ) : ℝ :=
  Complex.normSq (∑ d, star (v d)*ψ d)

private theorem sesq_proj (v ψ : Fin 3 → ℂ) :
    sesq (normalProjector v) ψ ψ = (overlapSq v ψ : ℂ) := by
  unfold sesq normalProjector
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul]
  have ha : star v ⬝ᵥ ψ = ∑ d, star (v d)*ψ d := rfl
  have hb : star ψ ⬝ᵥ v = star (∑ d, star (v d)*ψ d) := by
    rw [← ha, star_dotProduct]
  rw [ha,hb]
  change star (∑ d, star (v d)*ψ d) * (∑ d, star (v d)*ψ d) = _
  simp only [Complex.star_def, Complex.conj_mul', overlapSq, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

theorem normalProjector_hermitian (v : Fin 3 → ℂ) :
    (normalProjector v)ᴴ = normalProjector v := by
  ext i j
  change star (v j * star (v i)) = v i * star (v j)
  rw [star_mul, star_star]

theorem normalProjector_idempotent (v : Fin 3 → ℂ) (hv : (∑ d, Complex.normSq (v d))=1) :
    normalProjector v * normalProjector v = normalProjector v := by
  have hi : (∑ i : Fin 3, star (v i)*v i) = 1 := by
    have H := sesq_one v
    rw [hv] at H
    simpa only [sesq, one_mulVec, dotProduct, Pi.star_apply, Complex.ofReal_one] using H
  ext i j
  change (∑ k : Fin 3, (v i * star (v k))*(v k * star (v j))) = v i * star (v j)
  calc
    _ = v i * (∑ k : Fin 3, star (v k)*v k) * star (v j) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [hi, mul_one]

theorem planeEffect_psd (v : Fin 3 → ℂ) (hv : (∑ d, Complex.normSq (v d))=1) :
    (planeEffect v).PosSemidef := by
  let P := normalProjector v
  have hP : Pᴴ=P := normalProjector_hermitian v
  have hP2 : P*P=P := normalProjector_idempotent v hv
  have hC : (1-P)ᴴ * (1-P) = 1-P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hP2, sub_self, sub_zero]
  have hps := Matrix.posSemidef_conjTranspose_mul_self (1-P)
  rw [hC] at hps
  exact hps.smul (by norm_num)

theorem planeEffect_sqrt_kills (v : Fin 3 → ℂ) (hv : (∑ d, Complex.normSq (v d))=1) :
    normalProjector v * CFC.sqrt (planeEffect v) = 0 := by
  let P := normalProjector v
  let E := planeEffect v
  let K := CFC.sqrt E
  have hE : E.PosSemidef := planeEffect_psd v hv
  have hK : Kᴴ=K := (CFC.sqrt_nonneg E).isSelfAdjoint.star_eq
  have hP : P*E=0 := by
    change P*((3/2:ℝ) • (1-P))=0
    rw [Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,
      show P*P=P from normalProjector_idempotent v hv,sub_self,smul_zero]
  change P*K=0
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  rw [Matrix.conjTranspose_mul,hK,← Matrix.mul_assoc,
    Matrix.mul_assoc P K K,show K*K=E from CFC.sqrt_mul_sqrt_self E hE.nonneg,hP,Matrix.zero_mul]

private theorem normalProjector_average {I : Type} [Fintype I] (v : I → Fin 3 → ℂ) (w : I → ℝ)
    (hm : ∀ ψ, (∑ x, w x * overlapSq (v x) ψ) =
      (1/3 : ℝ)*(∑ d, Complex.normSq (ψ d))) :
    (∑ x, w x • normalProjector (v x)) = (1/3 : ℝ) • 1 := by
  apply sub_eq_zero.mp
  apply matrix_eq_zero_of_sesq
  intro ψ
  unfold sesq
  simp only [Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_sum, dotProduct_smul]
  change (∑ x : I, w x • sesq (normalProjector (v x)) ψ ψ) -
    (1/3 : ℝ) • sesq (1 : Matrix (Fin 3) (Fin 3) ℂ) ψ ψ = 0
  simp only [sesq_proj, sesq_one, Complex.real_smul]
  apply sub_eq_zero.mpr
  exact_mod_cast hm ψ

private theorem planeEffect_average {I : Type} [Fintype I] (v : I → Fin 3 → ℂ) (w : I → ℝ)
    (hw : ∑ x, w x=1) (hP : (∑ x, w x • normalProjector (v x)) = (1/3 : ℝ) • 1) :
    (∑ x, w x • planeEffect (v x))=1 := by
  unfold planeEffect
  simp_rw [smul_comm _ (3/2 : ℝ)]
  rw [← Finset.smul_sum]
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul,
    hP]
  have H : (1 : Matrix (Fin 3) (Fin 3) ℂ) - (1/3 : ℝ) • 1 = (2/3 : ℝ) • 1 := by
    calc
      _ = (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (1/3 : ℝ) • 1 := by rw [one_smul]
      _ = _ := by rw [← sub_smul]; norm_num
  rw [H, smul_smul]
  norm_num

theorem overlapSq_le_one (v ψ : Fin 3 → ℂ)
    (hv : (∑ d, Complex.normSq (v d))=1) (hψ : (∑ d, Complex.normSq (ψ d))=1) :
    overlapSq v ψ≤1 := by
  have hn : ‖∑ d, star (v d)*ψ d‖ ≤ ∑ d, ‖v d‖*‖ψ d‖ := by
    simpa only [norm_mul, norm_star] using
      (norm_sum_le Finset.univ (fun d : Fin 3 => star (v d)*ψ d))
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun d : Fin 3 => ‖v d‖) (fun d => ‖ψ d‖)
  simp only [← Complex.normSq_eq_norm_sq, hv,hψ,one_mul] at hc
  simpa only [overlapSq, Complex.normSq_eq_norm_sq] using
    (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hc

private theorem planeEffect_quad (v ψ : Fin 3 → ℂ) (hψ : (∑ d, Complex.normSq (ψ d))=1) :
    quad (planeEffect v) ψ = (3/2 : ℝ)*(1-overlapSq v ψ) := by
  have H : sesq (planeEffect v) ψ ψ = (((3/2 : ℝ)*(1-overlapSq v ψ)) : ℂ) := by
    unfold planeEffect sesq
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub]
    change (3/2:ℝ) • (sesq (1 : Matrix (Fin 3) (Fin 3) ℂ) ψ ψ -
      sesq (normalProjector v) ψ ψ) = _
    rw [sesq_proj,sesq_one,hψ,Complex.real_smul,Complex.ofReal_one]
  change (sesq (planeEffect v) ψ ψ).re=_
  rw [H]
  simp [Complex.mul_re, Complex.sub_re]

/-- Concrete finite physical effects at any moment cutoff, with no appeal
to a scalar-moment assumption in the conclusion. -/
theorem exists_finite_plane_effect_law (N : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (v : I → Fin 3 → ℂ) (w : I → ℝ),
      (∀ i, ∑ d, Complex.normSq (v i d)=1) ∧ (∀ i, 0≤w i) ∧ (∑ i, w i)=1 ∧
      (∀ i, (planeEffect (v i)).PosSemidef) ∧
      (∑ i, w i • planeEffect (v i))=1 ∧
      ∀ ψ : Fin 3 → ℂ, (∑ d, Complex.normSq (ψ d))=1 →
        (∑ i, w i * M4FiniteDesign.phi (quad (planeEffect (v i)) ψ)) ≤ M4HighDesignCost.costTail N := by
  obtain ⟨I,fI,v,w,hv,hw,hTot,hM⟩ :=
    M4AnyProjectiveMoment.exists_finite_complex_projective_moments (N+1)
  let _ := fI
  refine ⟨I,fI,v,w,hv,hw,hTot,fun i => planeEffect_psd (v i) (hv i), ?_, ?_⟩
  · apply planeEffect_average v w hTot
    apply normalProjector_average
    intro ψ
    have H := hM ψ 1 (by omega)
    norm_num [overlapSq] at H ⊢
    exact H
  · intro ψ hψ
    simp_rw [planeEffect_quad _ ψ hψ]
    apply M4HighDesignCost.finite_projective_moment_cost N w (fun i => overlapSq (v i) ψ) hw
      (fun i => Complex.normSq_nonneg _) (fun i => overlapSq_le_one _ _ (hv i) hψ) hTot
    intro m _ hm
    simpa only [overlapSq, hψ, one_pow, mul_one] using hM ψ m hm

#print axioms planeEffect_psd
#print axioms planeEffect_sqrt_kills
#print axioms exists_finite_plane_effect_law
end PlatypusV2.M4ProjectiveEffectLaw
