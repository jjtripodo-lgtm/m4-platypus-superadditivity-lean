module
public import PhaseBinTraceDistance
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-! A finite Powers–Størmer certificate in the literal Hermitian trace norm
used by the phase-bin decoupling donor. Reference: Powers–Størmer,
Comm. Math. Phys. 16 (1970), Lemma 4.1, DOI 10.1007/BF01645492. -/
open scoped BigOperators Matrix ComplexOrder
open Matrix
set_option linter.unusedSectionVars false

namespace PlatypusV2.PhaseBins
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Mat (I : Type*) := Matrix I I ℂ

def spectralDiagonal {A : Mat I} (h : A.IsHermitian) (f : ℝ→ℝ) : Mat I :=
  diagonal (fun i => (f (h.eigenvalues i):ℂ))

def spectralMap {A : Mat I} (h : A.IsHermitian) (f : ℝ→ℝ) : Mat I :=
  h.eigenvectorUnitary.val * spectralDiagonal h f * h.eigenvectorUnitary.valᴴ

theorem spectral_map_mul {A : Mat I} (h : A.IsHermitian) (f g : ℝ→ℝ) :
    spectralMap h f * spectralMap h g = spectralMap h (fun x => f x*g x) := by
  let U : Mat I := h.eigenvectorUnitary.val
  let D₁ := spectralDiagonal h f
  let D₂ := spectralDiagonal h g
  have hU : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  change (U*D₁*Uᴴ)*(U*D₂*Uᴴ)=U*spectralDiagonal h (fun x => f x*g x)*Uᴴ
  calc
    _ = U*(D₁*((Uᴴ*U)*D₂))*Uᴴ := by noncomm_ring
    _ = _ := by
      rw [hU,one_mul]
      simp [D₁,D₂,spectralDiagonal,Matrix.diagonal_mul_diagonal,Complex.ofReal_mul]

theorem spectral_map_id {A : Mat I} (h : A.IsHermitian) :
    spectralMap h id = A := h.spectral_theorem.symm

theorem spectral_map_congr {A : Mat I} (h : A.IsHermitian) (f g : ℝ→ℝ)
    (hf : ∀ i, f (h.eigenvalues i)=g (h.eigenvalues i)) : spectralMap h f=spectralMap h g := by
  unfold spectralMap spectralDiagonal
  have hh : (fun i => (f (h.eigenvalues i):ℂ)) = fun i => (g (h.eigenvalues i):ℂ) :=
    funext fun i => congrArg Complex.ofReal (hf i)
  rw [hh]

theorem spectral_map_sub {A : Mat I} (h : A.IsHermitian) (f g : ℝ→ℝ) :
    spectralMap h f-spectralMap h g=spectralMap h (fun x => f x-g x) := by
  unfold spectralMap spectralDiagonal
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  congr 2
  exact Matrix.diagonal_sub _ _ |>.trans (congrArg diagonal (funext fun i => Complex.ofReal_sub _ _ |>.symm))

theorem spectral_map_positive {A : Mat I} (h : A.IsHermitian) (f : ℝ→ℝ)
    (hp : ∀ i,0≤f (h.eigenvalues i)) : (spectralMap h f).PosSemidef := by
  have hd : (spectralDiagonal h f).PosSemidef := Matrix.PosSemidef.diagonal (fun i =>
    Complex.nonneg_iff.mpr ⟨hp i,rfl⟩)
  exact hd.mul_mul_conjTranspose_same _

theorem spectral_map_hermitian {A : Mat I} (h : A.IsHermitian) (f : ℝ→ℝ) :
    (spectralMap h f).IsHermitian := by
  unfold spectralMap spectralDiagonal
  change (_ : Mat I)ᴴ = _
  have hh : star (fun i => (f (h.eigenvalues i):ℂ)) = fun i => (f (h.eigenvalues i):ℂ) := by
    funext i
    change star (f (h.eigenvalues i):ℂ) = _
    rw [Complex.star_def,Complex.conj_ofReal]
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc,hh]

theorem spectral_map_trace {A : Mat I} (h : A.IsHermitian) (f : ℝ→ℝ) :
    (spectralMap h f).trace=∑ i,(f (h.eigenvalues i):ℂ) := by
  unfold spectralMap
  rw [Matrix.trace_mul_cycle,show h.eigenvectorUnitary.valᴴ*h.eigenvectorUnitary.val=1
    from Unitary.coe_star_mul_self _,one_mul,spectralDiagonal,Matrix.trace_diagonal]

def psdRoot {A : Mat I} (h : A.PosSemidef) : Mat I :=
  spectralMap h.isHermitian Real.sqrt

theorem psd_root_positive {A : Mat I} (h : A.PosSemidef) : (psdRoot h).PosSemidef :=
  spectral_map_positive _ _ (fun _ => Real.sqrt_nonneg _)

theorem psd_root_square {A : Mat I} (h : A.PosSemidef) : psdRoot h * psdRoot h = A := by
  unfold psdRoot
  rw [spectral_map_mul]
  exact (spectral_map_congr _ _ id (fun i => Real.mul_self_sqrt (h.eigenvalues_nonneg i))).trans
    (spectral_map_id h.isHermitian)

private def rotate (U X : Mat I) : Mat I := Uᴴ*X*U

private theorem rotate_trace (U X : Mat I) (hU : U*Uᴴ=1) : (rotate U X).trace=X.trace := by
  unfold rotate
  rw [Matrix.trace_mul_cycle,hU,one_mul]

private theorem rotate_sub (U X Y : Mat I) : rotate U (X-Y)=rotate U X-rotate U Y := by
  simp [rotate, Matrix.mul_sub, Matrix.sub_mul]

private theorem rotate_add (U X Y : Mat I) : rotate U (X+Y)=rotate U X+rotate U Y := by
  simp [rotate, Matrix.mul_add, Matrix.add_mul]

private theorem rotate_mul (U X Y : Mat I) (hU : U*Uᴴ=1) :
    rotate U (X*Y)=rotate U X*rotate U Y := by
  unfold rotate
  calc
    _ = Uᴴ*X*1*Y*U := by simp [Matrix.mul_assoc]
    _ = (Uᴴ*X*U)*(Uᴴ*Y*U) := by rw [← hU]; noncomm_ring

private theorem rotate_self_diagonal {A : Mat I} (h : A.IsHermitian) :
    rotate h.eigenvectorUnitary.val A=spectralDiagonal h id := by
  let U : Mat I := h.eigenvectorUnitary.val
  have hU : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  change Uᴴ*A*U=_
  calc
    _ = Uᴴ*(U*spectralDiagonal h id*Uᴴ)*U :=
      congrArg (fun X : Mat I => Uᴴ*X*U) (spectral_map_id h).symm
    _ = (Uᴴ*U)*spectralDiagonal h id*(Uᴴ*U) := by noncomm_ring
    _ = _ := by rw [hU,one_mul,mul_one]

private theorem rotate_positive (U : Mat I) {X : Mat I} (hX : X.PosSemidef) :
    (rotate U X).PosSemidef := hX.conjTranspose_mul_mul_same U

/-- The total absolute diagonal in any unitary basis is bounded by the
spectral trace norm. Proved from the positive and negative spectral parts. -/
private theorem diagonal_variation_le_hermitian_trace_norm (U X : Mat I)
    (hU : U*Uᴴ=1) (hX : X.IsHermitian) :
    (∑ i, |(rotate U X i i).re|) ≤ hermitianTraceNorm X hX := by
  let P := spectralMap hX (fun x => max x 0)
  let N := spectralMap hX (fun x => max (-x) 0)
  have hP := spectral_map_positive hX (fun x => max x 0) (fun _ => le_max_right _ _)
  have hN := spectral_map_positive hX (fun x => max (-x) 0) (fun _ => le_max_right _ _)
  have hXN : X=P-N := by
    dsimp only [P,N]
    rw [spectral_map_sub]
    refine (spectral_map_id hX).symm.trans ?_
    apply spectral_map_congr
    intro i
    dsimp
    rcases le_or_gt 0 (hX.eigenvalues i) with h|h
    · rw [max_eq_left h,max_eq_right (by linarith : -hX.eigenvalues i≤0)]
      ring
    · rw [max_eq_right (by linarith : hX.eigenvalues i≤0),max_eq_left (by linarith : 0≤-hX.eigenvalues i)]
      ring
  calc
    _ ≤ ∑ i, ((rotate U P i i).re+(rotate U N i i).re) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hXN,rotate_sub,Matrix.sub_apply,Complex.sub_re]
      have hp : 0≤(rotate U P i i).re := (Complex.nonneg_iff.mp (rotate_positive U hP).diag_nonneg).1
      have hn : 0≤(rotate U N i i).re := (Complex.nonneg_iff.mp (rotate_positive U hN).diag_nonneg).1
      apply abs_le.mpr
      constructor <;> linarith
    _ = (rotate U P).trace.re+(rotate U N).trace.re := by
      simp [Matrix.trace,Matrix.diag,Complex.re_sum,Finset.sum_add_distrib]
    _ = hermitianTraceNorm X hX := by
      rw [rotate_trace U P hU,rotate_trace U N hU]
      simp only [P,N,spectral_map_trace,hermitianTraceNorm,Complex.re_sum,Complex.ofReal_re,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases le_or_gt 0 (hX.eigenvalues i) with h|h
      · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (by linarith : -hX.eigenvalues i≤0), add_zero]
      · rw [abs_of_neg h,max_eq_right (by linarith : hX.eigenvalues i≤0),
          max_eq_left (by linarith : 0≤-hX.eigenvalues i),zero_add]

/-- Powers–Størmer, finite form: for positive S,T, the Hilbert–Schmidt
square between them is at most the trace norm of S²−T². -/
theorem powers_stormer_finite (S T : Mat I) (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hH : (S*S-T*T).IsHermitian) :
    ((S-T)*(S-T)).trace.re≤hermitianTraceNorm (S*S-T*T) hH := by
  let hD : (S-T).IsHermitian := hS.isHermitian.sub hT.isHermitian
  let U : Mat I := hD.eigenvectorUnitary.val
  let d := hD.eigenvalues
  have hU : U*Uᴴ=1 := Unitary.coe_mul_star_self _
  have hd : rotate U (S-T)=diagonal (fun i => (d i:ℂ)) := rotate_self_diagonal hD
  have hv (i : I) : d i=(rotate U S i i).re-(rotate U T i i).re := by
    have h := congrArg (fun X : Mat I => (X i i).re) hd.symm
    simpa only [rotate_sub,Matrix.sub_apply,Complex.sub_re,Matrix.diagonal_apply_eq,
      Complex.ofReal_re] using h
  have hDiag (i : I) :
      (rotate U (S*S-T*T) i i).re=d i*((rotate U S i i).re+(rotate U T i i).re) := by
    have hAlgebra : S*S-T*T=S*(S-T)+(S-T)*T := by noncomm_ring
    rw [hAlgebra,rotate_add,rotate_mul U S _ hU,rotate_mul U _ T hU,hd,
      Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Complex.add_re,
      Complex.mul_re,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
    ring
  have ht : ((S-T)*(S-T)).trace.re=∑ i,(d i)^2 := by
    rw [← rotate_trace U _ hU,rotate_mul U _ _ hU,hd,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
    simp [Complex.re_sum,pow_two,← Complex.ofReal_mul]
  rw [ht]
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans (diagonal_variation_le_hermitian_trace_norm U _ hU hH)
  have hs : 0≤(rotate U S i i).re := (Complex.nonneg_iff.mp (rotate_positive U hS).diag_nonneg).1
  have ht' : 0≤(rotate U T i i).re := (Complex.nonneg_iff.mp (rotate_positive U hT).diag_nonneg).1
  have hplus : 0≤(rotate U S i i).re+(rotate U T i i).re := add_nonneg hs ht'
  have hv' : |d i|≤(rotate U S i i).re+(rotate U T i i).re := by
    rw [hv]
    apply abs_le.mpr
    constructor <;> linarith
  rw [hDiag,abs_mul,abs_of_nonneg hplus,← sq_abs,pow_two]
  exact mul_le_mul_of_nonneg_left hv' (abs_nonneg _)

theorem hermitian_trace_norm_congr {X Y : Mat I} (he : X=Y)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    hermitianTraceNorm X hx=hermitianTraceNorm Y hy := by
  subst Y
  rfl


/-- Unit trace squares of any chosen positive roots. The comparison
purification can therefore use a literal product root without a spectral
ordering or positive-root uniqueness transport. -/
theorem chosen_root_overlap {S T : Mat I} (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hs : (S*S).trace=1) (ht : (T*T).trace=1)
    (hH : (S*S-T*T).IsHermitian) {ε : ℝ}
    (hDist : hermitianTraceNorm (S*S-T*T) hH≤ε) :
    1-ε/2≤(S*T).trace.re := by
  have hh := (powers_stormer_finite S T hS hT hH).trans hDist
  have hExp : (S-T)*(S-T)=S*S+T*T-S*T-T*S := by noncomm_ring
  rw [hExp,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_add,hs,ht,Matrix.trace_mul_comm T S] at hh
  simp only [Complex.sub_re,Complex.add_re,Complex.one_re] at hh
  linarith

theorem sqrt_overlap_from_trace_distance (A R : Mat I) (hA : A.PosSemidef) (hR : R.PosSemidef)
    (ha : A.trace=1) (hr : R.trace=1) (ε : ℝ)
    (hDist : hermitianTraceNorm (A-R) (hA.isHermitian.sub hR.isHermitian)≤ε) :
    1-ε/2≤(psdRoot hA*psdRoot hR).trace.re := by
  let S := psdRoot hA
  let T := psdRoot hR
  have hS := psd_root_positive hA
  have hT := psd_root_positive hR
  have hSqS : S*S=A := psd_root_square hA
  have hSqT : T*T=R := psd_root_square hR
  have hH : (S*S-T*T).IsHermitian := by rw [hSqS,hSqT]; exact hA.isHermitian.sub hR.isHermitian
  have hH' : hermitianTraceNorm (S*S-T*T) hH≤ε := by
    exact (hermitian_trace_norm_congr (show S*S-T*T=A-R by rw [hSqS,hSqT])
      hH (hA.isHermitian.sub hR.isHermitian)).le.trans hDist
  exact chosen_root_overlap hS hT ((congrArg Matrix.trace hSqS).trans ha) ((congrArg Matrix.trace hSqT).trans hr) hH hH'

#print axioms powers_stormer_finite
#print axioms chosen_root_overlap
#print axioms sqrt_overlap_from_trace_distance
end
end PlatypusV2.PhaseBins
