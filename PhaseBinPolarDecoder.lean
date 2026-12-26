module
public import PhaseBinPowersStormer

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators
set_option linter.unusedSectionVars false

namespace PlatypusV2.PhaseBins
noncomputable section

section Polar
variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

/-- The nullspace is treated by the inverse-zero convention of ℝ. -/
def rootInv {A : Mat I} (h : A.PosSemidef) : Mat I :=
  spectralMap h.isHermitian (fun x => (Real.sqrt x)⁻¹)

def supportProjection {A : Mat I} (h : A.PosSemidef) : Mat I :=
  spectralMap h.isHermitian (fun x => if x=0 then 0 else 1)

theorem positiveGram {A : Matrix I B ℂ} : (A*Aᴴ).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose A

private theorem mul_rootInv_scalar {x : ℝ} (hx : 0≤x) :
    x*(Real.sqrt x)⁻¹=Real.sqrt x := by
  rcases eq_or_lt_of_le hx with he|hp
  · subst x
    simp
  · calc
      _ = (Real.sqrt x * Real.sqrt x)*(Real.sqrt x)⁻¹ :=
        congrArg (fun y => y * (Real.sqrt x)⁻¹) (Real.mul_self_sqrt hx).symm
      _ = Real.sqrt x := by rw [mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.2 hp).ne',mul_one]

theorem mul_rootInv {A : Mat I} (h : A.PosSemidef) : A*rootInv h=psdRoot h := by
  calc
    _ = spectralMap h.isHermitian id * rootInv h :=
      congrArg (fun M => M*rootInv h) (spectral_map_id h.isHermitian).symm
    _ = _ := by
      unfold rootInv psdRoot
      rw [spectral_map_mul]
      exact spectral_map_congr _ _ _ (fun i => mul_rootInv_scalar (h.eigenvalues_nonneg i))

theorem rootInv_mul_root {A : Mat I} (h : A.PosSemidef) :
    rootInv h*psdRoot h=supportProjection h := by
  unfold rootInv psdRoot supportProjection
  rw [spectral_map_mul]
  apply spectral_map_congr
  intro i
  rcases eq_or_lt_of_le (h.eigenvalues_nonneg i) with hz|hp
  · rw [← hz]
    simp
  · rw [ite_eq_right hp.ne',inv_mul_cancel₀ (Real.sqrt_pos.2 hp).ne']

theorem support_mul_rootInv {A : Mat I} (h : A.PosSemidef) :
    supportProjection h*rootInv h=rootInv h := by
  unfold supportProjection rootInv
  rw [spectral_map_mul]
  apply spectral_map_congr
  intro i
  by_cases hg : h.isHermitian.eigenvalues i=0
  · simp [hg]
  · simp [hg]

def polarPart (Ψ : Matrix I B ℂ) : Matrix I B ℂ :=
  rootInv (positiveGram (A:=Ψ))*Ψ

theorem polar_cross (Ψ : Matrix I B ℂ) :
    Ψ*(polarPart Ψ)ᴴ=psdRoot (positiveGram (A:=Ψ)) := by
  calc
    _ = (Ψ*Ψᴴ)*rootInv (positiveGram (A:=Ψ)) := by
      unfold polarPart rootInv
      rw [Matrix.conjTranspose_mul,(spectral_map_hermitian _ _).eq,Matrix.mul_assoc]
    _ = _ := mul_rootInv _

theorem polar_gram (Ψ : Matrix I B ℂ) :
    polarPart Ψ * (polarPart Ψ)ᴴ=supportProjection (positiveGram (A:=Ψ)) := by
  calc
    _ = rootInv (positiveGram (A:=Ψ)) * (Ψ*(polarPart Ψ)ᴴ) := by
      unfold polarPart; rw [Matrix.mul_assoc]
    _ = _ := by rw [polar_cross,rootInv_mul_root]

theorem polar_gram_absorbs (Ψ : Matrix I B ℂ) :
    (polarPart Ψ * (polarPart Ψ)ᴴ)*polarPart Ψ=polarPart Ψ := by
  rw [polar_gram]
  unfold polarPart
  rw [← Matrix.mul_assoc,support_mul_rootInv]

/-- Decode amplitudes with transpose, not adjoint: this is the literal
linear-isometry action on the purifying column labels. -/
def successfulDecoder (Ψ : Matrix I B ℂ) : Matrix I B ℂ :=
  (polarPart Ψ)ᴴᵀ

theorem decoded_success_amplitude (Ψ : Matrix I B ℂ) :
    Ψ*(successfulDecoder Ψ)ᵀ=psdRoot (positiveGram (A:=Ψ)) := by
  rw [successfulDecoder,Matrix.transpose_transpose,polar_cross]

def successInput (Ψ : Matrix I B ℂ) : Mat B := (successfulDecoder Ψ)ᴴ*(successfulDecoder Ψ)

theorem success_input_hermitian (Ψ : Matrix I B ℂ) : (successInput Ψ).IsHermitian :=
  (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian

theorem success_input_projection (Ψ : Matrix I B ℂ) :
    successInput Ψ*successInput Ψ=successInput Ψ := by
  let M := polarPart Ψ
  have hC : (successfulDecoder Ψ)ᴴ=Mᵀ := by
    ext i j
    simp [successfulDecoder,M,Matrix.conjTranspose_apply,Matrix.transpose_apply]
  have hP : successInput Ψ=(Mᴴ*M)ᵀ := by
    rw [successInput,hC,successfulDecoder,Matrix.transpose_mul]
  have hQ : (Mᴴ*M)*(Mᴴ*M)=Mᴴ*M := by
    calc
      _ = Mᴴ*((M*Mᴴ)*M) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [polar_gram_absorbs]
  rw [hP,← Matrix.transpose_mul,hQ]

end Polar

section Complete
variable {G E B : Type*} [Fintype G] [DecidableEq G] [Fintype E] [DecidableEq E]
    [Fintype B] [DecidableEq B]

def slices {D : Type*} (V : Matrix (G×D) B ℂ) (e : D) : Matrix G B ℂ :=
  fun g b => V (g,e) b

theorem slices_complete {D : Type*} [Fintype D] (V : Matrix (G×D) B ℂ) :
    (∑ e : D, (slices V e)ᴴ*slices V e)=Vᴴ*V := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,slices,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

def fallback (g₀ : G) (M : Mat B) (b : B) : Matrix G B ℂ :=
  fun g j => if g=g₀ then M b j else 0

theorem fallback_complete (g₀ : G) (M : Mat B) :
    (∑ b : B,(fallback g₀ M b)ᴴ*fallback g₀ M b)=Mᴴ*M := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,fallback,
    apply_ite,star_zero,ite_mul,zero_mul,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

def physicalDecoder (g₀ : G) (Ψ : Matrix (G×E) B ℂ) (d : E⊕B) : Matrix G B ℂ :=
  Sum.elim (slices (successfulDecoder Ψ)) (fallback g₀ (1-successInput Ψ)) d

theorem physical_decoder_complete (g₀ : G) (Ψ : Matrix (G×E) B ℂ) :
    (∑ d : E⊕B,(physicalDecoder g₀ Ψ d)ᴴ*physicalDecoder g₀ Ψ d)=1 := by
  rw [Fintype.sum_sum_type]
  change (∑ e : E,(slices (successfulDecoder Ψ) e)ᴴ*slices (successfulDecoder Ψ) e) +
    (∑ b : B,(fallback g₀ (1-successInput Ψ) b)ᴴ*fallback g₀ (1-successInput Ψ) b) = _
  rw [slices_complete,fallback_complete]
  change successInput Ψ+(1-successInput Ψ)ᴴ*(1-successInput Ψ)=_
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,(success_input_hermitian Ψ).eq,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,
    success_input_projection]
  abel

def physicalDecoderIsometry (g₀ : G) (Ψ : Matrix (G×E) B ℂ) :
    Matrix (G×(E⊕B)) B ℂ := fun gd b => physicalDecoder g₀ Ψ gd.2 gd.1 b

theorem physical_decoder_isometry (g₀ : G) (Ψ : Matrix (G×E) B ℂ) :
    (physicalDecoderIsometry g₀ Ψ)ᴴ*(physicalDecoderIsometry g₀ Ψ)=1 := by
  rw [← slices_complete]
  exact physical_decoder_complete g₀ Ψ

end Complete

#print axioms decoded_success_amplitude
#print axioms success_input_projection
#print axioms physical_decoder_complete
#print axioms physical_decoder_isometry
end
end PlatypusV2.PhaseBins
