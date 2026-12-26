module
public import PhaseBinPolarDecoder

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option linter.unusedSectionVars false

namespace PlatypusV2.PhaseBins
noncomputable section
variable {G E B D : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B] [Fintype D]

def bellScale (G : Type*) [Fintype G] : ℝ := (Real.sqrt (Fintype.card G:ℝ))⁻¹

private theorem bellScale_sq : (bellScale G)^2=(Fintype.card G:ℝ)⁻¹ := by
  unfold bellScale
  rw [inv_pow,Real.sq_sqrt (by positivity)]

private theorem bellScale_nonneg : 0≤bellScale G := by unfold bellScale; positivity

def referenceProduct (G : Type*) [Fintype G] [DecidableEq G] (τ : Mat E) : Mat (G×E) :=
  ((Fintype.card G:ℂ)⁻¹ • (1:Mat G)) ⊗ₖ τ

def productRoot (G : Type*) [Fintype G] [DecidableEq G] (Q : Mat E) : Mat (G×E) :=
  ((((bellScale G):ℝ):ℂ) • (1:Mat G)) ⊗ₖ Q

theorem product_root_positive {Q : Mat E} (hQ : Q.PosSemidef) :
    (productRoot G Q).PosSemidef := by
  unfold productRoot
  have h : (bellScale G) • (1:Mat G) = ((bellScale G:ℝ):ℂ) • (1:Mat G) := by
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul]
  rw [← h]
  exact (Matrix.PosSemidef.one.smul bellScale_nonneg).kronecker hQ

theorem product_root_square {Q τ : Mat E} (h : Q*Q=τ) :
    productRoot G Q * productRoot G Q=referenceProduct G τ := by
  unfold productRoot referenceProduct
  rw [← Matrix.mul_kronecker_mul,h,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,smul_smul, ← Complex.ofReal_mul, ← pow_two,bellScale_sq,
    Complex.ofReal_inv,Complex.ofReal_natCast]

theorem reference_product_trace {τ : Mat E} (hτ : τ.trace=1) :
    (referenceProduct G τ).trace=1 := by
  unfold referenceProduct
  rw [Matrix.trace_kronecker,Matrix.trace_smul,hτ,mul_one,Matrix.trace_one,smul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem reference_product_positive {τ : Mat E} (hτ : τ.PosSemidef) :
    (referenceProduct G τ).PosSemidef := by
  rw [← product_root_square (G:=G) (psd_root_square hτ)]
  have h := product_root_positive (G:=G) (psd_root_positive hτ)
  have H := Matrix.posSemidef_self_mul_conjTranspose (productRoot G (psdRoot hτ))
  rwa [h.isHermitian.eq] at H

/-- Matrix of the original pure state's amplitudes after the coherent
isometry realizing the decoder. The right column consists of the original
environment and the physical discarded label. -/
def bellEffect : Mat (G×G) :=
  fun i j => if i.1=i.2 ∧ j.1=j.2 then (Fintype.card G:ℂ)⁻¹ else 0

def decodedAmplitude (Ψ : Matrix (G×E) B ℂ) (K : D → Matrix G B ℂ) :
    Matrix (G×G) (E×D) ℂ :=
  fun rg ed => ∑ b, Ψ (rg.1,ed.1) b * K ed.2 rg.2 b

def bellColumn : Matrix (G×G) Unit ℂ :=
  fun rg _ => if rg.1=rg.2 then (bellScale G:ℂ) else 0

def bellResidual (Ψ : Matrix (G×E) B ℂ) (K : D → Matrix G B ℂ) :
    Matrix Unit (E×D) ℂ :=
  (bellColumn (G:=G))ᴴ*decodedAmplitude Ψ K

def physicalBellFidelity (Ψ : Matrix (G×E) B ℂ) (K : D → Matrix G B ℂ) : ℝ :=
  let X := decodedAmplitude Ψ K
  ((X*Xᴴ)*bellEffect).trace.re

theorem bell_column_projector :
    bellColumn (G:=G)*(bellColumn (G:=G))ᴴ=bellEffect := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_unique,bellColumn, Matrix.conjTranspose_apply,bellEffect]
  by_cases hi : i.1=i.2 <;> by_cases hj : j.1=j.2 <;> simp [hi,hj]
  rw [← Complex.ofReal_mul,← pow_two,bellScale_sq,Complex.ofReal_inv,Complex.ofReal_natCast]

theorem physical_bell_probability_sum (Ψ : Matrix (G×E) B ℂ) (K : D → Matrix G B ℂ) :
    physicalBellFidelity Ψ K=∑ z : E×D,Complex.normSq (bellResidual Ψ K () z) := by
  let X := decodedAmplitude Ψ K
  let b := bellColumn (G:=G)
  let R := bellResidual Ψ K
  change ((X*Xᴴ)*bellEffect).trace.re=_
  rw [← bell_column_projector]
  have h : ((X*Xᴴ)*(b*bᴴ)).trace=(R*Rᴴ).trace := by
    calc
      _ = ((X*(Xᴴ*b))*bᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (bᴴ*(X*(Xᴴ*b))).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [R,b,X,bellResidual,Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [h]
  simp [R, Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.mul_conj,Complex.re_sum]

private theorem bell_residual_eval (Ψ : Matrix (G×E) B ℂ) (K : D → Matrix G B ℂ)
    (e : E) (d : D) :
    bellResidual Ψ K () (e,d) =
      (bellScale G:ℂ)*∑ g : G, ∑ b : B, Ψ (g,e) b*K d g b := by
  unfold bellResidual
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  simp only [Matrix.conjTranspose_apply, bellColumn, apply_ite, Complex.star_def,
    Complex.conj_ofReal, map_zero, decodedAmplitude,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

private theorem physical_success_residual (g₀ : G) (Ψ : Matrix (G×E) B ℂ) (e f : E) :
    bellResidual Ψ (physicalDecoder g₀ Ψ) () (e,Sum.inl f) =
      (bellScale G:ℂ) * ∑ g : G, psdRoot (positiveGram (A:=Ψ)) (g,e) (g,f) := by
  rw [bell_residual_eval]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (fun X : Mat (G×E) => X (g,e) (g,f)) (decoded_success_amplitude Ψ)

def traceFiber (Q : Mat (G×E)) (e f : E) : ℂ :=
  (bellScale G:ℂ) * ∑ g : G, Q (g,e) (g,f)

theorem physical_bell_success_lower (g₀ : G) (Ψ : Matrix (G×E) B ℂ) :
    (∑ e : E,∑ f : E,Complex.normSq (traceFiber (psdRoot (positiveGram (A:=Ψ))) e f)) ≤
      physicalBellFidelity Ψ (physicalDecoder g₀ Ψ) := by
  rw [physical_bell_probability_sum,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro e _
  rw [Fintype.sum_sum_type]
  simp only [physical_success_residual,traceFiber]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

private theorem trace_product_fiber (Q : Mat (G×E)) (Y : Mat E) :
    (Q*productRoot G Y).trace=∑ e : E,∑ f : E, traceFiber Q e f * Y f e := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,productRoot,
    Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,
    mul_one,mul_zero,ite_mul,zero_mul]
  have hc (g : G) (e : E) :
      (∑ x : G,∑ f : E, if x=g then Q (g,e) (x,f)*(↑(bellScale G)*Y f e) else 0) =
        ∑ f : E,Q (g,e) (g,f)*(↑(bellScale G)*Y f e) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [hc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  simp only [traceFiber,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  ring

private theorem gram_trace_sum_norm {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℂ) :
    (A*Aᴴ).trace.re=∑ i,∑ j,‖A i j‖^2 := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.mul_conj,Complex.re_sum,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem cauchy_fiber (Q : Mat (G×E)) (Y : Mat E) (hY : (Y*Yᴴ).trace=1) :
    ‖(Q*productRoot G Y).trace‖^2≤∑ e : E,∑ f : E,Complex.normSq (traceFiber Q e f) := by
  let a (z : E×E) := traceFiber Q z.1 z.2
  let b (z : E×E) := Y z.2 z.1
  have hY' : (∑ z : E×E,‖b z‖^2)=1 := by
    simp only [b,Fintype.sum_prod_type]
    rw [Finset.sum_comm,← gram_trace_sum_norm,hY,Complex.one_re]
  have he : (∑ e : E,∑ f : E,traceFiber Q e f*Y f e)=∑ z : E×E,a z*b z :=
    (Fintype.sum_prod_type (fun z : E×E => a z*b z)).symm
  rw [trace_product_fiber,he]
  have h := (norm_sum_le (Finset.univ : Finset (E×E)) (fun z => a z*b z))
  simp only [norm_mul] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (E×E)) (fun z => ‖a z‖) (fun z => ‖b z‖)
  rw [hY',mul_one] at h3
  refine h2.trans (h3.trans_eq ?_)
  simp [Fintype.sum_prod_type,a,Complex.normSq_eq_norm_sq]

/-- Finite decoding of the same actual purification. The decoder is a
literal CPTP Kraus family; Bell score is the physical projector probability.
No asymptotic, postselection or dimension-matching hypothesis is used. -/
theorem actual_phase_bin_bell_decoder (g₀ : G) (Ψ : Matrix (G×E) B ℂ)
    (hΨ : (Ψ*Ψᴴ).trace=1) (τ : Mat E) (hτ : τ.PosSemidef) (hτ₁ : τ.trace=1)
    (ε : ℝ)
    (hDist : hermitianTraceNorm (Ψ*Ψᴴ-referenceProduct G τ)
      ((positiveGram (A:=Ψ)).isHermitian.sub (reference_product_positive (G:=G) hτ).isHermitian)≤ε) :
    ∃ K : (E⊕B)→Matrix G B ℂ, (∑ d,(K d)ᴴ*K d)=1 ∧
      (max 0 (1-ε/2))^2≤physicalBellFidelity Ψ K := by
  let S := psdRoot (positiveGram (A:=Ψ))
  let Y := psdRoot hτ
  let T := productRoot G Y
  have hS := psd_root_positive (positiveGram (A:=Ψ))
  have hY := psd_root_positive hτ
  have hT := product_root_positive (G:=G) hY
  have hs : S*S=Ψ*Ψᴴ := psd_root_square _
  have hy : Y*Y=τ := psd_root_square _
  have ht : T*T=referenceProduct G τ := product_root_square hy
  have hYY : (Y*Yᴴ).trace=1 := by rw [hY.isHermitian.eq,hy,hτ₁]
  have hh : (S*S-T*T).IsHermitian := by
    rw [hs,ht]
    exact (positiveGram (A:=Ψ)).isHermitian.sub (reference_product_positive (G:=G) hτ).isHermitian
  have hd : hermitianTraceNorm (S*S-T*T) hh≤ε :=
    (hermitian_trace_norm_congr (show S*S-T*T=Ψ*Ψᴴ-referenceProduct G τ by rw [hs,ht])
      hh _).le.trans hDist
  have hOv : 1-ε/2≤(S*T).trace.re :=
    chosen_root_overlap hS hT ((congrArg Matrix.trace hs).trans hΨ)
      ((congrArg Matrix.trace ht).trans (reference_product_trace hτ₁)) hh hd
  have hNorm : max 0 (1-ε/2) ≤ ‖(S*T).trace‖ :=
    max_le (norm_nonneg _) (hOv.trans (Complex.re_le_norm _))
  exact ⟨physicalDecoder g₀ Ψ,physical_decoder_complete g₀ Ψ,
    (pow_le_pow_left₀ (le_max_left _ _) hNorm 2).trans
      ((cauchy_fiber S Y hYY).trans (physical_bell_success_lower g₀ Ψ))⟩

#print axioms physical_bell_probability_sum
#print axioms actual_phase_bin_bell_decoder
end
end PlatypusV2.PhaseBins
