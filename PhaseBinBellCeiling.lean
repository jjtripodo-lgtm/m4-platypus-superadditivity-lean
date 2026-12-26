module
public import PhaseBinBellDecoder

@[expose] public section

open Matrix
open scoped Matrix BigOperators

namespace PlatypusV2.PhaseBins
noncomputable section
variable {G E B D : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B] [Fintype D]

private theorem frobenius_trace {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℂ) :
    (A*Aᴴ).trace.re = ∑ i,∑ j, ‖A i j‖^2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem physical_fidelity_le_one (Ψ : Matrix (G×E) B ℂ) (K : D → Matrix G B ℂ)
    (hΨ : (Ψ*Ψᴴ).trace = 1) (hK : (∑ d, (K d)ᴴ*K d) = (1:Mat B)) :
    physicalBellFidelity Ψ K ≤ 1 := by
  let U : Matrix (D×G) B ℂ := fun dg b => K dg.1 dg.2 b
  have hU : Uᴴ*U = 1 := by
    ext i j
    change (∑ z : D×G, star (U z i) * U z j) = (1:Mat B) i j
    rw [Fintype.sum_prod_type]
    change (∑ d : D, ∑ g : G, star (K d g i)*K d g j) = (1:Mat B) i j
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Fintype.sum_prod_type,
      Matrix.sum_apply] using congrArg (fun M : Mat B => M i j) hK
  have hrows (g : G) (e : E) :
      (∑ d : D, ∑ h : G, ‖decodedAmplitude Ψ K (g,h) (e,d)‖^2) =
      ∑ b : B, ‖Ψ (g,e) b‖^2 := by
    let P : Matrix B Unit ℂ := fun b _ => Ψ (g,e) b
    have hg : (U*P)ᴴ*(U*P)=Pᴴ*P := by
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Pᴴ Uᴴ U,
        hU, Matrix.mul_one]
    have ht : ((U*P)*(U*P)ᴴ).trace.re = (P*Pᴴ).trace.re := by
      rw [Matrix.trace_mul_comm (U*P), hg, Matrix.trace_mul_comm Pᴴ]
    rw [frobenius_trace, frobenius_trace] at ht
    simp only [Fintype.sum_prod_type, Fintype.sum_unique] at ht
    change (∑ d : D, ∑ h : G, ‖∑ b : B, K d h b * Ψ (g,e) b‖^2) = _ at ht
    simpa only [decodedAmplitude, mul_comm] using ht
  have hc : (∑ i : G×G, ‖bellColumn i ()‖^2) = 1 := by
    have hn : (Fintype.card G:ℝ) ≠ 0 := by positivity
    simp only [Fintype.sum_prod_type, bellColumn, bellScale]
    simp [apply_ite (fun x : ℂ => ‖x‖^2), hn]
  have hbound (ed : E×D) :
      Complex.normSq (bellResidual Ψ K () ed) ≤
        ∑ rg : G×G, ‖decodedAmplitude Ψ K rg ed‖^2 := by
    let a (rg : G×G) := star (bellColumn (G:=G) rg ())
    let b (rg : G×G) := decodedAmplitude Ψ K rg ed
    have hv : (∑ rg, ‖a rg‖^2) = 1 := by simpa [a] using hc
    rw [Complex.normSq_eq_norm_sq]
    change ‖∑ rg, a rg*b rg‖^2 ≤ _
    have h := norm_sum_le (Finset.univ : Finset (G×G)) (fun rg => a rg*b rg)
    simp only [norm_mul] at h
    have C := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (G×G))
      (fun rg => ‖a rg‖) (fun rg => ‖b rg‖)
    rw [hv, one_mul] at C
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans C
  rw [physical_bell_probability_sum]
  refine (Finset.sum_le_sum (fun ed _ => hbound ed)).trans_eq ?_
  simp only [Fintype.sum_prod_type]
  let f (e : E) (d : D) (g h : G) := ‖decodedAmplitude Ψ K (g,h) (e,d)‖^2
  change (∑ e,∑ d,∑ g,∑ h,f e d g h) = 1
  calc
    _ = ∑ e,∑ g,∑ d,∑ h,f e d g h := by
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm
    _ = ∑ g,∑ e,∑ d,∑ h,f e d g h := Finset.sum_comm
    _ = ∑ g,∑ e,∑ b,‖Ψ (g,e) b‖^2 := by
      apply Finset.sum_congr rfl
      intro g _
      exact Finset.sum_congr rfl (fun e _ => hrows g e)
    _ = 1 := by
      have h := frobenius_trace Ψ
      rw [hΨ, Complex.one_re, Fintype.sum_prod_type] at h
      exact h.symm
end
end PlatypusV2.PhaseBins
