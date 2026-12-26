module
public import PhaseBinPhysicalType
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Finite, two-sided spectral typicality with a non-asymptotic exponential
mass bound. No full-rank assumption and no measure-theory or iid oracle. -/
namespace PlatypusV2.PhaseBins
open Filter Matrix
open scoped BigOperators Topology Classical ComplexOrder

section Finite
variable {A : Type*} [Fintype A]

noncomputable def tiltedSum (p f : A → ℝ) (η t : ℝ) : ℝ :=
  ∑ a, p a * Real.exp (t * (f a - η))

theorem exists_finite_exponential_tilt
    (p f : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hn : ∑ a,p a=1)
    (hf : ∑ a,p a*f a=0) {η : ℝ} (hη : 0<η) :
    ∃ t : ℝ, 0<t ∧ 0≤tiltedSum p f η t ∧ tiltedSum p f η t<1 := by
  classical
  have hD : HasDerivAt (tiltedSum p f η) (-η) 0 := by
    have localD (a : A) : HasDerivAt (fun t : ℝ => p a * Real.exp (t * (f a-η)))
        (p a * (f a-η)) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).mul_const (f a-η)).exp.const_mul (p a))
    have hsum : (∑ a,p a*(f a-η)) = -η := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hf,hn,one_mul,zero_sub]
    rw [← hsum]
    exact HasDerivAt.fun_sum (fun a _ => localD a)
  have hz : tiltedSum p f η 0 = 1 := by simp [tiltedSum,hn]
  have hs := hD.tendsto_slope_zero_right.eventually_lt_const (neg_lt_zero.mpr hη)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,hs⟩ := (ht.and hs).exists
  refine ⟨t,ht,Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (Real.exp_pos _).le,?_⟩
  have hNeg : t⁻¹ * (tiltedSum p f η t - 1) < 0 := by simpa [hz] using hs
  exact sub_neg.mp (neg_of_mul_neg_right hNeg (inv_nonneg.mpr ht.le))

noncomputable def spectralWordMass (p : A → ℝ) {n : ℕ} (w : Fin n → A) : ℝ :=
  ∏ i, p (w i)

theorem spectralWordMass_total (p : A → ℝ) (hn : ∑ a,p a=1) (n : ℕ) :
    ∑ w : Fin n → A, spectralWordMass p w = 1 := by
  classical
  unfold spectralWordMass
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : A) => p a)]
  simp [hn]

theorem tiltedSum_word_exact (p f : A → ℝ) (η t : ℝ) (n : ℕ) :
    ∑ w : Fin n → A, spectralWordMass p w *
      Real.exp (t * ∑ i, (f (w i)-η)) = (tiltedSum p f η t)^n := by
  classical
  calc
    _ = ∑ w : Fin n → A, ∏ i, p (w i) * Real.exp (t * (f (w i)-η)) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.mul_sum, Real.exp_sum, spectralWordMass, Finset.prod_mul_distrib]
    _ = ∏ _i : Fin n, tiltedSum p f η t := (Fintype.prod_sum (fun (_i : Fin n) (a : A) => p a * Real.exp (t * (f a-η)))).symm
    _ = _ := by simp

noncomputable def eigenSpectrumEntropy (p : A → ℝ) : ℝ :=
  ∑ a,p a * (-Real.log (p a))

noncomputable def spectralTypicalWords (p : A → ℝ) (n : ℕ) (η : ℝ) :
    Finset (Fin n → A) := by
  classical
  exact Finset.univ.filter fun w =>
    0 < spectralWordMass p w ∧
      |(∑ i, -Real.log (p (w i))) - n * eigenSpectrumEntropy p| ≤ n * η

theorem spectralTypicalWords_omitted_mass [DecidableEq A]
    (p : A → ℝ) (hp : ∀ a,0≤p a) (hn : ∑ a,p a=1) {η : ℝ} (hη : 0<η) :
    ∃ qp qm : ℝ, (0≤qp ∧ qp<1) ∧ (0≤qm ∧ qm<1) ∧ ∀ n : ℕ,
      ∑ w : Fin n → A, (if w ∉ spectralTypicalWords p n η then spectralWordMass p w else 0)
        ≤ qp^n + qm^n := by
  classical
  let f := fun a => -Real.log (p a) - eigenSpectrumEntropy p
  have hf : ∑ a,p a*f a = 0 := by
    simp only [f,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hn,one_mul,eigenSpectrumEntropy,sub_self]
  have hfNeg : ∑ a,p a*(-f a) = 0 := by simp only [mul_neg,Finset.sum_neg_distrib,hf,neg_zero]
  obtain ⟨tp,htp,hqp,hqp1⟩ := exists_finite_exponential_tilt p f hp hn hf hη
  obtain ⟨tm,htm,hqm,hqm1⟩ := exists_finite_exponential_tilt p (fun a => -f a) hp hn hfNeg hη
  refine ⟨_,_,⟨hqp,hqp1⟩,⟨hqm,hqm1⟩,fun n => ?_⟩
  rw [← tiltedSum_word_exact p f η tp n, ← tiltedSum_word_exact p (fun a => -f a) η tm n,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  have hMass : 0 ≤ spectralWordMass p w :=
    Finset.prod_nonneg fun i _ => hp (w i)
  have hP : 0 ≤ spectralWordMass p w * Real.exp (tp * ∑ i, (f (w i)-η)) :=
    mul_nonneg hMass (Real.exp_pos _).le
  have hM : 0 ≤ spectralWordMass p w * Real.exp (tm * ∑ i, (-f (w i)-η)) :=
    mul_nonneg hMass (Real.exp_pos _).le
  by_cases h : w ∈ spectralTypicalWords p n η
  · rw [ite_eq_right (not_not_intro h)]
    exact add_nonneg hP hM
  rw [ite_eq_left h]
  rcases hMass.eq_or_lt with hzero | hPos
  · simp [← hzero]
  have hbad : ¬ |(∑ i, -Real.log (p (w i))) - n * eigenSpectrumEntropy p| ≤ n * η := by
    intro hnear
    exact h (by simpa [spectralTypicalWords,hPos] using hnear)
  rw [abs_le] at hbad
  by_cases hlo : -(n*η) ≤ (∑ i, -Real.log (p (w i))) - n * eigenSpectrumEntropy p
  · have hhi : n*η < (∑ i, -Real.log (p (w i))) - n * eigenSpectrumEntropy p :=
      lt_of_not_ge (fun hh => hbad ⟨hlo,hh⟩)
    have hz : 0 ≤ ∑ i, (f (w i) - η) := by
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      linarith
    have h1 := Real.one_le_exp_iff.mpr (mul_nonneg htp.le hz)
    exact (le_mul_of_one_le_right hMass h1).trans (le_add_of_nonneg_right hM)
  · have hlo' := lt_of_not_ge hlo
    have hz : 0 ≤ ∑ i, (-f (w i) - η) := by
      simp only [f, neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      linarith
    have h1 := Real.one_le_exp_iff.mpr (mul_nonneg htm.le hz)
    exact (le_mul_of_one_le_right hMass h1).trans (le_add_of_nonneg_left hP)

theorem spectralTypicalWord_weight_bounds (p : A → ℝ) {n : ℕ} {η : ℝ}
    {w : Fin n → A} (hw : w ∈ spectralTypicalWords p n η) :
    Real.exp (-(n*(eigenSpectrumEntropy p+η))) ≤ spectralWordMass p w ∧
      spectralWordMass p w ≤ Real.exp (-(n*(eigenSpectrumEntropy p-η))) := by
  classical
  obtain ⟨hPos,hNear⟩ : 0< spectralWordMass p w ∧
      |(∑ i, -Real.log (p (w i))) - n * eigenSpectrumEntropy p| ≤ n*η := by
    simpa [spectralTypicalWords] using hw
  have hlog : Real.log (spectralWordMass p w) = ∑ i, Real.log (p (w i)) := by
    exact Real.log_prod (Finset.prod_ne_zero_iff.mp hPos.ne')
  rw [Finset.sum_neg_distrib, ← hlog,abs_le] at hNear
  exact ⟨(Real.le_log_iff_exp_le hPos).mp (by linarith [hNear.2]),
    (Real.log_le_iff_le_exp hPos).mp (by linarith [hNear.1])⟩

theorem spectralTypicalWords_card_le (p : A → ℝ) (hp : ∀ a,0≤p a)
    (hn : ∑ a,p a=1) (n : ℕ) (η : ℝ) :
    ((spectralTypicalWords p n η).card : ℝ) ≤ Real.exp (n*(eigenSpectrumEntropy p+η)) := by
  classical
  let T := spectralTypicalWords p n η
  let u := n*(eigenSpectrumEntropy p+η)
  have hSum : (T.card : ℝ) * Real.exp (-u) ≤ ∑ w ∈ T, spectralWordMass p w := by
    simpa only [nsmul_eq_mul] using (Finset.card_nsmul_le_sum T
      (fun w => spectralWordMass p w) (Real.exp (-u))
      (fun _ hw => (spectralTypicalWord_weight_bounds p hw).1))
  have h1 : ∑ w ∈ T, spectralWordMass p w ≤ 1 := by
    calc
      _ ≤ ∑ w : Fin n → A, spectralWordMass p w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => Finset.prod_nonneg fun i _ => hp _
      _ = 1 := spectralWordMass_total p hn n
  rw [Real.exp_neg, ← div_eq_mul_inv] at hSum
  simpa using (div_le_iff₀ (Real.exp_pos u)).mp (hSum.trans h1)

noncomputable def spectralTypicalDiag [DecidableEq A] (p : A → ℝ) (n : ℕ) (η : ℝ) :
    Matrix (Fin n → A) (Fin n → A) ℂ :=
  diagonal (fun w => if w ∈ spectralTypicalWords p n η then 1 else 0)

noncomputable def spectralTypicalCut [DecidableEq A] (p : A → ℝ) (n : ℕ) (η : ℝ) :
    Matrix (Fin n → A) (Fin n → A) ℂ :=
  diagonal (fun w => if w ∈ spectralTypicalWords p n η then (spectralWordMass p w : ℂ) else 0)

theorem spectralTypicalDiag_rank [DecidableEq A] (p : A → ℝ) (n : ℕ) (η : ℝ) :
    (spectralTypicalDiag p n η).rank = (spectralTypicalWords p n η).card := by
  classical
  rw [spectralTypicalDiag, Matrix.rank_diagonal]
  rw [← Fintype.card_coe (spectralTypicalWords p n η)]
  apply Fintype.card_congr (Equiv.subtypeEquivRight _)
  intro w
  by_cases h : w ∈ spectralTypicalWords p n η <;> simp [h]

theorem spectralTypicalCut_squeeze [DecidableEq A] (p : A → ℝ) (hp : ∀ a,0≤p a)
    (n : ℕ) (η : ℝ) :
    (spectralTypicalCut p n η).PosSemidef ∧
    (((Real.exp (-(n*(eigenSpectrumEntropy p-η))) : ℝ) : ℂ) • spectralTypicalDiag p n η -
      spectralTypicalCut p n η).PosSemidef := by
  classical
  constructor
  · unfold spectralTypicalCut
    apply Matrix.PosSemidef.diagonal
    intro w
    change (0:ℂ) ≤ (if w ∈ spectralTypicalWords p n η then (spectralWordMass p w:ℂ) else 0)
    by_cases hw : w ∈ spectralTypicalWords p n η
    · rw [ite_eq_left hw]
      have h : 0 ≤ spectralWordMass p w := Finset.prod_nonneg fun _ _ => hp _
      exact_mod_cast h
    · simp [hw]
  · rw [spectralTypicalDiag,spectralTypicalCut,← Matrix.diagonal_smul,Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro w
    change (0:ℂ) ≤ (Real.exp (-(n*(eigenSpectrumEntropy p-η))) : ℂ) *
        (if w ∈ spectralTypicalWords p n η then 1 else 0) -
        (if w ∈ spectralTypicalWords p n η then (spectralWordMass p w:ℂ) else 0)
    by_cases hw : w ∈ spectralTypicalWords p n η
    · have h := (spectralTypicalWord_weight_bounds p hw).2
      simpa [hw,sub_nonneg] using (show (spectralWordMass p w : ℂ) ≤ (Real.exp (-(n*(eigenSpectrumEntropy p-η))) : ℂ) from by exact_mod_cast h)
    · simp [hw]

theorem spectralTypicalCut_trace [DecidableEq A] (p : A → ℝ) (hp : ∀ a,0≤p a)
    (hn : ∑ a,p a=1) {η : ℝ} (hη : 0<η) :
    ∃ qp qm : ℝ, (0≤qp ∧ qp<1) ∧ (0≤qm ∧ qm<1) ∧ ∀ n : ℕ,
      1 - (spectralTypicalCut p n η).trace.re ≤ qp^n + qm^n := by
  classical
  obtain ⟨qp,qm,hp,qmPos,hMass⟩ := spectralTypicalWords_omitted_mass p hp hn hη
  refine ⟨qp,qm,hp,qmPos,fun n => ?_⟩
  have ht : (spectralTypicalCut p n η).trace.re =
      ∑ w : Fin n → A, if w ∈ spectralTypicalWords p n η then spectralWordMass p w else 0 := by
    rw [spectralTypicalCut, Matrix.trace_diagonal]
    change Complex.reLm (∑ w : Fin n → A, if w ∈ spectralTypicalWords p n η then
      (spectralWordMass p w : ℂ) else 0) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w ∈ spectralTypicalWords p n η <;> simp [hw]
  have hsplit : (∑ w : Fin n → A, spectralWordMass p w) =
      (∑ w : Fin n → A, if w ∈ spectralTypicalWords p n η then spectralWordMass p w else 0) +
      (∑ w : Fin n → A, if w ∉ spectralTypicalWords p n η then spectralWordMass p w else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w ∈ spectralTypicalWords p n η <;> simp [hw]
  rw [spectralWordMass_total p hn,← ht] at hsplit
  rw [hsplit,add_sub_cancel_left]
  exact hMass n

end Finite

section Matrix
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem eigenSpectrum_total {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace=1) :
    ∑ a,hρ.isHermitian.eigenvalues a = 1 := by
  have h := hρ.isHermitian.trace_eq_sum_eigenvalues
  rw [htr] at h
  have hh := congrArg Complex.reLm h.symm
  rw [map_sum] at hh
  simpa using hh

noncomputable def eigenWordUnitary {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    Matrix (Fin n → A) (Fin n → A) ℂ :=
  wordTensor n (hρ.isHermitian.eigenvectorUnitary : Matrix A A ℂ)

theorem eigenWordUnitary_gram {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    (eigenWordUnitary hρ n)ᴴ * eigenWordUnitary hρ n = 1 := by
  rw [eigenWordUnitary, ← wordTensor_conjTranspose, ← wordTensor_mul, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self, wordTensor_one]

theorem eigenWordUnitary_cogram {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    eigenWordUnitary hρ n * (eigenWordUnitary hρ n)ᴴ = 1 := by
  rw [eigenWordUnitary, ← wordTensor_conjTranspose, ← wordTensor_mul, ← Matrix.star_eq_conjTranspose,
    ← Unitary.coe_star, Unitary.coe_mul_star_self, wordTensor_one]

theorem eigenWordUnitary_density {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    wordTensor n ρ = eigenWordUnitary hρ n * diagonal
        (fun w => (spectralWordMass hρ.isHermitian.eigenvalues w : ℂ)) *
        (eigenWordUnitary hρ n)ᴴ := by
  have h := hρ.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
  nth_rw 1 [h]
  rw [wordTensor_mul,wordTensor_mul,wordTensor_diagonal,wordTensor_conjTranspose]
  simp only [eigenWordUnitary,spectralWordMass,Complex.ofReal_prod,Function.comp_apply]
  rfl

noncomputable def physicalTypicalProjection {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef)
    (n : ℕ) (η : ℝ) : Matrix (Fin n → A) (Fin n → A) ℂ :=
  eigenWordUnitary hρ n * spectralTypicalDiag hρ.isHermitian.eigenvalues n η *
    (eigenWordUnitary hρ n)ᴴ

theorem spectralTypicalDiag_hermitian (p : A → ℝ) (n : ℕ) (η : ℝ) :
    (spectralTypicalDiag p n η).IsHermitian := by
  unfold Matrix.IsHermitian spectralTypicalDiag
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  ext w
  by_cases hw : w ∈ spectralTypicalWords p n η <;> simp [hw]

theorem spectralTypicalDiag_mul (p : A → ℝ) (n : ℕ) (η : ℝ) :
    spectralTypicalDiag p n η * spectralTypicalDiag p n η = spectralTypicalDiag p n η := by
  rw [spectralTypicalDiag,Matrix.diagonal_mul_diagonal]
  congr 1
  ext w
  by_cases hw : w ∈ spectralTypicalWords p n η <;> simp [hw]

theorem physicalTypicalProjection_hermitian {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef)
    (n : ℕ) (η : ℝ) : (physicalTypicalProjection hρ n η).IsHermitian := by
  unfold Matrix.IsHermitian physicalTypicalProjection
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (spectralTypicalDiag_hermitian _ _ _).eq,Matrix.mul_assoc]

theorem physicalTypicalProjection_mul {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef)
    (n : ℕ) (η : ℝ) :
    physicalTypicalProjection hρ n η * physicalTypicalProjection hρ n η =
      physicalTypicalProjection hρ n η := by
  unfold physicalTypicalProjection
  rw [← Matrix.mul_assoc _ _ ((eigenWordUnitary hρ n)ᴴ),
    ← Matrix.mul_assoc _ (eigenWordUnitary hρ n), Matrix.mul_assoc (_ * spectralTypicalDiag _ _ _),
    eigenWordUnitary_gram,Matrix.mul_one,Matrix.mul_assoc (eigenWordUnitary hρ n),
    spectralTypicalDiag_mul]

theorem physicalTypicalProjection_rank {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace=1)
    (n : ℕ) (η : ℝ) :
    ((physicalTypicalProjection hρ n η).rank : ℝ) ≤
      Real.exp (n*(eigenSpectrumEntropy hρ.isHermitian.eigenvalues+η)) := by
  have hh : (physicalTypicalProjection hρ n η).rank ≤
      (spectralTypicalDiag hρ.isHermitian.eigenvalues n η).rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [spectralTypicalDiag_rank] at hh
  exact (by exact_mod_cast hh : (_ : ℝ) ≤ _).trans
    (spectralTypicalWords_card_le _ hρ.eigenvalues_nonneg (eigenSpectrum_total hρ htr) n η)

private theorem unitary_sandwich_mul (U X Y : Matrix A A ℂ) (hU : Uᴴ*U=1) :
    (U*X*Uᴴ)*(U*Y*Uᴴ) = U*(X*Y)*Uᴴ := by
  rw [← Matrix.mul_assoc _ _ Uᴴ, ← Matrix.mul_assoc _ U Y, Matrix.mul_assoc (U*X),
    hU,Matrix.mul_one, Matrix.mul_assoc U X Y]

private theorem spectralTypicalDiag_cut (p : A → ℝ) (n : ℕ) (η : ℝ) :
    spectralTypicalDiag p n η *
      diagonal (fun w => (spectralWordMass p w : ℂ)) * spectralTypicalDiag p n η =
      spectralTypicalCut p n η := by
  unfold spectralTypicalDiag spectralTypicalCut
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext w
  by_cases hw : w ∈ spectralTypicalWords p n η <;> simp [hw]

theorem physicalTypicalProjection_cut {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef)
    (n : ℕ) (η : ℝ) :
    physicalTypicalProjection hρ n η * wordTensor n ρ * physicalTypicalProjection hρ n η =
      eigenWordUnitary hρ n * spectralTypicalCut hρ.isHermitian.eigenvalues n η *
        (eigenWordUnitary hρ n)ᴴ := by
  rw [eigenWordUnitary_density hρ n,physicalTypicalProjection,
    unitary_sandwich_mul _ _ _ (eigenWordUnitary_gram hρ n),
    unitary_sandwich_mul _ _ _ (eigenWordUnitary_gram hρ n), spectralTypicalDiag_cut]

theorem physicalTypicalProjection_squeeze {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef)
    (n : ℕ) (η : ℝ) :
    ((Real.exp (-(n*(eigenSpectrumEntropy hρ.isHermitian.eigenvalues-η))) : ℂ) •
        physicalTypicalProjection hρ n η -
      physicalTypicalProjection hρ n η * wordTensor n ρ *
        physicalTypicalProjection hρ n η).PosSemidef := by
  have h := (spectralTypicalCut_squeeze _ hρ.eigenvalues_nonneg n η).2.mul_mul_conjTranspose_same
    (eigenWordUnitary hρ n)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at h
  rw [physicalTypicalProjection_cut,physicalTypicalProjection]
  exact h

theorem physicalTypicalProjection_trace_loss {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace=1) {η : ℝ} (hη : 0<η) :
    ∃ qp qm : ℝ, (0≤qp ∧ qp<1) ∧ (0≤qm ∧ qm<1) ∧ ∀ n : ℕ,
      1 - (physicalTypicalProjection hρ n η * wordTensor n ρ *
        physicalTypicalProjection hρ n η).trace.re ≤ qp^n + qm^n := by
  obtain ⟨qp,qm,hp,hm,h⟩ := spectralTypicalCut_trace _ hρ.eigenvalues_nonneg
    (eigenSpectrum_total hρ htr) hη
  refine ⟨qp,qm,hp,hm,fun n => ?_⟩
  rw [physicalTypicalProjection_cut, Matrix.trace_mul_cycle, eigenWordUnitary_gram, Matrix.one_mul]
  exact h n

theorem wordTensor_psd {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    (wordTensor n ρ).PosSemidef := by
  rw [eigenWordUnitary_density hρ]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro w
  have hp : 0 ≤ spectralWordMass hρ.isHermitian.eigenvalues w :=
    Finset.prod_nonneg fun i _ => hρ.eigenvalues_nonneg (w i)
  change (0:ℂ) ≤ (spectralWordMass hρ.isHermitian.eigenvalues w:ℂ)
  exact_mod_cast hp

omit [DecidableEq A] in
theorem wordTensor_trace (ρ : Matrix A A ℂ) (n : ℕ) :
    (wordTensor n ρ).trace = ρ.trace ^ n := by
  change (∑ w : Fin n → A, ∏ i,ρ (w i) (w i)) = (∑ x,ρ x x)^n
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : A) => ρ x x)]
  simp

private theorem sandwich_trace_complement (P X : Matrix A A ℂ) (hP : P*P=P) :
    ((1-P)*X*(1-P)).trace = X.trace - (P*X*P).trace := by
  have hQ : (1-P)*(1-P)=1-P := by
    rw [Matrix.sub_mul,Matrix.mul_sub P,Matrix.one_mul,Matrix.mul_one,hP,sub_self,sub_zero]
  rw [Matrix.trace_mul_cycle, hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_mul_cycle P X P,hP]

theorem projected_trace_loss_of_domination {P X Y : Matrix A A ℂ}
    (hPH : P.IsHermitian) (hPP : P*P=P) (s : ℝ)
    (h : ((s:ℂ) • X - Y).PosSemidef) :
    Y.trace.re - (P*Y*P).trace.re ≤
      s * (X.trace.re - (P*X*P).trace.re) := by
  have hQ : (1-P).IsHermitian := (Matrix.isHermitian_one.sub hPH)
  have ht := (h.mul_mul_conjTranspose_same (1-P)).trace_nonneg
  rw [hQ.eq, sandwich_trace_complement _ _ hPP] at ht
  have hRe : 0 ≤ (_ : ℂ).re := (Complex.le_def.mp ht).1
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hRe
  linarith

omit [DecidableEq A] in
theorem projected_psd_ceiling_of_domination {P X Y : Matrix A A ℂ}
    (hPH : P.IsHermitian) (s a : ℝ) (hs : 0≤s)
    (h : ((s:ℂ) • X - Y).PosSemidef) (hceil : ((a:ℂ) • P - P*X*P).PosSemidef) :
    (((s*a : ℝ):ℂ) • P - P*Y*P).PosSemidef := by
  have hSC : (0:ℂ) ≤ (s:ℂ) := by exact_mod_cast hs
  have h1 := h.mul_mul_conjTranspose_same P
  rw [hPH.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at h1
  have hh := (hceil.smul hSC).add h1
  rw [smul_sub,smul_smul, ← Complex.ofReal_mul] at hh
  convert hh using 1
  abel

omit [Fintype A] [DecidableEq A] in
theorem enlarge_psd_domination {X Y : Matrix A A ℂ} (hX : X.PosSemidef)
    {a b : ℝ} (hab : a≤b) (h : ((a:ℂ) • X-Y).PosSemidef) :
    ((b:ℂ) • X-Y).PosSemidef := by
  have hC : (0:ℂ) ≤ ((b-a:ℝ):ℂ) := by exact_mod_cast sub_nonneg.mpr hab
  have hh := h.add (hX.smul hC)
  push_cast at hh
  rw [sub_smul] at hh
  convert hh using 1
  abel

end Matrix

section Assisted
open PlatypusV2.M4HalfDamping PlatypusV2.M4Logdet

noncomputable def assistedReceiverEntropy : ℝ :=
  eigenSpectrumEntropy joint_complex_receiver_psd.isHermitian.eigenvalues

noncomputable def assistedEnvironmentEntropy : ℝ :=
  eigenSpectrumEntropy joint_complex_environment_psd.isHermitian.eigenvalues

noncomputable def assistedReceiverSpectralProjector (n : ℕ) (η : ℝ) :
    Matrix (Fin n → Fin 8) (Fin n → Fin 8) ℂ :=
  physicalTypicalProjection joint_complex_receiver_psd n η

noncomputable def assistedEnvironmentSpectralProjector (n : ℕ) (η : ℝ) :
    Matrix (Fin n → Fin 6) (Fin n → Fin 6) ℂ :=
  physicalTypicalProjection joint_complex_environment_psd n η

theorem assistedSpectralEntropy_gap :
    (6039/10000:ℝ)*Real.log 2 < assistedReceiverEntropy - assistedEnvironmentEntropy := by
  have h := actual_joint_complex_coherent_gt
  simpa only [assistedReceiverEntropy,assistedEnvironmentEntropy,eigenSpectrumEntropy,spectralEntropy,
    Real.negMulLog,neg_mul,mul_neg,mul_comm] using h

/-- Actual receiver and environment spectral truncations of the *same* native
three-letter type. No filter is performed by the encoder or decoder; this
statement is solely about retained rank, positivity and lost probability. -/
theorem assistedPhysicalType_typical_outputs {η : ℝ} (hη : 0<η) :
    ∃ q : ℝ, 0≤q ∧ q<1 ∧ ∀ n : ℕ, ∃ c : Fin 3 → Fin (n+1),
      2^n/(n+1:ℝ)^3 ≤ ((typeWords c).card : ℝ) ∧
      (assistedPhysicalType n c).PosSemidef ∧ (assistedPhysicalType n c).trace=1 ∧
      let PB := assistedReceiverSpectralProjector n η
      let PE := assistedEnvironmentSpectralProjector n η
      let B := assistedWordReceiver n (assistedPhysicalType n c)
      let E := assistedWordEnvironment n (assistedPhysicalType n c)
      PB.IsHermitian ∧ PB*PB=PB ∧ PE.IsHermitian ∧ PE*PE=PE ∧
      (PE.rank : ℝ) ≤ Real.exp (n*(assistedEnvironmentEntropy+η)) ∧
      (((((n+1:ℝ)^3 * Real.exp (-(n*(assistedReceiverEntropy-η)))) : ℝ) : ℂ) • PB -
        PB*B*PB).PosSemidef ∧
      1-(PB*B*PB).trace.re ≤ 2*(n+1:ℝ)^3*q^n ∧
      1-(PE*E*PE).trace.re ≤ 2*(n+1:ℝ)^3*q^n := by
  have htrB : (actualJointComplexReceiver actualJointComplexInput).trace=1 :=
    (actual_joint_receiver_trace_complex _).trans actual_joint_complex_input_trace
  have htrE : (actualJointComplexEnvironment actualJointComplexInput).trace=1 :=
    (actual_joint_environment_trace_complex _).trans actual_joint_complex_input_trace
  obtain ⟨bp,bm,hbp,hbm,hLossB⟩ :=
    physicalTypicalProjection_trace_loss joint_complex_receiver_psd htrB hη
  obtain ⟨ep,em,hep,hem,hLossE⟩ :=
    physicalTypicalProjection_trace_loss joint_complex_environment_psd htrE hη
  let q := max (max bp bm) (max ep em)
  have hbpq : bp≤q := (le_max_left _ _).trans (le_max_left _ _)
  have hbmq : bm≤q := (le_max_right _ _).trans (le_max_left _ _)
  have hepq : ep≤q := (le_max_left _ _).trans (le_max_right _ _)
  have hemq : em≤q := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨q,hbp.1.trans hbpq,max_lt (max_lt hbp.2 hbm.2) (max_lt hep.2 hem.2),fun n => ?_⟩
  obtain ⟨c,hmass,hsize,hInput,hTr,hB,hE⟩ := assistedPhysicalType_outputs_every_n n
  let a : ℝ := (n+1:ℝ)^3
  have ha : 0<a := by dsimp [a]; positivity
  have hInv : (wordTypeMass assistedTypeAlphabet c)⁻¹ ≤ a := by
    have H := one_div_le_one_div_of_le (show 0<1/a by positivity) hmass
    simpa [one_div] using H
  have hDomB := enlarge_psd_domination (wordTensor_psd joint_complex_receiver_psd n)
    hInv (by exact_mod_cast hB)
  have hDomE := enlarge_psd_domination (wordTensor_psd joint_complex_environment_psd n)
    hInv (by exact_mod_cast hE)
  let PB := assistedReceiverSpectralProjector n η
  let PE := assistedEnvironmentSpectralProjector n η
  have hPBH : PB.IsHermitian := physicalTypicalProjection_hermitian _ _ _
  have hPBP : PB*PB=PB := physicalTypicalProjection_mul _ _ _
  have hPEH : PE.IsHermitian := physicalTypicalProjection_hermitian _ _ _
  have hPEP : PE*PE=PE := physicalTypicalProjection_mul _ _ _
  have hCeil := projected_psd_ceiling_of_domination hPBH a _ ha.le hDomB
    (physicalTypicalProjection_squeeze joint_complex_receiver_psd n η)
  have hBtrace : (assistedWordReceiver n (assistedPhysicalType n c)).trace.re=1 := by
    rw [assistedWordReceiver_trace,hTr,Complex.one_re]
  have hEtrace : (assistedWordEnvironment n (assistedPhysicalType n c)).trace.re=1 := by
    rw [assistedWordEnvironment_trace,hTr,Complex.one_re]
  have hIdealB : (wordTensor n (actualJointComplexReceiver actualJointComplexInput)).trace.re=1 := by
    rw [wordTensor_trace,htrB,one_pow,Complex.one_re]
  have hIdealE : (wordTensor n (actualJointComplexEnvironment actualJointComplexInput)).trace.re=1 := by
    rw [wordTensor_trace,htrE,one_pow,Complex.one_re]
  have hBtail := projected_trace_loss_of_domination hPBH hPBP a hDomB
  have hEtail := projected_trace_loss_of_domination hPEH hPEP a hDomE
  rw [hBtrace,hIdealB] at hBtail
  rw [hEtrace,hIdealE] at hEtail
  have hBR : bp^n+bm^n ≤ 2*q^n := by
    nlinarith [pow_le_pow_left₀ hbp.1 hbpq n,pow_le_pow_left₀ hbm.1 hbmq n]
  have hER : ep^n+em^n ≤ 2*q^n := by
    nlinarith [pow_le_pow_left₀ hep.1 hepq n,pow_le_pow_left₀ hem.1 hemq n]
  refine ⟨c,hsize,hInput,hTr,hPBH,hPBP,hPEH,hPEP,physicalTypicalProjection_rank _ htrE n η,
    hCeil,?_,?_⟩
  · have H := hBtail.trans (mul_le_mul_of_nonneg_left ((hLossB n).trans hBR) ha.le)
    convert H using 1
    ring
  · have H := hEtail.trans (mul_le_mul_of_nonneg_left ((hLossE n).trans hER) ha.le)
    convert H using 1
    ring

end Assisted


#print axioms exists_finite_exponential_tilt
#print axioms spectralTypicalWords_omitted_mass
#print axioms spectralTypicalWords_card_le
#print axioms spectralTypicalDiag_rank
#print axioms spectralTypicalCut_squeeze
#print axioms spectralTypicalCut_trace
#print axioms physicalTypicalProjection_hermitian
#print axioms physicalTypicalProjection_mul
#print axioms physicalTypicalProjection_rank
#print axioms physicalTypicalProjection_squeeze
#print axioms physicalTypicalProjection_trace_loss
#print axioms projected_trace_loss_of_domination
#print axioms projected_psd_ceiling_of_domination
#print axioms enlarge_psd_domination
#print axioms assistedSpectralEntropy_gap
#print axioms assistedPhysicalType_typical_outputs
end PlatypusV2.PhaseBins
