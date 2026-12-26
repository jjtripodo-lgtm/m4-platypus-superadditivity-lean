module
public import M4HalfDampingComplexWitness
public import M4NativeUpperAssembly
public import PlatypusV2.M4HalfDampingSelfComplement

@[expose] public section

/-! Regularized coherent information of literal tensor-product channels.
The upper terminal marginal input is kept explicit until its adapter is
mounted. Operational coding is a separate theorem. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open PlatypusV2.M4Logdet PlatypusV2.M4AlignedScalar
open scoped BigOperators MatrixOrder ComplexOrder

noncomputable def entropyRoots {D : Type*} [Fintype D] [DecidableEq D] (X : Matrix D D ℂ) :=
  (X.charpoly.roots.map (fun z => Real.negMulLog z.re)).sum

theorem entropyRoots_eq_spectral {D : Type*} [Fintype D] [DecidableEq D] (X : Matrix D D ℂ)
    (hX : X.PosSemidef) : entropyRoots X = spectralEntropy X hX := by
  unfold entropyRoots
  rw [hX.isHermitian.roots_charpoly_eq_eigenvalues]
  simp only [spectralEntropy, Finset.sum, Multiset.map_map, Function.comp_def]
  rfl

private theorem sum_eigenvalues_one {D : Type*} [Fintype D] [DecidableEq D] (X : Matrix D D ℂ)
    (hX : X.PosSemidef) (htr : X.trace=1) : (∑ i, hX.isHermitian.eigenvalues i)=1 := by
  have h := congrArg Complex.re (hX.isHermitian.trace_eq_sum_eigenvalues)
  rw [htr] at h
  have hre (r : ℝ) : Complex.re (@RCLike.ofReal ℂ _ r) = r := rfl
  simpa only [Complex.one_re,Complex.re_sum,hre] using h.symm

theorem entropyRoots_nonneg {D : Type*} [Fintype D] [DecidableEq D] (X : Matrix D D ℂ)
    (hX : X.PosSemidef) (htr : X.trace=1) : 0 ≤ entropyRoots X := by
  rw [entropyRoots_eq_spectral X hX]
  unfold spectralEntropy
  apply Finset.sum_nonneg
  intro i _
  apply Real.negMulLog_nonneg (hX.eigenvalues_nonneg i)
  rw [← sum_eigenvalues_one X hX htr]
  exact Finset.single_le_sum (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)

theorem entropyRoots_le_log_card {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (X : Matrix D D ℂ) (hX : X.PosSemidef) (htr : X.trace=1) :
    entropyRoots X ≤ Real.log (Fintype.card D) := by
  let n := (Fintype.card D : ℝ)
  have hn : 0<n := Nat.cast_pos.mpr (Fintype.card_pos)
  let a (i : D) := hX.isHermitian.eigenvalues i
  have ht : ∑ i, a i = 1 := sum_eigenvalues_one X hX htr
  have H : (∑ i : D, Real.negMulLog (n*a i)) ≤ ∑ i : D, (1-n*a i) := by
    exact Finset.sum_le_sum (fun i _ =>
      Real.negMulLog_le_one_sub_self (mul_nonneg hn.le (hX.eigenvalues_nonneg i)))
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ht, one_mul, mul_one, n] at H
  rw [entropyRoots_eq_spectral X hX]
  change (∑ i, Real.negMulLog (a i)) ≤ Real.log n
  unfold Real.negMulLog at H
  change -n * Real.log n + n * (∑ i, Real.negMulLog (a i)) ≤ n - n at H
  exact le_of_mul_le_mul_left (by linarith : n*(∑ i, Real.negMulLog (a i))≤n*(Real.log n)) hn

abbrev Word (A : Type*) (n : ℕ) := Fin n → A

noncomputable def tensorAmp {A B E : Type*} {n : ℕ}
    (W : A → B → E → ℝ) (a : Word A n) (b : Word B n) (e : Word E n) : ℝ :=
  ∏ i, W (a i) (b i) (e i)

theorem tensorAmp_orthonormal {A B E : Type*} [DecidableEq A] [Fintype B] [Fintype E]
    (W : A → B → E → ℝ)
    (hW : ∀ a a', (∑ e, ∑ b, W a b e * W a' b e)= if a=a' then 1 else 0)
    {n : ℕ} (a a' : Word A n) :
    (∑ e, ∑ b, tensorAmp W a b e * tensorAmp W a' b e) = if a=a' then 1 else 0 := by
  classical
  unfold tensorAmp
  simp only [← Finset.prod_mul_distrib]
  have hf :
      (∑ e : Word E n, ∑ b : Word B n, ∏ i, W (a i) (b i) (e i) * W (a' i) (b i) (e i)) =
      ∏ i, ∑ e : E, ∑ b : B, W (a i) b e * W (a' i) b e := by
    symm
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Fintype.prod_sum]
  rw [hf]
  simp_rw [hW]
  by_cases ha : a=a'
  · subst a'
    simp
  · rw [ite_eq_right ha]
    have hneq : ∃ i, a i ≠ a' i := by
      by_contra! h
      exact ha (funext h)
    obtain ⟨i,hi⟩ := hneq
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

noncomputable def tensorReceiverKraus {A B E : Type*} {n : ℕ}
    (W : A → B → E → ℝ) (e : Word E n) : Matrix (Word B n) (Word A n) ℂ :=
  fun b a => (tensorAmp W a b e : ℂ)

noncomputable def tensorEnvironmentKraus {A B E : Type*} {n : ℕ}
    (W : A → B → E → ℝ) (b : Word B n) : Matrix (Word E n) (Word A n) ℂ :=
  fun e a => (tensorAmp W a b e : ℂ)

noncomputable def tensorReceiver {A B E : Type*} [Fintype A] [Fintype E] {n : ℕ}
    (W : A → B → E → ℝ) (ρ : Matrix (Word A n) (Word A n) ℂ) :
    Matrix (Word B n) (Word B n) ℂ :=
  ∑ e, tensorReceiverKraus W e * ρ * (tensorReceiverKraus W e)ᴴ

noncomputable def tensorEnvironment {A B E : Type*} [Fintype A] [Fintype B] {n : ℕ}
    (W : A → B → E → ℝ) (ρ : Matrix (Word A n) (Word A n) ℂ) :
    Matrix (Word E n) (Word E n) ℂ :=
  ∑ b, tensorEnvironmentKraus W b * ρ * (tensorEnvironmentKraus W b)ᴴ

theorem tensorReceiver_psd {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq B] {n : ℕ} (W : A → B → E → ℝ) (ρ : Matrix (Word A n) (Word A n) ℂ)
    (hρ : ρ.PosSemidef) : (tensorReceiver W ρ).PosSemidef := by
  unfold tensorReceiver
  exact (Finset.sum_nonneg (fun e _ => (hρ.mul_mul_conjTranspose_same _).nonneg)).posSemidef

theorem tensorEnvironment_psd {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq E] {n : ℕ} (W : A → B → E → ℝ) (ρ : Matrix (Word A n) (Word A n) ℂ)
    (hρ : ρ.PosSemidef) : (tensorEnvironment W ρ).PosSemidef := by
  unfold tensorEnvironment
  exact (Finset.sum_nonneg (fun b _ => (hρ.mul_mul_conjTranspose_same _).nonneg)).posSemidef

theorem tensor_receiver_Kraus_complete {A B E : Type*} [Fintype B] [Fintype E]
    [DecidableEq A] (W : A → B → E → ℝ)
    (hW : ∀ a a', (∑ e, ∑ b, W a b e * W a' b e)= if a=a' then 1 else 0)
    (n : ℕ) :
    (∑ e, (tensorReceiverKraus (n:=n) W e)ᴴ * tensorReceiverKraus W e)
      = (1 : Matrix (Word A n) (Word A n) ℂ) := by
  ext a a'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    tensorReceiverKraus, Complex.star_def, Complex.conj_ofReal]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [tensorAmp_orthonormal W hW]
  by_cases h : a=a' <;> simp [Matrix.one_apply,h]

theorem tensor_environment_Kraus_complete {A B E : Type*} [Fintype B] [Fintype E]
    [DecidableEq A] (W : A → B → E → ℝ)
    (hW : ∀ a a', (∑ e, ∑ b, W a b e * W a' b e)= if a=a' then 1 else 0)
    (n : ℕ) :
    (∑ b, (tensorEnvironmentKraus (n:=n) W b)ᴴ * tensorEnvironmentKraus W b)
      = (1 : Matrix (Word A n) (Word A n) ℂ) := by
  ext a a'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    tensorEnvironmentKraus, Complex.star_def, Complex.conj_ofReal]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [Finset.sum_comm, tensorAmp_orthonormal W hW]
  by_cases h : a=a' <;> simp [Matrix.one_apply,h]

private theorem trace_Kraus_of_complete {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq A] (K : I → Matrix B A ℂ) (hK : (∑ i, (K i)ᴴ * K i)=1)
    (ρ : Matrix A A ℂ) : (∑ i, K i * ρ * (K i)ᴴ).trace=ρ.trace := by
  rw [Matrix.trace_sum]
  calc
    (∑ i, (K i * ρ * (K i)ᴴ).trace) = ∑ i, ((K i)ᴴ * K i * ρ).trace := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.trace_mul_comm (K i * ρ) ((K i)ᴴ), ← Matrix.mul_assoc]
    _ = _ := by
      rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

theorem tensorReceiver_trace {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] {n : ℕ} (W : A → B → E → ℝ)
    (hW : ∀ a a', (∑ e, ∑ b, W a b e * W a' b e)= if a=a' then 1 else 0)
    (ρ : Matrix (Word A n) (Word A n) ℂ) : (tensorReceiver W ρ).trace=ρ.trace :=
  trace_Kraus_of_complete (tensorReceiverKraus W) (tensor_receiver_Kraus_complete W hW n) ρ

theorem tensorEnvironment_trace {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] {n : ℕ} (W : A → B → E → ℝ)
    (hW : ∀ a a', (∑ e, ∑ b, W a b e * W a' b e)= if a=a' then 1 else 0)
    (ρ : Matrix (Word A n) (Word A n) ℂ) : (tensorEnvironment W ρ).trace=ρ.trace :=
  trace_Kraus_of_complete (tensorEnvironmentKraus W) (tensor_environment_Kraus_complete W hW n) ρ

#print axioms entropyRoots_le_log_card
#print axioms tensorReceiver_trace
#print axioms tensorEnvironment_trace

noncomputable def m4_product_amp (a : JointInput) (b : Fin 8) (e : Fin 6) : ℝ :=
  isometryImage a.1 a.2 b e

private theorem one_receiver_eq (ρ : Matrix JointInput JointInput ℂ) :
    let eA := Equiv.funUnique (Fin 1) JointInput
    let eB := Equiv.funUnique (Fin 1) (Fin 8)
    tensorReceiver m4_product_amp (ρ.submatrix eA eA) =
      (actualJointComplexReceiver ρ).submatrix eB eB := by
  dsimp only
  let eA := Equiv.funUnique (Fin 1) JointInput
  let eB := Equiv.funUnique (Fin 1) (Fin 8)
  let eE := Equiv.funUnique (Fin 1) (Fin 6)
  let K (i : Fin 6) := liftComplex (jointReceiverKraus i)
  have hK (w : Word (Fin 6) 1) :
      tensorReceiverKraus m4_product_amp w = (K (eE w)).submatrix eB eA := by
    ext b a
    change ((∏ i : Fin 1, m4_product_amp (a i) (b i) (w i) : ℝ) : ℂ) = _
    rw [Fin.prod_univ_one]
    rfl
  change (∑ w, tensorReceiverKraus m4_product_amp w * ρ.submatrix eA eA *
      (tensorReceiverKraus m4_product_amp w)ᴴ) = (∑ i, K i * ρ * (K i)ᴴ).submatrix eB eB
  ext b b'
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp eE (fun i : Fin 6 => (K i * ρ * (K i)ᴴ) (eB b) (eB b'))]
  apply Finset.sum_congr rfl
  intro e _
  rw [hK, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

private theorem one_environment_eq (ρ : Matrix JointInput JointInput ℂ) :
    let eA := Equiv.funUnique (Fin 1) JointInput
    let eE := Equiv.funUnique (Fin 1) (Fin 6)
    tensorEnvironment m4_product_amp (ρ.submatrix eA eA) =
      (actualJointComplexEnvironment ρ).submatrix eE eE := by
  dsimp only
  let eA := Equiv.funUnique (Fin 1) JointInput
  let eB := Equiv.funUnique (Fin 1) (Fin 8)
  let eE := Equiv.funUnique (Fin 1) (Fin 6)
  let K (i : Fin 8) := liftComplex (jointEnvironmentKraus i)
  have hK (w : Word (Fin 8) 1) :
      tensorEnvironmentKraus m4_product_amp w = (K (eB w)).submatrix eE eA := by
    ext e a
    change ((∏ i : Fin 1, m4_product_amp (a i) (w i) (e i) : ℝ) : ℂ) = _
    rw [Fin.prod_univ_one]
    rfl
  change (∑ w, tensorEnvironmentKraus m4_product_amp w * ρ.submatrix eA eA *
      (tensorEnvironmentKraus m4_product_amp w)ᴴ) = (∑ i, K i * ρ * (K i)ᴴ).submatrix eE eE
  ext e e'
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp eB (fun i : Fin 8 => (K i * ρ * (K i)ᴴ) (eE e) (eE e'))]
  apply Finset.sum_congr rfl
  intro w _
  rw [hK, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

theorem entropyRoots_submatrix_equiv {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃ B) (ρ : Matrix B B ℂ) :
    entropyRoots (ρ.submatrix e e) = entropyRoots ρ := by
  unfold entropyRoots
  change ((Matrix.reindex e.symm e.symm ρ).charpoly.roots.map _).sum = _
  rw [Matrix.charpoly_reindex]

private theorem trace_submatrix_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (ρ : Matrix B B ℂ) : (ρ.submatrix e e).trace = ρ.trace :=
  Equiv.sum_comp e (fun b => ρ b b)

def actualM4Rates : Set ℝ :=
  {r | ∃ n : ℕ, 0<n ∧ ∃ ρ : Matrix (InputWords n) (InputWords n) ℂ,
    ρ.PosSemidef ∧ ρ.trace=1 ∧
    r=(entropyRoots (m4NativeReceiver ρ)-entropyRoots (m4NativeEnvironment ρ))/((n:ℝ)*Real.log 2)}

def actualHalfRates : Set ℝ :=
  {r | ∃ n : ℕ, 0<n ∧ ∃ ρ : Matrix (HalfDampingWords n) (HalfDampingWords n) ℂ,
    ρ.PosSemidef ∧ ρ.trace=1 ∧
    r=(entropyRoots (halfReceiver ρ)-entropyRoots (halfEnvironment ρ))/((n:ℝ)*Real.log 2)}

def actualJointRates : Set ℝ :=
  {r | ∃ n : ℕ, 0<n ∧ ∃ ρ : Matrix (Word JointInput n) (Word JointInput n) ℂ,
    ρ.PosSemidef ∧ ρ.trace=1 ∧
    r=(entropyRoots (tensorReceiver (B:=Fin 8) m4_product_amp ρ)-
      entropyRoots (tensorEnvironment (E:=Fin 6) m4_product_amp ρ))/((n:ℝ)*Real.log 2)}

noncomputable def actualM4Regularized := sSup actualM4Rates
noncomputable def actualHalfRegularized := sSup actualHalfRates
noncomputable def actualJointRegularized := sSup actualJointRates

theorem actualJointRates_bddAbove : BddAbove actualJointRates := by
  refine ⟨3,?_⟩
  rintro r ⟨n,hn,ρ,hρ,htr,rfl⟩
  have hW : ∀ a a' : JointInput,
      (∑ e : Fin 6, ∑ b : Fin 8, m4_product_amp a b e * m4_product_amp a' b e) =
        if a=a' then 1 else 0 := actualJointIso_orthonormal
  have hB := entropyRoots_le_log_card (tensorReceiver m4_product_amp ρ)
    (tensorReceiver_psd _ _ hρ) ((tensorReceiver_trace _ hW _).trans htr)
  have hE := entropyRoots_nonneg (tensorEnvironment m4_product_amp ρ)
    (tensorEnvironment_psd _ _ hρ) ((tensorEnvironment_trace _ hW _).trans htr)
  have H : Real.log (Fintype.card (Word (Fin 8) n)) = (n:ℝ)* (3 * Real.log 2) := by
    simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.log_pow, show (8:ℝ)=2^3 by norm_num, Real.log_pow]
    norm_num
  rw [H] at hB
  apply (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn) (Real.log_pos (by norm_num)))).mpr
  linarith

theorem actualJointRegularized_gt :
    (6039/10000:ℝ) < actualJointRegularized := by
  let ρ := actualJointComplexInput
  let eA := Equiv.funUnique (Fin 1) JointInput
  let ρ₁ := ρ.submatrix eA eA
  let w := (entropyRoots (actualJointComplexReceiver ρ)-
      entropyRoots (actualJointComplexEnvironment ρ))/Real.log 2
  have hw : w ∈ actualJointRates := by
    refine ⟨1,by decide,ρ₁,actual_joint_complex_input_psd.submatrix _,?_ ,?_⟩
    · exact (trace_submatrix_equiv eA ρ).trans actual_joint_complex_input_trace
    · change _ = (entropyRoots (tensorReceiver m4_product_amp ρ₁) -
          entropyRoots (tensorEnvironment m4_product_amp ρ₁))/(((1:ℕ):ℝ)*Real.log 2)
      rw [one_receiver_eq ρ, one_environment_eq ρ, entropyRoots_submatrix_equiv,
        entropyRoots_submatrix_equiv]
      simp [w]
  apply lt_of_lt_of_le _ (le_csSup actualJointRates_bddAbove hw)
  change _ < (entropyRoots (actualJointComplexReceiver ρ) -
    entropyRoots (actualJointComplexEnvironment ρ))/Real.log 2
  rw [entropyRoots_eq_spectral _ joint_complex_receiver_psd,
    entropyRoots_eq_spectral _ joint_complex_environment_psd]
  exact (lt_div_iff₀ (Real.log_pos (by norm_num))).mpr actual_joint_complex_coherent_gt

private noncomputable def pointDensity {A : Type*} [DecidableEq A] (a : A) : Matrix A A ℂ :=
  Matrix.diagonal (Pi.single a 1)

private theorem pointDensity_psd {A : Type*} [DecidableEq A] (a : A) :
    (pointDensity a).PosSemidef := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  by_cases h : i=a <;> simp [h]

private theorem pointDensity_trace {A : Type*} [Fintype A] [DecidableEq A] (a : A) :
    (pointDensity a).trace=1 := by simp [pointDensity]

theorem actualHalfRegularized_zero : actualHalfRegularized=0 := by
  have H : actualHalfRates = {0} := by
    ext r
    constructor
    · rintro ⟨n,_,ρ,_,_,rfl⟩
      simp [halfDamping_all_block_receiver_eq_environment]
    · intro h
      rw [Set.mem_singleton_iff.mp h]
      let a : HalfDampingWords 1 := fun _ => 0
      exact ⟨1,by decide,pointDensity a,pointDensity_psd a,pointDensity_trace a,by
        simp [halfDamping_all_block_receiver_eq_environment]⟩
  unfold actualHalfRegularized
  rw [H,csSup_singleton]

theorem actualM4Regularized_le_from_terminal
    (hTerminal : ∀ k (s : NativePlaneState k), s.hasAllPlanes →
      s.value ≤ ∑ i, alignedValue (s.active i)) :
    actualM4Regularized ≤ (6005/10000:ℝ) := by
  apply csSup_le
  · let a : InputWords 1 := fun _ => 0
    exact ⟨_,1,by decide,pointDensity a,pointDensity_psd a,pointDensity_trace a,rfl⟩
  · rintro r ⟨n, hn, ρ, hρ, ht, rfl⟩
    have h := native_finite_design_upper_from_terminal hn (hTerminal n) ρ hρ ht
    have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
    rw [entropyRoots_eq_spectral _ (native_receiver_psd ρ hρ),
      entropyRoots_eq_spectral _ (native_environment_psd ρ hρ)]
    apply (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn) hLog)).mpr
    nlinarith only [h]

theorem actualRegularizedStrictSuperadditivity_from_terminal
    (hTerminal : ∀ k (s : NativePlaneState k), s.hasAllPlanes →
      s.value ≤ ∑ i, alignedValue (s.active i)) :
    actualJointRegularized - (actualM4Regularized + actualHalfRegularized) > (34/10000:ℝ) := by
  linarith only [actualJointRegularized_gt, actualM4Regularized_le_from_terminal hTerminal,
    actualHalfRegularized_zero]

#print axioms actualJointRegularized_gt
#print axioms actualHalfRegularized_zero
#print axioms actualRegularizedStrictSuperadditivity_from_terminal

end PlatypusV2.M4HalfDamping
