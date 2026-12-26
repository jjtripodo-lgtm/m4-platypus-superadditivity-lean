module
public import PhaseBinSpectralTypicality
public import PhaseBinPhysicalType
public import PhaseBinTraceDistance

@[expose] public section

/-! The actual M4 × half-damping Stinespring tensor isometry and literal
restriction to an orthonormal heavy type. No smoothing has been performed. -/
namespace PlatypusV2.PhaseBins
open Matrix
open PlatypusV2.M4HalfDamping
open scoped BigOperators MatrixOrder ComplexOrder Classical

abbrev AssistedReceiverWords (n : ℕ) := Fin n → Fin 8
abbrev AssistedEnvironmentWords (n : ℕ) := Fin n → Fin 6
abbrev AssistedInputWords (n : ℕ) := Fin n → JointInput
abbrev AssistedTypeBasis (n : ℕ) (c : Fin 3 → Fin (n+1)) := ↥(typeWords c)

noncomputable def assistedWordStinespring (n : ℕ) :
    Matrix (AssistedReceiverWords n × AssistedEnvironmentWords n) (AssistedInputWords n) ℂ :=
  fun z a => ∏ i, (isometryImage (a i).1 (a i).2 (z.1 i) (z.2 i) : ℂ)

theorem assistedWordStinespring_receiver_entry (n : ℕ)
    (b : AssistedReceiverWords n) (e : AssistedEnvironmentWords n) (a : AssistedInputWords n) :
    assistedWordStinespring n (b,e) a =
      wordKraus n (fun j => liftComplex (jointReceiverKraus j)) e b a := rfl

theorem assistedWordStinespring_environment_entry (n : ℕ)
    (b : AssistedReceiverWords n) (e : AssistedEnvironmentWords n) (a : AssistedInputWords n) :
    assistedWordStinespring n (b,e) a =
      wordKraus n (fun j => liftComplex (jointEnvironmentKraus j)) b e a := rfl

theorem assistedWordStinespring_gram (n : ℕ) :
    (assistedWordStinespring n)ᴴ * assistedWordStinespring n = 1 := by
  have h := wordKrausApply_complete n (fun j => liftComplex (jointEnvironmentKraus j))
    joint_environment_Kraus_complete
  ext a a'
  have h' := congrArg (fun M : Matrix (AssistedInputWords n) (AssistedInputWords n) ℂ => M a a') h
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Fintype.sum_prod_type,
    assistedWordStinespring_environment_entry] using h'

noncomputable def assistedRestrictedFrame (n : ℕ) (c : Fin 3 → Fin (n+1)) :
    Matrix (AssistedInputWords n) (AssistedTypeBasis n c) ℂ :=
  (assistedWordFrame n).submatrix id Subtype.val

theorem assistedRestrictedFrame_gram (n : ℕ) (c : Fin 3 → Fin (n+1)) :
    (assistedRestrictedFrame n c)ᴴ * assistedRestrictedFrame n c = 1 := by
  ext a b
  have h := congrArg (fun M : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ => M a.val b.val)
      (assistedWordFrame_gram n)
  simpa only [assistedRestrictedFrame,Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply,id_eq, Matrix.one_apply, Subtype.ext_iff] using h

theorem assistedRestrictedFrame_density (n : ℕ) (c : Fin 3 → Fin (n+1)) :
    ((typeWords c).card : ℂ)⁻¹ • (assistedRestrictedFrame n c * (assistedRestrictedFrame n c)ᴴ) =
      assistedPhysicalType n c := by
  ext a b
  let F := assistedWordFrame n
  let T := typeWords c
  change ((T.card : ℂ)⁻¹ * ∑ w : ↥T, F a w.val * star (F b w.val)) =
    ∑ w : Fin n → Fin 3, (F * diagonal (fun w => (uniformWordType c w:ℂ))) a w * star (F b w)
  simp_rw [Matrix.mul_diagonal]
  rw [Finset.univ_eq_attach, Finset.sum_attach T
    (fun w : Fin n → Fin 3 => F a w * star (F b w)), Finset.mul_sum]
  have hFilter := Finset.sum_filter (s := (Finset.univ : Finset (Fin n → Fin 3))) (fun w => w ∈ T)
    (fun w => (T.card:ℂ)⁻¹ * (F a w * star (F b w)))
  have hT : Finset.univ.filter (fun w => w ∈ T) = T := by ext w; simp
  rw [hT] at hFilter
  rw [hFilter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w ∈ T <;>
    simp [hw, T, uniformWordType, mul_assoc, mul_comm, mul_left_comm] at *

noncomputable def assistedTypeStinespring (n : ℕ) (c : Fin 3 → Fin (n+1)) :
    Matrix (AssistedReceiverWords n × AssistedEnvironmentWords n) (AssistedTypeBasis n c) ℂ :=
  assistedWordStinespring n * assistedRestrictedFrame n c

theorem assistedTypeStinespring_gram (n : ℕ) (c : Fin 3 → Fin (n+1)) :
    (assistedTypeStinespring n c)ᴴ * assistedTypeStinespring n c = 1 := by
  rw [assistedTypeStinespring,Matrix.conjTranspose_mul,← Matrix.mul_assoc _ _ (assistedRestrictedFrame n c),
    Matrix.mul_assoc (assistedRestrictedFrame n c)ᴴ,assistedWordStinespring_gram,
    Matrix.mul_one,assistedRestrictedFrame_gram]

section Marginal
variable {B E : Type*} [Fintype B] [Fintype E]
omit [Fintype B] in
noncomputable def receiverMarginalOf (X : Matrix (B×E) (B×E) ℂ) : Matrix B B ℂ :=
  fun b b' => ∑ e, X (b,e) (b',e)

omit [Fintype E] in
noncomputable def environmentMarginalOf (X : Matrix (B×E) (B×E) ℂ) : Matrix E E ℂ :=
  fun e e' => ∑ b, X (b,e) (b,e')

end Marginal

theorem assistedWordStinespring_receiver (n : ℕ)
    (ρ : Matrix (AssistedInputWords n) (AssistedInputWords n) ℂ) :
    receiverMarginalOf (assistedWordStinespring n * ρ * (assistedWordStinespring n)ᴴ) =
      assistedWordReceiver n ρ := by
  ext b b'
  simp only [receiverMarginalOf, assistedWordReceiver, wordKrausApply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, assistedWordStinespring_receiver_entry]

theorem assistedWordStinespring_environment (n : ℕ)
    (ρ : Matrix (AssistedInputWords n) (AssistedInputWords n) ℂ) :
    environmentMarginalOf (assistedWordStinespring n * ρ * (assistedWordStinespring n)ᴴ) =
      assistedWordEnvironment n ρ := by
  ext e e'
  simp only [environmentMarginalOf, assistedWordEnvironment, wordKrausApply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, assistedWordStinespring_environment_entry]

section PureParent
variable {G B E : Type*} [Fintype G] [Fintype B] [Fintype E]

omit [Fintype E] in
noncomputable def isometryEnvBlocks (V : Matrix (B×E) G ℂ) (x y : G) : Matrix E E ℂ :=
  fun e f => ∑ b, V (b,e) x * star (V (b,f) y)

omit [Fintype G] [Fintype E] in
theorem isometryEnvBlocks_hermitian (V : Matrix (B×E) G ℂ) (x y : G) (e f : E) :
    star (isometryEnvBlocks V x y e f) = isometryEnvBlocks V y x f e := by
  simp only [isometryEnvBlocks, star_sum, star_mul, star_star]

noncomputable def uniformIsometryOutput (V : Matrix (B×E) G ℂ) : Matrix (B×E) (B×E) ℂ :=
  (Fintype.card G : ℂ)⁻¹ • (V * Vᴴ)

omit [Fintype B] [Fintype E] in
noncomputable def uniformIsometryParentAmp (V : Matrix (B×E) G ℂ) : Matrix (G×E) B ℂ :=
  fun x b => (Real.sqrt ((Fintype.card G : ℝ)⁻¹) : ℂ) * V (b,x.2) x.1

private theorem uniformIsometryParentScale (D : ℕ) :
    (Real.sqrt ((D:ℝ)⁻¹) : ℂ) * (Real.sqrt ((D:ℝ)⁻¹) : ℂ) = (D:ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  rw [Complex.ofReal_inv,Complex.ofReal_natCast]

omit [Fintype E] in
theorem uniformIsometryParentAmp_environment (V : Matrix (B×E) G ℂ) :
    phaseBinUniformParent (isometryEnvBlocks V) =
      uniformIsometryParentAmp V * (uniformIsometryParentAmp V)ᴴ := by
  ext x y
  simp only [phaseBinUniformParent, isometryEnvBlocks, uniformIsometryParentAmp, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_mul]
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.star_def,Complex.conj_ofReal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← uniformIsometryParentScale]
  ring

omit [Fintype B] in
theorem uniformIsometryParentAmp_receiver (V : Matrix (B×E) G ℂ) :
    (uniformIsometryParentAmp V)ᴴ * uniformIsometryParentAmp V =
      (receiverMarginalOf (uniformIsometryOutput V))ᵀ := by
  ext b b'
  simp only [uniformIsometryParentAmp, uniformIsometryOutput,receiverMarginalOf,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul,star_mul,Fintype.sum_prod_type,Finset.mul_sum]
  simp only [Complex.star_def,Complex.conj_ofReal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro x _
  rw [← uniformIsometryParentScale]
  ring

end PureParent

theorem assistedTypeStinespring_output (n : ℕ) (c : Fin 3 → Fin (n+1)) :
    uniformIsometryOutput (assistedTypeStinespring n c) =
      assistedWordStinespring n * assistedPhysicalType n c * (assistedWordStinespring n)ᴴ := by
  have h := assistedRestrictedFrame_density n c
  unfold uniformIsometryOutput assistedTypeStinespring
  rw [Fintype.card_coe, ← h, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc _ _ ((assistedWordStinespring n)ᴴ),
    Matrix.mul_assoc (assistedWordStinespring n)]

theorem assistedTypeStinespring_receiver (n : ℕ) (c : Fin 3 → Fin (n+1)) :
    receiverMarginalOf (uniformIsometryOutput (assistedTypeStinespring n c)) =
      assistedWordReceiver n (assistedPhysicalType n c) := by
  rw [assistedTypeStinespring_output,assistedWordStinespring_receiver]

theorem assistedTypeStinespring_environment (n : ℕ) (c : Fin 3 → Fin (n+1)) :
    environmentMarginalOf (uniformIsometryOutput (assistedTypeStinespring n c)) =
      assistedWordEnvironment n (assistedPhysicalType n c) := by
  rw [assistedTypeStinespring_output,assistedWordStinespring_environment]

section Collision
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem frobeniusSq_transpose (X : Matrix I I ℂ) :
    frobeniusSq Xᵀ = frobeniusSq X := by
  simp only [frobeniusSq,Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem frobeniusSq_of_psd_ceiling (X : Matrix I I ℂ) (hX : X.PosSemidef)
    {a : ℝ} (ha : 0≤a) (hTop : ((a:ℂ) • (1 : Matrix I I ℂ) - X).PosSemidef)
    (hTr : X.trace.re ≤ 1) : frobeniusSq X ≤ a := by
  let U : Matrix I I ℂ := hX.isHermitian.eigenvectorUnitary
  have hU : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  have hSpec := hX.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] at hSpec
  change X = U * diagonal (fun i => (hX.isHermitian.eigenvalues i:ℂ)) * Uᴴ at hSpec
  have hD : Uᴴ*X*U=diagonal (fun i => (hX.isHermitian.eigenvalues i:ℂ)) := by
    nth_rw 1 [hSpec]
    rw [← Matrix.mul_assoc _ _ Uᴴ, ← Matrix.mul_assoc _ U, hU,Matrix.one_mul,Matrix.mul_assoc,
      hU,Matrix.mul_one]
  have hTop' := hTop.conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hU,hD] at hTop'
  have hUpper (i : I) : hX.isHermitian.eigenvalues i ≤ a := by
    have hi : (0:ℂ) ≤ ((a:ℂ) • (1:Matrix I I ℂ) -
        diagonal (fun i => (hX.isHermitian.eigenvalues i:ℂ))) i i := hTop'.diag_nonneg
    have hr := (Complex.le_def.mp hi).1
    simpa using hr
  have hTr' := congrArg Complex.reLm hX.isHermitian.trace_eq_sum_eigenvalues
  rw [map_sum] at hTr'
  change X.trace.re = ∑ i, ((hX.isHermitian.eigenvalues i:ℂ)).re at hTr'
  simp only [Complex.ofReal_re] at hTr'
  rw [hermitian_frobeniusSq_eigenvalues X hX.isHermitian]
  calc
    _ ≤ ∑ i, a*hX.isHermitian.eigenvalues i := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [pow_two] using (mul_le_mul_of_nonneg_right (hUpper i) (hX.eigenvalues_nonneg i))
    _ ≤ a := by rw [← Finset.mul_sum,← hTr']; simpa using mul_le_mul_of_nonneg_left hTr ha

end Collision

section LocalBasis
variable {G B E : Type*} [Fintype G] [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]

noncomputable def bipartiteColumn (V : Matrix (B×E) G ℂ) (x : G) : Matrix B E ℂ :=
  fun b e => V (b,e) x

omit [Fintype B] [DecidableEq B] [DecidableEq E] in
theorem receiverMarginalOf_uniform_sum (V : Matrix (B×E) G ℂ) :
    receiverMarginalOf (uniformIsometryOutput V) =
      (Fintype.card G : ℂ)⁻¹ • ∑ x, (bipartiteColumn V x)*(bipartiteColumn V x)ᴴ := by
  ext b b'
  simp only [receiverMarginalOf, uniformIsometryOutput, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, bipartiteColumn]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

omit [Fintype E] [DecidableEq B] [DecidableEq E] in
theorem environmentMarginalOf_uniform_sum (V : Matrix (B×E) G ℂ) :
    (environmentMarginalOf (uniformIsometryOutput V))ᵀ =
      (Fintype.card G : ℂ)⁻¹ • ∑ x, (bipartiteColumn V x)ᴴ*(bipartiteColumn V x) := by
  ext e e'
  simp only [environmentMarginalOf, uniformIsometryOutput, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    bipartiteColumn]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro b _
  ring

noncomputable def rotateOutputBasis (U : Matrix B B ℂ) (Z : Matrix E E ℂ)
    (V : Matrix (B×E) G ℂ) : Matrix (B×E) G ℂ :=
  fun z x => (Uᴴ * bipartiteColumn V x * Zᴴᵀ) z.1 z.2

omit [Fintype E] [DecidableEq E] in
private theorem conjTranspose_of_conjTranspose_transpose (U : Matrix E E ℂ) :
    Uᴴᵀᴴ = Uᵀ := by
  rw [Matrix.transpose_conjTranspose,← Matrix.conjTranspose_transpose,
    Matrix.conjTranspose_conjTranspose]

omit [DecidableEq B] in
private theorem bipartiteColumn_rotate_receiver (U : Matrix B B ℂ) (Z : Matrix E E ℂ)
    (hZ : Z*Zᴴ=1) (X : Matrix B E ℂ) :
    (Uᴴ*X*Zᴴᵀ)*(Uᴴ*X*Zᴴᵀ)ᴴ = Uᴴ*(X*Xᴴ)*U := by
  have hZ' : Zᴴᵀ * Zᵀ = 1 := by
    rw [← Matrix.transpose_mul]
    rw [hZ,Matrix.transpose_one]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    conjTranspose_of_conjTranspose_transpose,← Matrix.mul_assoc _ _ (Xᴴ*U),
    Matrix.mul_assoc (Uᴴ*X), hZ',Matrix.mul_one, ← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ X]

omit [DecidableEq E] in
private theorem bipartiteColumn_rotate_environment (U : Matrix B B ℂ) (Z : Matrix E E ℂ)
    (hU : U*Uᴴ=1) (X : Matrix B E ℂ) :
    (Uᴴ*X*Zᴴᵀ)ᴴ*(Uᴴ*X*Zᴴᵀ) = Zᵀ*(Xᴴ*X)*Zᴴᵀ := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,conjTranspose_of_conjTranspose_transpose,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc _ _ Zᴴᵀ,
    Matrix.mul_assoc Zᵀ, ← Matrix.mul_assoc (Xᴴ*U) Uᴴ X, Matrix.mul_assoc Xᴴ U Uᴴ,
    hU,Matrix.mul_one,← Matrix.mul_assoc]

omit [DecidableEq B] in
theorem rotateOutputBasis_receiver (U : Matrix B B ℂ) (Z : Matrix E E ℂ)
    (hZ : Z*Zᴴ=1) (V : Matrix (B×E) G ℂ) :
    receiverMarginalOf (uniformIsometryOutput (rotateOutputBasis U Z V)) =
      Uᴴ * receiverMarginalOf (uniformIsometryOutput V) * U := by
  rw [receiverMarginalOf_uniform_sum,receiverMarginalOf_uniform_sum,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact bipartiteColumn_rotate_receiver U Z hZ (bipartiteColumn V x)

omit [DecidableEq E] in
theorem rotateOutputBasis_environment (U : Matrix B B ℂ) (Z : Matrix E E ℂ)
    (hU : U*Uᴴ=1) (V : Matrix (B×E) G ℂ) :
    environmentMarginalOf (uniformIsometryOutput (rotateOutputBasis U Z V)) =
      Zᴴ * environmentMarginalOf (uniformIsometryOutput V) * Z := by
  apply Matrix.transpose_injective
  rw [environmentMarginalOf_uniform_sum,Matrix.transpose_mul,Matrix.transpose_mul,
    environmentMarginalOf_uniform_sum]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Matrix.mul_assoc]
  exact bipartiteColumn_rotate_environment U Z hU (bipartiteColumn V x)

end LocalBasis

section Cut
variable {G B E : Type*} [Fintype G] [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]

noncomputable def outputRowProjector {I : Type*} [DecidableEq I] (T : Finset I) : Matrix I I ℂ :=
  diagonal (fun i => if i ∈ T then 1 else 0)

noncomputable def cutOutputRows (S : Finset B) (T : Finset E)
    (V : Matrix (B×E) G ℂ) : Matrix (B×E) G ℂ :=
  fun z x => if z.1 ∈ S ∧ z.2 ∈ T then V z x else 0

omit [Fintype G] [Fintype E] in
theorem cutOutputRows_environment_support (S : Finset B) (T : Finset E)
    (V : Matrix (B×E) G ℂ) (x y : G) (e f : E) (he : e ∉ T) :
    isometryEnvBlocks (cutOutputRows S T V) x y e f = 0 := by
  simp [isometryEnvBlocks,cutOutputRows,he]


theorem receiverMarginalOf_cut_B (S : Finset B) (V : Matrix (B×E) G ℂ) :
    receiverMarginalOf (uniformIsometryOutput (cutOutputRows S Finset.univ V)) =
      outputRowProjector S * receiverMarginalOf (uniformIsometryOutput V) * outputRowProjector S := by
  ext b b'
  unfold outputRowProjector
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [receiverMarginalOf,
    uniformIsometryOutput,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.conjTranspose_apply,cutOutputRows,Finset.mem_univ,and_true]
  by_cases hb : b ∈ S <;> by_cases hb' : b' ∈ S <;> simp [hb,hb']


theorem environmentMarginalOf_cut_E (T : Finset E) (V : Matrix (B×E) G ℂ) :
    environmentMarginalOf (uniformIsometryOutput (cutOutputRows Finset.univ T V)) =
      outputRowProjector T * environmentMarginalOf (uniformIsometryOutput V) * outputRowProjector T := by
  ext e e'
  unfold outputRowProjector
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [environmentMarginalOf,
    uniformIsometryOutput,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.conjTranspose_apply,cutOutputRows,Finset.mem_univ,true_and]
  by_cases he : e ∈ T <;> by_cases he' : e' ∈ T <;> simp [he,he']

theorem outputRowProjector_complement_psd {I : Type*} [DecidableEq I] (T : Finset I) :
    (1-outputRowProjector T).PosSemidef := by
  rw [outputRowProjector,← Matrix.diagonal_one,Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ) ≤ 1 - (if i ∈ T then 1 else 0)
  by_cases hi : i ∈ T <;> simp [hi]

private noncomputable def envSlice (V : Matrix (B×E) G ℂ) (e : E) : Matrix B G ℂ :=
  fun b x => V (b,e) x

omit [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E] in
theorem uniformIsometryOutput_psd (V : Matrix (B×E) G ℂ) :
    (uniformIsometryOutput V).PosSemidef := by
  unfold uniformIsometryOutput
  have hc : (0:ℂ) ≤ ((Fintype.card G:ℂ)⁻¹) := by
    have h : (0:ℝ) ≤ ((Fintype.card G:ℝ)⁻¹) := by positivity
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
    exact_mod_cast h
  exact (Matrix.posSemidef_self_mul_conjTranspose V).smul hc

omit [Fintype B] [DecidableEq B] [DecidableEq E] in
theorem receiverMarginalOf_uniform_psd (V : Matrix (B×E) G ℂ) :
    (receiverMarginalOf (uniformIsometryOutput V)).PosSemidef := by
  have hEq : receiverMarginalOf (uniformIsometryOutput V) = ∑ e : E,
      (uniformIsometryOutput V).submatrix (fun b => (b,e)) (fun b => (b,e)) := by
    ext b b'
    simp only [receiverMarginalOf,Matrix.sum_apply,Matrix.submatrix_apply]
  rw [hEq]
  exact Matrix.posSemidef_sum _ (fun e _ =>
    (uniformIsometryOutput_psd V).submatrix (fun b => (b,e)))

omit [Fintype B] in
theorem receiverMarginalOf_cut_domination (S : Finset B) (T : Finset E)
    (V : Matrix (B×E) G ℂ) :
    (receiverMarginalOf (uniformIsometryOutput (cutOutputRows S Finset.univ V)) -
      receiverMarginalOf (uniformIsometryOutput (cutOutputRows S T V))).PosSemidef := by
  have h : ((Fintype.card G:ℂ)⁻¹ • ∑ e,
      if e ∉ T then envSlice (cutOutputRows S Finset.univ V) e *
        (envSlice (cutOutputRows S Finset.univ V) e)ᴴ else 0).PosSemidef := by
    apply Matrix.PosSemidef.smul
    · apply Matrix.posSemidef_sum
      intro e _
      by_cases he : e∈T
      · simp [he, Matrix.PosSemidef.zero]
      · simp [he, Matrix.posSemidef_self_mul_conjTranspose]
    · have hh : (0:ℝ) ≤ ((Fintype.card G:ℝ)⁻¹) := by positivity
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      exact_mod_cast hh
  convert h using 1
  ext b b'
  simp only [receiverMarginalOf,uniformIsometryOutput,Matrix.sub_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  simp only [← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e∈T <;> simp [he,cutOutputRows,envSlice,Matrix.mul_apply,Matrix.conjTranspose_apply]

omit [DecidableEq B] [DecidableEq E] in
theorem receiverMarginalOf_trace (X : Matrix (B×E) (B×E) ℂ) :
    (receiverMarginalOf X).trace = X.trace := by
  simp [receiverMarginalOf,Matrix.trace,Matrix.diag,Fintype.sum_prod_type]

omit [DecidableEq B] [DecidableEq E] in
theorem environmentMarginalOf_trace (X : Matrix (B×E) (B×E) ℂ) :
    (environmentMarginalOf X).trace = X.trace := by
  simp only [environmentMarginalOf,Matrix.trace,Matrix.diag,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

omit [DecidableEq B] [DecidableEq E] in
theorem uniformIsometryOutput_trace_real (V : Matrix (B×E) G ℂ) :
    (uniformIsometryOutput V).trace.re =
      ((Fintype.card G:ℝ)⁻¹) * ∑ b, ∑ e, ∑ x, Complex.normSq (V (b,e) x) := by
  rw [uniformIsometryOutput, Matrix.trace_smul,smul_eq_mul,Complex.mul_re,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  congr 1
  change Complex.reLm (∑ z : B×E, ∑ x, V z x * star (V z x)) = _
  simp only [Fintype.sum_prod_type,map_sum]
  congr 1
  ext b
  congr 1
  ext e
  congr 1
  ext x
  simp [Complex.normSq_apply,Complex.mul_re]

theorem uniformIsometryOutput_cut_loss (S : Finset B) (T : Finset E)
    (V : Matrix (B×E) G ℂ) :
    (uniformIsometryOutput V).trace.re -
      (uniformIsometryOutput (cutOutputRows S T V)).trace.re ≤
      ((uniformIsometryOutput V).trace.re -
        (uniformIsometryOutput (cutOutputRows S Finset.univ V)).trace.re) +
      ((uniformIsometryOutput V).trace.re -
        (uniformIsometryOutput (cutOutputRows Finset.univ T V)).trace.re) := by
  simp only [uniformIsometryOutput_trace_real, ← mul_sub,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro e _
  apply Finset.sum_le_sum
  intro x _
  by_cases hb : b∈S <;> by_cases he : e∈T <;> simp [cutOutputRows,hb,he,Complex.normSq_nonneg]

theorem uniformIsometryOutput_cut_trace_le (S : Finset B) (T : Finset E)
    (V : Matrix (B×E) G ℂ) :
    (uniformIsometryOutput (cutOutputRows S T V)).trace.re ≤
      (uniformIsometryOutput V).trace.re := by
  simp only [uniformIsometryOutput_trace_real]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro e _
  apply Finset.sum_le_sum
  intro x _
  by_cases hb : b∈S <;> by_cases he : e∈T <;> simp [cutOutputRows,hb,he,Complex.normSq_nonneg]

theorem uniformCut_collision_of_receiver_cut (S : Finset B) (T : Finset E)
    (V : Matrix (B×E) G ℂ) (a : ℝ) (ha : 0≤a)
    (hTr : (uniformIsometryOutput V).trace.re ≤ 1)
    (hB : ((a:ℂ) • outputRowProjector S -
      receiverMarginalOf (uniformIsometryOutput (cutOutputRows S Finset.univ V))).PosSemidef) :
    frobeniusSq ((uniformIsometryParentAmp (cutOutputRows S T V))ᴴ *
      uniformIsometryParentAmp (cutOutputRows S T V)) ≤ a := by
  rw [uniformIsometryParentAmp_receiver,frobeniusSq_transpose]
  apply frobeniusSq_of_psd_ceiling _ (receiverMarginalOf_uniform_psd _) ha
  · have hc : (0:ℂ)≤(a:ℂ) := by exact_mod_cast ha
    have hd := (outputRowProjector_complement_psd S).smul hc
    have he := receiverMarginalOf_cut_domination S T V
    have h := (hd.add hB).add he
    rw [smul_sub] at h
    convert h using 1
    abel
  · rw [receiverMarginalOf_trace]
    exact (uniformIsometryOutput_cut_trace_le S T V).trans hTr

end Cut

section Transfer
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem conjugate_to_basis (U D : Matrix I I ℂ) (hU : Uᴴ*U=1) :
    Uᴴ*(U*D*Uᴴ)*U = D := by
  rw [← Matrix.mul_assoc Uᴴ (U*D) Uᴴ,← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul,
    Matrix.mul_assoc D,hU,Matrix.mul_one]

private theorem projected_basis_eq (U D X : Matrix I I ℂ) (hU : Uᴴ*U=1) :
    Uᴴ*((U*D*Uᴴ)*X*(U*D*Uᴴ))*U = D*(Uᴴ*X*U)*D := by
  have h : (U*D*Uᴴ)*X*(U*D*Uᴴ)=U*(D*(Uᴴ*X*U)*D)*Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h]
  exact conjugate_to_basis U _ hU

theorem projected_basis_trace (U D X : Matrix I I ℂ) (hU : Uᴴ*U=1) :
    (D*(Uᴴ*X*U)*D).trace = ((U*D*Uᴴ)*X*(U*D*Uᴴ)).trace := by
  have h : (U*D*Uᴴ)*X*(U*D*Uᴴ)=U*(D*(Uᴴ*X*U)*D)*Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h,Matrix.trace_mul_cycle U (D*(Uᴴ*X*U)*D) Uᴴ,hU,Matrix.one_mul]

theorem projected_basis_psd_ceiling (U D X : Matrix I I ℂ) (hU : Uᴴ*U=1)
    (a : ℝ) (h : ((a:ℂ) • (U*D*Uᴴ) - (U*D*Uᴴ)*X*(U*D*Uᴴ)).PosSemidef) :
    ((a:ℂ) • D - D*(Uᴴ*X*U)*D).PosSemidef := by
  have hh := h.conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    conjugate_to_basis U D hU, projected_basis_eq U D X hU] at hh
  exact hh

end Transfer


section Actual
noncomputable def assistedRotatedType (n : ℕ) (c : Fin 3 → Fin (n+1)) :
    Matrix (AssistedReceiverWords n × AssistedEnvironmentWords n) (AssistedTypeBasis n c) ℂ :=
  rotateOutputBasis (eigenWordUnitary joint_complex_receiver_psd n)
    (eigenWordUnitary joint_complex_environment_psd n) (assistedTypeStinespring n c)

noncomputable def assistedTypicalReceiverWords (n : ℕ) (η : ℝ) :
    Finset (AssistedReceiverWords n) :=
  spectralTypicalWords joint_complex_receiver_psd.isHermitian.eigenvalues n η

noncomputable def assistedTypicalEnvironmentWords (n : ℕ) (η : ℝ) :
    Finset (AssistedEnvironmentWords n) :=
  spectralTypicalWords joint_complex_environment_psd.isHermitian.eigenvalues n η

noncomputable def assistedCutType (n : ℕ) (c : Fin 3 → Fin (n+1)) (η : ℝ) :
    Matrix (AssistedReceiverWords n × AssistedEnvironmentWords n) (AssistedTypeBasis n c) ℂ :=
  cutOutputRows (assistedTypicalReceiverWords n η) (assistedTypicalEnvironmentWords n η)
      (assistedRotatedType n c)

/-- Both cuts are made on the same actual uniformly typed input isometry.
The selected environment support, complementary Gram collision, and
projection loss are all bounds for this particular subnormalized parent. -/
theorem assistedCutType_same_parent {η : ℝ} (hη : 0<η) :
    ∃ q : ℝ, 0≤q ∧ q<1 ∧ ∀ n : ℕ, ∃ c : Fin 3 → Fin (n+1),
      2^n/(n+1:ℝ)^3 ≤ ((typeWords c).card : ℝ) ∧
      let V := assistedCutType n c η
      let T := assistedTypicalEnvironmentWords n η
      let W := uniformIsometryParentAmp V
      ((T.card : ℝ) ≤ Real.exp (n*(assistedEnvironmentEntropy+η))) ∧
      (∀ x y e f, e∉T → isometryEnvBlocks V x y e f=0) ∧
      phaseBinUniformParent (isometryEnvBlocks V) = W*Wᴴ ∧
      frobeniusSq (Wᴴ*W) ≤ (n+1:ℝ)^3 * Real.exp (-(n*(assistedReceiverEntropy-η))) ∧
      (uniformIsometryOutput (assistedRotatedType n c)).trace.re=1 ∧
      1-(uniformIsometryOutput V).trace.re ≤ 4*(n+1:ℝ)^3*q^n := by
  obtain ⟨q,hq,hq1,h⟩ := assistedPhysicalType_typical_outputs hη
  refine ⟨q,hq,hq1,fun n => ?_⟩
  obtain ⟨c,hCount,_,hTr,hPBH,hPBP,hPEH,hPEP,hRank,hB,hLossB,hLossE⟩ := h n
  let U := eigenWordUnitary joint_complex_receiver_psd n
  let Z := eigenWordUnitary joint_complex_environment_psd n
  let S := assistedTypicalReceiverWords n η
  let T := assistedTypicalEnvironmentWords n η
  let DB := outputRowProjector S
  let DE := outputRowProjector T
  let X := assistedRotatedType n c
  let V := assistedCutType n c η
  let B := assistedWordReceiver n (assistedPhysicalType n c)
  let E := assistedWordEnvironment n (assistedPhysicalType n c)
  let a := (n+1:ℝ)^3 * Real.exp (-(n*(assistedReceiverEntropy-η)))
  have hU : Uᴴ*U=1 := eigenWordUnitary_gram _ _
  have hUc : U*Uᴴ=1 := eigenWordUnitary_cogram _ _
  have hZ : Zᴴ*Z=1 := eigenWordUnitary_gram _ _
  have hZc : Z*Zᴴ=1 := eigenWordUnitary_cogram _ _
  have hBX : receiverMarginalOf (uniformIsometryOutput X) = Uᴴ*B*U := by
    change receiverMarginalOf (uniformIsometryOutput (rotateOutputBasis U Z
      (assistedTypeStinespring n c))) = _
    rw [rotateOutputBasis_receiver U Z hZc, assistedTypeStinespring_receiver]
  have hEX : environmentMarginalOf (uniformIsometryOutput X) = Zᴴ*E*Z := by
    change environmentMarginalOf (uniformIsometryOutput (rotateOutputBasis U Z
      (assistedTypeStinespring n c))) = _
    rw [rotateOutputBasis_environment U Z hUc, assistedTypeStinespring_environment]
  have hTrX : (uniformIsometryOutput X).trace=1 := by
    rw [← receiverMarginalOf_trace, hBX, Matrix.trace_mul_cycle,hUc, Matrix.one_mul]
    exact (assistedWordReceiver_trace n _).trans hTr
  have hTrXre : (uniformIsometryOutput X).trace.re=1 := by rw [hTrX,Complex.one_re]
  have hTrXB :
      (uniformIsometryOutput (cutOutputRows S Finset.univ X)).trace =
        (assistedReceiverSpectralProjector n η * B * assistedReceiverSpectralProjector n η).trace := by
    rw [← receiverMarginalOf_trace, receiverMarginalOf_cut_B, hBX]
    exact projected_basis_trace U DB B hU
  have hTrXE :
      (uniformIsometryOutput (cutOutputRows Finset.univ T X)).trace =
        (assistedEnvironmentSpectralProjector n η * E * assistedEnvironmentSpectralProjector n η).trace := by
    rw [← environmentMarginalOf_trace, environmentMarginalOf_cut_E, hEX]
    exact projected_basis_trace Z DE E hZ
  have hBS : ((a:ℂ) • DB - receiverMarginalOf
      (uniformIsometryOutput (cutOutputRows S Finset.univ X))).PosSemidef := by
    rw [receiverMarginalOf_cut_B,hBX]
    exact projected_basis_psd_ceiling U DB B hU _ hB
  have hLoss := uniformIsometryOutput_cut_loss S T X
  rw [hTrXre,hTrXB,hTrXE] at hLoss
  have hTrE : (actualJointComplexEnvironment actualJointComplexInput).trace=1 :=
    (actual_joint_environment_trace_complex _).trans actual_joint_complex_input_trace
  refine ⟨c,hCount,spectralTypicalWords_card_le _ joint_complex_environment_psd.eigenvalues_nonneg
      (eigenSpectrum_total joint_complex_environment_psd hTrE) n η,
    cutOutputRows_environment_support S T X,uniformIsometryParentAmp_environment V,?_,hTrXre,?_⟩
  · exact uniformCut_collision_of_receiver_cut S T X a (by dsimp [a]; positivity)
      hTrXre.le hBS
  · have H := hLoss.trans (add_le_add hLossB hLossE)
    calc
      _ ≤ 2*(n+1:ℝ)^3*q^n + 2*(n+1:ℝ)^3*q^n := H
      _ = _ := by ring

end Actual

#print axioms assistedCutType_same_parent
#print axioms uniformIsometryOutput_cut_loss
#print axioms receiverMarginalOf_cut_domination
#print axioms rotateOutputBasis_receiver
#print axioms rotateOutputBasis_environment
#print axioms frobeniusSq_of_psd_ceiling
#print axioms assistedTypeStinespring_receiver
#print axioms assistedTypeStinespring_environment
#print axioms uniformIsometryParentAmp_environment
#print axioms uniformIsometryParentAmp_receiver
#print axioms assistedWordStinespring_gram
#print axioms assistedRestrictedFrame_density
#print axioms assistedTypeStinespring_gram
end PlatypusV2.PhaseBins
