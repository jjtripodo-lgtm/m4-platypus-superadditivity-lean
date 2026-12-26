module
public import PlatypusV2.PlaneMixedMarginal
public import M4NativeUpperAssembly

@[expose] public section

/-! Exact physical state reconstruction from arbitrary correlated active
sector densities in a common system of two-dimensional coordinates. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open PlanePhysicalFlags PlaneSectorDensity
open scoped BigOperators MatrixOrder ComplexOrder

abbrev PlaneP (k : ℕ) : Fin k → Type := fun _ => Bool
abbrev PlaneQ (k : ℕ) : Fin k → Type := fun _ => Unit
abbrev PlaneSector (k : ℕ) (z : Fin k → Bool) := SectorIndex (PlaneP k) z

def planeInputIndex (k : ℕ) : (Σ z : Fin k → Bool, PlaneSector k z) ≃ Inputs (PlaneP k) :=
  (Equiv.sigmaCongrRight (fun z => sectorEquiv (P:=PlaneP k) z)).trans
    (Equiv.sigmaFiberEquiv activity)

theorem planeInputIndex_apply {k : ℕ} (z : Fin k → Bool) (u : PlaneSector k z) :
    planeInputIndex k ⟨z,u⟩ = encode z u := rfl

noncomputable def planeInput {k : ℕ} (m : (Fin k → Bool) → ℝ)
    (σ : ∀ z, Matrix (PlaneSector k z) (PlaneSector k z) ℂ) :
    Matrix (Inputs (PlaneP k)) (Inputs (PlaneP k)) ℂ :=
  (Matrix.blockDiagonal' (fun z => m z • σ z)).submatrix
    (planeInputIndex k).symm (planeInputIndex k).symm

theorem planeInput_restricted {k : ℕ} (m : (Fin k → Bool) → ℝ)
    (σ : ∀ z, Matrix (PlaneSector k z) (PlaneSector k z) ℂ) (z : Fin k → Bool) :
    restricted z (planeInput m σ) = m z • σ z := by
  ext u v
  unfold restricted planeInput
  simp only [Matrix.submatrix_apply, ← planeInputIndex_apply,
    Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq]

theorem planeInput_activityPinch {k : ℕ} (m : (Fin k → Bool) → ℝ)
    (σ : ∀ z, Matrix (PlaneSector k z) (PlaneSector k z) ℂ) :
    activityPinch (planeInput m σ) = planeInput m σ := by
  ext a b
  obtain ⟨⟨z,u⟩, rfl⟩ := (planeInputIndex k).surjective a
  obtain ⟨⟨w,v⟩, rfl⟩ := (planeInputIndex k).surjective b
  by_cases hz : z=w
  · subst w
    simp [activityPinch, planeInputIndex_apply, encode_activity]
  · have hz' : activity (planeInputIndex k ⟨z,u⟩) ≠ activity (planeInputIndex k ⟨w,v⟩) := by
      simpa only [planeInputIndex_apply,encode_activity] using hz
    simp only [activityPinch,hz',ite_false,planeInput,Matrix.submatrix_apply,Equiv.symm_apply_apply]
    simp [Matrix.blockDiagonal',hz]

theorem planeInput_psd {k : ℕ} (m : (Fin k → Bool) → ℝ)
    (σ : ∀ z, Matrix (PlaneSector k z) (PlaneSector k z) ℂ)
    (hm : ∀ z, 0 ≤ m z) (hσ : ∀ z, (σ z).PosSemidef) :
    (planeInput m σ).PosSemidef := by
  let A z := m z • σ z
  let S z := CFC.sqrt (A z)
  have hS (z : Fin k → Bool) : S z * (S z)ᴴ = A z := by
    rw [show (S z)ᴴ = S z from (CFC.sqrt_nonneg (A z)).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self _ ((hσ z).smul (hm z)).nonneg
  have hD : (Matrix.blockDiagonal' A).PosSemidef := by
    have he : Matrix.blockDiagonal' S * (Matrix.blockDiagonal' S)ᴴ = Matrix.blockDiagonal' A := by
      rw [Matrix.blockDiagonal'_conjTranspose,← Matrix.blockDiagonal'_mul]
      exact congrArg Matrix.blockDiagonal' (funext hS)
    rw [←he]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  exact hD.submatrix _

theorem planeInput_trace {k : ℕ} (m : (Fin k → Bool) → ℝ)
    (σ : ∀ z, Matrix (PlaneSector k z) (PlaneSector k z) ℂ)
    (hm : ∑ z, m z=1) (hσ : ∀ z, m z ≠ 0 → (σ z).trace=1) :
    (planeInput m σ).trace=1 := by
  unfold planeInput
  let D := Matrix.blockDiagonal' (fun z => m z • σ z)
  change (D.submatrix (planeInputIndex k).symm (planeInputIndex k).symm).trace=1
  have H : (D.submatrix (planeInputIndex k).symm (planeInputIndex k).symm).trace = D.trace :=
    Equiv.sum_comp (planeInputIndex k).symm (fun a => D a a)
  rw [H, Matrix.trace_blockDiagonal']
  have hcell (z : Fin k → Bool) : (m z • σ z).trace = (m z : ℂ) := by
    by_cases hz : m z = 0
    · simp [hz]
    · rw [Matrix.trace_smul, hσ z hz, Complex.real_smul, mul_one]
  simp_rw [hcell, ← Complex.ofReal_sum, hm, Complex.ofReal_one]

theorem planeInput_sectorMass {k : ℕ} (m : (Fin k → Bool) → ℝ)
    (σ : ∀ z, Matrix (PlaneSector k z) (PlaneSector k z) ℂ)
    (hσ : ∀ z, m z ≠ 0 → (σ z).trace=1) (z : Fin k → Bool) :
    sectorMass z (planeInput m σ) = m z := by
  rw [sectorMass, planeInput_restricted, Matrix.trace_smul]
  by_cases hz : m z=0
  · simp [hz]
  · simp [hσ z hz, Complex.real_smul]


/-- Native finite-set labels and legacy Boolean activity labels in exact
bijection; the relabelling preserves the inactivity set, including k=0. -/
def planeMaskIndex (k : ℕ) : Finset (Fin k) ≃ (Fin k → Bool) where
  toFun := fun A i => decide (i ∈ A)
  invFun := fun z => Finset.univ.filter (fun i => z i)
  left_inv A := by
    ext i
    simp
  right_inv z := by
    funext i
    cases hz : z i <;> simp [hz]

noncomputable def planeMassOf {k : ℕ} (s : NativePlaneState k) (z : Fin k → Bool) : ℝ :=
  s.mass ((planeMaskIndex k).symm z)

theorem planeMassOf_sum {k : ℕ} (s : NativePlaneState k) :
    (∑ z, planeMassOf s z) = 1 := by
  unfold planeMassOf
  rw [Equiv.sum_comp (planeMaskIndex k).symm]
  exact s.mass_total

theorem planeMassOf_nonneg {k : ℕ} (s : NativePlaneState k) (z : Fin k → Bool) :
    0 ≤ planeMassOf s z :=
  s.mass_nonneg _

theorem planeMassOf_apply {k : ℕ} (s : NativePlaneState k) (A : Finset (Fin k)) :
    planeMassOf s (planeMaskIndex k A) = s.mass A := by
  simp [planeMassOf]

theorem planeMassOf_inactive {k : ℕ} (s : NativePlaneState k) (i : Fin k) :
    PlaneFlagMass.inactive (planeMassOf s) (fun z => z) i = 1 - s.active i := by
  unfold PlaneFlagMass.inactive
  have h (A : Finset (Fin k)) :
      (if (planeMaskIndex k A) i then 0 else planeMassOf s (planeMaskIndex k A)) =
      if i∈A then 0 else s.mass A := by
    rw [planeMassOf_apply s]
    simp [planeMaskIndex]
  have hc : (∑ z : Fin k → Bool, if z i then 0 else planeMassOf s z) =
      ∑ A : Finset (Fin k), if i∈A then 0 else s.mass A := by
    exact (Equiv.sum_comp (planeMaskIndex k) _).symm.trans
      (Finset.sum_congr rfl (fun A _ => h A))
  change (∑ z : Fin k → Bool, if z i then 0 else planeMassOf s z) = _
  rw [hc, ← s.mass_total]
  unfold NativePlaneState.active nativeSiteActiveMass
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hi : i∈A <;> simp [hi]

#print axioms planeMassOf_sum
#print axioms planeMassOf_inactive


abbrev MaskOfPlane {k : ℕ} (z : Fin k → Bool) : Finset (Fin k) := (planeMaskIndex k).symm z

/-- Summed state-site compression by one exact coordinated product frame.
No choice of coordinates is allowed to alter the sector weights. -/
noncomputable def planeCompress {k : ℕ} (s : NativePlaneState k)
    (F : ∀ z : Fin k → Bool, Matrix (ActiveWords (MaskOfPlane z)) (PlaneSector k z) ℂ)
    (z : Fin k → Bool) : Matrix (PlaneSector k z) (PlaneSector k z) ℂ :=
  (F z)ᴴ * s.σ (MaskOfPlane z) * F z

theorem planeCompress_psd {k : ℕ} (s : NativePlaneState k)
    (F : ∀ z : Fin k → Bool, Matrix (ActiveWords (MaskOfPlane z)) (PlaneSector k z) ℂ) (z) :
    (planeCompress s F z).PosSemidef :=
  (s.σ_psd _).conjTranspose_mul_mul_same _

theorem planeCompress_trace {k : ℕ} (s : NativePlaneState k)
    (F : ∀ z : Fin k → Bool, Matrix (ActiveWords (MaskOfPlane z)) (PlaneSector k z) ℂ)
    (z) (hs : F z * (F z)ᴴ * s.σ (MaskOfPlane z) = s.σ (MaskOfPlane z)) :
    (planeCompress s F z).trace = 1 := by
  unfold planeCompress
  rw [Matrix.trace_mul_comm ((F z)ᴴ * s.σ (MaskOfPlane z)) (F z),
    ← Matrix.mul_assoc, hs, s.σ_trace]

theorem planeCompress_reexpand {k : ℕ} (s : NativePlaneState k)
    (F : ∀ z : Fin k → Bool, Matrix (ActiveWords (MaskOfPlane z)) (PlaneSector k z) ℂ)
    (z) (hs : F z * (F z)ᴴ * s.σ (MaskOfPlane z) = s.σ (MaskOfPlane z)) :
    F z * planeCompress s F z * (F z)ᴴ = s.σ (MaskOfPlane z) := by
  have hr := congrArg Matrix.conjTranspose hs
  have hH : (s.σ (MaskOfPlane z))ᴴ = s.σ (MaskOfPlane z) := (s.σ_psd _).isHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hH] at hr
  unfold planeCompress
  rw [← Matrix.mul_assoc (F z), ← Matrix.mul_assoc (F z), hs, Matrix.mul_assoc, hr]

#print axioms planeCompress_psd
#print axioms planeCompress_trace
#print axioms planeCompress_reexpand

#print axioms planeInput_restricted
#print axioms planeInput_activityPinch
#print axioms planeInput_psd
#print axioms planeInput_trace
#print axioms planeInput_sectorMass


open PlaneReceiverEntropy PlaneFlagMass PlaneResetEntropy PlaneEntropyChain PlaneFlagIndex
open PlanePhysicalPinch TriangleMatrixEntropy HeterogeneousPlatypus
open PlatypusV2.M4AlignedScalar PlatypusV2.M4Logdet

noncomputable def planeReset {k : ℕ} :
    ∀ i, Env (PlaneP k i) (PlaneQ k i) → ℂ :=
  fun _ _ => (Real.sqrt (1/3 : ℝ) : ℂ)

noncomputable def planeSplitReset {k : ℕ} :
    ∀ i, Env (PlaneP k i) (PlaneQ k i) → ℂ :=
  fun _ e => match e with | Sum.inl _ => (1/2 : ℂ) | Sum.inr _ => 1

theorem planeReset_prob {k : ℕ} (i : Fin k) (e : Env (PlaneP k i) (PlaneQ k i)) :
    resetProb planeReset i e = 1/3 := by
  unfold resetProb planeReset
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

theorem planeReset_prob_sum {k : ℕ} (i : Fin k) :
    (∑ e : Env (PlaneP k i) (PlaneQ k i), resetProb planeReset i e) = 1 := by
  simp only [planeReset_prob, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_bool,Fintype.card_unit,nsmul_eq_mul]
  norm_num

theorem planeReset_entropy {k : ℕ} (i : Fin k) :
    shannon (resetProb planeReset i) = Real.log 3 := by
  simp only [shannon,planeReset_prob, Finset.sum_const, Finset.card_univ,
    Fintype.card_sum,Fintype.card_bool,Fintype.card_unit,nsmul_eq_mul]
  rw [Real.negMulLog, Real.log_div (by norm_num) (by norm_num), Real.log_one]
  ring

theorem planeReset_split {k : ℕ} (i : Fin k) (e : Env (PlaneP k i) (PlaneQ k i)) :
    planeReset i e * (starRingEnd ℂ) (planeReset i e) =
      ((localWeight (2/3) false (!outside e) : ℝ) : ℂ)*planeSplitReset i e := by
  have h : (Real.sqrt (1/3 : ℝ) : ℂ) * (Real.sqrt (1/3 : ℝ) : ℂ) = ((1/3 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (show (0:ℝ) ≤ 1/3 by norm_num)
  have hh : (starRingEnd ℂ) (Real.sqrt (1/3 : ℝ) : ℂ) = (Real.sqrt (1/3 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  unfold planeReset
  rw [hh,h]
  cases e <;> norm_num [localWeight,outside,planeSplitReset]

theorem pureCoherent_eq_nativeAligned {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    M4ScalarMaximum.pureCoherent a = alignedValue a := by
  have hm : (1+2*a)/3 = markedMass a := by unfold markedMass; ring
  rw [M4ScalarMaximum.pureCoherent, hm, alignedValue_eq_entropy ha,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold M4ScalarMaximum.H resetTail Real.negMulLog
  ring

theorem flat_plane_coherent_upper_actual {k : ℕ}
    (ρ : Matrix (Inputs (PlaneP k)) (Inputs (PlaneP k)) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace=1) :
    coherent (Q:=PlaneQ k) planeReset ρ hρ ≤
      ∑ i, M4ScalarMaximum.pureCoherent (1-inactive (fun z => sectorMass z ρ) (fun z => z) i) := by
  have h :=
    PlaneActualUpper.fixed_plane_mixed_M4_marginal_upper
      (P:=PlaneP k) (Q:=PlaneQ k) (fun _ => Equiv.refl Bool)
      planeReset planeSplitReset (fun _ => 2/3) (fun _ => 1/2)
      (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by constructor <;> norm_num)
      planeReset_split planeReset_prob_sum
      (fun i b => by cases b <;> norm_num [planeSplitReset,spinProb])
      (fun i a => by simp [planeSplitReset]) (fun i _ => by simp [outProb,planeSplitReset])
      (fun _ => true) (fun _ _ => ⟨rfl,rfl⟩) ρ hρ ht
  simpa only [ite_true] using h

theorem plane_count_reset {k : ℕ} (A : Finset (Fin k)) :
    Fintype.card (OutsideSite (planeMaskIndex k A)) = numResets A := by
  unfold numResets
  rw [Fintype.card_subtype]
  congr 1

theorem planeInput_receiver_native_entropy {k : ℕ} (s : NativePlaneState k)
    (σ : ∀ z, Matrix (PlaneSector k z) (PlaneSector k z) ℂ)
    (hσ : ∀ z, (σ z).PosSemidef) (ht : ∀ z, planeMassOf s z ≠ 0 → (σ z).trace=1) :
    entropy
      (PlanePhysicalReceiver.tensorRecv (Q:=PlaneQ k) planeReset (planeInput (planeMassOf s) σ))
      (tensorRecv_psd planeReset (planeInput_psd _ σ (planeMassOf_nonneg s) hσ)) =
    M4Likelihood.H s.mass + ∑ A, s.mass A * ((numResets A : ℝ) * Real.log 3) := by
  let ρ := planeInput (planeMassOf s) σ
  have hp := planeInput_psd _ σ (planeMassOf_nonneg s) hσ
  have E := receiver_entropy_formula (Q:=PlaneQ k) planeReset planeReset_prob_sum ρ hp
  have hpinch : activityPinch ρ=ρ := planeInput_activityPinch _ σ
  have hRec : entropy _ (tensorRecv_psd planeReset (activityPinch_psd hp)) =
      entropy _ (tensorRecv_psd (Q:=PlaneQ k) planeReset hp) := by
    have hh := congrArg (PlanePhysicalReceiver.tensorRecv (Q:=PlaneQ k) planeReset) hpinch
    have H (X Y : Matrix (Recvs (PlaneP k) (PlaneQ k)) _ ℂ) (hX : X.PosSemidef)
        (hY : Y.PosSemidef) (h : X=Y) : entropy X hX=entropy Y hY := by
      subst Y
      rfl
    exact H _ _ _ _ hh
  rw [hRec] at E
  simp_rw [show ∀ z, sectorMass z ρ=planeMassOf s z from planeInput_sectorMass _ σ ht] at E
  rw [E]
  congr 1
  · unfold shannon M4Likelihood.H
    exact (Equiv.sum_comp (planeMaskIndex k).symm
      (fun A : Finset (Fin k) => Real.negMulLog (s.mass A)))
  · let f (z : Fin k → Bool) := planeMassOf s z * ∑ i : OutsideSite z, shannon (resetProb planeReset i.1)
    change ∑ z, f z = _
    calc
      _ = ∑ A, f (planeMaskIndex k A) := (Equiv.sum_comp (planeMaskIndex k) f).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro A _
        unfold f
        rw [planeMassOf_apply]
        simp only [planeReset_entropy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, plane_count_reset]

theorem native_plane_mixture_psd {k : ℕ} (s : NativePlaneState k) :
    (sectorMixture s.mass s.σ).PosSemidef := by
  unfold sectorMixture
  exact (Finset.sum_nonneg (fun A _ => ((embedSector_psd A _ (s.σ_psd A)).smul (s.mass_nonneg A)).nonneg)).posSemidef

/-- Only the literal complement equality (under the common environment
rotation) remains for the native branch to inherit the checked legacy bound. -/
theorem native_terminal_from_flat_plane_entropy {k : ℕ} (s : NativePlaneState k)
    (σ : ∀ z, Matrix (PlaneSector k z) (PlaneSector k z) ℂ)
    (hσ : ∀ z, (σ z).PosSemidef) (ht : ∀ z, planeMassOf s z ≠ 0 → (σ z).trace=1)
    (hEnv :
      entropy (tensorEnv (Q:=PlaneQ k) planeReset (planeInput (planeMassOf s) σ))
        (tensorEnv_psd planeReset (planeInput_psd _ σ (planeMassOf_nonneg s) hσ)) =
      spectralEntropy (m4NativeEnvironment (sectorMixture s.mass s.σ))
        (native_environment_psd _ (native_plane_mixture_psd s))) :
    s.value ≤ ∑ i, alignedValue (s.active i) := by
  let ρ := planeInput (planeMassOf s) σ
  have hp := planeInput_psd _ σ (planeMassOf_nonneg s) hσ
  have G := flat_plane_coherent_upper_actual ρ hp (planeInput_trace _ σ (planeMassOf_sum s) ht)
  have hm (z) : sectorMass z ρ = planeMassOf s z := planeInput_sectorMass _ σ ht z
  simp_rw [hm, planeMassOf_inactive] at G
  have hfun (i : Fin k) : 1-(1-s.active i) = s.active i := by ring
  have ha (i : Fin k) : M4ScalarMaximum.pureCoherent (s.active i) = alignedValue (s.active i) :=
    pureCoherent_eq_nativeAligned ⟨s.active_nonneg i,s.active_le_one i⟩
  simp_rw [hfun,ha] at G
  unfold coherent at G
  rw [planeInput_receiver_native_entropy s σ hσ ht,hEnv] at G
  exact G

#print axioms flat_plane_coherent_upper_actual
#print axioms planeInput_receiver_native_entropy
#print axioms native_terminal_from_flat_plane_entropy



private theorem plane_spectralEntropy_roots {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℂ) (hp : M.PosSemidef) :
    spectralEntropy M hp = (M.charpoly.roots.map (fun z => Real.negMulLog z.re)).sum := by
  rw [hp.isHermitian.roots_charpoly_eq_eigenvalues]
  simp only [spectralEntropy, Finset.sum, Multiset.map_map, Function.comp_def]
  rfl

private theorem plane_entropy_charpoly {D F : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] (X : Matrix D D ℂ) (Y : Matrix F F ℂ)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (he : X.charpoly=Y.charpoly) :
    entropy X hx = spectralEntropy Y hy := by
  change spectralEntropy X hx = spectralEntropy Y hy
  rw [plane_spectralEntropy_roots X hx, plane_spectralEntropy_roots Y hy,he]

/-- Exact matrix comparison suffices; the adaptor may supply any environmental
basis and any common unitary admitting the checked column Gram equality. -/
theorem native_terminal_from_flat_plane_conjugate {k : ℕ} (s : NativePlaneState k)
    (σ : ∀ z, Matrix (PlaneSector k z) (PlaneSector k z) ℂ)
    (hσ : ∀ z, (σ z).PosSemidef) (ht : ∀ z, planeMassOf s z ≠ 0 → (σ z).trace=1)
    (e : Envs (PlaneP k) (PlaneQ k) ≃ EnvironmentWords k)
    (U : Matrix (EnvironmentWords k) (EnvironmentWords k) ℂ) (hU : Uᴴ*U=1)
    (hEnv : tensorEnv (Q:=PlaneQ k) planeReset (planeInput (planeMassOf s) σ) =
      (U * m4NativeEnvironment (sectorMixture s.mass s.σ) * Uᴴ).submatrix e e) :
    s.value ≤ ∑ i, alignedValue (s.active i) := by
  apply native_terminal_from_flat_plane_entropy s σ hσ ht
  apply plane_entropy_charpoly
  let X := m4NativeEnvironment (sectorMixture s.mass s.σ)
  rw [hEnv]
  change (Matrix.reindex e.symm e.symm (U*X*Uᴴ)).charpoly = X.charpoly
  rw [Matrix.charpoly_reindex, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,hU, Matrix.one_mul]

#print axioms native_terminal_from_flat_plane_conjugate
end PlatypusV2.M4HalfDamping
