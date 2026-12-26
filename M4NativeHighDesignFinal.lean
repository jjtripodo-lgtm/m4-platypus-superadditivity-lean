module
public import M4NativeCalibratedBranch
public import FourUseNativeAllUseFinal
public import PlatypusV2.M4HighDesignCost

@[expose] public section

/-! Literal filtered-Gram coordinate transport for the calibrated native
branch. No positivity requirement on the likelihood-zero branches. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Kronecker
open PlatypusV2.M4Logdet PlatypusV2.M4FiniteDesignPhase PlatypusV2.M4ProjectiveEffectLaw

set_option maxHeartbeats 350000 in
private theorem filterGram_rotation {D C : Type*} [Fintype D] [Fintype C] [DecidableEq D]
    (V B K K₀ : Matrix D D ℂ) (G G₀ : Matrix D C ℂ)
    (hB : V*B*Vᴴ=B) (hG : G₀*G₀ᴴ=V*(G*Gᴴ)*Vᴴ)
    (hK : K₀*V=V*K) :
    filteredGram B K₀ G₀ = V*filteredGram B K G*Vᴴ := by
  have hAd : Vᴴ*K₀ᴴ=Kᴴ*Vᴴ := by rw [← Matrix.conjTranspose_mul, hK, Matrix.conjTranspose_mul]
  have hOne (F : Matrix D D ℂ) (W : Matrix D C ℂ) :
      (F*W)*(F*W)ᴴ = F*(W*Wᴴ)*Fᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have H : K₀*(G₀*G₀ᴴ)*K₀ᴴ = V*(K*(G*Gᴴ)*Kᴴ)*Vᴴ := calc
    K₀*(G₀*G₀ᴴ)*K₀ᴴ = K₀*(V*(G*Gᴴ)*Vᴴ)*K₀ᴴ := by rw [hG]
    _ = (K₀*V)*(G*Gᴴ)*(Vᴴ*K₀ᴴ) := by simp only [Matrix.mul_assoc]
    _ = (V*K)*(G*Gᴴ)*(Kᴴ*Vᴴ) := by rw [hK,hAd]
    _ = _ := by simp only [Matrix.mul_assoc]
  calc
    filteredGram B K₀ G₀ = B+(K₀*(G₀*G₀ᴴ)*K₀ᴴ) := congrArg
      (fun X : Matrix D D ℂ => B+X) (hOne K₀ G₀)
    _ = V*B*Vᴴ+V*(K*(G*Gᴴ)*Kᴴ)*Vᴴ := by rw [hB,H]
    _ = V*filteredGram B K G*Vᴴ := by
      rw [filteredGram,hOne K G,Matrix.mul_add,Matrix.add_mul]

private theorem sqrt_conjugation {D : Type*} [Fintype D] [DecidableEq D]
    (V L : Matrix D D ℂ) (hV : Vᴴ*V=1) (hL : L.PosSemidef) :
    CFC.sqrt (V*L*Vᴴ)=V*CFC.sqrt L*Vᴴ := by
  apply CFC.sqrt_unique _ ((CFC.sqrt_nonneg L).posSemidef.mul_mul_conjTranspose_same V).nonneg
  calc
    _ = V*(CFC.sqrt L*CFC.sqrt L)*Vᴴ := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
    _ = _ := by rw [CFC.sqrt_mul_sqrt_self L hL.nonneg]

private theorem kron_site_right_gram {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : Uᴴ*U=1) :
    (U ⊗ₖ (1 : Matrix d d ℂ))ᴴ * (U ⊗ₖ (1 : Matrix d d ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    hU,Matrix.one_mul,Matrix.one_kronecker_one]

set_option maxHeartbeats 1200000 in
/-- The actual canonical rotated successor output is unitarily conjugate to
the arbitrary-effect normalized native filtered Gram. -/
theorem native_calibrated_branch_matrix {k : ℕ} (s : NativePlaneState k) (j : Fin k)
    (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U*Uᴴ=1) (hU' : Uᴴ*U=1)
    (v : Fin 3 → ℂ) (hv : (∑ a, Complex.normSq (v a))=1)
    (hvU : ∀ a, U 2 a=star (v a)) (ha : s.active j≠0) (ht : 0<nativePlaneLikelihood s j v) :
    let V := U ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)
    let B := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ inactiveSiteReference j s.mass s.σ
    let G := nativeSitePacked j s.mass s.σ
    let K := CFC.sqrt ((nativePlaneLikelihood s j v)⁻¹ •
      (planeEffect v ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ)))
    let z := nativeCalibratedBranch s j U hU hU'
    nativeSiteEnvironment j z.mass z.σ = V * filteredGram B K G * Vᴴ := by
  dsimp only
  let r := nativeCalibratedState s j U hU hU'
  let I : Matrix (OtherWords j) (OtherWords j) ℂ := 1
  let V := U ⊗ₖ I
  let B := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ inactiveSiteReference j s.mass s.σ
  let G := nativeSitePacked j s.mass s.σ
  let G₀ := nativeSitePacked j s.mass r.σ
  let t := nativePlaneLikelihood s j v
  let L := t⁻¹ • (planeEffect v ⊗ₖ I)
  let L₀ := t⁻¹ • nativeSiteEffect j (0,0,0,0)
  let K := CFC.sqrt L
  let K₀ := CFC.sqrt L₀
  have hrt : r.t j (0,0,0,0)=t := nativeCalibratedState_tick s j U hU hU' v hvU
  have hs : nativeCalibratedBranch s j U hU hU' = r.advance j (0,0,0,0) := ite_eq_right ha
  have hp : r.active j≠0 ∧ 0<r.t j (0,0,0,0) := ⟨ha,hrt.symm ▸ ht⟩
  have en := native_site_whole_posterior_eq_filter j s.mass s.mass_nonneg r.σ r.σ_psd
    (0,0,0,0) t ht
  have hRef : inactiveSiteReference j s.mass r.σ = inactiveSiteReference j s.mass s.σ := by
    unfold inactiveSiteReference
    apply Finset.sum_congr rfl
    intro A _
    by_cases hm : j∈A
    · simp [hm]
    · simp [hm,r,nativeCalibratedState,nativeOneSiteRotate]
  rw [hRef] at en
  change _ = filteredGram B K₀ G₀ at en
  have heq : nativeSiteEnvironment j (nativeCalibratedBranch s j U hU hU').mass
      (nativeCalibratedBranch s j U hU hU').σ = filteredGram B K₀ G₀ := by
    rw [hs]
    unfold NativePlaneState.advance
    rw [dite_eq_left hp]
    change nativeSiteEnvironment j (nativeSiteNextMass j s.mass r.σ (0,0,0,0) (r.t j (0,0,0,0)))
      (nativeSiteNextBlocks j r.σ (0,0,0,0)) = _
    rw [hrt]
    exact en
  rw [heq]
  change _ = V*filteredGram B K G*Vᴴ
  apply filterGram_rotation
  · dsimp only [V,B]
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one,hU]
  · have heq (A : Finset (Fin k)) : 0 ≤ (if j∈A then s.mass A else 0) := by
      split
      · exact s.mass_nonneg A
      · exact le_rfl
    unfold G G₀ nativeSitePacked
    rw [packedSector_gram_sum _ heq,packedSector_gram_sum _ heq,Matrix.mul_sum,Matrix.sum_mul]
    simp_rw [nativeSectorColumns_gram j _ _ (r.σ_psd _),nativeSectorColumns_gram j _ _ (s.σ_psd _)]
    apply Finset.sum_congr rfl
    intro A _
    change _ • nativeSectorReindexed j A (nativeOneSiteRotate s.σ j U A) = _
    rw [native_one_site_rotation_exact s.σ j U hU A,Matrix.mul_smul,Matrix.smul_mul]
  · have hV : Vᴴ*V=1 := kron_site_right_gram U hU'
    have hVp : V*Vᴴ=1 := by
      dsimp only [V]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hU, Matrix.mul_one, Matrix.one_kronecker_one]
    have hL : L.PosSemidef :=
      ((planeEffect_psd v hv).kronecker Matrix.PosSemidef.one).smul (inv_nonneg.mpr ht.le)
    have he : Vᴴ*L₀*V=L := by
      dsimp only [V,L,L₀,nativeSiteEffect]
      rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul,
        canonical_effect_pullback U hU hU' v hvU]
    have he' : V*L*Vᴴ=L₀ := by
      rw [← he]
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc V Vᴴ,hVp,Matrix.one_mul,Matrix.mul_one]
    change CFC.sqrt L₀*V=V*CFC.sqrt L
    rw [← he',sqrt_conjugation V L hV hL,Matrix.mul_assoc,hV,Matrix.mul_one]

#print axioms native_calibrated_branch_matrix

end PlatypusV2.M4HalfDamping


namespace PlatypusV2.M4HalfDamping
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Kronecker
open PlatypusV2.M4Logdet PlatypusV2.M4FiniteDesignPhase PlatypusV2.M4ProjectiveEffectLaw

private noncomputable def resetLinear {k : ℕ} (m : Finset (Fin k) → ℝ) : ℝ :=
  ∑ A, m A*((numResets A : ℝ)*Real.log 3)

private theorem value_eq_env {k : ℕ} (s : NativePlaneState k)
    (j : Fin k) (hp : (nativeSiteEnvironment j s.mass s.σ).PosSemidef) :
    s.value =
      M4Likelihood.H s.mass + resetLinear s.mass -
        spectralEntropy (nativeSiteEnvironment j s.mass s.σ) hp := by
  have hMix : (sectorMixture s.mass s.σ).PosSemidef := by
    unfold sectorMixture
    exact (Finset.sum_nonneg (fun A _ =>
      ((embedSector_psd A _ (s.σ_psd A)).smul (s.mass_nonneg A)).nonneg)).posSemidef
  have hNat := native_environment_psd _ hMix
  unfold NativePlaneState.value nativeSectorObjective resetLinear
  have E := physicalEntropy_reindex (splitSite j) _ hNat hp
  change spectralEntropy (nativeSiteEnvironment j s.mass s.σ) hp = _ at E
  rw [E]

private theorem entropy_conjugate {D : Type*} [Fintype D] [DecidableEq D]
    (X V Y : Matrix D D ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hV : Vᴴ*V=1) (hY' : Y=V*X*Vᴴ) :
    spectralEntropy Y hY = spectralEntropy X hX := by
  have E (M : Matrix D D ℂ) (hM : M.PosSemidef) :
      spectralEntropy M hM = (M.charpoly.roots.map (fun z => Real.negMulLog z.re)).sum := by
    rw [hM.isHermitian.roots_charpoly_eq_eigenvalues]
    simp only [spectralEntropy, Finset.sum, Multiset.map_map, Function.comp_def]
    rfl
  rw [E,E,hY',Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,hV, Matrix.one_mul]

private theorem nativeCalibratedBranch_mass {k : ℕ} (s : NativePlaneState k) (j : Fin k)
    (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U*Uᴴ=1) (hU' : Uᴴ*U=1)
    (v : Fin 3 → ℂ) (hrow : ∀ a, U 2 a=star (v a))
    (ha : s.active j≠0) (ht : 0<nativePlaneLikelihood s j v) (A : Finset (Fin k)) :
    (nativeCalibratedBranch s j U hU hU').mass A =
      s.mass A*(if j∈A then activeTrace (nativeSectorColumns j A (s.σ A))
        (planeEffect v ⊗ₖ (1 : Matrix (OtherWords j) (OtherWords j) ℂ))
        else nativePlaneLikelihood s j v) / nativePlaneLikelihood s j v := by
  let r := nativeCalibratedState s j U hU hU'
  have ht' : r.t j (0,0,0,0)=nativePlaneLikelihood s j v :=
    nativeCalibratedState_tick s j U hU hU' v hrow
  have hS : nativeCalibratedBranch s j U hU hU' = r.advance j (0,0,0,0) := ite_eq_right ha
  rw [hS]
  unfold NativePlaneState.advance
  rw [dite_eq_left (show r.active j≠0 ∧ 0<r.t j (0,0,0,0) from ⟨ha,ht'.symm ▸ ht⟩)]
  change nativeSiteNextMass j s.mass (nativeOneSiteRotate s.σ j U) (0,0,0,0) (r.t j (0,0,0,0)) A=_
  rw [ht']
  unfold nativeSiteNextMass
  rw [nativeSiteZ_rotate_to_canonical s.σ j U hU hU' v hrow A (s.σ_psd A)]

noncomputable def nativeLawProbability {k : ℕ} (s : NativePlaneState k) (j : Fin k)
    (v : Fin 3 → ℂ) (w : ℝ) : ℝ :=
  if s.active j=0 then w else w*nativePlaneLikelihood s j v

set_option maxHeartbeats 1600000 in
theorem native_actual_upper_step_law {k : ℕ} {I : Type} [Fintype I]
    (s : NativePlaneState k) (j : Fin k) (v : I → Fin 3 → ℂ) (w : I → ℝ)
    (hv : ∀ x, (∑ a, Complex.normSq (v x a))=1)
    (hw : ∀ x, 0≤w x) (hw1 : ∑ x, w x=1)
    (hE1 : (∑ x, w x • planeEffect (v x)) = 1)
    (δ : ℝ) (hPure : ∀ ψ : Fin 3 → ℂ, sliceMass ψ=1 →
      (∑ x, w x * M4FiniteDesign.phi (quad (planeEffect (v x)) ψ)) ≤ δ)
    (U : I → Matrix (Fin 3) (Fin 3) ℂ) (hU : ∀ x, U x*(U x)ᴴ=1)
    (hU' : ∀ x, (U x)ᴴ*U x=1) (hrow : ∀ x a, U x 2 a=star (v x a)) :
    let p (x : I) := nativeLawProbability s j (v x) (w x)
    let z (x : I) := nativeCalibratedBranch s j (U x) (hU x) (hU' x)
    (∀ x, 0≤p x) ∧ (∑ x,p x)=1 ∧
    (∀ A, (∑ x,p x*(z x).mass A)=s.mass A) ∧
    s.value ≤ s.active j*δ + ∑ x,p x*(z x).value := by
  by_cases ha0 : s.active j=0
  · simp only [nativeLawProbability,nativeCalibratedBranch,ha0,ite_true,hw,hw1,
      zero_mul,zero_add,true_and]
    simp_rw [← Finset.sum_mul,hw1,one_mul]
    exact ⟨fun _ => trivial,fun _ => trivial,le_rfl⟩
  · let t (x : I) := nativePlaneLikelihood s j (v x)
    let p (x : I) := nativeLawProbability s j (v x) (w x)
    let z (x : I) := nativeCalibratedBranch s j (U x) (hU x) (hU' x)
    let A : Finset (Finset (Fin k)) := Finset.univ.filter (fun A => j∈A)
    let a := s.active j
    let D : Matrix (OtherWords j) (OtherWords j) ℂ := 1
    let W (A : Finset (Fin k)) := nativeSectorColumns j A (s.σ A)
    let G := nativeSitePacked j s.mass s.σ
    let T := inactiveSiteReference j s.mass s.σ
    let B := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ T
    let hT := inactiveSiteReference_psd j s.mass s.mass_nonneg s.σ s.σ_psd
    let hB : B.PosSemidef := Matrix.PosSemidef.one.kronecker hT
    let L (x : I) := planeEffect (v x) ⊗ₖ D
    let m (x : I) (S : Finset (Fin k)) :=
      s.mass S*(if j∈S then activeTrace (W S) (L x) else t x)/t x
    have ha : 0<a := lt_of_le_of_ne (s.active_nonneg j) (Ne.symm ha0)
    have H := arbitrary_effect_one_site_step w (fun x => planeEffect (v x)) δ hw hw1
      (fun x => planeEffect_psd (v x) (hv x)) hE1 hPure T hT A s.mass W
      s.mass_nonneg s.mass_total
      (fun S _ => nativeSectorColumns_activeTrace_one j S _ (s.σ_psd S) (s.σ_trace S)) ha
    have hA (S : Finset (Fin k)) : S∈A ↔ j∈S := by simp [A]
    simp_rw [hA] at H
    have hpEq (x : I) : p x = w x*t x := ite_eq_right ha0
    change (∀ x, 0≤w x*t x) ∧ (∑ x,w x*t x)=1 ∧ (∀ S, (∑ x,w x*t x*m x S)=s.mass S) ∧
      M4Likelihood.H s.mass - filteredEntropy B 1 G hB ≤ a*δ +
        ∑ x,w x*t x*(M4Likelihood.H (m x) - effectEntropy B G hB ((t x)⁻¹ • L x)) at H
    simp_rw [← hpEq] at H
    obtain ⟨hp,hp1,hMart,H⟩ := H
    have ht (x : I) (h : 0<p x) : 0<t x := by
      rw [hpEq] at h
      exact lt_of_not_ge (fun ht => (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (hw x) ht)) h)
    have hMass (x : I) (hx : 0<p x) : (z x).mass = m x :=
      funext (nativeCalibratedBranch_mass s j (U x) (hU x) (hU' x) (v x) (hrow x) ha0 (ht x hx))
    have hM' (S : Finset (Fin k)) (x : I) : p x*(z x).mass S=p x*m x S := by
      by_cases h0 : p x=0
      · simp [h0]
      · rw [hMass x (lt_of_le_of_ne (hp x) (Ne.symm h0))]
    have hMart' (S : Finset (Fin k)) : (∑ x,p x*(z x).mass S)=s.mass S := by
      simp_rw [hM']
      exact hMart S
    refine ⟨hp,hp1,hMart',?_⟩
    have hEnv : nativeSiteEnvironment j s.mass s.σ = filteredGram B 1 G := by
      have H' := native_site_gram_identification j s.mass s.mass_nonneg s.σ s.σ_psd
      change nativeSiteEnvironment j s.mass s.σ = B + G*Gᴴ at H'
      unfold filteredGram
      rw [Matrix.one_mul]
      exact H'
    have hOrig : s.value = M4Likelihood.H s.mass + resetLinear s.mass - filteredEntropy B 1 G hB := by
      have hP : (nativeSiteEnvironment j s.mass s.σ).PosSemidef :=
        hEnv.symm ▸ filteredGram_psd B 1 G hB
      rw [value_eq_env s j hP]
      have EE {X Y : Matrix (Fin 3 × OtherWords j) _ ℂ}
          (hX : X.PosSemidef) (hY : Y.PosSemidef) (eq : X=Y) :
          spectralEntropy X hX=spectralEntropy Y hY := by subst Y; rfl
      rw [EE hP (filteredGram_psd B 1 G hB) hEnv]
      rfl
    have hlin : (∑ x,p x*resetLinear (z x).mass)=resetLinear s.mass := by
      unfold resetLinear
      simp_rw [Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,hMart']
    have hBranch (x : I) (hx : 0<p x) :
        (z x).value = M4Likelihood.H (m x) + resetLinear (z x).mass -
          effectEntropy B G hB ((t x)⁻¹ • L x) := by
      let V := U x ⊗ₖ D
      let K := CFC.sqrt ((t x)⁻¹ • L x)
      let Y := nativeSiteEnvironment j (z x).mass (z x).σ
      let X := filteredGram B K G
      have hXY : Y=V*X*Vᴴ := native_calibrated_branch_matrix s j (U x) (hU x) (hU' x)
        (v x) (hv x) (hrow x) ha0 (ht x hx)
      have hX : X.PosSemidef := filteredGram_psd B K G hB
      have hY : Y.PosSemidef := hXY.symm ▸ hX.mul_mul_conjTranspose_same V
      have hV : Vᴴ*V=1 := by
        dsimp only [V,D]
        rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
          hU',Matrix.one_mul,Matrix.one_kronecker_one]
      rw [value_eq_env (z x) j hY, entropy_conjugate X V Y hX hY hV hXY]
      have hh := congrArg M4Likelihood.H (hMass x hx)
      rw [hh]
      rfl
    have hAdd : (∑ x,p x*(z x).value) =
        (∑ x,p x*(M4Likelihood.H (m x) - effectEntropy B G hB ((t x)⁻¹ • L x))) +
          ∑ x,p x*resetLinear (z x).mass := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h0 : p x=0
      · simp [h0]
      · rw [hBranch x (lt_of_le_of_ne (hp x) (Ne.symm h0))]
        ring
    change s.value ≤ a*δ + ∑ x,p x*(z x).value
    rw [hAdd,hlin,hOrig]
    linarith only [H]

#print axioms native_actual_upper_step_law
end PlatypusV2.M4HalfDamping


namespace PlatypusV2.M4HalfDamping
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Kronecker
open PlatypusV2.M4Logdet PlatypusV2.M4FiniteDesignPhase PlatypusV2.M4ProjectiveEffectLaw
open PlatypusV2.FourUse PlatypusV2.M4AlignedScalar

private noncomputable def retainedPotential {k : ℕ}
    (δ : ℝ) (s : NativePlaneState k) (done : Finset (Fin k)) : ℝ :=
  s.value + δ * ∑ i ∈ done, s.active i

private theorem choose_branch_of_mean {I : Type} [Fintype I]
    (p f : I → ℝ) (c : ℝ) (hp : ∀ x, 0≤p x) (h1 : ∑ x,p x=1)
    (hm : c≤∑ x,p x*f x) : ∃ x, 0<p x ∧ c≤f x := by
  have hPos : ∃ x, 0<p x := by
    by_contra! h
    have H : (∑ x,p x)≤0:=Finset.sum_nonpos (fun x _ => h x)
    linarith
  by_contra! h
  have H : (∑ x,p x*f x)<∑ x,p x*c := by
    apply Finset.sum_lt_sum
    · intro x _
      by_cases hx : 0<p x
      · exact mul_le_mul_of_nonneg_left (h x hx).le (hp x)
      · have h0 : p x=0 := le_antisymm (le_of_not_gt hx) (hp x)
        simp [h0]
    · obtain ⟨x,hx⟩ := hPos
      exact ⟨x,Finset.mem_univ _,mul_lt_mul_of_pos_left (h x hx) hx⟩
  rw [← Finset.sum_mul,h1,one_mul] at H
  exact (not_lt_of_ge hm) H

private theorem choose_rotation_for_normal (v : Fin 3 → ℂ) (hv : (∑ a, Complex.normSq (v a))=1) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ∀ a, U 2 a = star (v a) := by
  let z : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 v
  have hz : ‖z‖=1 := by
    rw [EuclideanSpace.norm_eq]
    simp_rw [← Complex.normSq_eq_norm_sq]
    change Real.sqrt (∑ a, Complex.normSq (v a))=1
    rw [hv, Real.sqrt_one]
  obtain ⟨V, h1, h2, hcol⟩ := unitary_with_chosen_column (I := Fin 3) (J := Fin 3)
    rfl 2 z hz
  refine ⟨Vᴴ, ?_, ?_, ?_⟩
  · simpa only [Matrix.conjTranspose_conjTranspose] using h1
  · simpa only [Matrix.conjTranspose_conjTranspose] using h2
  · intro a
    rw [Matrix.conjTranspose_apply, hcol]

private theorem choose_progress_branch {k : ℕ} {I : Type} [Fintype I]
    (s : NativePlaneState k) (done : Finset (Fin k)) (j : Fin k) (hj : j∉done)
    (hs : s.tracks done (fun _ => (0,0,0,0)))
    (v : I → Fin 3 → ℂ) (w : I → ℝ)
    (hv : ∀ x, (∑ a, Complex.normSq (v x a))=1)
    (hw : ∀ x, 0≤w x) (hw1 : ∑ x,w x=1)
    (hE1 : (∑ x,w x • planeEffect (v x))=1)
    (δ : ℝ) (hPure : ∀ ψ : Fin 3 → ℂ, sliceMass ψ=1 →
      (∑ x,w x*M4FiniteDesign.phi (quad (planeEffect (v x)) ψ)) ≤ δ) :
    ∃ r : NativePlaneState k, r.tracks (insert j done) (fun _ => (0,0,0,0)) ∧
      retainedPotential δ s done ≤ retainedPotential δ r (insert j done) := by
  choose U hU hU' hrow using fun x => choose_rotation_for_normal (v x) (hv x)
  let p (x : I) := nativeLawProbability s j (v x) (w x)
  let z (x : I) := nativeCalibratedBranch s j (U x) (hU x) (hU' x)
  have h := native_actual_upper_step_law s j v w hv hw hw1 hE1 δ hPure U hU hU' hrow
  change (∀ x, 0≤p x) ∧ (∑ x,p x)=1 ∧
    (∀ A, (∑ x,p x*(z x).mass A)=s.mass A) ∧
    s.value ≤ s.active j*δ + ∑ x,p x*(z x).value at h
  obtain ⟨hp,h1,hMart,hStep⟩ := h
  have hAct (i : Fin k) : (∑ x,p x*(z x).active i)=s.active i := by
    unfold NativePlaneState.active nativeSiteActiveMass
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hMart]
  have hDone : (∑ x,p x*∑ i ∈ insert j done, (z x).active i) =
      ∑ i ∈ insert j done, s.active i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => hAct i)
  have hMean : retainedPotential δ s done ≤
      ∑ x,p x*retainedPotential δ (z x) (insert j done) := by
    unfold retainedPotential
    simp_rw [mul_add, mul_left_comm (p _) δ]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hDone,Finset.sum_insert hj,mul_add]
    linarith only [hStep]
  obtain ⟨x,hpx,hx⟩ := choose_branch_of_mean p
    (fun x => retainedPotential δ (z x) (insert j done)) _ hp h1 hMean
  refine ⟨z x,nativeCalibratedBranch_tracks s j (U x) (hU x) (hU' x)
    (v x) (hrow x) done hj hs ?_,hx⟩
  intro ha
  change 0 < nativeLawProbability s j (v x) (w x) at hpx
  rw [nativeLawProbability,ite_eq_right ha] at hpx
  exact lt_of_not_ge (fun ht => (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (hw x) ht)) hpx)

private theorem choose_terminal {k : ℕ} {I : Type} [Fintype I]
    (v : I → Fin 3 → ℂ) (w : I → ℝ)
    (hv : ∀ x, (∑ a, Complex.normSq (v x a))=1)
    (hw : ∀ x, 0≤w x) (hw1 : ∑ x,w x=1)
    (hE1 : (∑ x,w x • planeEffect (v x))=1)
    (δ : ℝ) (hPure : ∀ ψ : Fin 3 → ℂ, sliceMass ψ=1 →
      (∑ x,w x*M4FiniteDesign.phi (quad (planeEffect (v x)) ψ)) ≤ δ)
    (sites : List (Fin k)) (s : NativePlaneState k) (done : Finset (Fin k))
    (hs : s.tracks done (fun _ => (0,0,0,0))) (hn : sites.Nodup)
    (hd : ∀ i∈sites, i∉done) (hc : ∀ i, i∈done ∨ i∈sites) :
    ∃ r : NativePlaneState k, r.hasAllPlanes ∧
      retainedPotential δ s done ≤ retainedPotential δ r Finset.univ := by
  induction sites generalizing s done with
  | nil =>
    have H : done=Finset.univ := by
      ext i
      have hi : i∈done := (hc i).resolve_right (List.not_mem_nil)
      simp [hi]
    subst done
    exact ⟨s,⟨fun _ => (0,0,0,0),hs⟩,le_rfl⟩
  | cons j js ih =>
    have hj := hd j List.mem_cons_self
    obtain ⟨t,ht,hUp⟩ := choose_progress_branch s done j hj hs v w hv hw hw1 hE1 δ hPure
    have hN := List.nodup_cons.mp hn
    obtain ⟨r,hR,hRUp⟩ := ih t (insert j done) ht hN.2 (by
      intro i hi
      rw [Finset.mem_insert]
      exact fun hh => hh.elim (fun h => hN.1 (h ▸ hi)) (hd i (List.mem_cons_of_mem _ hi))) (by
      intro i
      rcases hc i with hOld | hList
      · exact Or.inl (Finset.mem_insert_of_mem hOld)
      · rcases List.mem_cons.mp hList with hNew | hTail
        · exact Or.inl (Finset.mem_insert.mpr (Or.inl hNew))
        · exact Or.inr hTail)
    exact ⟨r,hR,hUp.trans hRUp⟩

/-- The literal physical M4 coherent information for every normalized
entangled input at every nonempty number of uses. -/
theorem actual_native_all_use_high_design_upper {k : ℕ} (hk : 0<k)
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace=1) :
    spectralEntropy (m4NativeReceiver ρ) (native_receiver_psd ρ hρ) -
      spectralEntropy (m4NativeEnvironment ρ) (native_environment_psd ρ hρ) <
        (k:ℝ)*(596588/1000000:ℝ)*Real.log 2 := by
  obtain ⟨I,fi,v,w,hv,hw,hw1,_,he,hc⟩ := exists_finite_plane_effect_law 511
  let _ := fi
  let s := nativeInitialPlaneState ρ hρ htr
  let δ := M4HighDesignCost.costTail 511
  have hp (ψ : Fin 3 → ℂ) (hψ : sliceMass ψ=1) :
      (∑ x,w x*M4FiniteDesign.phi (quad (planeEffect (v x)) ψ)) ≤ δ := hc ψ hψ
  obtain ⟨r,hr,hUp⟩ := choose_terminal v w hv hw hw1 he δ hp
    (Finset.univ.toList : List (Fin k)) s ∅ (by simp [NativePlaneState.tracks])
    (Finset.nodup_toList _) (by simp) (by simp)
  have ht := native_all_planes_terminal r hr
  have hOp : s.value ≤ ∑ i, (alignedValue (r.active i)+δ*r.active i) := by
    unfold retainedPotential at hUp
    simp only [Finset.sum_empty,mul_zero,add_zero] at hUp
    simpa only [Finset.sum_add_distrib,← Finset.mul_sum] using
      hUp.trans (add_le_add_left ht (δ * ∑ i, r.active i))
  let c := (596588/1000000:ℝ)*Real.log 2
  have hin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  have hStrict : (∑ i, (alignedValue (r.active i)+δ*r.active i)) < ∑ _ : Fin k,c :=
    Finset.sum_lt_sum_of_nonempty hin
      (fun i _ => M4HighDesignCost.aligned_plus_highCost_nats_lt ⟨r.active_nonneg i,r.active_le_one i⟩)
  have H := (native_actual_input_le_plane_initial ρ hρ htr).trans_lt (hOp.trans_lt hStrict)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,c,← mul_assoc] using H

#print axioms actual_native_all_use_high_design_upper
end PlatypusV2.M4HalfDamping
