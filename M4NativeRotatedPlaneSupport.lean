module
public import M4NativeFlatPlaneTerminal
public import M4NativeActiveSupportReflect
public import FourUseFlatEnvRotation
public import FourUseNativePlaneEnv

@[expose] public section

namespace PlatypusV2.M4HalfDamping
open Matrix
open PlatypusV2.M4FiniteDesignPhase PlatypusV2.FourUse
open scoped BigOperators MatrixOrder ComplexOrder

private theorem sampleVector_has_nonzero (x : PhysicalSample) :
    ∃ a : Fin 3, sampleVector x a ≠ 0 := by
  by_contra! h
  have hc : (∑ a : Fin 3, Complex.normSq (sampleVector x a)) = 1 :=
    projectiveVector_unit _ _ _ _
  simp [h] at hc

theorem native_sample_normal_row_kills {k : ℕ} (j : Fin k)
    (A : Finset (Fin k)) (hj : j∈A) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ)
    (x : PhysicalSample) (h : nativePosteriorTest A σ j x) (u v : ActiveWords A) :
    (∑ a : Fin 3, star (sampleVector x a) * σ (Function.update u ⟨j,hj⟩ a) v) = 0 := by
  obtain ⟨b,hb⟩ := sampleVector_has_nonzero x
  let w := Function.update u ⟨j,hj⟩ b
  have H := native_support_implies_active_left_zero j A hj σ x h w v
  simp only [sampleProjector,Matrix.vecMulVec_apply,Pi.star_apply,w,Function.update_self,
    Function.update_idem] at H
  simp_rw [mul_assoc] at H
  rw [← Finset.mul_sum] at H
  exact (mul_eq_zero.mp H).resolve_left hb

private def splitAt' {D : Type*} [DecidableEq D] (i : D) :
    (D → Fin 3) ≃ Fin 3 × ({j : D // j≠i} → Fin 3) where
  toFun u := (u i, fun j => u j)
  invFun p j := if h : j=i then p.1 else p.2 ⟨j,h⟩
  left_inv u := by funext j; by_cases h : j=i <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext j
      simp [j.property]

/-- On a native entangled active block, exactly contracting the sampled
normal at any one site forces the entire corresponding rotated row to
zero. No assumptions on the other tensor directions. -/
theorem active_product_sample_normal_row_zero {k : ℕ} (A : Finset (Fin k))
    (i : Fin k) (hi : i∈A) (x : PhysicalSample)
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ)
    (h : nativePosteriorTest A σ i x)
    (L : {j : Fin k // j∈A} → Fin 3 → ℂ)
    (hL : ∀ a, L ⟨i,hi⟩ a = star (sampleVector x a)) (v : ActiveWords A) :
    (∑ u : ActiveWords A, (∏ j, L j (u j)) * σ u v) = 0 := by
  classical
  let j : {j : Fin k // j∈A} := ⟨i,hi⟩
  let E := splitAt' j
  let f (u : ActiveWords A) := (∏ j, L j (u j)) * σ u v
  change (∑ u, f u) = 0
  rw [← Equiv.sum_comp E.symm f, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r _
  let u₀ := E.symm (0,r)
  have hU (a : Fin 3) : E.symm (a,r) = Function.update u₀ j a := by
    funext t
    by_cases ht : t=j
    · subst t; simp [E,splitAt']
    · simp [E,splitAt',ht,u₀]
  have hTerm (a : Fin 3) :
      f (E.symm (a,r)) = (∏ t ∈ Finset.univ.erase j, L t (u₀ t)) *
        (star (sampleVector x a) * σ (Function.update u₀ j a) v) := by
    unfold f
    rw [hU, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, hL]
    have hRest :
        (∏ t ∈ Finset.univ.erase j, L t (Function.update u₀ j a t)) =
          ∏ t ∈ Finset.univ.erase j, L t (u₀ t) := by
      apply Finset.prod_congr rfl
      intro t ht
      rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
    rw [hRest]
    ring
  change (∑ a : Fin 3, f (E.symm (a,r))) = 0
  rw [Finset.sum_congr rfl (fun a _ => hTerm a), ← Finset.mul_sum]
  rw [native_sample_normal_row_kills i A hi σ x h u₀ v, mul_zero]

#print axioms native_sample_normal_row_kills
#print axioms active_product_sample_normal_row_zero


private noncomputable def nativeSectorInjection {k : ℕ} (A : Finset (Fin k)) :
    Matrix (InputWords k) (ActiveWords A) ℂ :=
  fun u a => if sectorWord A a=u then 1 else 0

private theorem nativeSectorInjection_embed {k : ℕ} (A : Finset (Fin k))
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    embedSector A σ = nativeSectorInjection A * σ * (nativeSectorInjection A)ᴴ := by
  classical
  let E := nativeSectorInjection A
  ext u v
  have hAdj (a : ActiveWords A) (v : InputWords k) :
      Eᴴ a v = if sectorWord A a = v then 1 else 0 := by
    change star (if sectorWord A a = v then (1:ℂ) else 0) = _
    split <;> simp
  change _ = (E * σ * Eᴴ) u v
  simp only [embedSector, Fintype.sum_prod_type, Matrix.mul_apply (M := E * σ),
      Matrix.mul_apply (M := E), hAdj]
  simp_rw [E,nativeSectorInjection, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  by_cases h : sectorWord A a'=u <;> by_cases h' : sectorWord A a=v <;> simp [h,h']

private theorem m4InputEquiv_symm_zero : m4NativeInputEquiv.symm (0 : Fin 4) = none := rfl
private theorem m4InputEquiv_symm_succ (t : Fin 3) :
    m4NativeInputEquiv.symm t.succ = some t := by
  exact m4NativeInputEquiv.symm_apply_apply (some t)
    
noncomputable def rotatedSectorEmbedding {k : ℕ} (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ)
    (A : Finset (Fin k)) : Matrix (InputWords k) (ActiveWords A) ℂ :=
  fun u a => nativeFlatInputProduct U u (sectorWord A a)

private theorem rotatedSectorEmbedding_factor {k : ℕ} (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ)
    (A : Finset (Fin k)) :
    rotatedSectorEmbedding U A = nativeFlatInputProduct U * nativeSectorInjection A := by
  classical
  ext u a
  simp [rotatedSectorEmbedding, Matrix.mul_apply,nativeSectorInjection,mul_ite]

theorem rotated_sector_exact {k : ℕ} (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ)
    (A : Finset (Fin k)) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    nativeFlatInputProduct U * embedSector A σ * (nativeFlatInputProduct U)ᴴ =
      rotatedSectorEmbedding U A * σ * (rotatedSectorEmbedding U A)ᴴ := by
  rw [nativeSectorInjection_embed, rotatedSectorEmbedding_factor, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem rotated_mixture_exact {k : ℕ} (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ)
    (s : NativePlaneState k) :
    nativeFlatInputProduct U * sectorMixture s.mass s.σ * (nativeFlatInputProduct U)ᴴ =
      ∑ A, s.mass A • (rotatedSectorEmbedding U A * s.σ A * (rotatedSectorEmbedding U A)ᴴ) := by
  unfold sectorMixture
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, rotated_sector_exact]

theorem rotatedSectorEmbedding_mask_zero {k : ℕ}
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) (A : Finset (Fin k))
    (u : InputWords k) (a : ActiveWords A) (h : activeMask u≠A) :
    rotatedSectorEmbedding U A u a = 0 := by
  classical
  have H : ∃ i : Fin k, (i∈activeMask u ∧ i∉A) ∨ (i∉activeMask u ∧ i∈A) := by
    by_contra! HH
    apply h
    ext i
    exact ⟨(HH i).1, fun ha => by_contra (fun hn => (HH i).2 hn ha)⟩
  obtain ⟨i,hi⟩ := H
  unfold rotatedSectorEmbedding nativeFlatInputProduct
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hi with ⟨hu,ha⟩ | ⟨hu,ha⟩
  · have hn : u i≠0 := by simpa only [activeMask,Finset.mem_filter, Finset.mem_univ,true_and] using hu
    have hs : m4NativeInputEquiv.symm (u i) = some ((u i).pred hn) := by
      have hx := m4NativeInputEquiv.symm_apply_apply (some ((u i).pred hn))
      change m4NativeInputEquiv.symm ((u i).pred hn).succ = _ at hx
      simpa only [Fin.succ_pred] using hx
    rw [hs]
    simp [sectorWord,ha, m4InputEquiv_symm_zero,flatInputChange]
  · have hz : u i=0 := by
      change ¬ i ∈ (Finset.univ.filter (fun x => u x≠0)) at hu
      simpa using hu
    simp [sectorWord,ha,hz,m4InputEquiv_symm_zero,m4InputEquiv_symm_succ,flatInputChange]

theorem rotatedSectorEmbedding_on_mask {k : ℕ}
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) (A : Finset (Fin k))
    (u a : ActiveWords A) :
    rotatedSectorEmbedding U A (sectorWord A u) a = ∏ i, U i.val (u i) (a i) := by
  unfold rotatedSectorEmbedding nativeFlatInputProduct
  rw [← Finset.prod_filter_of_ne (p := fun i => i∈A)]
  · rw [Finset.prod_subtype _ (fun i => Finset.mem_filter_univ i)]
    apply Finset.prod_congr rfl
    intro i _
    simp [sectorWord,i.property,m4InputEquiv_symm_succ,flatInputChange]
  · intro i _ hn
    by_contra hi
    apply hn
    have h1 : sectorWord A u i = 0 := dite_eq_right hi
    have h2 : sectorWord A a i = 0 := dite_eq_right hi
    rw [h1,h2]
    rfl

theorem canonical_input_word_range_iff {k : ℕ} (u : InputWords k) :
    u ∈ Set.range (@m4CanonicalInputWord k) ↔ ∀ i, u i≠3 := by
  constructor
  · rintro ⟨x,rfl⟩ i
    have h : ∀ a : Unit ⊕ Bool, m4CanonicalPlaneInput a ≠ 3 := by decide
    exact h (x i)
  · intro h
    have H : ∀ a : Fin 4, a≠3 → ∃ x : Unit ⊕ Bool, m4CanonicalPlaneInput x=a := by decide
    choose F hF using (fun i => H (u i) (h i))
    exact ⟨F,funext hF⟩

/-- Exact row support of a positive-mass rotated active sector in the
canonical plane. Zero-weight sectors need not be supported. -/
theorem rotated_sector_row_zero_outside_canonical {k : ℕ}
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) (C : Fin k → PhysicalSample)
    (hU : ∀ i a, U i 2 a = star (sampleVector (C i) a))
    (A : Finset (Fin k)) (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ)
    (hS : ∀ i, i∈A → nativePosteriorTest A σ i (C i))
    (u : InputWords k) (hu : u ∉ Set.range (@m4CanonicalInputWord k))
    (v : ActiveWords A) : (rotatedSectorEmbedding U A * σ) u v=0 := by
  classical
  by_cases H : activeMask u=A
  · have hn : ∃ i, u i=3 := by
      by_contra! h
      exact hu ((canonical_input_word_range_iff u).mpr h)
    obtain ⟨i,hi⟩ := hn
    have ha : i∈A := H ▸ (by simp [activeMask,hi])
    let w := sectorIndex A u H
    have hw : sectorWord A w = u := sectorWord_sectorIndex A u H
    have hl : w ⟨i,ha⟩=2 := by
      have hh := congrFun hw i
      rw [hi] at hh
      have hh' : (w ⟨i,ha⟩).succ = (3 : Fin 4) := by
        simpa only [sectorWord,ha,dite_true] using hh
      apply Fin.ext
      have hv := congrArg Fin.val hh'
      norm_num at hv ⊢
      omega
    rw [← hw, Matrix.mul_apply]
    simp_rw [rotatedSectorEmbedding_on_mask]
    exact active_product_sample_normal_row_zero A i ha (C i) σ (hS i ha)
      (fun j => U j.val (w j)) (fun a => by rw [hl,hU]) v
  · simp only [Matrix.mul_apply, rotatedSectorEmbedding_mask_zero U A u _ H,
      zero_mul, Finset.sum_const_zero]

theorem rotated_native_mixture_zero_outside_canonical {k : ℕ}
    (s : NativePlaneState k) (C : Fin k → PhysicalSample) (hC : s.tracks Finset.univ C)
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ)
    (hU : ∀ i a, U i 2 a = star (sampleVector (C i) a))
    (u v : InputWords k) (h : u ∉ Set.range (@m4CanonicalInputWord k) ∨
      v ∉ Set.range (@m4CanonicalInputWord k)) :
    (nativeFlatInputProduct U * sectorMixture s.mass s.σ * (nativeFlatInputProduct U)ᴴ) u v = 0 := by
  rw [rotated_mixture_exact, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro A _
  by_cases hm : s.mass A=0
  · simp [hm]
  · let R := rotatedSectorEmbedding U A
    let M := R * s.σ A * Rᴴ
    have hP : M.PosSemidef := (s.σ_psd A).mul_mul_conjTranspose_same R
    have hrow (a b : InputWords k) (ha : a ∉ Set.range (@m4CanonicalInputWord k)) : M a b=0 := by
      have H := rotated_sector_row_zero_outside_canonical U C hU A (s.σ A)
        (fun i hi => hC A (lt_of_le_of_ne (s.mass_nonneg A) (Ne.symm hm)) i (Finset.mem_univ i) hi) a ha
      simp [M,Matrix.mul_apply (M:=R*s.σ A),R,H]
    change (s.mass A • M) u v=0
    rw [Matrix.smul_apply]
    rcases h with hu | hv
    · rw [hrow u v hu, smul_zero]
    · have hr := congrArg (fun X : Matrix (InputWords k) _ ℂ => X u v) hP.isHermitian.eq
      simp only [Matrix.conjTranspose_apply, hrow v u hv, star_zero] at hr
      rw [← hr, smul_zero]

#print axioms rotated_mixture_exact
#print axioms rotatedSectorEmbedding_mask_zero
#print axioms rotatedSectorEmbedding_on_mask
#print axioms rotated_native_mixture_zero_outside_canonical

end PlatypusV2.M4HalfDamping
