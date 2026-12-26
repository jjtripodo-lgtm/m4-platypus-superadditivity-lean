module
public import M4NativeRotatedPlaneSupport

@[expose] public section

namespace PlatypusV2.M4HalfDamping
open Matrix PlanePhysicalFlags PlaneSectorDensity
open PlatypusV2.FourUse PlatypusV2.M4FiniteDesignPhase
open scoped BigOperators ComplexOrder MatrixOrder

theorem canonicalInputWord_injective {k : ℕ} : Function.Injective (@m4CanonicalInputWord k) := by
  have h : Function.Injective m4CanonicalPlaneInput := by decide
  intro a b hab
  funext i
  exact h (congrFun hab i)

theorem canonicalInputWord_mask {k : ℕ} (a : Inputs (PlaneP k)) :
    activeMask (m4CanonicalInputWord a) = MaskOfPlane (activity a) := by
  ext i
  change (i ∈ Finset.univ.filter (fun j => m4CanonicalPlaneInput (a j) ≠ 0)) ↔
    i ∈ Finset.univ.filter (fun j => active (a j))
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have h : ∀ q : Unit ⊕ Bool, m4CanonicalPlaneInput q ≠ 0 ↔ active q = true := by decide
  exact h (a i)

theorem canonicalInputWord_mask_encode {k : ℕ} (z : Fin k → Bool) (a : PlaneSector k z) :
    activeMask (m4CanonicalInputWord (encode z a)) = MaskOfPlane z := by
  rw [canonicalInputWord_mask,encode_activity]

theorem canonicalEncode_range {k : ℕ} (z : Fin k → Bool) (u : InputWords k) :
    u ∈ Set.range (m4CanonicalInputWord ∘ (encode (P:=PlaneP k) z)) ↔
      u ∈ Set.range (@m4CanonicalInputWord k) ∧ activeMask u=MaskOfPlane z := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨encode z a,rfl⟩,canonicalInputWord_mask_encode z a⟩
  · rintro ⟨⟨a,rfl⟩,ha⟩
    rw [canonicalInputWord_mask] at ha
    have H : activity a=z := (planeMaskIndex k).symm.injective ha
    let f : Fiber (PlaneP k) z := ⟨a,H⟩
    have he := congrArg Subtype.val ((sectorEquiv (P:=PlaneP k) z).apply_symm_apply f)
    exact ⟨(sectorEquiv z).symm f,congrArg m4CanonicalInputWord he⟩

theorem canonicalEncode_injective {k : ℕ} (z : Fin k → Bool) :
    Function.Injective (m4CanonicalInputWord ∘ (encode (P:=PlaneP k) z)) := by
  apply canonicalInputWord_injective.comp
  intro a b h
  exact (sectorEquiv z).injective (Subtype.ext h)

noncomputable def rotatedSectorBlock {k : ℕ} (s : NativePlaneState k)
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) (A : Finset (Fin k)) :
    Matrix (InputWords k) (InputWords k) ℂ :=
  rotatedSectorEmbedding U A * s.σ A * (rotatedSectorEmbedding U A)ᴴ

noncomputable def canonicalRotatedBlocks {k : ℕ} (s : NativePlaneState k)
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) (z : Fin k → Bool) :
    Matrix (PlaneSector k z) (PlaneSector k z) ℂ :=
  (rotatedSectorBlock s U (MaskOfPlane z)).submatrix
    (m4CanonicalInputWord ∘ encode z) (m4CanonicalInputWord ∘ encode z)

theorem rotatedSectorBlock_psd {k : ℕ} (s : NativePlaneState k)
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) (A : Finset (Fin k)) :
    (rotatedSectorBlock s U A).PosSemidef :=
  (s.σ_psd A).mul_mul_conjTranspose_same _

theorem canonicalRotatedBlocks_psd {k : ℕ} (s : NativePlaneState k)
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) (z : Fin k → Bool) :
    (canonicalRotatedBlocks s U z).PosSemidef :=
  (rotatedSectorBlock_psd s U _).submatrix _

theorem rotatedSectorBlock_zero_of_mask_mismatch {k : ℕ} (s : NativePlaneState k)
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) (A : Finset (Fin k)) (u v : InputWords k)
    (h : activeMask u≠A ∨ activeMask v≠A) :
    rotatedSectorBlock s U A u v=0 := by
  have hRow (a b : InputWords k) (ha : activeMask a≠A) : rotatedSectorBlock s U A a b=0 := by
    unfold rotatedSectorBlock
    simp only [Matrix.mul_apply]
    simp_rw [rotatedSectorEmbedding_mask_zero U A a _ ha,zero_mul,Finset.sum_const_zero]
    simp
  rcases h with h | h
  · exact hRow u v h
  · have H := congrArg (fun X : Matrix (InputWords k) _ ℂ => X u v)
      (rotatedSectorBlock_psd s U A).isHermitian.eq
    simpa only [Matrix.conjTranspose_apply, hRow v u h,star_zero] using H.symm

theorem rotatedSectorBlock_zero_outside_canonical {k : ℕ} (s : NativePlaneState k)
    (C : Fin k → PhysicalSample) (hC : s.tracks Finset.univ C)
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ)
    (hU : ∀ i a, U i 2 a = star (sampleVector (C i) a))
    (A : Finset (Fin k)) (hm : 0<s.mass A) (u v : InputWords k)
    (h : u ∉ Set.range (@m4CanonicalInputWord k) ∨ v ∉ Set.range (@m4CanonicalInputWord k)) :
    rotatedSectorBlock s U A u v=0 := by
  let R := rotatedSectorEmbedding U A
  have hrow (a b : InputWords k) (ha : a ∉ Set.range (@m4CanonicalInputWord k)) :
      rotatedSectorBlock s U A a b=0 := by
    have H := rotated_sector_row_zero_outside_canonical U C hU A (s.σ A)
      (fun i hi => hC A hm i (Finset.mem_univ i) hi) a ha
    unfold rotatedSectorBlock
    simp [Matrix.mul_apply (M:=R*s.σ A),R,H]
  rcases h with h | h
  · exact hrow u v h
  · have H := congrArg (fun X : Matrix (InputWords k) _ ℂ => X u v)
      (rotatedSectorBlock_psd s U A).isHermitian.eq
    simpa only [Matrix.conjTranspose_apply, hrow v u h,star_zero] using H.symm

theorem canonicalRotatedBlocks_hin {k : ℕ} (s : NativePlaneState k)
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ) (a b : Inputs (PlaneP k)) :
    (nativeFlatInputProduct U * sectorMixture s.mass s.σ * (nativeFlatInputProduct U)ᴴ)
      (m4CanonicalInputWord a) (m4CanonicalInputWord b) =
      planeInput (planeMassOf s) (canonicalRotatedBlocks s U) a b := by
  classical
  obtain ⟨⟨z,u⟩, rfl⟩ := (planeInputIndex k).surjective a
  obtain ⟨⟨w,v⟩, rfl⟩ := (planeInputIndex k).surjective b
  rw [rotated_mixture_exact]
  change (∑ A, s.mass A • rotatedSectorBlock s U A)
    (m4CanonicalInputWord (planeInputIndex k ⟨z,u⟩))
    (m4CanonicalInputWord (planeInputIndex k ⟨w,v⟩)) = _
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  by_cases h : z=w
  · subst w
    rw [Finset.sum_eq_single (MaskOfPlane z)]
    · have hh := congrArg (fun X : Matrix (PlaneSector k z) _ ℂ => X u v)
        (planeInput_restricted (planeMassOf s) (canonicalRotatedBlocks s U) z)
      change planeInput (planeMassOf s) (canonicalRotatedBlocks s U) (encode z u) (encode z v) = _ at hh
      simp only [planeInputIndex_apply]
      rw [hh]
      rfl
    · intro A _ hA
      rw [planeInputIndex_apply,planeInputIndex_apply,rotatedSectorBlock_zero_of_mask_mismatch]
      · simp
      · left
        rw [canonicalInputWord_mask_encode]
        exact Ne.symm hA
    · simp
  · unfold planeInput
    simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply,
      Matrix.blockDiagonal'_apply_ne _ u v h]
    apply Finset.sum_eq_zero
    intro A _
    rw [planeInputIndex_apply,planeInputIndex_apply,rotatedSectorBlock_zero_of_mask_mismatch]
    · simp
    · rw [canonicalInputWord_mask_encode,canonicalInputWord_mask_encode]
      by_cases hz : MaskOfPlane z=A
      · exact Or.inr (fun hw => h ((planeMaskIndex k).symm.injective (hz.trans hw.symm)))
      · exact Or.inl hz

/-- The trace on canonical coordinates equals the original full rotated
block trace, for each positive weight. A later one-line column Gram
calculation establishes the latter is one. -/
theorem canonicalRotatedBlocks_trace_eq_full {k : ℕ} (s : NativePlaneState k)
    (C : Fin k → PhysicalSample) (hC : s.tracks Finset.univ C)
    (U : Fin k → Matrix (Fin 3) (Fin 3) ℂ)
    (hU : ∀ i a, U i 2 a = star (sampleVector (C i) a))
    (z : Fin k → Bool) (hm : 0<planeMassOf s z) :
    (canonicalRotatedBlocks s U z).trace = (rotatedSectorBlock s U (MaskOfPlane z)).trace := by
  classical
  let R := rotatedSectorBlock s U (MaskOfPlane z)
  let e := m4CanonicalInputWord ∘ encode (P:=PlaneP k) z
  change (∑ i, R (e i) (e i)) = ∑ a, R a a
  have HS : (∑ a ∈ (Finset.univ.image e), R a a) = ∑ i, R (e i) (e i) :=
    Finset.sum_image (canonicalEncode_injective z).injOn
  rw [← HS]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro u _ hm'
  have he : u ∉ Set.range e := by
    rintro ⟨a,rfl⟩
    exact hm' (Finset.mem_image_of_mem e (Finset.mem_univ a))
  by_cases h : activeMask u=MaskOfPlane z
  · have H : u ∉ Set.range (@m4CanonicalInputWord k) := fun hr =>
      he ((canonicalEncode_range z u).mpr ⟨hr,h⟩)
    exact rotatedSectorBlock_zero_outside_canonical s C hC U hU _ hm u u (Or.inl H)
  · exact rotatedSectorBlock_zero_of_mask_mismatch s U _ u u (Or.inl h)

#print axioms canonicalInputWord_mask
#print axioms canonicalEncode_range
#print axioms canonicalRotatedBlocks_psd
#print axioms canonicalRotatedBlocks_hin
#print axioms canonicalRotatedBlocks_trace_eq_full
end PlatypusV2.M4HalfDamping
