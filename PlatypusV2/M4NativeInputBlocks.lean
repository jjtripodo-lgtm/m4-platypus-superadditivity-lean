module
public import PlatypusV2.M4NativeReceiver

@[expose] public section

/-! Exact input identification: every pinched matrix is the direct sum of
its actual activation blocks, with no coordinate or product-state assumption. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

theorem activeMask_sectorWord {k : ℕ} (A : Finset (Fin k)) (u : ActiveWords A) :
    activeMask (sectorWord A u) = A := by
  ext i
  by_cases hi : i∈A
  · simp [activeMask, sectorWord, hi, Fin.succ_ne_zero]
  · simp [activeMask, sectorWord, hi]

def sectorIndex {k : ℕ} (A : Finset (Fin k)) (u : InputWords k)
    (h : activeMask u=A) : ActiveWords A :=
  fun i => (u i).pred (by
    have hi : i.val ∈ activeMask u := h.symm ▸ i.property
    simpa only [activeMask, Finset.mem_filter, Finset.mem_univ, true_and] using hi)

theorem sectorWord_sectorIndex {k : ℕ} (A : Finset (Fin k)) (u : InputWords k)
    (h : activeMask u=A) : sectorWord A (sectorIndex A u h) = u := by
  funext i
  by_cases hi : i∈A
  · simp [sectorWord, sectorIndex, hi]
  · have hz : u i=0 := by
      by_contra hh
      have hi' : i ∈ activeMask u := by simp [activeMask,hh]
      exact hi (h ▸ hi')
    simp [sectorWord,hi,hz]

theorem sectorWord_injective {k : ℕ} (A : Finset (Fin k)) :
    Function.Injective (sectorWord A) := by
  intro u v h
  funext i
  have hh := congrFun h i.val
  simpa [sectorWord, i.property] using hh

def sectorWordEquiv {k : ℕ} (A : Finset (Fin k)) :
    ActiveWords A ≃ {u : InputWords k // activeMask u=A} where
  toFun u := ⟨sectorWord A u, activeMask_sectorWord A u⟩
  invFun u := sectorIndex A u.val u.property
  left_inv u := sectorWord_injective A (sectorWord_sectorIndex A (sectorWord A u) (activeMask_sectorWord A u))
  right_inv u := Subtype.ext (sectorWord_sectorIndex A u.val u.property)

noncomputable def inputSectorBlock {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ)
    (A : Finset (Fin k)) : Matrix (ActiveWords A) (ActiveWords A) ℂ :=
  ρ.submatrix (sectorWord A) (sectorWord A)

theorem inputSectorBlock_psd {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ)
    (hρ : ρ.PosSemidef) (A : Finset (Fin k)) : (inputSectorBlock ρ A).PosSemidef :=
  hρ.submatrix (sectorWord A)

theorem embed_inputSectorBlock_eval {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ)
    (A : Finset (Fin k)) (u v : InputWords k) :
    embedSector A (inputSectorBlock ρ A) u v =
      if activeMask u=A ∧ activeMask v=A then ρ u v else 0 := by
  by_cases h : activeMask u=A ∧ activeMask v=A
  · let w : ActiveWords A × ActiveWords A := (sectorIndex A u h.1, sectorIndex A v h.2)
    have hu : sectorWord A w.1 = u := sectorWord_sectorIndex A u h.1
    have hv : sectorWord A w.2 = v := sectorWord_sectorIndex A v h.2
    unfold embedSector
    rw [Finset.sum_eq_single w]
    · simp [h,hu,hv,inputSectorBlock]
    · intro vv _ hne
      have hh : ¬ (sectorWord A vv.1=u ∧ sectorWord A vv.2=v) := by
        intro hh
        exact hne (Prod.ext (sectorWord_injective A (hh.1.trans hu.symm))
          (sectorWord_injective A (hh.2.trans hv.symm)))
      simp only [hh, ite_false]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro w _
    have hh : ¬ (sectorWord A w.1=u ∧ sectorWord A w.2=v) := by
      intro hh
      apply h
      rw [← hh.1, ← hh.2, activeMask_sectorWord, activeMask_sectorWord]
      exact ⟨rfl,rfl⟩
    simp only [hh, ite_false]

/-- Native activation-sector pinching equals exactly the sum of genuine
embedded PSD blocks whenever the original matrix is PSD. -/
theorem pinchSectorInput_eq_native_blocks {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ) :
    pinchSectorInput ρ = ∑ A : Finset (Fin k), embedSector A (inputSectorBlock ρ A) := by
  ext u v
  simp only [pinchSectorInput, Matrix.sum_apply, embed_inputSectorBlock_eval]
  rw [Finset.sum_eq_single (activeMask u)]
  · simp only [true_and, eq_comm (a := activeMask v)]
  · intro A _ hA
    have h : ¬ (activeMask u=A ∧ activeMask v=A) := fun h => hA h.1.symm
    simp only [h, ite_false]
  · simp

theorem pinchSectorInput_psd {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ)
    (hρ : ρ.PosSemidef) : (pinchSectorInput ρ).PosSemidef := by
  rw [pinchSectorInput_eq_native_blocks]
  exact (Finset.sum_nonneg (fun A _ =>
    (embedSector_psd A _ (inputSectorBlock_psd ρ hρ A)).nonneg)).posSemidef

theorem inputSectorBlock_trace {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ)
    (A : Finset (Fin k)) : (inputSectorBlock ρ A).trace = inputSectorMass ρ A := by
  classical
  change (∑ x : ActiveWords A, ρ (sectorWord A x) (sectorWord A x)) = _
  have H := Fintype.sum_equiv (sectorWordEquiv A)
      (fun x : ActiveWords A => ρ (sectorWord A x) (sectorWord A x))
      (fun u : {u : InputWords k // activeMask u=A} => ρ u.val u.val) (fun _ => rfl)
  rw [H]
  unfold inputSectorMass
  rw [← Finset.sum_filter]
  simpa only [Finset.subtype_univ] using (Finset.sum_subtype_eq_sum_filter
    (s := Finset.univ) (p := fun u : InputWords k => activeMask u=A) (fun u => ρ u u))

noncomputable def realSectorMass {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ)
    (A : Finset (Fin k)) : ℝ := (inputSectorMass ρ A).re

theorem realSectorMass_total {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ) :
    (∑ A, realSectorMass ρ A) = ρ.trace.re := by
  unfold realSectorMass inputSectorMass
  simp_rw [Complex.re_sum]
  rw [Finset.sum_comm]
  rw [show ρ.trace = ∑ a, ρ a a from rfl, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (activeMask a)]
  · simp
  · intro A _ hA
    simp only [ite_eq_right (Ne.symm hA), Complex.zero_re]
  · simp

noncomputable def referenceSectorState {k : ℕ} (A : Finset (Fin k)) :
    Matrix (ActiveWords A) (ActiveWords A) ℂ :=
  Matrix.diagonal (fun j => if j = (fun _ => 0) then 1 else 0)

noncomputable def normalizedInputSector {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ)
    (A : Finset (Fin k)) : Matrix (ActiveWords A) (ActiveWords A) ℂ :=
  if realSectorMass ρ A=0 then referenceSectorState A
  else (realSectorMass ρ A)⁻¹ • inputSectorBlock ρ A

theorem normalizedInputSector_properties {k : ℕ} (ρ : Matrix (InputWords k) (InputWords k) ℂ)
    (hρ : ρ.PosSemidef) (A : Finset (Fin k)) :
    0 ≤ realSectorMass ρ A ∧ (normalizedInputSector ρ A).PosSemidef ∧
      (normalizedInputSector ρ A).trace=1 ∧
      realSectorMass ρ A • normalizedInputSector ρ A = inputSectorBlock ρ A := by
  have hP := inputSectorBlock_psd ρ hρ A
  have hm : 0 ≤ realSectorMass ρ A := by
    unfold realSectorMass
    rw [← inputSectorBlock_trace]
    exact hP.trace_nonneg.1
  have ht : (inputSectorBlock ρ A).trace = (realSectorMass ρ A : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, realSectorMass, inputSectorBlock_trace]
    · simpa only [Complex.ofReal_im, Complex.zero_im] using hP.trace_nonneg.2.symm
  refine ⟨hm, ?_⟩
  by_cases h0 : realSectorMass ρ A=0
  · have hZ := hP.trace_eq_zero_iff.mp (by rw [ht,h0, Complex.ofReal_zero])
    rw [normalizedInputSector, ite_eq_left h0]
    refine ⟨?_, ?_, ?_⟩
    · apply Matrix.posSemidef_diagonal_iff.mpr
      intro i
      by_cases hi : i=(fun _ => 0) <;> simp [hi]
    · simp [referenceSectorState, Matrix.trace_diagonal, Finset.sum_ite_eq']
    · rw [h0,zero_smul,hZ]
  · rw [normalizedInputSector, ite_eq_right h0]
    refine ⟨hP.smul (inv_nonneg.mpr hm), ?_, ?_⟩
    · rw [Matrix.trace_smul, Complex.real_smul, ht, ← Complex.ofReal_mul,
        inv_mul_cancel₀ h0, Complex.ofReal_one]
    · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

private theorem embedSector_smul {k : ℕ} (A : Finset (Fin k)) (a : ℝ)
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    embedSector A (a • σ) = a • embedSector A σ := by
  ext u v
  change (∑ xx : ActiveWords A × ActiveWords A,
      if sectorWord A xx.1=u ∧ sectorWord A xx.2=v then a • σ xx.1 xx.2 else 0) =
    a • ∑ xx : ActiveWords A × ActiveWords A,
      if sectorWord A xx.1=u ∧ sectorWord A xx.2=v then σ xx.1 xx.2 else 0
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases H : sectorWord A w.1=u ∧ sectorWord A w.2=v <;> simp [H]

theorem pinchSectorInput_as_normalized_mixture {k : ℕ}
    (ρ : Matrix (InputWords k) (InputWords k) ℂ) (hρ : ρ.PosSemidef) :
    pinchSectorInput ρ = sectorMixture (realSectorMass ρ) (normalizedInputSector ρ) := by
  rw [pinchSectorInput_eq_native_blocks]
  unfold sectorMixture
  apply Finset.sum_congr rfl
  intro A _
  rw [← embedSector_smul, (normalizedInputSector_properties ρ hρ A).2.2.2]

#print axioms pinchSectorInput_as_normalized_mixture
#print axioms normalizedInputSector_properties
#print axioms pinchSectorInput_eq_native_blocks
#print axioms pinchSectorInput_psd
end PlatypusV2.M4HalfDamping
