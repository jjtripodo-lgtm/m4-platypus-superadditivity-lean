module
public import PlatypusV2.M4NativeInputBlocks
public import M4PosteriorRecomposition
public import M4OneSitePlaneStep

@[expose] public section

/-! Literal state-to-Gram identification for a selected active site, valid
for arbitrary actual normalized quantum input blocks and sector mixtures. -/
namespace PlatypusV2.M4HalfDamping
open Matrix
open PlatypusV2.M4Logdet PlatypusV2.M4FiniteDesignPhase
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

theorem embedSector_trace {k : ℕ} (A : Finset (Fin k))
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    (embedSector A σ).trace = σ.trace := by
  classical
  change (∑ u : InputWords k, ∑ xx : ActiveWords A × ActiveWords A,
      if sectorWord A xx.1=u ∧ sectorWord A xx.2=u then σ xx.1 xx.2 else 0) = ∑ x, σ x x
  rw [Finset.sum_comm]
  have H (xx : ActiveWords A × ActiveWords A) :
      (∑ u : InputWords k,
        if sectorWord A xx.1=u ∧ sectorWord A xx.2=u then σ xx.1 xx.2 else 0) =
        if xx.1=xx.2 then σ xx.1 xx.2 else 0 := by
    rw [Finset.sum_eq_single (sectorWord A xx.1)]
    · have hc : (sectorWord A xx.2 = sectorWord A xx.1) ↔ xx.1=xx.2 := by
        exact ⟨fun h => (sectorWord_injective A h).symm, fun h => congrArg (sectorWord A) h.symm⟩
      simp only [true_and, hc]
    · intro u _ hu
      have h : ¬ (sectorWord A xx.1=u ∧ sectorWord A xx.2=u) := fun h => hu h.1.symm
      simp only [h, ite_false]
    · simp
  simp_rw [H]
  rw [Fintype.sum_prod_type]
  simp

noncomputable def nativeSectorReindexed {k : ℕ} (j : Fin k) (A : Finset (Fin k))
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    Matrix (Fin 3 × OtherWords j) (Fin 3 × OtherWords j) ℂ :=
  Matrix.reindex (splitSite j) (splitSite j) (m4NativeEnvironment (embedSector A σ))

theorem nativeSectorReindexed_psd {k : ℕ} (j : Fin k) (A : Finset (Fin k))
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) (hσ : σ.PosSemidef) :
    (nativeSectorReindexed j A σ).PosSemidef :=
  (native_environment_psd _ (embedSector_psd A σ hσ)).submatrix (splitSite j).symm

theorem nativeSectorReindexed_trace {k : ℕ} (j : Fin k) (A : Finset (Fin k))
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    (nativeSectorReindexed j A σ).trace = σ.trace := by
  calc
    _ = (m4NativeEnvironment (embedSector A σ)).trace := by
      change (∑ x : Fin 3 × OtherWords j, m4NativeEnvironment (embedSector A σ)
        ((splitSite j).symm x) ((splitSite j).symm x)) =
        ∑ x : EnvironmentWords k, m4NativeEnvironment (embedSector A σ) x x
      exact Fintype.sum_equiv (splitSite j).symm _ _ (fun _ => rfl)
    _ = _ := by rw [m4_native_environment_trace, embedSector_trace]

noncomputable def nativeSectorColumns {k : ℕ} (j : Fin k) (A : Finset (Fin k))
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) :
    Matrix (Fin 3 × OtherWords j) (Fin 3 × OtherWords j) ℂ :=
  CFC.sqrt (nativeSectorReindexed j A σ)

theorem nativeSectorColumns_gram {k : ℕ} (j : Fin k) (A : Finset (Fin k))
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) (hσ : σ.PosSemidef) :
    nativeSectorColumns j A σ * (nativeSectorColumns j A σ)ᴴ =
      nativeSectorReindexed j A σ := by
  unfold nativeSectorColumns
  rw [show (CFC.sqrt (nativeSectorReindexed j A σ))ᴴ = CFC.sqrt (nativeSectorReindexed j A σ)
      from (CFC.sqrt_nonneg (nativeSectorReindexed j A σ)).isSelfAdjoint.star_eq,
    CFC.sqrt_mul_sqrt_self _ (nativeSectorReindexed_psd j A σ hσ).nonneg]

theorem nativeSectorColumns_activeTrace_one {k : ℕ} (j : Fin k) (A : Finset (Fin k))
    (σ : Matrix (ActiveWords A) (ActiveWords A) ℂ) (hσ : σ.PosSemidef) (hT : σ.trace=1) :
    activeTrace (nativeSectorColumns j A σ) 1 = 1 := by
  let W := nativeSectorColumns j A σ
  change (Wᴴ * (1 : Matrix (Fin 3 × OtherWords j) (Fin 3 × OtherWords j) ℂ) * W).trace.re = 1
  rw [Matrix.mul_one, Matrix.trace_mul_comm Wᴴ W, nativeSectorColumns_gram j A σ hσ,
    nativeSectorReindexed_trace j A σ, hT, Complex.one_re]

theorem packedSector_gram_sum {S R D N : Type*}
    [Fintype S] [Fintype N] (m : S → ℝ) (hm : ∀ s, 0 ≤ m s)
    (W : S → Matrix (R × D) N ℂ) :
    packedSector m W * (packedSector m W)ᴴ = ∑ s, m s • (W s * (W s)ᴴ) := by
  ext i j
  rw [Matrix.mul_apply (M := packedSector m W), Matrix.sum_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.smul_apply, Complex.real_smul, Matrix.mul_apply (M := W s), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
  change (W s i c * (Real.sqrt (m s) : ℂ)) * star (W s j c * (Real.sqrt (m s) : ℂ)) =
    (m s : ℂ) * (W s i c * star (W s j c))
  have hs : (Real.sqrt (m s) : ℂ) * (Real.sqrt (m s) : ℂ) = (m s : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hm s)
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← hs, ← Complex.star_def]
  ring

/-- Exact native complementary output in the literal I⊗T + WW† form
used by the one-site random-plane theorem. There is no rank/product
assumption on the sector matrices. -/
theorem native_site_gram_identification {k : ℕ} (j : Fin k)
    (m : Finset (Fin k) → ℝ) (hm : ∀ A, 0 ≤ m A)
    (σ : ∀ A : Finset (Fin k), Matrix (ActiveWords A) (ActiveWords A) ℂ)
    (hσ : ∀ A, (σ A).PosSemidef) :
    let G := packedSector (fun A => if j∈A then m A else 0) (fun A => nativeSectorColumns j A (σ A))
    Matrix.reindex (splitSite j) (splitSite j) (m4NativeEnvironment (sectorMixture m σ)) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ inactiveSiteReference j m σ + G*Gᴴ := by
  have hMix (u : Finset (Fin k) → ℝ) :
      Matrix.reindex (splitSite j) (splitSite j) (m4NativeEnvironment (sectorMixture u σ)) =
        ∑ A, u A • nativeSectorReindexed j A (σ A) := by
    ext x y
    change m4NativeEnvironment (sectorMixture u σ) (joinSite j x) (joinSite j y) = _
    rw [native_environment_sector_mixture, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro A _
    rw [Matrix.smul_apply]
    congr 1
    change _ = m4NativeEnvironment (embedSector A (σ A)) (joinSite j x) (joinSite j y)
    rw [native_environment_embedded_sector]
  dsimp only
  rw [← native_inactive_site_mixture_kronecker j m σ, hMix, hMix,
    packedSector_gram_sum _ (fun A => by split <;> simp_all)]
  simp_rw [nativeSectorColumns_gram j _ _ (hσ _)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : j∈A <;> simp [h]

#print axioms nativeSectorColumns_activeTrace_one
#print axioms native_site_gram_identification
end PlatypusV2.M4HalfDamping
