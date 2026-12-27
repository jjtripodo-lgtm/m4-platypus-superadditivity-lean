module
public import Solution

@[expose] public section
namespace CoherentM4Operational
open Matrix Filter Set
open scoped BigOperators Kronecker Topology
noncomputable section

/-- Equality of the actual Bell scores, including every discarded label.
The matrix identity holds even without completeness hypotheses. -/
theorem same_bell_score (n k : ℕ) (L : Matrix (JInput n) (Fin k) ℂ)
    (D : JDiscard n → Matrix (Fin k) (JReceiver n) ℂ) :
    physicalBell (jIso n) (fun _ : Unit => L) D = jointBell n k L D := by
  let R : Matrix (Fin k × JReceiver n) (JEnvironment n) ℂ :=
    fun rb e => (jIso n * L) (rb.2,e) rb.1
  let U := fun j => (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ D j
  let c : ℝ := Real.sqrt ((Fintype.card (Fin k) : ℝ)⁻¹)
  let X : Matrix (Fin k × Fin k) (JEnvironment n × JDiscard n) ℂ :=
    fun rg ed => ∑ b, (c:ℂ) * (jIso n * L) (b,ed.1) rg.1 * D ed.2 rg.2 b
  have hx (i : Fin k × Fin k) (e : JEnvironment n) (j : JDiscard n) :
      X i (e,j) = (c:ℂ) * (U j * R) i e := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp [U, Matrix.one_apply, Finset.mul_sum, ite_mul]
    unfold X R
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hc : (c:ℂ) * (c:ℂ) = (Fintype.card (Fin k) : ℂ)⁻¹ := by
    have h : c*c = (Fintype.card (Fin k) : ℝ)⁻¹ :=
      Real.mul_self_sqrt (by positivity)
    rw [← Complex.ofReal_mul, h, Complex.ofReal_inv, Complex.ofReal_natCast]
  have h : (∑ j, U j * (((Fintype.card (Fin k) : ℂ)⁻¹) • (R * Rᴴ)) * (U j)ᴴ) = X * Xᴴ := by
    ext i l : 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, ← Matrix.mul_assoc, conjTranspose_apply, hx]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Matrix.conjTranspose_apply, star_mul, Complex.star_def, Complex.conj_ofReal, ← hc]
    ring
  unfold physicalBell
  simp only [Fintype.sum_unique]
  exact congrArg (fun Z => (Z * bellEffect (Fin k)).trace.re) h

/-- A single Kraus encoder uses Unit as label. The rate limit implies
the eventual lower bound at every strictly smaller rate. -/
theorem isometry_rate_is_kraus {r : ℝ} (h : jointRate r) : krausRate jIso r := by
  obtain ⟨d,hd,L,D,hN,hR,hF⟩ := h
  refine ⟨fun n => Fin (d n), fun _ => Unit, JDiscard, inferInstance, inferInstance,
    inferInstance, inferInstance, fun n => ⟨⟨0,hd n⟩⟩, fun n _ => L n, D, ?_, fun n => (hN n).2, ?_, ?_⟩
  · intro n
    simpa only [Fintype.sum_unique] using (hN n).1
  · simp only [same_bell_score]
    exact hF
  · intro s hs
    simp only [Fintype.card_fin]
    exact (hR.eventually (lt_mem_nhds (sub_lt_self r hs))).mono fun _ hn => le_of_lt hn

/-- Same zero-rate convention as the separate capacities. All nonzero
rates now require the general complete Kraus code predicate. -/
def krausProductQ : EReal :=
  sSup {x | ∃ r : ℝ, x = (r : EReal) ∧ (r = 0 ∨ krausRate jIso r)}

theorem productQ_eq_kraus : productQ = krausProductQ := by
  unfold productQ krausProductQ
  congr 1
  ext x
  constructor
  · rintro ⟨r,hr,h⟩
    exact ⟨r,hr,h.imp_right (fun h' => h'.elim id isometry_rate_is_kraus)⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨r,hr,h.imp_right Or.inl⟩

theorem kraus_superadditivity :
    ((separateQ (krausRate mIso) + separateQ (krausRate hIso) +
      (7312/1000000:ℝ) : ℝ) : EReal) < krausProductQ := by
  rw [← productQ_eq_kraus]
  exact operational_superadditivity.2.2

#print axioms same_bell_score
#print axioms isometry_rate_is_kraus
#print axioms productQ_eq_kraus
#print axioms kraus_superadditivity
end
end CoherentM4Operational
