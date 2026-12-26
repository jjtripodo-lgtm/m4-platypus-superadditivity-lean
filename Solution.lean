module
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import NativeM4AssistedWitnessRates
public import NativeM4JointFactorCrosswalk

@[expose] public section
namespace CoherentM4Operational
open Matrix Filter Set
open scoped BigOperators MatrixOrder ComplexOrder Kronecker Topology
noncomputable section

/-- Literal M4, four-dimensional input and output, flat qutrit environment. -/
def mAmp (a b : Fin 4) (e : Fin 3) : ℝ :=
  if a = 0 then (if b.val = e.val then Real.sqrt (1/3 : ℝ) else 0)
  else if b = 3 ∧ a.val = e.val + 1 then 1 else 0

/-- Literal half-amplitude-damping qubit isometry. -/
def hAmp (a b e : Fin 2) : ℝ :=
  if a = 0 then (if b = 0 ∧ e = 0 then 1 else 0)
  else if b.val + e.val = 1 then Real.sqrt (1/2 : ℝ) else 0

abbrev MWord (n : ℕ) := Fin n → Fin 4
abbrev EWord (n : ℕ) := Fin n → Fin 3
abbrev HWord (n : ℕ) := Fin n → Fin 2
abbrev JInput (n : ℕ) := Fin n → Fin 4 × Fin 2
abbrev JReceiver (n : ℕ) := Fin n → Fin 8
abbrev JEnvironment (n : ℕ) := Fin n → Fin 6
abbrev JDiscard (n : ℕ) := JEnvironment n ⊕ JReceiver n

def mIso (n : ℕ) : Matrix (MWord n × EWord n) (MWord n) ℂ :=
  fun z a => ((∏ i : Fin n, mAmp (a i) (z.1 i) (z.2 i)) : ℝ)
/-- Literal native M4 partial traces; amplitudes are real. -/
def mReceiver {n : ℕ} (ρ : Matrix (MWord n) (MWord n) ℂ) :
    Matrix (MWord n) (MWord n) ℂ :=
  fun b b' => ∑ e : EWord n, ∑ a : MWord n, ∑ a' : MWord n,
    ρ a a' * mIso n (b,e) a * mIso n (b',e) a'
def mEnvironment {n : ℕ} (ρ : Matrix (MWord n) (MWord n) ℂ) :
    Matrix (EWord n) (EWord n) ℂ :=
  fun e e' => ∑ b : MWord n, ∑ a : MWord n, ∑ a' : MWord n,
    ρ a a' * mIso n (b,e) a * mIso n (b,e') a'
def entropy {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) : ℝ :=
  ∑ i, Real.negMulLog (hρ.isHermitian.eigenvalues i)

def hIso (n : ℕ) : Matrix (HWord n × HWord n) (HWord n) ℂ :=
  fun z a => ((∏ i : Fin n, hAmp (a i) (z.1 i) (z.2 i)) : ℝ)

def bP : Fin 8 → Fin 4 := ![0,0,1,1,2,2,3,3]
def bD : Fin 8 → Fin 2 := ![0,1,0,1,0,1,0,1]
def eP : Fin 6 → Fin 3 := ![0,1,1,0,2,2]
def eD : Fin 6 → Fin 2 := ![0,1,0,1,0,1]

/-- One tick applies both factors; receiver and environment permutations
are explicit (the latter swaps labels 1 and 3). -/
def jIso (n : ℕ) : Matrix (JReceiver n × JEnvironment n) (JInput n) ℂ :=
  fun z a => ∏ i, ((mAmp (a i).1 (bP (z.1 i)) (eP (z.2 i)) *
    hAmp (a i).2 (bD (z.1 i)) (eD (z.2 i)) : ℝ) : ℂ)

def bellEffect (κ : Type*) [Fintype κ] [DecidableEq κ] : Matrix (κ × κ) (κ × κ) ℂ :=
  fun a b => if a.1=a.2 ∧ b.1=b.2 then (Fintype.card κ : ℂ)⁻¹ else 0

/-- Physical unconditioned Bell probability for a complete finite Kraus
encoder and decoder, not a coherent-information surrogate. -/
def physicalBell {A B E K G J : Type*}
    [Fintype A] [Fintype B] [Fintype E] [Fintype K] [Fintype G] [Fintype J]
    [DecidableEq K]
    (V : Matrix (B × E) A ℂ) (L : G → Matrix A K ℂ) (D : J → Matrix K B ℂ) : ℝ :=
  let regroup (a : G) : Matrix (K × B) E ℂ := fun rb e => (V * L a) (rb.2,e) rb.1
  let pre := ((Fintype.card K : ℂ)⁻¹) • ∑ a, regroup a * (regroup a)ᴴ
  let dec (j : J) : Matrix (K × K) (K × B) ℂ := (1 : Matrix K K ℂ) ⊗ₖ D j
  ((∑ j, dec j * pre * (dec j)ᴴ) * bellEffect K).trace.re

/-- Joint pure isometric encoder score, written directly in Stinespring
amplitudes; all discarded labels remain summed. -/
def jointBell (n K : ℕ) (Enc : Matrix (JInput n) (Fin K) ℂ)
    (Dec : JDiscard n → Matrix (Fin K) (JReceiver n) ℂ) : ℝ :=
  let V := jIso n * Enc
  let Ψ : Matrix (Fin K × JEnvironment n) (JReceiver n) ℂ :=
    fun x b => (Real.sqrt ((Fintype.card (Fin K) : ℝ)⁻¹) : ℂ) * V (b,x.2) x.1
  let X : Matrix (Fin K × Fin K) (JEnvironment n × JDiscard n) ℂ :=
    fun rg ed => ∑ b, Ψ (rg.1,ed.1) b * Dec ed.2 rg.2 b
  ((X * Xᴴ) * bellEffect (Fin K)).trace.re

def jointRate (r : ℝ) : Prop :=
  ∃ d : ℕ → ℕ, (∀ n, 0 < d n) ∧
    ∃ (Enc : ∀ n, Matrix (JInput n) (Fin (d n)) ℂ)
      (Dec : ∀ n, JDiscard n → Matrix (Fin (d n)) (JReceiver n) ℂ),
      (∀ n, (Enc n)ᴴ * Enc n = 1 ∧ (∑ j,(Dec n j)ᴴ * Dec n j)=1) ∧
      Tendsto (fun n : ℕ => Real.log (d n : ℝ) / ((n : ℝ)*Real.log 2)) atTop (𝓝 r) ∧
      Tendsto (fun n : ℕ => jointBell n (d n) (Enc n) (Dec n)) atTop (𝓝 1)

private theorem jointRate_of_donor (r : ℝ)
    (h : PlatypusV2.PhaseBins.assistedNativeRateAt r) : jointRate r := by
  obtain ⟨Enc,Dec,hNorm,hR,hF⟩ := h
  refine ⟨PlatypusV2.PhaseBins.assistedOperationalDimensionAt r,
    PlatypusV2.PhaseBins.assistedOperationalDimensionAt_pos r,Enc,Dec,hNorm,hR,?_⟩
  exact hF

theorem m4_operational_upper
    (K G J : ℕ → Type*) [∀ n, Fintype (K n)] [∀ n, Fintype (G n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (K n)] [∀ n, Nonempty (K n)]
    (L : ∀ n, G n → Matrix (MWord n) (K n) ℂ)
    (D : ∀ n, J n → Matrix (K n) (MWord n) ℂ)
    (hL : ∀ n, (∑ a,(L n a)ᴴ * L n a)=1)
    (hD : ∀ n, (∑ a,(D n a)ᴴ * D n a)=1)
    (ε : ℕ → ℝ) (R : ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hF : ∀ᶠ n in atTop, ε n∈Icc (0:ℝ) (1/2) ∧
      1-ε n≤physicalBell (mIso n) (L n) (D n))
    (hR : ∀ s>0, ∀ᶠ n in atTop, R-s ≤ Real.log (Fintype.card (K n):ℝ)/((n:ℝ)*Real.log 2)) :
    R ≤ (596588/1000000:ℝ) := by
  exact PlatypusV2.M4HalfDamping.m4_operational_weak_converse_bits K G J L D hL hD ε R hε hF hR

theorem half_operational_upper
    (K G J : ℕ → Type*) [∀ n, Fintype (K n)] [∀ n, Fintype (G n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (K n)] [∀ n, Nonempty (K n)]
    (L : ∀ n, G n → Matrix (HWord n) (K n) ℂ)
    (D : ∀ n, J n → Matrix (K n) (HWord n) ℂ)
    (hL : ∀ n, (∑ a,(L n a)ᴴ * L n a)=1)
    (hD : ∀ n, (∑ a,(D n a)ᴴ * D n a)=1)
    (ε : ℕ → ℝ) (R : ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hF : ∀ᶠ n in atTop, ε n∈Icc (0:ℝ) (1/2) ∧
      1-ε n≤physicalBell (hIso n) (L n) (D n))
    (hR : ∀ s>0, ∀ᶠ n in atTop, R-s ≤ Real.log (Fintype.card (K n):ℝ)/((n:ℝ)*Real.log 2)) :
    R ≤ 0 := by
  exact PlatypusV2.M4HalfDamping.half_operational_weak_converse_bits K G J L D hL hD ε R hε hF hR

theorem joint_rate_6039 : jointRate (6039/10000:ℝ) := by
  exact jointRate_of_donor _ PlatypusV2.PhaseBins.assisted_native_rate_6039

theorem joint_rate_strictly_above_6039 :
    ∃ r : ℝ, (6039/10000:ℝ) < r ∧ jointRate r := by
  let w := (PlatypusV2.PhaseBins.assistedReceiverEntropy -
    PlatypusV2.PhaseBins.assistedEnvironmentEntropy) / Real.log 2
  have hw : (6039/10000:ℝ) < w :=
    (lt_div_iff₀ (Real.log_pos (by norm_num))).mpr PlatypusV2.PhaseBins.assistedSpectralEntropy_gap
  let r := ((6039/10000:ℝ)+w)/2
  have h1 : (6039/10000:ℝ) < r := by dsimp [r]; linarith
  have h2 : r < w := by dsimp [r]; linarith
  exact ⟨r,h1,jointRate_of_donor r
    (PlatypusV2.PhaseBins.assisted_native_rate_below_exact_witness r (by linarith) h2)⟩

theorem joint_factor_coordinates
    (n : ℕ) (a : JInput n) (b : JReceiver n) (e : JEnvironment n) :
    jIso n (b,e) a =
      mIso n (bP ∘ b,eP ∘ e) (fun i => (a i).1) *
      hIso n (bD ∘ b,eD ∘ e) (fun i => (a i).2) := by
  exact PlatypusV2.PhaseBins.native_joint_word_factor n a b e

theorem receiver_environment_permutations :
    Function.Bijective (fun b : Fin 8 => (bP b,bD b)) ∧
    Function.Bijective (fun e : Fin 6 => (eP e,eD e)) := by
  decide

theorem strict_achievable_rate_gap :
    ∃ r : ℝ, jointRate r ∧ (7312/1000000:ℝ) < r-(596588/1000000+0) := by
  obtain ⟨r,hr,h⟩ := joint_rate_strictly_above_6039
  exact ⟨r,h,by linarith⟩

theorem m4_all_use_coherent_upper
    {n : ℕ} (hn : 0 < n) (ρ : Matrix (MWord n) (MWord n) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ∃ (hB : (mReceiver ρ).PosSemidef) (hE : (mEnvironment ρ).PosSemidef),
      entropy (mReceiver ρ) hB - entropy (mEnvironment ρ) hE <
        (n:ℝ)*(596588/1000000:ℝ)*Real.log 2 := by
  refine ⟨PlatypusV2.M4HalfDamping.native_receiver_psd ρ hρ,
      PlatypusV2.M4HalfDamping.native_environment_psd ρ hρ, ?_⟩
  exact PlatypusV2.M4HalfDamping.actual_native_all_use_high_design_upper hn ρ hρ htr

theorem m4_finite_weak_converse
    {n : ℕ} (hn : 0<n) {K G J : Type*}
    [Fintype K] [DecidableEq K] [Nonempty K] [Fintype G] [Fintype J]
    (L : G → Matrix (MWord n) K ℂ) (hL : (∑ a,(L a)ᴴ * L a)=1)
    (D : J → Matrix K (MWord n) ℂ) (hD : (∑ a,(D a)ᴴ * D a)=1)
    {ε : ℝ} (hε : ε∈Icc (0:ℝ) (1/2))
    (hfid : 1-ε≤physicalBell (mIso n) L D) :
      (1-2*ε)*Real.log (Fintype.card K : ℝ) ≤
        (n:ℝ)*((596588/1000000:ℝ)*Real.log 2) + Real.binEntropy ε := by
  exact PlatypusV2.M4HalfDamping.m4_physical_finite_weak_converse hn L hL D hD hε hfid

theorem half_finite_weak_converse
    {n : ℕ} {K G J : Type*}
    [Fintype K] [DecidableEq K] [Nonempty K] [Fintype G] [Fintype J]
    (L : G → Matrix (HWord n) K ℂ) (hL : (∑ a,(L a)ᴴ * L a)=1)
    (D : J → Matrix K (HWord n) ℂ) (hD : (∑ a,(D a)ᴴ * D a)=1)
    {ε : ℝ} (hε : ε∈Icc (0:ℝ) (1/2))
    (hfid : 1-ε≤physicalBell (hIso n) L D) :
      (1-2*ε)*Real.log (Fintype.card K : ℝ) ≤ Real.binEntropy ε := by
  exact PlatypusV2.M4HalfDamping.half_physical_finite_weak_converse L hL D hD hε hfid

/-- A complete finite Kraus code at each length, with vanishing error
and eventual lower bounds for every rate strictly below R. -/
def krausRate {A B E : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    [∀ n, Fintype (E n)] [∀ n, DecidableEq (B n)]
    (V : ∀ n, Matrix (B n × E n) (A n) ℂ) (R : ℝ) : Prop :=
  ∃ (K G J : ℕ → Type) (_ : ∀ n, Fintype (K n)) (_ : ∀ n, Fintype (G n))
    (_ : ∀ n, Fintype (J n)) (_ : ∀ n, DecidableEq (K n)) (_ : ∀ n, Nonempty (K n))
    (L : ∀ n, G n → Matrix (A n) (K n) ℂ)
    (D : ∀ n, J n → Matrix (K n) (B n) ℂ),
    (∀ n, (∑ a,(L n a)ᴴ * L n a)=1) ∧
    (∀ n, (∑ a,(D n a)ᴴ * D n a)=1) ∧
    Tendsto (fun n => physicalBell (V n) (L n) (D n)) atTop (𝓝 1) ∧
    ∀ s>0, ∀ᶠ n in atTop, R-s ≤ Real.log (Fintype.card (K n):ℝ)/((n:ℝ)*Real.log 2)

/-- The null communication option is included explicitly. -/
def separateQ (P : ℝ → Prop) : ℝ := sSup (insert 0 {r | P r})

/-- Extended supremum avoids assuming a joint converse. The second
presentation is the explicit one-isometry code with its amplitude score. -/
def productQ : EReal :=
  sSup {x | ∃ r : ℝ, x = (r : EReal) ∧ (r = 0 ∨ krausRate jIso r ∨ jointRate r)}

private theorem vanishing_error (f : ℕ → ℝ) (h : Tendsto f atTop (𝓝 1)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ε n ∈ Icc (0:ℝ) (1/2) ∧ 1-ε n ≤ f n := by
  have he : Tendsto (fun n => |1 - f n|) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub h).abs
  refine ⟨_, he, ?_⟩
  filter_upwards [he.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn
  exact ⟨⟨abs_nonneg _, le_of_lt hn⟩, by linarith [le_abs_self (1 - f n)]⟩

theorem operational_superadditivity :
    separateQ (krausRate mIso) ≤ (596588/1000000:ℝ) ∧
    separateQ (krausRate hIso) = 0 ∧
    ((separateQ (krausRate mIso) + separateQ (krausRate hIso) +
        (7312/1000000:ℝ) : ℝ) : EReal) < productQ := by
  have hm : separateQ (krausRate mIso) ≤ (596588/1000000:ℝ) := by
    apply csSup_le (Set.insert_nonempty _ _)
    rintro r (rfl | ⟨K,G,J,iK,iG,iJ,dK,nK,L,D,hL,hD,hF,hR⟩)
    · norm_num
    obtain ⟨ε,hε,h⟩ := vanishing_error _ hF
    exact m4_operational_upper K G J L D hL hD ε r hε h hR
  have hh : separateQ (krausRate hIso) = 0 := by
    have hu : ∀ r ∈ insert (0:ℝ) {r | krausRate hIso r}, r ≤ 0 := by
      rintro r (rfl | ⟨K,G,J,iK,iG,iJ,dK,nK,L,D,hL,hD,hF,hR⟩)
      · exact le_rfl
      obtain ⟨ε,hε,h⟩ := vanishing_error _ hF
      exact half_operational_upper K G J L D hL hD ε r hε h hR
    exact le_antisymm (csSup_le (Set.insert_nonempty _ _) hu)
      (le_csSup ⟨0, fun r hr => hu r hr⟩ (Set.mem_insert _ _))
  refine ⟨hm, hh, ?_⟩
  obtain ⟨r,hr,hcode⟩ := joint_rate_strictly_above_6039
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (show _ < r by linarith))
    (le_sSup (s := {x | ∃ s : ℝ, x = (s : EReal) ∧
      (s = 0 ∨ krausRate jIso s ∨ jointRate s)}) ⟨r,rfl,Or.inr (Or.inr hcode)⟩)

end
end CoherentM4Operational

