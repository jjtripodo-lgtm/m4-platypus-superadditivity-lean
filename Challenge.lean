module
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace CoherentM4Operational
open Matrix Filter Set
open scoped BigOperators ComplexOrder Kronecker Topology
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
  sorry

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
  sorry

theorem joint_rate_6039 : jointRate (6039/10000:ℝ) := by
  sorry

theorem joint_rate_strictly_above_6039 :
    ∃ r : ℝ, (6039/10000:ℝ) < r ∧ jointRate r := by
  sorry

theorem joint_factor_coordinates
    (n : ℕ) (a : JInput n) (b : JReceiver n) (e : JEnvironment n) :
    jIso n (b,e) a =
      mIso n (bP ∘ b,eP ∘ e) (fun i => (a i).1) *
      hIso n (bD ∘ b,eD ∘ e) (fun i => (a i).2) := by
  sorry

theorem receiver_environment_permutations :
    Function.Bijective (fun b : Fin 8 => (bP b,bD b)) ∧
    Function.Bijective (fun e : Fin 6 => (eP e,eD e)) := by
  sorry

theorem strict_achievable_rate_gap :
    ∃ r : ℝ, jointRate r ∧ (7312/1000000:ℝ) < r-(596588/1000000+0) := by
  sorry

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

theorem operational_superadditivity :
    separateQ (krausRate mIso) ≤ (596588/1000000:ℝ) ∧
    separateQ (krausRate hIso) = 0 ∧
    ((separateQ (krausRate mIso) + separateQ (krausRate hIso) +
        (7312/1000000:ℝ) : ℝ) : EReal) < productQ := by
  sorry

end
end CoherentM4Operational

