module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact finite word-type domination, without a multinomial mode or
rational-divisibility premise. Classical only. -/
namespace PlatypusV2.PhaseBins
open scoped BigOperators ComplexOrder

section
variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}

def wordType (w : Fin n→C) (a : C) : Fin (n+1) :=
  ⟨(Finset.univ.filter (fun i=>w i=a)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n))⟩

def typeWords (c : C→Fin (n+1)) : Finset (Fin n→C) :=
  Finset.univ.filter (fun w=>wordType w=c)

noncomputable def wordProductMass (p : C→ℝ) (w : Fin n→C) : ℝ :=
  ∏ i,p (w i)

noncomputable def wordTypeMass (p : C→ℝ) (c : C→Fin (n+1)) : ℝ :=
  ∑ w∈typeWords c,wordProductMass p w

noncomputable def uniformWordType (c : C→Fin (n+1)) (w : Fin n→C) : ℝ :=
  if w∈typeWords c then ((typeWords c).card:ℝ)⁻¹ else 0

theorem wordProductMass_by_counts (p : C→ℝ) (w : Fin n→C) :
    wordProductMass p w=∏ a,(p a)^(wordType w a).val := by
  unfold wordProductMass
  rw [← Finset.prod_fiberwise Finset.univ w]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  have h (i : Fin n) (hi : i∈Finset.univ.filter (fun i=>w i=a)) : p (w i)=p a :=
    congrArg p (Finset.mem_filter.mp hi).2
  rw [Finset.prod_congr rfl h]
  simp [wordType]

theorem wordTypeMass_mul_uniform (p : C→ℝ) (c : C→Fin (n+1)) (w : Fin n→C) :
    wordTypeMass p c * uniformWordType c w =
      if w∈typeWords c then wordProductMass p w else 0 := by
  by_cases h : w∈typeWords c
  · simp only [uniformWordType,h,ite_true,wordTypeMass]
    have hW : wordType w=c := (Finset.mem_filter.mp h).2
    have hP (u : Fin n→C) (hu : u∈typeWords c) : wordProductMass p u=wordProductMass p w := by
      rw [wordProductMass_by_counts,wordProductMass_by_counts,hW,(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hP,Finset.sum_const,nsmul_eq_mul]
    have hC : 0<((typeWords c).card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w,h⟩)
    field_simp
  · simp [uniformWordType,h]

theorem uniformWordType_le_domination (p : C→ℝ) (hp : ∀ a,0≤p a)
    (c : C→Fin (n+1)) (h : 0<wordTypeMass p c) (w : Fin n→C) :
    uniformWordType c w ≤ wordProductMass p w/wordTypeMass p c := by
  apply (le_div_iff₀ h).2
  rw [mul_comm,wordTypeMass_mul_uniform]
  split
  · exact le_rfl
  · exact Finset.prod_nonneg (fun i _=>hp (w i))

theorem typeDomination_diagonal_psd (p : C→ℝ) (hp : ∀ a,0≤p a)
    (c : C→Fin (n+1)) (h : 0<wordTypeMass p c) :
    (Matrix.diagonal (fun w : Fin n→C =>
      ((wordProductMass p w/wordTypeMass p c-uniformWordType c w:ℝ):ℂ))).PosSemidef := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro w
  exact (RCLike.ofReal_nonneg (K:=ℂ)).mpr (sub_nonneg.mpr (uniformWordType_le_domination p hp c h w))

theorem wordTypeMass_total (p : C→ℝ) (hp : ∑ a,p a=1) :
    ∑ c : C→Fin (n+1),wordTypeMass p c=1 := by
  simp only [wordTypeMass,typeWords,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,wordProductMass]
  rw [← Fintype.prod_sum (fun _ : Fin n=>p)]
  simp [hp]

/-- No need to show that a particular intended type is a multinomial
mode. A largest type has probability at least the inverse type count. -/
theorem exists_heavy_wordType (p : C→ℝ) (hp : ∑ a,p a=1) :
    ∃ c : C→Fin (n+1), 1/((n:ℝ)+1)^Fintype.card C≤wordTypeMass p c := by
  let T := (Fintype.card (C→Fin (n+1)):ℝ)
  have hT : 0<T := by
    dsimp [T]
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    positivity
  have he : T=((n:ℝ)+1)^Fintype.card C := by
    simp [T,Fintype.card_fin,push_cast]
  rw [← he]
  by_contra! hh
  let c₀ : C→Fin (n+1) := fun _=>0
  have H := Finset.sum_lt_sum (s:=(Finset.univ : Finset (C→Fin (n+1))))
    (fun c _ => (hh c).le) ⟨c₀, Finset.mem_univ _,hh c₀⟩
  rw [wordTypeMass_total p hp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  change 1<T*(1/T) at H
  rw [mul_one_div,div_self hT.ne'] at H
  exact (lt_irrefl _) H

omit [Fintype C] [DecidableEq C] in
private theorem wordProductMass_le_half_pow (p : C→ℝ) (hp : ∀ a,0≤p a)
    (hp' : ∀ a,p a≤1/2) (w : Fin n→C) :
    wordProductMass p w≤(1/2:ℝ)^n := by
  unfold wordProductMass
  calc
    _ ≤ ∏ i : Fin n,(1/2:ℝ) := Finset.prod_le_prod₀ (fun i _=>hp (w i)) (fun i _=>hp' (w i))
    _ = _ := by simp

/-- Heavy exact type and sufficient type dimension at every n when each
letter probability is at most one half. The same type satisfies pointwise
domination; there is no subsequence or large-denominator requirement. -/
theorem exists_wordType_dominating_and_large
    (p : C→ℝ) (hp : ∀ a,0≤p a) (hp' : ∀ a,p a≤1/2) (h1 : ∑ a,p a=1) :
    ∃ c : C→Fin (n+1), 
      1/((n:ℝ)+1)^Fintype.card C≤wordTypeMass p c ∧
      (2:ℝ)^n/((n:ℝ)+1)^Fintype.card C≤((typeWords c).card:ℝ) ∧
      ∀ w,uniformWordType c w≤wordProductMass p w/wordTypeMass p c := by
  obtain ⟨c,hc⟩ := exists_heavy_wordType (n:=n) p h1
  have hT : 0<((n:ℝ)+1)^Fintype.card C := by positivity
  have hm : 0<wordTypeMass p c := (one_div_pos.mpr hT).trans_le hc
  have hM : wordTypeMass p c≤((typeWords c).card:ℝ)*(1/2:ℝ)^n := by
    unfold wordTypeMass
    calc
      _ ≤ ∑ w∈typeWords c,(1/2:ℝ)^n :=
        Finset.sum_le_sum (fun w _=>wordProductMass_le_half_pow p hp hp' w)
      _ = _ := by simp [nsmul_eq_mul]
  rw [one_div_pow,mul_one_div] at hM
  have h := (div_le_div_iff₀ hT (by positivity : 0<(2:ℝ)^n)).mp (hc.trans hM)
  refine ⟨c,hc,(div_le_iff₀ hT).2 (by simpa only [one_mul] using h),?_⟩
  exact uniformWordType_le_domination p hp c hm

#print axioms wordProductMass_by_counts
#print axioms wordTypeMass_mul_uniform
#print axioms typeDomination_diagonal_psd
#print axioms exists_wordType_dominating_and_large

theorem uniformWordType_total (c : C→Fin (n+1)) (hc : 0<(typeWords c).card) :
    ∑ w,uniformWordType c w=1 := by
  unfold uniformWordType
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun w=>w∈typeWords c)=typeWords c := by ext w; simp
  rw [he,Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ (Nat.cast_pos.mpr hc).ne']

end

/-- Exact eigenvalue weights of the rank-three assisted M4 witness. -/
noncomputable def assistedTypeAlphabet (a : Fin 3) : ℝ :=
  if a=0 then 23647/50000 else if a=1 then 3103/50000 else 23250/50000

/-- Concrete all-n type selection for the certified joint-channel
input weights. The selected type state is exactly uniform, normalized,
large enough geometrically, and dominated in matrix order by the
stated polynomial multiple of the product distribution. -/
theorem assistedType_exists_every_n (n : ℕ) :
    ∃ c : Fin 3→Fin (n+1),
      1/((n:ℝ)+1)^3≤wordTypeMass assistedTypeAlphabet c ∧
      (2:ℝ)^n/((n:ℝ)+1)^3≤((typeWords c).card:ℝ) ∧
      (∑ w,uniformWordType c w)=1 ∧
      (Matrix.diagonal (fun w : Fin n→Fin 3 =>
        ((wordProductMass assistedTypeAlphabet w/wordTypeMass assistedTypeAlphabet c -
          uniformWordType c w : ℝ):ℂ))).PosSemidef := by
  have hp (a : Fin 3) : 0≤assistedTypeAlphabet a := by
    fin_cases a <;> norm_num [assistedTypeAlphabet]
  have hp' (a : Fin 3) : assistedTypeAlphabet a≤1/2 := by
    fin_cases a <;> norm_num [assistedTypeAlphabet]
  have h1 : ∑ a,assistedTypeAlphabet a=1 := by norm_num [Fin.sum_univ_succ,assistedTypeAlphabet]
  obtain ⟨c,hc,hD,_⟩ := exists_wordType_dominating_and_large (n:=n) assistedTypeAlphabet hp hp' h1
  have hC : 0<(typeWords c).card := by
    have H : 0<((typeWords c).card:ℝ) :=
      (div_pos (by positivity : 0<(2:ℝ)^n) (by positivity : 0<((n:ℝ)+1)^Fintype.card (Fin 3))).trans_le hD
    exact_mod_cast H
  have hM : 0<wordTypeMass assistedTypeAlphabet c :=
    (one_div_pos.mpr (by positivity)).trans_le hc
  exact ⟨c,by simpa only [Fintype.card_fin] using hc,
    by simpa only [Fintype.card_fin] using hD,
    uniformWordType_total c hC,typeDomination_diagonal_psd assistedTypeAlphabet hp c hM⟩

#print axioms assistedType_exists_every_n

end PlatypusV2.PhaseBins
