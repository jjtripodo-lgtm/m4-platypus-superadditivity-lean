module
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

namespace PlatypusV2.M4FiniteQuadrature
open Set MeasureTheory
open scoped BigOperators

/-- Compact finite-dimensional convex hull via one fixed-length padded
Carathéodory simplex. The continuous map itself is a finite sum. -/
theorem compact_convexHull_of_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  by_cases hn : s.Nonempty
  · obtain ⟨x₀,h₀⟩ := hn
    let D := Fin (Module.finrank ℝ E+1)
    let B : Set (D → E) := Set.pi Set.univ (fun _ => s)
    let W : Set (D → ℝ) := Set.Icc 0 1 ∩ {w | ∑ i, w i = 1}
    let K := W ×ˢ B
    let F (y : (D → ℝ) × (D → E)) : E := ∑ i, y.1 i • y.2 i
    have hC : Continuous (fun w : D → ℝ => ∑ i, w i) := by fun_prop
    have hcW : IsCompact W := isCompact_Icc.inter_right (isClosed_singleton.preimage hC)
    have hcK : IsCompact K := hcW.prod (isCompact_univ_pi (fun _ => hs))
    have hcF : Continuous F := by
      unfold F
      fun_prop
    have H : F '' K = convexHull ℝ s := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨w,z⟩,⟨hw,hz⟩,rfl⟩
        apply (convex_convexHull ℝ s).sum_mem (t:=Finset.univ)
          (fun i _ => hw.1.1 i) hw.2
        intro i _
        exact subset_convexHull ℝ s (hz i (Set.mem_univ i))
      · intro y hy
        obtain ⟨I, hI, z, w, hz, hInd, hw, hSum, hval⟩ := eq_pos_convex_span_of_mem_convexHull hy
        have hdim : Fintype.card I ≤ Fintype.card D := by
          rw [Fintype.card_fin]
          exact hInd.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)
        obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hdim
        let w' : D → ℝ := Function.extend e w 0
        let z' : D → E := Function.extend e z (fun _ => x₀)
        have hw₀ : ∀ i, 0≤w' i := by
          intro i
          by_cases h : ∃ a, e a=i
          · obtain ⟨a,rfl⟩ := h
            dsimp only [w']
            rw [e.injective.extend_apply]
            exact (hw a).le
          · dsimp only [w']
            rw [Function.extend_apply' _ _ _ h]
            exact le_rfl
        have hw₁ : ∑ i, w' i=1 :=
          (Finset.sum_extend_zero_of_injective w e.injective (fun _ => Finset.mem_univ _)).trans hSum
        have hz' : z'∈B := by
          intro i _
          by_cases h : ∃ a, e a=i
          · obtain ⟨a,rfl⟩ := h
            dsimp only [z']
            rw [e.injective.extend_apply]
            exact hz ⟨a,rfl⟩
          · dsimp only [z']
            rw [Function.extend_apply' _ _ _ h]
            exact h₀
        have he : (fun i => w' i • z' i) = Function.extend e (fun i => w i • z i) 0 := by
          funext i
          by_cases h : ∃ a, e a=i
          · obtain ⟨a,rfl⟩ := h
            dsimp only [w',z']
            rw [e.injective.extend_apply,e.injective.extend_apply,e.injective.extend_apply]
          · dsimp only [w',z']
            rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h,
              Function.extend_apply' _ _ _ h]
            simp
        have hw₂ (i : D) : w' i ≤ 1 := by
          rw [← hw₁]
          exact Finset.single_le_sum (fun j _ => hw₀ j) (Finset.mem_univ i)
        refine ⟨(w',z'),⟨⟨⟨hw₀,hw₂⟩,hw₁⟩,hz'⟩,?_⟩
        change (∑ i, w' i • z' i)=y
        simp_rw [congrFun he]
        exact (Finset.sum_extend_zero_of_injective _ e.injective (fun _ => Finset.mem_univ _)).trans hval
    rw [←H]
    exact hcK.image hcF
  · rw [Set.not_nonempty_iff_eq_empty.mp hn,convexHull_empty]
    exact isCompact_empty

/-- Finite exact positive quadrature of any declared list of continuous
functions on [0,1], obtained from the compact moment curve barycenter. -/
theorem exists_exact_finite_cubature {J : Type} [Fintype J] (f : ℝ → J → ℝ) (hf : Continuous f) :
    ∃ (I : Type) (_ : Fintype I) (nodes weights : I → ℝ),
      (∀ i, nodes i ∈ Set.Icc 0 1) ∧ (∀ i, 0<weights i) ∧
      (∑ i, weights i)=1 ∧
      ∀ j, (∑ i, weights i * f (nodes i) j) = ∫ t in (0:ℝ)..1, f t j := by
  let μ := volume.restrict (Set.Icc (0:ℝ) 1)
  let s := f '' Set.Icc (0:ℝ) 1
  have hμ : IsProbabilityMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ,Real.volume_Icc]
    norm_num⟩
  have hfi : Integrable f μ := hf.integrableOn_Icc
  have hInt : (∫ t, f t ∂μ) ∈ convexHull ℝ s := by
    have hc : IsCompact s := isCompact_Icc.image hf
    apply (convex_convexHull ℝ s).integral_mem (compact_convexHull_of_compact hc).isClosed _ hfi
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Set.Icc (0:ℝ) 1) measurableSet_Icc] with t ht
    exact subset_convexHull ℝ s ⟨t,ht,rfl⟩
  obtain ⟨I,hI,z,w,hz,hInd,hw,hS,hZ⟩ := eq_pos_convex_span_of_mem_convexHull hInt
  have hpre (i : I) : ∃ t ∈ Set.Icc (0:ℝ) 1, f t=z i := hz ⟨i,rfl⟩
  choose t ht htz using hpre
  refine ⟨I,hI,t,w,ht,hw,hS,?_⟩
  intro j
  have H := congrArg (fun z : J → ℝ => z j) hZ
  simp only [Fintype.sum_apply,Pi.smul_apply,smul_eq_mul] at H
  simp_rw [htz]
  rw [H]
  have hP := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) j).integral_comp_comm hfi
  change (∫ t, f t j ∂μ) = (∫ t, f t ∂μ) j at hP
  rw [← hP]
  dsimp only [μ]
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

theorem exists_finite_power_quadrature (D : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (nodes weights : I → ℝ),
      (∀ i, nodes i ∈ Set.Icc 0 1) ∧ (∀ i, 0<weights i) ∧
      (∑ i, weights i)=1 ∧
      ∀ n : ℕ, n≤D → (∑ i, weights i * (nodes i)^n) = 1/((n:ℝ)+1) := by
  let f (x : ℝ) (i : Fin (D+1)) := x^i.val
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨I,hI,t,w,ht,hw,hS,h⟩ := exists_exact_finite_cubature f hf
  refine ⟨I,hI,t,w,ht,hw,hS,?_⟩
  intro n hn
  have H := h ⟨n,by omega⟩
  change (∑ i, w i * (t i)^n) = (∫ x in (0:ℝ)..1, x^n) at H
  rw [H,integral_pow]
  simp


/-- Evaluation of the polynomial Beta integral, deduced from the existing
Complex Gamma identity rather than a floating-point approximation. -/
theorem beta_integral_nat (a b : ℕ) :
    (∫ x in (0:ℝ)..1, x^a*(1-x)^b) = ((a.factorial:ℝ)*b.factorial)/(a+b+1).factorial := by
  have hu : 0 < Complex.re ((a:ℂ)+1) := by rw [Complex.add_re,Complex.natCast_re,Complex.one_re]; positivity
  have hv : 0 < Complex.re ((b:ℂ)+1) := by rw [Complex.add_re,Complex.natCast_re,Complex.one_re]; positivity
  have he := Complex.betaIntegral_eq_Gamma_mul_div ((a:ℂ)+1) ((b:ℂ)+1) hu hv
  have hh : ((a:ℂ)+1)+((b:ℂ)+1) = ((a+b+1:ℕ):ℂ)+1 := by push_cast; ring
  rw [hh,Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial] at he
  simp only [Complex.betaIntegral, add_sub_cancel_right, Complex.cpow_natCast] at he
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  exact he

/-- One positive 1D quadrature rule simultaneously integrates every
polynomial of the required Beta family. -/
theorem exists_finite_beta_quadrature (D : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (nodes weights : I → ℝ),
      (∀ i, nodes i ∈ Set.Icc 0 1) ∧ (∀ i, 0<weights i) ∧
      (∑ i, weights i)=1 ∧ ∀ a b : ℕ, a≤D → b≤D →
        (∑ i, weights i * (nodes i)^a * (1-nodes i)^b) =
          ((a.factorial:ℝ)*b.factorial)/(a+b+1).factorial := by
  let f (x : ℝ) (j : Fin (D+1) × Fin (D+1)) := x^j.1.val*(1-x)^j.2.val
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨I,hI,t,w,ht,hw,hS,h⟩ := exists_exact_finite_cubature f hf
  refine ⟨I,hI,t,w,ht,hw,hS,?_⟩
  intro a b ha hb
  have H := h (⟨a,by omega⟩,⟨b,by omega⟩)
  change (∑ i, w i * ((t i)^a * (1-t i)^b)) = (∫ x in (0:ℝ)..1, x^a*(1-x)^b) at H
  calc
    _ = ∑ i, w i * ((t i)^a * (1-t i)^b) := by simp only [mul_assoc]
    _ = _ := H.trans (beta_integral_nat a b)

namespace Radial

noncomputable def coord (u v : ℝ) (d : Fin 3) : ℝ :=
  if d=0 then u else if d=1 then (1-u)*v else (1-u)*(1-v)

theorem coord_nonneg {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) (d : Fin 3) :
    0 ≤ coord u v d := by
  unfold coord
  split_ifs
  · exact hu.1
  · exact mul_nonneg (sub_nonneg.mpr hu.2) hv.1
  · exact mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2)

theorem coord_sum (u v : ℝ) : ∑ d : Fin 3, coord u v d = 1 := by
  simp [Fin.sum_univ_three,coord]
  ring

end Radial

/-- An actual finite positive weighted simplex law integrates every
Dirichlet(1,1,1) radial monomial of degree at most D. -/
theorem exists_finite_dirichlet3_quadrature (D : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (r : I → Fin 3 → ℝ) (w : I → ℝ),
      (∀ i d, 0≤r i d) ∧ (∀ i, ∑ d, r i d=1) ∧
      (∀ i, 0≤w i) ∧ (∑ i, w i)=1 ∧
      ∀ a b c : ℕ, a+b+c≤D →
        (∑ i, w i*(r i 0)^a*(r i 1)^b*(r i 2)^c) =
          2*(a.factorial:ℝ)*b.factorial*c.factorial/(a+b+c+2).factorial := by
  obtain ⟨I,hI,t,w,ht,hw,hS,hB⟩ := exists_finite_beta_quadrature (D+1)
  let r (ij : I × I) := Radial.coord (t ij.1) (t ij.2)
  let W (ij : I × I) := 2*w ij.1*(1-t ij.1)*w ij.2
  have hMom (a b c : ℕ) (h : a+b+c≤D) :
      (∑ ij, W ij*(r ij 0)^a*(r ij 1)^b*(r ij 2)^c) =
        2*(a.factorial:ℝ)*b.factorial*c.factorial/(a+b+c+2).factorial := by
    have hcell (i j : I) :
        W (i,j)*(r (i,j) 0)^a*(r (i,j) 1)^b*(r (i,j) 2)^c =
          2*(w i*(t i)^a*(1-t i)^(b+c+1))*
            (w j*(t j)^b*(1-t j)^c) := by
      simp only [W,r,Radial.coord]
      norm_num [Radial.coord]
      simp only [mul_pow, pow_add,pow_one]
      ring
    rw [Fintype.sum_prod_type]
    simp_rw [hcell,← Finset.mul_sum,← Finset.sum_mul]
    rw [← Finset.mul_sum]
    have hh1 := hB a (b+c+1) (by omega) (by omega)
    have hh2 := hB b c (by omega) (by omega)
    rw [hh1,hh2,show a+(b+c+1)+1=a+b+c+2 by omega]
    have hB1 : ((b+c+1).factorial:ℝ) ≠ 0 := by positivity
    have hB2 : ((a+b+c+2).factorial:ℝ) ≠ 0 := by positivity
    field_simp [hB1,hB2]
  refine ⟨I×I,inferInstance,r,W,(fun i d => Radial.coord_nonneg (ht i.1) (ht i.2) d),
    (fun i => Radial.coord_sum _ _),(fun i => by
      unfold W
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hw _).le) (sub_nonneg.mpr (ht _).2)) (hw _).le),?_,hMom⟩
  have H := hMom 0 0 0 (by omega)
  norm_num [Nat.factorial] at H
  exact H

#print axioms beta_integral_nat
#print axioms exists_finite_dirichlet3_quadrature
#print axioms compact_convexHull_of_compact
#print axioms exists_exact_finite_cubature
#print axioms exists_finite_power_quadrature
end PlatypusV2.M4FiniteQuadrature
