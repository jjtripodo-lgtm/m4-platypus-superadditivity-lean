module
public import PlatypusV2.PlaneResetEntropy
public import PlatypusV2.M4QutritCoordinate

@[expose] public section
namespace PlatypusV2.PlaneM4Specialization
open PlaneConcavity PlaneEntropyChain PlaneResetEntropy PlaneSectorDensity HeterogeneousPlatypus M4ScalarMaximum
set_option maxHeartbeats 800000

theorem flat_plane_perspective_eq_M4 (p : ℝ) (_hp : 0 ≤ p) (hp' : p ≤ 1) :
    let z := 1-(1-(2/3:ℝ))*p
    z * J (1-(1/2:ℝ)) (Real.binEntropy (1/2:ℝ)) ((2/3:ℝ)*p/z) = pureCoherent (1-p) := by
  let z := 1-(1-(2/3:ℝ))*p
  let a := (2/3:ℝ)*p/z
  let x := 1-(1-(1/2:ℝ))*a
  have hz : 0 < z := by dsimp [z]; linarith
  have hza : z*a = (2/3:ℝ)*p := by
    dsimp [a]
    field_simp [hz.ne']
  have hzr : z*(1-x)=p/3 := by
    change z*(1-(1-(1-(1/2:ℝ))*a))=_
    linear_combination (1/2:ℝ)*hza
  have hzl : z*x = (1+2*(1-p))/3 := by
    dsimp [z] at *
    linear_combination -hzr
  have hout : 1-z=p/3 := by dsimp [z]; ring
  have hbin := binary_grouping p (2/3) hz
  change Real.binEntropy p + p*Real.binEntropy (2/3) =
    Real.binEntropy z + z*Real.binEntropy a at hbin
  have hhalf : Real.binEntropy (1/2:ℝ) = Real.log 2 := by
    simp [one_div]
  have hreset : Real.binEntropy (2/3:ℝ) + (2/3:ℝ)*Real.log 2 = Real.log 3 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1-(2/3:ℝ)=1/3 by norm_num]
    simp only [Real.negMulLog_def]
    rw [Real.log_div (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
      Real.log_div one_ne_zero (by norm_num : (3:ℝ) ≠ 0),Real.log_one]
    ring
  have hxEnt : Real.binEntropy z+z*Real.binEntropy x =
      Real.negMulLog ((1+2*(1-p))/3)+2*Real.negMulLog (p/3) := by
    have hreg : Real.negMulLog (z*x)+Real.negMulLog (z*(1-x)) =
        Real.negMulLog z+z*Real.binEntropy x := by
      rw [Real.negMulLog_mul,Real.negMulLog_mul,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring
    rw [hzl,hzr] at hreg
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub z,hout]
    linarith only [hreg]
  have hpow : pureCoherent (1-p) = Real.binEntropy p+p*Real.log 3 -
      (Real.negMulLog ((1+2*(1-p))/3)+2*Real.negMulLog (p/3)) := by
    unfold pureCoherent H
    rw [show 1-(1-p)=p by ring,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub p]
    simp only [Real.negMulLog_def]
    ring
  rw [hpow,←hxEnt]
  change z*J (1-(1/2:ℝ)) (Real.binEntropy (1/2:ℝ)) a = _
  have hsym : Real.binEntropy ((1-(1/2:ℝ))*a)=Real.binEntropy x := by
    unfold x
    rw [Real.binEntropy_one_sub]
  unfold J
  rw [hsym,hhalf]
  linear_combination -hbin + (Real.log 2)*hza +p*hreset


#print axioms flat_plane_perspective_eq_M4
end PlatypusV2.PlaneM4Specialization
