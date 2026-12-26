module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! An exact, base-normalized numerical certificate for the fixed input of the
dimension-four platypus times the half amplitude-damping channel.
The separate channel/operational identifications are not asserted here. -/

namespace PlatypusV2.M4HalfDamping

noncomputable def eta (x : ℝ) := -x * Real.log x
noncomputable def b0 : ℝ := (16799 / 100000 : ℝ)
noncomputable def b1 : ℝ := (3103 / 300000 : ℝ)
noncomputable def b2 : ℝ := (161169 / 400000 : ℝ)
noncomputable def b3 : ℝ := (24831 / 400000 : ℝ)
noncomputable def e2 : ℝ := b0 + b3
noncomputable def eTrace : ℝ := (697507 / 1200000 : ℝ)
noncomputable def eDisc : ℝ := (396133267417 / 1440000000000 : ℝ)
noncomputable def ep : ℝ := (eTrace + Real.sqrt eDisc) / 2
noncomputable def em : ℝ := (eTrace - Real.sqrt eDisc) / 2

/-- Receiver and environment sums, in nats, at the displayed spectrum. -/
noncomputable def receiverNats : ℝ := 3*eta b0 + 3*eta b1 + eta b2 + eta b3
noncomputable def environmentNats : ℝ := eta ep + eta em + eta e2 + eta b0 + 2*eta b1
noncomputable def jointNats : ℝ := receiverNats - environmentNats

theorem receiver_trace :
    3*b0 + 3*b1 + b2 + b3 = 1 := by norm_num [b0, b1, b2, b3]

theorem environment_trace :
    ep + em + e2 + b0 + 2*b1 = 1 := by
  unfold ep em eTrace e2 b0 b1 b3
  ring

private theorem sqrt_bracket :
    (1048985313 / 2000000000 : ℝ) < Real.sqrt eDisc ∧ Real.sqrt eDisc < (2622463283 / 5000000000 : ℝ) := by
  constructor
  · apply (Real.lt_sqrt (by norm_num)).2
    norm_num [eDisc]
  · apply (Real.sqrt_lt' (by norm_num)).2
    norm_num [eDisc]

private theorem log_two :
    (13862943 / 20000000 : ℝ) ≤ Real.log (2 / 1 : ℝ) ∧ Real.log (2 / 1 : ℝ) ≤ (69314721 / 100000000 : ℝ) := by
  have e : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = (2 / 1 : ℝ) := by norm_num
  constructor
  · have h := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  · have h := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith

private theorem log_b0 :
    (9938911 / 25000000 : ℝ) ≤ Real.log (25000 / 16799 : ℝ) ∧ Real.log (25000 / 16799 : ℝ) ≤ (310591 / 781250 : ℝ) := by
  have e : (1 + (8201 / 41799 : ℝ)) / (1 - (8201 / 41799 : ℝ)) = (25000 / 16799 : ℝ) := by norm_num
  constructor
  · have h := Real.sum_range_le_log_div (x := (8201 / 41799 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  · have h := Real.log_div_le_sum_range_add (x := (8201 / 41799 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith

private theorem log_b1 :
    (20626499 / 50000000 : ℝ) ≤ Real.log (9375 / 6206 : ℝ) ∧ Real.log (9375 / 6206 : ℝ) ≤ (20626501 / 50000000 : ℝ) := by
  have e : (1 + (3169 / 15581 : ℝ)) / (1 - (3169 / 15581 : ℝ)) = (9375 / 6206 : ℝ) := by norm_num
  constructor
  · have h := Real.sum_range_le_log_div (x := (3169 / 15581 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  · have h := Real.log_div_le_sum_range_add (x := (3169 / 15581 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith

private theorem log_b2 :
    (1349149 / 6250000 : ℝ) ≤ Real.log (200000 / 161169 : ℝ) ∧ Real.log (200000 / 161169 : ℝ) ≤ (5396597 / 25000000 : ℝ) := by
  have e : (1 + (38831 / 361169 : ℝ)) / (1 - (38831 / 361169 : ℝ)) = (200000 / 161169 : ℝ) := by norm_num
  constructor
  · have h := Real.sum_range_le_log_div (x := (38831 / 361169 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  · have h := Real.log_div_le_sum_range_add (x := (38831 / 361169 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith

private theorem log_b3 :
    (678293 / 100000000 : ℝ) ≤ Real.log (25000 / 24831 : ℝ) ∧ Real.log (25000 / 24831 : ℝ) ≤ (678297 / 100000000 : ℝ) := by
  have e : (1 + (169 / 49831 : ℝ)) / (1 - (169 / 49831 : ℝ)) = (25000 / 24831 : ℝ) := by norm_num
  constructor
  · have h := Real.sum_range_le_log_div (x := (169 / 49831 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  · have h := Real.log_div_le_sum_range_add (x := (169 / 49831 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith

private theorem log_e2 :
    (1661763 / 20000000 : ℝ) ≤ Real.log (100000 / 92027 : ℝ) ∧ Real.log (100000 / 92027 : ℝ) ≤ (8308819 / 100000000 : ℝ) := by
  have e : (1 + (7973 / 192027 : ℝ)) / (1 - (7973 / 192027 : ℝ)) = (100000 / 92027 : ℝ) := by norm_num
  constructor
  · have h := Real.sum_range_le_log_div (x := (7973 / 192027 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  · have h := Real.log_div_le_sum_range_add (x := (7973 / 192027 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith

private theorem log_em :
    (9627871 / 100000000 : ℝ) ≤ Real.log (937500000 / 851447651 : ℝ) ∧ Real.log (937500000 / 851447651 : ℝ) ≤ (77023 / 800000 : ℝ) := by
  have e : (1 + (86052349 / 1788947651 : ℝ)) / (1 - (86052349 / 1788947651 : ℝ)) = (937500000 / 851447651 : ℝ) := by norm_num
  constructor
  · have h := Real.sum_range_le_log_div (x := (86052349 / 1788947651 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  · have h := Real.log_div_le_sum_range_add (x := (86052349 / 1788947651 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith

private theorem log_ep :
    (14815617 / 25000000 : ℝ) ≤ Real.log (12000000000 / 6634490939 : ℝ) ∧ Real.log (12000000000 / 6634490939 : ℝ) ≤ (7407809 / 12500000 : ℝ) := by
  have e : (1 + (5365509061 / 18634490939 : ℝ)) / (1 - (5365509061 / 18634490939 : ℝ)) = (12000000000 / 6634490939 : ℝ) := by norm_num
  constructor
  · have h := Real.sum_range_le_log_div (x := (5365509061 / 18634490939 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  · have h := Real.log_div_le_sum_range_add (x := (5365509061 / 18634490939 : ℝ)) (by norm_num) (by norm_num) 8
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    linarith

private theorem log_inv_b0 :
    (178385045 / 100000000 : ℝ) ≤ Real.log (100000 / 16799 : ℝ) := by
  have e : (100000 / 16799 : ℝ) = (25000 / 16799 : ℝ) * (2:ℝ)^2 := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  linarith [log_b0.1, log_two.1]

private theorem log_inv_b1 :
    (457141271 / 100000000 : ℝ) ≤ Real.log (300000 / 3103 : ℝ) := by
  have e : (300000 / 3103 : ℝ) = (9375 / 6206 : ℝ) * (2:ℝ)^6 := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  linarith [log_b1.1, log_two.1]

private theorem log_inv_b2 :
    (90901067 / 100000000 : ℝ) ≤ Real.log (400000 / 161169 : ℝ) := by
  have e : (400000 / 161169 : ℝ) = (200000 / 161169 : ℝ) * (2:ℝ)^1 := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  linarith [log_b2.1, log_two.1]

private theorem log_inv_b3 :
    (277937130 / 100000000 : ℝ) ≤ Real.log (400000 / 24831 : ℝ) := by
  have e : (400000 / 24831 : ℝ) = (25000 / 24831 : ℝ) * (2:ℝ)^4 := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  linarith [log_b3.1, log_two.1]

private theorem log_inv_e2 :
    Real.log (400000 / 92027 : ℝ) ≤ (146938293 / 100000000 : ℝ) := by
  have e : (400000 / 92027 : ℝ) = (100000 / 92027 : ℝ) * (2:ℝ)^2 := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  linarith [log_e2.2, log_two.2]

private theorem log_inv_em :
    Real.log (30000000000 / 851447651 : ℝ) ≤ (356201509 / 100000000 : ℝ) := by
  have e : (30000000000 / 851447651 : ℝ) = (937500000 / 851447651 : ℝ) * (2:ℝ)^5 := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  linarith [log_em.2, log_two.2]

private theorem log_inv_ep :
    Real.log (12000000000 / 6634490939 : ℝ) ≤ (7407809 / 12500000 : ℝ) := by
  have e : (12000000000 / 6634490939 : ℝ) = (12000000000 / 6634490939 : ℝ) * (2:ℝ)^0 := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  linarith [log_ep.2, log_two.2]

private theorem eta_b0 : (16799 / 100000 : ℝ) * (178385045 / 100000000 : ℝ) ≤ eta b0 := by
  have hp : 0 < b0 := by norm_num [b0]
  unfold eta
  have he : Real.log (1 / b0) = -Real.log b0 := by
    rw [Real.log_div one_ne_zero hp.ne', Real.log_one, zero_sub]
  have hp' : (16799 / 100000 : ℝ) = b0 := by norm_num [b0]
  have hq : (1 : ℝ)/b0 = (100000 / 16799 : ℝ) := by norm_num [b0]
  have hl := log_inv_b0
  rw [← hq, he] at hl
  rw [hp']
  linarith only [mul_le_mul_of_nonneg_left hl hp.le]

private theorem eta_b1 : (3103 / 300000 : ℝ) * (457141271 / 100000000 : ℝ) ≤ eta b1 := by
  have hp : 0 < b1 := by norm_num [b1]
  unfold eta
  have he : Real.log (1 / b1) = -Real.log b1 := by
    rw [Real.log_div one_ne_zero hp.ne', Real.log_one, zero_sub]
  have hp' : (3103 / 300000 : ℝ) = b1 := by norm_num [b1]
  have hq : (1 : ℝ)/b1 = (300000 / 3103 : ℝ) := by norm_num [b1]
  have hl := log_inv_b1
  rw [← hq, he] at hl
  rw [hp']
  linarith only [mul_le_mul_of_nonneg_left hl hp.le]

private theorem eta_b2 : (161169 / 400000 : ℝ) * (90901067 / 100000000 : ℝ) ≤ eta b2 := by
  have hp : 0 < b2 := by norm_num [b2]
  unfold eta
  have he : Real.log (1 / b2) = -Real.log b2 := by
    rw [Real.log_div one_ne_zero hp.ne', Real.log_one, zero_sub]
  have hp' : (161169 / 400000 : ℝ) = b2 := by norm_num [b2]
  have hq : (1 : ℝ)/b2 = (400000 / 161169 : ℝ) := by norm_num [b2]
  have hl := log_inv_b2
  rw [← hq, he] at hl
  rw [hp']
  linarith only [mul_le_mul_of_nonneg_left hl hp.le]

private theorem eta_b3 : (24831 / 400000 : ℝ) * (277937130 / 100000000 : ℝ) ≤ eta b3 := by
  have hp : 0 < b3 := by norm_num [b3]
  unfold eta
  have he : Real.log (1 / b3) = -Real.log b3 := by
    rw [Real.log_div one_ne_zero hp.ne', Real.log_one, zero_sub]
  have hp' : (24831 / 400000 : ℝ) = b3 := by norm_num [b3]
  have hq : (1 : ℝ)/b3 = (400000 / 24831 : ℝ) := by norm_num [b3]
  have hl := log_inv_b3
  rw [← hq, he] at hl
  rw [hp']
  linarith only [mul_le_mul_of_nonneg_left hl hp.le]

private theorem eta_e2 : eta e2 ≤ (92027 / 400000 : ℝ) * (146938293 / 100000000 : ℝ) := by
  have hp : 0 < e2 := by norm_num [e2, b0, b3]
  have hpl : (92027 / 400000 : ℝ) ≤ e2 := by norm_num [e2, b0, b3]
  have hpu : e2 ≤ (92027 / 400000 : ℝ) := by norm_num [e2, b0, b3]
  have hq : (1 : ℝ) / (92027 / 400000 : ℝ) = (400000 / 92027 : ℝ) := by norm_num
  have hl : Real.log (1/e2) ≤ (146938293 / 100000000 : ℝ) := by
    calc
      _ ≤ Real.log (1/(92027 / 400000 : ℝ)) := Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) hpl)
      _ ≤ _ := by rw [hq]; exact log_inv_e2
  unfold eta
  rw [Real.log_div one_ne_zero hp.ne', Real.log_one, zero_sub] at hl
  linarith only [mul_le_mul_of_nonneg_left hl hp.le, mul_le_mul_of_nonneg_right hpu
      (show 0 ≤ (146938293 / 100000000 : ℝ) by norm_num)]

private theorem eta_em : eta em ≤ (340579061 / 12000000000 : ℝ) * (356201509 / 100000000 : ℝ) := by
  have hp : 0 < em := by unfold em eTrace; linarith [sqrt_bracket.1, sqrt_bracket.2]
  have hpl : (851447651 / 30000000000 : ℝ) ≤ em := by unfold em eTrace; linarith [sqrt_bracket.1, sqrt_bracket.2]
  have hpu : em ≤ (340579061 / 12000000000 : ℝ) := by unfold em eTrace; linarith [sqrt_bracket.1, sqrt_bracket.2]
  have hq : (1 : ℝ) / (851447651 / 30000000000 : ℝ) = (30000000000 / 851447651 : ℝ) := by norm_num
  have hl : Real.log (1/em) ≤ (356201509 / 100000000 : ℝ) := by
    calc
      _ ≤ Real.log (1/(851447651 / 30000000000 : ℝ)) := Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) hpl)
      _ ≤ _ := by rw [hq]; exact log_inv_em
  unfold eta
  rw [Real.log_div one_ne_zero hp.ne', Real.log_one, zero_sub] at hl
  linarith only [mul_le_mul_of_nonneg_left hl hp.le, mul_le_mul_of_nonneg_right hpu
      (show 0 ≤ (356201509 / 100000000 : ℝ) by norm_num)]

private theorem eta_ep : eta ep ≤ (16586227349 / 30000000000 : ℝ) * (7407809 / 12500000 : ℝ) := by
  have hp : 0 < ep := by unfold ep eTrace; linarith [sqrt_bracket.1, sqrt_bracket.2]
  have hpl : (6634490939 / 12000000000 : ℝ) ≤ ep := by unfold ep eTrace; linarith [sqrt_bracket.1, sqrt_bracket.2]
  have hpu : ep ≤ (16586227349 / 30000000000 : ℝ) := by unfold ep eTrace; linarith [sqrt_bracket.1, sqrt_bracket.2]
  have hq : (1 : ℝ) / (6634490939 / 12000000000 : ℝ) = (12000000000 / 6634490939 : ℝ) := by norm_num
  have hl : Real.log (1/ep) ≤ (7407809 / 12500000 : ℝ) := by
    calc
      _ ≤ Real.log (1/(6634490939 / 12000000000 : ℝ)) := Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) hpl)
      _ ≤ _ := by rw [hq]; exact log_inv_ep
  unfold eta
  rw [Real.log_div one_ne_zero hp.ne', Real.log_one, zero_sub] at hl
  linarith only [mul_le_mul_of_nonneg_left hl hp.le, mul_le_mul_of_nonneg_right hpu
      (show 0 ≤ (7407809 / 12500000 : ℝ) by norm_num)]

/-- Strict literal scalar certificate in nats. Dividing by log 2 gives
a fixed witness exceeding 0.6039 bits. -/
theorem fixed_input_nats_gt :
    (6039 / 10000 : ℝ) * Real.log 2 < jointNats := by
  unfold jointNats receiverNats environmentNats
  linarith only [eta_b0, eta_b1, eta_b2, eta_b3,
    eta_e2, eta_em, eta_ep, log_two.2]

/-- The certified scalar inequality gives the desired strict comparison when the
separately stated operational upper/lower bounds are available, all in bits. -/
theorem strict_superadditivity_of_physical_links
    {jointCap singleCap dampingCap : ℝ}
    (hlower : jointNats / Real.log 2 ≤ jointCap)
    (hupper : singleCap ≤ 596589 / 1000000)
    (hdamping : dampingCap = 0) :
    singleCap + dampingCap < jointCap := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj : (6039 / 10000 : ℝ) < jointNats / Real.log 2 :=
    (lt_div_iff₀ hlog).2 fixed_input_nats_gt
  linarith

#print axioms receiver_trace
#print axioms environment_trace
#print axioms fixed_input_nats_gt
#print axioms strict_superadditivity_of_physical_links

end PlatypusV2.M4HalfDamping
