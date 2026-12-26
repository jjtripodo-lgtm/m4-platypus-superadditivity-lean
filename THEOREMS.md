# Manuscript to Lean

Open the module by replacing dots with slashes and appending .lean. Short names in Solution and BellBridge use the CoherentM4Operational namespace. The JSON map contains the complete names. Only rows marked yes are configured in comparator.json.

| Manuscript | Module | Declaration | Protected target |
| --- | --- | --- | --- |
| Theorem 1.1, separate suprema and strict operational gain | [Solution](Solution.lean) | operational_superadditivity | yes |
| Theorem 1.1, rate exactly .6039 | [Solution](Solution.lean) | joint_rate_6039 | yes |
| Theorem 1.1, strict witness | [Solution](Solution.lean) | joint_rate_strictly_above_6039 | yes |
| Theorem 1.1, achievable excess over .596588 | [Solution](Solution.lean) | strict_achievable_rate_gap | yes |
| Section 1, tensor coordinates | [Solution](Solution.lean) | joint_factor_coordinates | yes |
| Section 1, receiver and environment bijections | [Solution](Solution.lean) | receiver_environment_permutations | yes |
| Theorem 2.2, all-use coherent upper | [Solution](Solution.lean) | m4_all_use_coherent_upper | no |
| Section 3, finite weak converse for M4 | [Solution](Solution.lean) | m4_finite_weak_converse | no |
| Section 3, finite weak converse for half damping | [Solution](Solution.lean) | half_finite_weak_converse | no |
| Section 3, arbitrary M4 code sequence | [Solution](Solution.lean) | m4_operational_upper | yes |
| Section 3, arbitrary half-damping code sequence | [Solution](Solution.lean) | half_operational_upper | yes |
| Section 6, equal unconditional Bell scores | [BellBridge](BellBridge.lean) | same_bell_score | no |
| Section 6, isometry rates are Kraus rates | [BellBridge](BellBridge.lean) | isometry_rate_is_kraus | no |
| Section 6, equal product suprema | [BellBridge](BellBridge.lean) | productQ_eq_kraus | no |
| Theorem 1.1, strict gain using only the Kraus predicate | [BellBridge](BellBridge.lean) | kraus_superadditivity | no |
| Section 2.3, fixed-plane upper bound | [PlatypusV2.PlaneActualUpper](PlatypusV2/PlaneActualUpper.lean) | fixed_plane_coherent_upper | no |
| Appendix A, weighted dual via its flat specialization | [PlatypusV2.PlaneWeightedQubit](PlatypusV2/PlaneWeightedQubit.lean) | plane_weighted_ensemble_dual | no |

The first eleven rows are literal endpoints. The next four are the Section 6 supplement. The last two locate the underlying matrix arguments. The weighted dual takes a general bias and a trace-pairing identity. Set each bias to one half for the flat qubit reset. These pointers do not claim that every intermediate step in the appendix follows the same route in Lean.

The null rate is included explicitly. The joint supremum uses extended reals. The general rate predicate quantifies over finite Kraus families. The strict conditional estimate of roughly 0.0525 qubits in Section 1 is illustrative and assumes additivity. It is outside the verified claim.
