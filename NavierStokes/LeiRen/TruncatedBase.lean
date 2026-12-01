/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.BaseForce
import Questions.NavierStokes

/-!
# The base expansion truncated after finitely many orders

## Motivation

What is left of the base flow, of its blowup and of its force, when its expansion is cut after
finitely many orders? The potentials, the pressure and the stresses of the base flow
`(u_B, p_B)` of the construction (`NavierStokes.AnnularSlowBase.velocity`,
`NavierStokes.AnnularSlowBase.pressure`) are sums over the orders `n = 0, 1, 2, …` of terms
`q ^ (b + 2 h n) f_n (X, η)` in the similarity variables, where `b` is the leading power and the
order `n ≥ 1` carries a cutoff `χ (a_n q)`; the velocity is the curl of the summed potential. On
a profile rectangle its Navier–Stokes residual is the force of a stress plus an error that is
smaller than every power of the similarity scale `q`
(`NavierStokes.AnnularSlowBase.residual_identity`, `NavierStokes.AnnularSlowBase.error_jetRate`).
This file is about the expansion cut after the order `N`: the sums of the orders `0, …, N`
without cutoffs, with the same decomposition of the residual into the force of the truncated
stress and an error. The default library proves the bound for this error inside the proof of the
flat bound, as a lemma (`NavierStokes.BaseResidual.finite_error_rate`). Here it is stated for
the base flows of the construction, together with the size of the truncated stress force on
circles around the axis and the velocity at the origin. The residual is the Navier–Stokes
residual at viscosity one (`NavierStokes.ProblemStatement.navierStokesResidual`).

The module belongs to question `truncation` (Hou's fourth question). The thought experiments
`truncate` and `truncate-cycles` of the site cut the waves and the correction cycles; here the
expansion of the base flow itself is cut, and the waves and the corrections do not enter.

## The idea

Every order of the expansion is a power of the similarity scale times a profile in the
similarity variables, and the power grows with the order. The expansion satisfies the equations
order by order. So the residual of the sum of the first orders splits into the force of the
truncated stress and an error, and the error is bounded by a power of the scale whose exponent
grows with the number of orders kept. The stress force is a finite sum whose first term is the
leading stress force of the full base flow, and the other terms are smaller by powers of the
scale. So on circles around the axis the stress force has the size of the leading term, for
every cut, and for cuts of high order the proved bound for the error is smaller than it, which
gives a lower bound for the whole residual. At the origin every order but the order zero
vanishes, so the velocity there is that of the base flow, for every cut.

## Main results

The definitions are for a cone certificate `H` and a modulation `v` of Theorem 4.6 (the
variables of `NavierStokes.AnnularSlowBase`) and `N : ℕ`. The statements marked **family** are
for every base flow of the family, that is, for every `H` and `v`.

* **definition** `NavierStokes.LeiRen.TruncatedBase.velocity`,
  `NavierStokes.LeiRen.TruncatedBase.pressure`: `velocity H v N`, `pressure H v N` are the
  velocity and the pressure of the orders `0, …, N` of the expansion, without cutoffs
  (`NavierStokes.BaseResidual.prefixVelocity`, `NavierStokes.BaseResidual.prefixPressure` for
  the coefficients of the profile).
* **definition** `NavierStokes.LeiRen.TruncatedBase.stressForce`: `stressForce H v N` is the
  stress force of the orders `0, …, N`, without cutoffs
  (`NavierStokes.BaseResidual.prefixStressForce`).
  `NavierStokes.LeiRen.TruncatedBase.error`: `error H v N` is the Navier–Stokes residual of
  `(velocity H v N, pressure H v N)` minus `stressForce H v N`.
* **definition** `NavierStokes.LeiRen.TruncatedBase.orderDivergence`: `orderDivergence d n X` is
  the pair of the two weighted radial divergences of the stress coefficients of order `n` at the
  point `(X, 0)` of the profile plane.
* **family** `NavierStokes.LeiRen.TruncatedBase.error_finiteJetRate`,
  `NavierStokes.LeiRen.TruncatedBase.eventually_error_jet_le`: along every approach to `q = 0`
  before time one that stays in a compact set of space-time with `lo ≤ X ≤ hi`
  (`NavierStokes.BaseResidual.PhysicalApproach`), for all `N` and `M` there is `K ≥ 0` such that
  eventually every derivative of order `m ≤ M` of the error, jointly in `(t, x)`, is at most
  `K q ^ (2 N h - 2 - M)` in norm.
* **family** `NavierStokes.LeiRen.TruncatedBase.repaired_finiteJetRate`: the same statement for
  every coefficient family `AssembledSlowBase.coefficients L B0 Z0 hI` with the finite residual
  identities, the generality of `ConstructedSlowBase.repaired_jetRate`.
* **family** `NavierStokes.LeiRen.TruncatedBase.eventually_jet_le`,
  `NavierStokes.LeiRen.TruncatedBase.eventually_error_le`: the same on the circles `t = 1 - q`,
  `r = √(2 q X)`, `z = 0` (`NavierStokes.BaseForce.planePoint`) for every `X ≥ 0`, all small
  `q > 0` and all angles; this is an approach of the kind above.
* **general lemma** `NavierStokes.LeiRen.TruncatedBase.order_ge_of_rate_nonneg`: for `h ≤ 1/1000`
  the exponent `2 N h - 2 - M` is nonnegative only if `N ≥ 1000 + 500 M`. The bound for `h` holds
  for every profile of the family (`NavierStokes.LeiRen.TruncatedBase.witness_order_ge`). This
  is a necessary condition for the proved upper bound, not a threshold for the error. In more
  detail (`NavierStokes.LeiRen.TruncatedBase.exponent_nonneg_iff`,
  `NavierStokes.LeiRen.TruncatedBase.rate_nonneg_iff`): for `h > 0` the exponent
  `2 N h - 2 - M` is nonnegative exactly for `N ≥ (2 + M) / (2 h)`; for `M = 0` this is
  `N ≥ 1 / h`. `NavierStokes.LeiRen.TruncatedBase.order_ge_of_exponent_nonneg` is the general
  form for a loss `c`. `NavierStokes.LeiRen.TruncatedBase.order_ge_of_leiRen_nonneg`: with the
  same bound for `h`, the exponent `2 h N - 3/2 - m` of Lei and Ren needs `N ≥ 750 + 500 m`.
  `NavierStokes.LeiRen.TruncatedBase.exists_order_forall_lt`: for every loss `c` the condition
  `N > c / (2 h)` holds from some order on.
* **family** `NavierStokes.LeiRen.TruncatedBase.eventually_error_bounded`,
  `NavierStokes.LeiRen.TruncatedBase.error_tendsto_zero`,
  `NavierStokes.LeiRen.TruncatedBase.error_tendsto_zero_of_large`: the upper bounds for the
  error. For `N ≥ (2 + M) / (2 h)` the derivatives of the error of order at most `M` are bounded
  along the approach, for `N > (2 + M) / (2 h)` they tend to zero, and so they do for all `N`
  from some order on.
* **family** `NavierStokes.LeiRen.TruncatedBase.velocity_smooth`,
  `NavierStokes.LeiRen.TruncatedBase.pressure_smooth`,
  `NavierStokes.LeiRen.TruncatedBase.divergence_zero`: the truncated field is smooth and
  divergence free. The truncated velocity and pressure are smooth before time one, and the
  truncated velocity is divergence free there
  (`NavierStokes.LeiRen.TruncatedBase.prefixVelocity_divergence_zero` for general smooth
  coefficients).
* **family** `NavierStokes.LeiRen.TruncatedBase.velocity_origin`: at the origin the truncated
  velocity is `(1 - t) ^ (-(1/2 + h)) j e_z` for every `N` and every `t < 1`, the value of the
  base velocity (`NavierStokes.LeiRen.TruncatedBase.velocity_origin_eq_base`), and its norm
  tends to infinity as `t ↑ 1` (`NavierStokes.LeiRen.TruncatedBase.velocity_axis_tendsto`).
  `NavierStokes.LeiRen.TruncatedBase.prefixVelocity_origin` is the statement for general smooth
  coefficients whose axial coefficients of positive order vanish at the axis point.
* **general lemma** `NavierStokes.LeiRen.TruncatedBase.prefixStress_eq_sum`,
  `NavierStokes.LeiRen.TruncatedBase.radialDivergence_prefix`,
  `NavierStokes.LeiRen.TruncatedBase.divergence_prefix_plane`: for `t < 1` the two stresses
  whose force is `stressForce H v N` are `∑ n ≤ N, q ^ (-(1 + h) + 2 h n) T_n (X, η)`, with
  `T_n` the stress coefficients of order `n`; their weighted radial divergences are finite sums
  of the same kind, and on the plane `z = 0` they are
  `∑ n ≤ N, q ^ (-(3/2 + h) + 2 h n) • orderDivergence d n X`. These hold for all smooth
  coefficients.
* **family** `NavierStokes.LeiRen.TruncatedBase.exists_stressForce_ge`: on a full true cone
  there are a radius `X` in the active annulus and `c > 0`, the same for all `N`, such that the
  truncated stress force is at least `c q ^ (-(3/2 + h))` on the circles `t = 1 - q`, `z = 0`,
  `r² / 2 = q X`, for small `q`. How small `q` must be may depend on `N`. In more detail
  (`NavierStokes.LeiRen.TruncatedBase.norm_prefixStressForce_ge`,
  `NavierStokes.LeiRen.TruncatedBase.norm_prefixStressForce_le`,
  `NavierStokes.LeiRen.TruncatedBase.eventually_stressForce_ge`,
  `NavierStokes.LeiRen.TruncatedBase.exists_stressForce_le`): on the circles with `X > 0`, for
  every `N`, the truncated stress force is at most `C q ^ (-(3/2 + h))` for `0 < q ≤ 1`, and at
  least `‖leadingDivergence H v X‖ / 2` times `q ^ (-(3/2 + h))` for small `q` at a radius where
  the weighted divergences `BaseForce.leadingDivergence H v X` of the leading stress are not
  both zero; on a full true cone the active annulus contains such a radius, one for all `N`.
* **family** `NavierStokes.LeiRen.TruncatedBase.exists_residual_ge`: on a full true cone there
  are a radius `X` in the active annulus and `c > 0` such that for every `N` with
  `(2 N + 1) h > 1/2` the Navier–Stokes residual of `(velocity H v N, pressure H v N)` is at
  least `c q ^ (-(3/2 + h))` on the circles `t = 1 - q`, `z = 0`, `r² / 2 = q X`, for small `q`
  (how small may depend on `N`); so for all `N` from some order on
  (`NavierStokes.LeiRen.TruncatedBase.exists_residual_ge_of_large`). In more detail
  (`NavierStokes.LeiRen.TruncatedBase.eventually_residual_ge`,
  `NavierStokes.LeiRen.TruncatedBase.eventually_residual_le`): on the circles with `X > 0`, for
  small `q`, the residual is at most `C q ^ (-(3/2 + h))` if `(2 N + 1) h ≥ 1/2`, and at least
  `‖leadingDivergence H v X‖ / 4` times `q ^ (-(3/2 + h))` if `(2 N + 1) h > 1/2` and
  `leadingDivergence H v X ≠ 0`. The condition `(2 N + 1) h > 1/2` says that the exponent
  `2 N h - 2` of the error bound is larger than `-(3/2 + h)`, and for `h ≤ 1/1000` it needs
  `N ≥ 250`.
* **construction** `NavierStokes.LeiRen.TruncatedBase.selected_error_finiteJetRate`,
  `NavierStokes.LeiRen.TruncatedBase.selected_velocity_origin`,
  `NavierStokes.LeiRen.TruncatedBase.selected_exists_stressForce_ge`,
  `NavierStokes.LeiRen.TruncatedBase.selected_exists_residual_ge`: the same for the profile
  `SelectedPrimary` of the construction of Theorem 1.1. So are
  `selected_eventually_error_jet_le`, `selected_eventually_error_le`, `selected_order_ge`,
  `selected_velocity_axis_tendsto` and `selected_exists_residual_ge_of_large`.

## Relations

* The bound for the error is the lemma `NavierStokes.BaseResidual.finite_error_rate` of the
  default library, applied with the inputs of
  `NavierStokes.ConstructedSlowBase.repaired_jetRate`. The module also uses the value
  `NavierStokes.AnnularSlowBase.origin` and the limit `NavierStokes.AnnularSlowBase.axis_tendsto`
  of the base flow at the origin and, from `NavierStokes/Robustness`, the circles
  `NavierStokes.BaseForce.planePoint`, the divergences `NavierStokes.BaseForce.leadingDivergence`
  of the leading stress and the radius of
  `NavierStokes.BaseForce.exists_leadingDivergence_ne_zero`.
* The statements are the counterparts, for the truncated sums, of statements for the summed
  base flow: its residual is a stress force plus an error that is smaller than every power of
  `q` (`NavierStokes.AnnularSlowBase.residual_identity`,
  `NavierStokes.AnnularSlowBase.error_jetRate`), and its stress force has the size
  `q ^ (-(3/2 + h))` with the same constant (`NavierStokes.BaseForce.eventually_stressForce_ge`).
* Inside the module, `error_finiteJetRate` is `repaired_finiteJetRate` for the coefficients of a
  base flow of the family, and `eventually_error_jet_le` unfolds it. `eventually_jet_le` and
  `eventually_error_le` are its cases on the circles. `order_ge_of_rate_nonneg` and
  `order_ge_of_leiRen_nonneg` are cases of `order_ge_of_exponent_nonneg`, and `witness_order_ge`
  is `order_ge_of_rate_nonneg` for a profile of the family. `velocity_origin` follows from
  `velocity_origin_eq_base` and `NavierStokes.AnnularSlowBase.origin`.
  `eventually_stressForce_ge` follows from `norm_prefixStressForce_ge`, which rests on
  `divergence_prefix_plane`. `eventually_residual_ge` joins `eventually_error_le` and
  `eventually_stressForce_ge`. `exists_stressForce_ge` and `exists_residual_ge` take the radius
  of `NavierStokes.BaseForce.exists_leadingDivergence_ne_zero`, and
  `exists_residual_ge_of_large` is `exists_residual_ge` with `exists_order_forall_lt`. The
  statements for the selected profile are the instances for `SelectedPrimary`.
* The flow of the construction with the stage sum cut after finitely many correction cycles is
  the subject of the module `NavierStokes.Quantitative.TruncatedFlow`. The statements here are
  about the base flow alone: the waves and the corrections of Sections 7 to 9 of the paper do
  not enter.
* No module of the libraries imports this one.

## What stays open

* All bounds for the error are upper bounds for the part of the residual of the truncated flow
  beyond its stress force. The stress force is not small: for every `N` it has the size
  `q ^ (-(3/2 + h))` on the circles of a radius where the weighted divergences of the leading
  stress are not both zero (`eventually_stressForce_ge`, `exists_stressForce_le`); on a full
  true cone the active annulus contains such a radius. This is the size of the stress force of
  the summed base flow (`NavierStokes.BaseForce.eventually_stressForce_ge`), which is the term
  that the waves of the construction cancel. No lower bound is proved for the error. The
  constants `K`, `C`, `c`, the radius `X` of the lower bounds and the orders `N₀` are
  existential; the constants of the upper bounds depend on `N`, `M` and the approach, and how
  small `q` must be for the lower bounds depends on `N` and is not computed.
* The thresholds `N ≥ (2 + M) / (2 h)` and `(2 N + 1) h > 1/2` are properties of the proved
  upper bound for the error, not thresholds for the error or for the residual themselves: for
  `(2 N + 1) h ≤ 1/2` the proved bound for the error is not smaller than the stress force, and
  no lower bound for the residual is proved. Of the exponent `h` of a profile this file uses
  only `0 < h ≤ 1/1000`, and no positive lower bound. So `N ≥ 1000 + 500 M` and `N ≥ 250` are
  necessary and are not proved sufficient: at `N = 1000 + 500 M` the first threshold holds
  exactly when `h = 1/1000`, and at `N = 250` the second exactly when `h > 1/1002`; larger
  orders work for smaller `h`. The two thresholds hold for all `N` from some order on
  (`exists_order_forall_lt`), and no fixed numerical order is verified here, for the selected
  profile or any other.
* The lower bound for the residual is for the pressure `pressure H v N`; other pressures are
  not considered.
* The statements hold for every base flow of the family (every `H` and `v`) under their stated
  hypotheses; the existence of a radius of the active annulus with a lower bound needs
  `FullTrueCone v` in addition, which the selected profile has. The statements for the selected
  profile are for the one profile that the construction selects; that profile exists by choice.

## Implementation notes

Unlike the bound for the summed base flow, the bounds for the error need no cutoff scales:
there is no upper bound for the radius `hi` of the approach, and `lo` need not be `0` (for
`lo > hi` or `hi < 0` there is no nontrivial approach and the statements are empty).

The paper states the bound for the finite truncations as the estimate (5.25) of Proposition
5.3, `q ^ (2 h (N + 1) - K_m)` for all `0 < q ≤ 1`, with a loss `K_m` that does not depend on
`N`, and does not evaluate `K_m`. The exponent `2 N h - 2 - M` proved here is this form with
`K_M = 2 + 2 h + M`, for small `q` (eventually along the approach). Lei and Ren state the
corresponding bound for their truncated background: the residual of the sum through the order
`N`, with the stress force removed, is at most a constant times
`λ ^ (2 δ (N + 1) - 3 - 2 δ - 2 m)` in the derivatives of order at most `m`. In the variables of
this library, `q = λ ^ 2` and `h = δ / 2`, this is `q ^ (2 h N - 3/2 - m)`, the loss
`3/2 + 2 h + m`. The exponent proved here is smaller by `1/2`. This compares the exponents of
two upper bounds, each for the coefficient construction of its own paper; both concern the
residual with the stress force removed and derivatives in space-time. This file proves the
bound for the family of the default library, eventually along an approach, and does not
transfer the exponent of Lei and Ren to that family. With their exponent the error would be
smaller than the stress force for every `N ≥ 0`, since `-(3/2 + h) < 2 h N - 3/2`.

This file uses these declarations of other modules. From the default library:
`finite_error_rate` (`NavierStokes.Base.Bounds.Residual`), the bound itself;
`regularDomain_open`, `innerBox_subset_regularDomain`, `regular_fields_eq`
(`NavierStokes.Base.Construction.ConstructedSlowBase`), the inputs with which the default
library applies it; `radialDivergence_sum` (`NavierStokes.Base.Slow.Residual.Matching`), the
additivity of the radial divergence; and `physicalUncutPrefix_germ`
(`NavierStokes.Base.Construction.PrefixIdentity`), the uncut prefix as a finite profile near a
point. From `NavierStokes.Robustness.BaseForce`: `planeApproach`, the approach along the
circles, and `exists_angle_Icc`, the reduction of an angle to `[0, 2π]`. From
`NavierStokes.Robustness.StressForce`: `physicalChart_plane`, the chart on the plane `z = 0`;
`norm_divergence_le` and `norm_stressForce_le`, the stress force at a plane point against the
two weighted radial divergences.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*, Proposition 5.3, estimate (5.25) (the
  residual of the finite truncations), and Proposition 5.5 (the residual identity (5.41)).
* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part I*,
  arXiv:2609.35406v3, Section 8.3, Lemma 8.4, estimate (8.67): the residual of a finite
  truncation.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.LeiRen.TruncatedBase

open ProblemStatement SlowBorelBase BaseResidual DiagonalResidual CorrectionInitialization
open AnnularSlowBase (coefficients coefficients_smooth)
open BaseForce (planePoint divergencePair leadingDivergence)

open NavierStokes.ConstructedSlowBase (regularDomain_open innerBox_subset_regularDomain
  regular_fields_eq)
open NavierStokes.BaseForce (planeApproach exists_angle_Icc)
open NavierStokes.BaseForce (physicalChart_plane norm_divergence_le norm_stressForce_le)
open NavierStokes.SlowResidualMatching (radialDivergence_sum)
open NavierStokes.BasePrefixIdentity (physicalUncutPrefix_germ)

/-! ### The exponent of the bound -/

/-- For `h > 0` and a loss `c`, the exponent `2 N h - c` is nonnegative exactly when
`N ≥ c / (2 h)`.

Why it matters: it turns a statement about the exponent of an upper bound into a condition on
the order `N` of the cut.
Proof idea: divide by `2 h > 0`. -/
theorem exponent_nonneg_iff {h : ℝ} (hh : 0 < h) (c : ℝ) (N : ℕ) :
    0 ≤ 2 * (N : ℝ) * h - c ↔ c / (2 * h) ≤ N := by
  rw [div_le_iff₀ (mul_pos two_pos hh), sub_nonneg, show (N : ℝ) * (2 * h) = 2 * N * h by ring]

/-- For `h > 0` the exponent `2 N h - 2 - M` of the bound of this file for the derivatives of
order at most `M` is nonnegative exactly when `N ≥ (2 + M) / (2 h)`. This is a property of the
proved upper bound, not a threshold for the error itself. -/
theorem rate_nonneg_iff {h : ℝ} (hh : 0 < h) (N M : ℕ) :
    0 ≤ 2 * (N : ℝ) * h - 2 - M ↔ (2 + (M : ℝ)) / (2 * h) ≤ N := by
  rw [← exponent_nonneg_iff hh, sub_sub]

/-- For `h ≤ 1/1000` an exponent `2 N h - c` is nonnegative only if `N ≥ 500 c`.

Why it matters: the library has `h ≤ 1/1000` for every profile, so this gives a number for the
order of the cut that a nonnegative exponent needs, for every loss `c`.
Proof idea: `c ≤ 2 N h ≤ 2 N / 1000`. -/
theorem order_ge_of_exponent_nonneg {h c : ℝ} (hle : h ≤ 1 / 1000) {N : ℕ}
    (hc : 0 ≤ 2 * (N : ℝ) * h - c) : 500 * c ≤ N := by
  linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) N)]

/-- For `h ≤ 1/1000` the exponent `2 N h - 2 - M` of the bound of this file is nonnegative only
if `N ≥ 1000 + 500 M`; for the error itself (`M = 0`) only if `N ≥ 1000`. This is a property of
the proved upper bound, not a threshold for the error itself.

Why it matters: it says how far the expansion must be carried before the proved bound
`K q ^ (2 N h - 2 - M)` for the error of the cut expansion stays bounded as `q → 0`: at least
`1000` orders, and `500` more for every derivative. It is a necessary condition, for every
`h ≤ 1/1000`; it is not shown to be sufficient.
Proof idea: `order_ge_of_exponent_nonneg` with the loss `c = 2 + M`. -/
@[answers truncation : lemma]
theorem order_ge_of_rate_nonneg {h : ℝ} (hle : h ≤ 1 / 1000) {N M : ℕ}
    (hr : 0 ≤ 2 * (N : ℝ) * h - 2 - M) : 1000 + 500 * M ≤ N := by
  have hc := order_ge_of_exponent_nonneg (c := 2 + M) (N := N) hle (by linarith)
  have hN : ((1000 + 500 * M : ℕ) : ℝ) ≤ N := by
    push_cast
    linarith
  exact_mod_cast hN

/-- For `h ≤ 1/1000`, the bound of this library (Lei and Ren have `δ < 1/200`, that is
`h < 1/400`), the exponent `2 h N - 3/2 - m` that the estimate of Lei and Ren (Part I, Lemma
8.4) gives in the variables `q = λ ^ 2`, `h = δ / 2` is nonnegative only if `N ≥ 750 + 500 m`;
for `m = 0` only if `N ≥ 750`, where the exponent of this file needs `N ≥ 1000`.

Why it matters: it puts the exponent of Lei and Ren beside the exponent proved here in the
same terms, the order of the cut that a nonnegative exponent needs. It compares two upper
bounds; the exponent of Lei and Ren is not proved here.
Proof idea: `order_ge_of_exponent_nonneg` with the loss `c = 3/2 + m`. -/
theorem order_ge_of_leiRen_nonneg {h : ℝ} (hle : h ≤ 1 / 1000) {N m : ℕ}
    (hr : 0 ≤ 2 * (N : ℝ) * h - 3 / 2 - m) : 750 + 500 * m ≤ N := by
  have hc := order_ge_of_exponent_nonneg (c := 3 / 2 + m) (N := N) hle (by linarith)
  have hN : ((750 + 500 * m : ℕ) : ℝ) ≤ N := by
    push_cast
    linarith
  exact_mod_cast hN

/-- For every loss `c` there is an order `N₀` such that `N > c / (2 h)` for all `N ≥ N₀`. So
for `h > 0` the conditions of this file on `N` hold from some order on: `N > (2 + M) / (2 h)`
is this form with `c = 2 + M`, and `(2 N + 1) h > 1/2` follows from it with `c = 1/2`.

Why it matters: the statements that hold "from some order on" get their order from here. The
order is not computed, because no positive lower bound for `h` is used.
Proof idea: the natural numbers are unbounded. -/
theorem exists_order_forall_lt (h c : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c / (2 * h) < N := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (c / (2 * h))
  exact ⟨N₀, fun N hN ↦ hN₀.trans_le (by exact_mod_cast hN)⟩

/-! ### Every coefficient family of the constructed base -/

section Constructed

variable {S : Set ℝ} {h C rho inner : ℝ} {U : Set ℂ}
  {base : Fin 5 → SimilarityProfile.InnerProfile} {s : GlobalSlowProfiles.Scheme S h C}
  {A : SlowRecursion.LocalHierarchy rho U h C base}
  (L : GlobalSlowProfiles.Localization s A inner)
  (B0 : GlobalSlowProfiles.BaseAgreement s A inner)
  (Z0 : AssembledSlowBase.ZeroOrderSolved s inner) (hI : Icc (-1 : ℝ) 1 ⊆ S)

/-- **The error of a finite truncation, for every constructed coefficient family.** Let `d` be
the coefficient family `AssembledSlowBase.coefficients L B0 Z0 hI` of a scheme `s` with the
finite residual identities, `0 < h < 1/2`, and `N`, `M` natural numbers. Along every approach
`l` to `q = 0` before time one that stays in a compact set of space-time with `lo ≤ X ≤ hi`,
the Navier–Stokes residual of the uncut sum of the orders `0, …, N` minus the stress force of
these orders has finite jet rate `2 N h - 2 - M` up to the order `M`: there is `K ≥ 0` such
that eventually every derivative of order `m ≤ M` is at most `K q ^ (2 N h - 2 - M)` in norm.
This is the estimate (5.25) of Proposition 5.3 of the paper for small `q` (eventually along
the approach; the paper states it for all `0 < q ≤ 1`), with the loss `K_M = 2 + 2 h + M`, in
the generality of `ConstructedSlowBase.repaired_jetRate`, with the same inputs for
`BaseResidual.finite_error_rate`. No cutoff scales enter, so there is no upper bound for `hi`
and `lo` need not be `0` (for `lo > hi` or `hi < 0` there is no nontrivial approach and the
statement is empty). It is an upper bound for the part of the residual beyond the stress
force; the stress force is not bounded by it, and for the base flows of the construction it is
not small at the radii where the leading stress has nonzero weighted divergences
(`eventually_stressForce_ge`; for the summed base flow it is the term that the waves of the
construction cancel); `K` is existential.

Why it matters: the bound for the cut expansion, which the default library proves inside another
proof, becomes a statement of its own, in the generality in which the default library states the
bound for the summed base.
Proof idea: the lemma `BaseResidual.finite_error_rate` of the default library, with the inputs
that the default library gives it for the summed base. -/
theorem repaired_finiteJetRate {l : Filter SpaceTime} {lo hi : ℝ} (hh : 0 < h)
    (hh1 : h < 1 / 2) (P : PhysicalApproach l h lo hi)
    (hf : FiniteIdentities h C (AssembledSlowBase.coefficients L B0 Z0 hI)
      (GlobalSlowProfiles.asSlowProfiles s)) (N M : ℕ) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ navierStokesResidual
          (prefixVelocity N h C (AssembledSlowBase.coefficients L B0 Z0 hI))
          (prefixPressure N h C (AssembledSlowBase.coefficients L B0 Z0 hI)) z.1 z.2 -
        prefixStressForce N h C (AssembledSlowBase.coefficients L B0 Z0 hI) z)
      M (2 * (N : ℝ) * h - 2 - M) :=
  finite_error_rate hh hh1 P (div_pos L.inner_pos (by norm_num))
    (AssembledSlowBase.coefficients_smooth L B0 Z0 hI)
    (fun n _ hX _ _ ↦ AssembledSlowBase.coefficients_stress_zero_left L B0 Z0 hI n hX.2.le)
    (GlobalSlowProfiles.asSlowProfiles s) hf (regularDomain_open hI)
    (innerBox_subset_regularDomain hI hh hh1 lo hi) N
    (fun j ↦ AssembledSlowBase.extendedCoefficient s hI j 0)
    (fun j ↦ AssembledSlowBase.extendedCoefficient s hI j 1)
    (fun j ↦ AssembledSlowBase.extendedCoefficient s hI j 2)
    (fun j _ ↦ (AssembledSlowBase.extendedCoefficient_contDiff s hI j 0).contDiffOn)
    (fun j _ ↦ (AssembledSlowBase.extendedCoefficient_contDiff s hI j 1).contDiffOn)
    (fun j _ ↦ (AssembledSlowBase.extendedCoefficient_contDiff s hI j 2).contDiffOn)
    (fun j _ _ hw hx ↦ (regular_fields_eq hI j hw hx).2.2)
    (fun j _ _ hw hx ↦ (regular_fields_eq hI j hw hx).2.1)
    (fun j _ _ hw hx ↦ (regular_fields_eq hI j hw hx).1)
    (fun _ hw ↦ hw.2) M

end Constructed

/-! ### The truncated velocity at the origin and the truncated stresses -/

section Coefficients

/-- At a chart point `y = (q, w)` where the coefficients of all positive orders vanish, the
uncut prefix through any order `J` is the coefficient of order zero. -/
theorem uncutPrefix_eq_leading {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : ℝ)
    (J : ℕ) {f : ℕ → Inner → V} {y : Chart} (hz : ∀ j, 0 < j → f j y.2 = 0) :
    uncutPrefix h f J y = f 0 y.2 := by
  rw [uncutPrefix_eq_sum, Finset.sum_eq_single 0]
  · simp [powerCoefficient]
  · intro j _ hj
    simp [powerCoefficient, hz j (Nat.pos_of_ne_zero hj)]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos J)) h0

/-- **The truncated velocity at the origin.** For `0 < h < 1/2` and smooth coefficients `d`
whose axial coefficients of positive order vanish at `(X, η) = (0, 0)`, the velocity of the
uncut sum of the orders `0, …, J` at the origin is `(1 - t) ^ (-A) U₀ (0, 0) e_z` for every
`t < 1`, with `A = 1/2 + h`, for every `J`. The summed base velocity has the same value at the
origin, for every strictly increasing sequence of cutoff scales
(`BaseResidual.baseVelocity_at_origin`, a separate theorem).

Why it matters: the blowup of the velocity at the origin comes from the order zero alone, so
no cut of the expansion changes it.
Proof idea: on the axis the velocity is the value of the first potential times `e_z`. At the
chart point `(1 - t, (0, 0))` the uncut sum for this potential reduces to its term of order
zero (`uncutPrefix_eq_leading`), whose value at the axis is `U₀ (0, 0)`. -/
theorem prefixVelocity_origin (J : ℕ) {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {d : Coefficients}
    (hd : SmoothCoefficients d) (C : ℝ) (hz : ∀ j, 0 < j → d.axial j (0, 0) = 0) {t : ℝ}
    (ht : t < 1) :
    prefixVelocity J h C d (t, 0) =
      ((1 - t) ^ (-CoordinateAlgebra.A h) * d.axial 0 (0, 0)) • coordinateVector 2 := by
  have hp : (AxisymmetricFields.profilePoint t (0 : Space)).1 < 1 := ht
  have hH := (physicalUncutPrefix_smoothAt hh hh1 (bundleComponent_smooth hd C 0)
    (-CoordinateAlgebra.A h) J hp).differentiableAt (by simp)
  have hK := (physicalUncutPrefix_smoothAt hh hh1 (bundleComponent_smooth hd C 1)
    (1 / 2 - CoordinateAlgebra.A h) J hp).differentiableAt (by simp)
  have hchart : physicalChart h (t, (0, 0)) = (1 - t, (0, 0)) := by
    simpa only [sub_sub_cancel, zero_div] using physicalChart_plane hh hh1 (sub_pos.mpr ht) 0
  change AxisymmetricFields.velocity (prefixStream J h C d) (prefixSwirl J h C d) (t, 0) = _
  unfold prefixStream prefixSwirl
  rw [AxisymmetricFields.velocity_on_axis _ _ t 0 hH hK (by simp) (by simp)]
  change (physicalUncutPrefix h (-CoordinateAlgebra.A h) (bundleComponent C d 0) J
    (t, (0, 0))) • _ = _
  unfold physicalUncutPrefix
  rw [hchart, uncutPrefix_eq_leading]
  · change ((1 - t) ^ (-CoordinateAlgebra.A h) *
      ProfileHistories.average (d.axial 0) (0, 0)) • _ = _
    rw [ProfileHistories.average_at_axis]
  · intro j hj
    change ProfileHistories.average (d.axial j) (0, 0) = 0
    rw [ProfileHistories.average_at_axis]
    exact hz j hj

/-- **Every finite truncation is divergence free.** For `0 < h < 1/2` and smooth coefficients
`d` the velocity of the uncut sum of the orders `0, …, J` has zero divergence at every time
`t < 1` and every point, the axis included: it is the curl of a smooth potential. -/
theorem prefixVelocity_divergence_zero (J : ℕ) {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {d : Coefficients} (hd : SmoothCoefficients d) (C : ℝ) {t : ℝ} (ht : t < 1) (x : Space) :
    spatialDivergence (prefixVelocity J h C d) t x = 0 := by
  have hs : ∀ (b : ℝ) (i : Fin 7), ContDiffOn ℝ 2
      (physicalUncutPrefix h b (bundleComponent C d i) J) (Iio 1 ×ˢ (univ : Set Inner)) :=
    fun b i _ hp ↦ ((physicalUncutPrefix_smoothAt hh hh1 (bundleComponent_smooth hd C i) b J
      hp.1).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffWithinAt
  exact AxisymmetricFields.divergence_velocity_on (hs _ 0) (hs _ 1) ht x

/-- **The stresses of a finite truncation.** For `0 < h < 1/2` and `t < 1` the two stresses
whose force is `prefixStressForce J h C d` (that is,
`BaseResidual.stressForce (prefixStressTheta J h C d) (prefixStressAxial J h C d)`, the force
`-(∂_r + 2/r) T_θ e_θ - (∂_r + 1/r) T_z e_z`) are the finite sums
`∑ n ≤ J, q ^ (-A - 1/2 + 2 n h) T_n (X, η)` of the angular and of the axial stress
coefficients `T_n` of `d`, with `(q, X, η)` the similarity chart of the point and
`A = 1/2 + h`. These are the terms of order at most `J` of the stresses of the summed base,
without the cutoffs. -/
theorem prefixStress_eq_sum {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (C : ℝ) (d : Coefficients)
    (J : ℕ) {p : Chart} (hp : p.1 < 1) :
    prefixStressTheta J h C d p = ∑ n ∈ Finset.range (J + 1),
        (physicalChart h p).1 ^ (-CoordinateAlgebra.A h - 1 / 2 + 2 * (n : ℝ) * h) *
          d.stressTheta n (physicalChart h p).2 ∧
      prefixStressAxial J h C d p = ∑ n ∈ Finset.range (J + 1),
        (physicalChart h p).1 ^ (-CoordinateAlgebra.A h - 1 / 2 + 2 * (n : ℝ) * h) *
          d.stressAxial n (physicalChart h p).2 :=
  ⟨physicalUncutPrefix_eq_finiteProfile hh hh1 _ _ J hp,
    physicalUncutPrefix_eq_finiteProfile hh hh1 _ _ J hp⟩

/-- **The radial divergence of a finite truncation.** For `0 < h < 1/2`, smooth coefficients
`f n`, a weight `k` and `t < 1`, the weighted radial divergence `(∂_r + k/r)` of the uncut sum
`∑ n ≤ J, q ^ (b + 2 n h) f_n (X, η)` at a point with similarity chart `(q, X, η)` is
`∑ n ≤ J, q ^ (b + 2 n h - 1/2) (√(2X) ∂_X f_n + k f_n / √(2X)) (X, η)`. On the axis both sides
are zero, by the convention `x / 0 = 0`.

Why it matters: the stress force is made of two such divergences, so this writes the truncated
stress force as a finite sum over the orders.
Proof idea: near the point the uncut sum is a finite sum of pullbacks of profiles
(`physicalUncutPrefix_germ` of the default library); the radial divergence is additive and is
known for each pullback. -/
theorem radialDivergence_prefix {h b : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (k : ℝ)
    {f : ℕ → Inner → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n)) (J : ℕ) {p : Chart} (hp : p.1 < 1) :
    LeadingStress.radialDivergence k (physicalUncutPrefix h b f J) p =
      ∑ n ∈ Finset.range (J + 1), (physicalChart h p).1 ^ (b + 2 * (n : ℝ) * h - 1 / 2) *
        (Real.sqrt (2 * (physicalChart h p).2.1) *
            fderiv ℝ (f n) (physicalChart h p).2 (1, 0) +
          k * f n (physicalChart h p).2 / Real.sqrt (2 * (physicalChart h p).2.1)) := by
  have he := physicalUncutPrefix_germ hh hh1 b f J hp
  have hd : ∀ n, DifferentiableAt ℝ (f n) (SimilarityProfile.inner h p) :=
    fun n ↦ ((hf n).differentiable (by simp)).differentiableAt
  have h1 : LeadingStress.radialDivergence k (physicalUncutPrefix h b f J) p =
      LeadingStress.radialDivergence k (SlowExpansionResidual.finiteProfile J h b f) p := by
    unfold LeadingStress.radialDivergence SimilarityProfile.partialS
    rw [he.eq_of_nhds, he.fderiv_eq]
  rw [h1]
  unfold SlowExpansionResidual.finiteProfile
  rw [radialDivergence_sum _ _ _ _ (fun n _ ↦
    SimilarityProfile.pullback_differentiableAt hh hh1 hp (hd n))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [LeadingStress.radialDivergence_pullback hh hh1 k hp (hd n)]
  rfl

/-- The two weighted radial divergences of the stress coefficients of order `n` of `d` at the
point `(X, 0)` of the profile plane: `BaseForce.divergencePair` of the value and of the
`X`-derivative of the pair of stress coefficients, that is,
`(√(2X) ∂_X T_θ + 2 T_θ / √(2X), √(2X) ∂_X T_z + T_z / √(2X))`. The expression is defined for
every real `X`; for smooth coefficients and `X > 0` it is the pair of weighted radial
divergences, and for `X ≤ 0` it is zero by the conventions `√x = 0` for `x ≤ 0` and `x / 0 = 0`.
For the order zero of the coefficients of a profile this is `BaseForce.leadingDivergence`
(`orderDivergence_zero`). -/
def orderDivergence (d : Coefficients) (n : ℕ) (X : ℝ) : ℝ × ℝ :=
  divergencePair X (stressPair d n (X, 0)) (fderiv ℝ (stressPair d n) (X, 0) (1, 0))

/-- **The radial divergences of the truncated stresses on the plane `z = 0`.** For
`0 < h < 1/2`, smooth coefficients `d`, `q > 0` and every real `X`, at the chart point
`(t, s, z) = (1 - q, q X, 0)` the weighted radial divergences `(∂_r + 2/r) T_θ` and
`(∂_r + 1/r) T_z` of the stresses of the truncation through the order `J` are the pair
`∑ n ≤ J, q ^ (-(3/2 + h) + 2 n h) • orderDivergence d n X`. For `X ≥ 0` the chart point is the
circle `r² / 2 = q X` of the plane `z = 0` at the time `1 - q`.

Why it matters: on the circles of the plane `z = 0` the truncated stress force is a finite sum
of powers of `q` with fixed vectors, whose first term is that of the leading stress. The upper
and the lower bound for the stress force are read off this sum.
Proof idea: on the plane `z = 0` the similarity chart of the point is `(q, (X, 0))`, and
`radialDivergence_prefix` applies to the angular and to the axial stress, with the weights `2`
and `1`. -/
theorem divergence_prefix_plane {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (C : ℝ)
    {d : Coefficients} (hd : SmoothCoefficients d) (J : ℕ) {q : ℝ} (hq : 0 < q) (X : ℝ) :
    (LeadingStress.radialDivergence 2 (prefixStressTheta J h C d) (1 - q, (q * X, 0)),
        LeadingStress.radialDivergence 1 (prefixStressAxial J h C d) (1 - q, (q * X, 0))) =
      ∑ n ∈ Finset.range (J + 1),
        q ^ (-(3 / 2 + h) + 2 * (n : ℝ) * h) • orderDivergence d n X := by
  have hp : ((1 - q, (q * X, (0 : ℝ))) : Chart).1 < 1 := sub_lt_self 1 hq
  -- On the plane `z = 0` the similarity chart of the point is `(q, (X, 0))`.
  have hchart : physicalChart h (1 - q, (q * X, 0)) = (q, (X, 0)) := by
    rw [physicalChart_plane hh hh1 hq, mul_div_cancel_left₀ X hq.ne']
  -- The `X`-derivative of the pair of stress coefficients is the pair of the `X`-derivatives.
  have hpair : ∀ n, fderiv ℝ (stressPair d n) (X, 0) (1, 0) =
      (fderiv ℝ (d.stressTheta n) (X, 0) (1, 0), fderiv ℝ (d.stressAxial n) (X, 0) (1, 0)) := by
    intro n
    have ht := ((hd.stressTheta n).differentiable (by simp)).differentiableAt
      (x := ((X, 0) : Inner))
    have ha := ((hd.stressAxial n).differentiable (by simp)).differentiableAt
      (x := ((X, 0) : Inner))
    exact congrArg (fun L : Inner →L[ℝ] ℝ × ℝ ↦ L (1, 0))
      (ht.hasFDerivAt.prodMk ha.hasFDerivAt).fderiv
  have hexp : ∀ n : ℕ, -CoordinateAlgebra.A h - 1 / 2 + 2 * (n : ℝ) * h - 1 / 2 =
      -(3 / 2 + h) + 2 * (n : ℝ) * h := by
    intro n
    unfold CoordinateAlgebra.A
    ring
  -- The angular stress (weight `2`), then the axial stress (weight `1`).
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    change LeadingStress.radialDivergence 2 (physicalUncutPrefix h
      (-CoordinateAlgebra.A h - 1 / 2) (bundleComponent C d 3) J) (1 - q, (q * X, 0)) = _
    rw [radialDivergence_prefix hh hh1 2 (bundleComponent_smooth hd C 3) J hp, hchart]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hexp n]
    simp only [orderDivergence, divergencePair, hpair n, Prod.smul_fst, smul_eq_mul]
    rfl
  · rw [Prod.snd_sum]
    change LeadingStress.radialDivergence 1 (physicalUncutPrefix h
      (-CoordinateAlgebra.A h - 1 / 2) (bundleComponent C d 4) J) (1 - q, (q * X, 0)) = _
    rw [radialDivergence_prefix hh hh1 1 (bundleComponent_smooth hd C 4) J hp, hchart]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hexp n]
    simp only [orderDivergence, divergencePair, hpair n, Prod.smul_snd, smul_eq_mul]
    rfl

/-- For `0 < q ≤ 1` and `h ≥ 0` a finite sum `∑ n ≤ J, q ^ (e + 2 n h) • D n` in a normed space
has norm at most `q ^ e ∑ n ≤ J, ‖D n‖`. -/
theorem norm_sum_rpow_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : ℕ → E)
    (e : ℝ) {h q : ℝ} (hh : 0 ≤ h) (hq : 0 < q) (hq1 : q ≤ 1) (J : ℕ) :
    ‖∑ n ∈ Finset.range (J + 1), q ^ (e + 2 * (n : ℝ) * h) • D n‖ ≤
      q ^ e * ∑ n ∈ Finset.range (J + 1), ‖D n‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hq hq1
    (le_add_of_nonneg_right (by positivity))) (norm_nonneg _)

/-- For `0 < q ≤ 1` and `h ≥ 0` a finite sum `∑ n ≤ J, q ^ (e + 2 n h) • D n` in a normed space
has norm at least `q ^ e (‖D 0‖ - q ^ (2 h) ∑ 1 ≤ n ≤ J, ‖D n‖)`. -/
theorem le_norm_sum_rpow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : ℕ → E)
    (e : ℝ) {h q : ℝ} (hh : 0 ≤ h) (hq : 0 < q) (hq1 : q ≤ 1) (J : ℕ) :
    q ^ e * (‖D 0‖ - q ^ (2 * h) * ∑ n ∈ Finset.range J, ‖D (n + 1)‖) ≤
      ‖∑ n ∈ Finset.range (J + 1), q ^ (e + 2 * (n : ℝ) * h) • D n‖ := by
  rw [Finset.sum_range_succ']
  have h0 : ‖q ^ (e + 2 * ((0 : ℕ) : ℝ) * h) • D 0‖ = q ^ e * ‖D 0‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _), Nat.cast_zero, mul_zero,
      zero_mul, add_zero]
  have hrest : ‖∑ n ∈ Finset.range J, q ^ (e + 2 * ((n + 1 : ℕ) : ℝ) * h) • D (n + 1)‖ ≤
      q ^ e * (q ^ (2 * h) * ∑ n ∈ Finset.range J, ‖D (n + 1)‖) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _), ← mul_assoc,
      ← Real.rpow_add hq]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hq hq1 ?_)
      (norm_nonneg _)
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh]
  have htri := norm_sub_le
    (∑ n ∈ Finset.range J, q ^ (e + 2 * ((n + 1 : ℕ) : ℝ) * h) • D (n + 1) +
      q ^ (e + 2 * ((0 : ℕ) : ℝ) * h) • D 0)
    (∑ n ∈ Finset.range J, q ^ (e + 2 * ((n + 1 : ℕ) : ℝ) * h) • D (n + 1))
  rw [add_sub_cancel_left, h0] at htri
  rw [mul_sub]
  linarith

/-- **The truncated stress force at a plane point, from below.** For `0 < h < 1/2`, smooth
coefficients `d`, `0 < X`, `0 < q ≤ 1` and every angle `θ` the stress force of the truncation
through the order `J` at `planePoint X θ q` has norm at least `q ^ (-(3/2 + h))` times
`‖orderDivergence d 0 X‖ - q ^ (2 h) ∑ 1 ≤ n ≤ J, ‖orderDivergence d n X‖`. The norm of a pair
is the larger of the two absolute values.

Why it matters: for small `q` the term of order zero dominates, so the truncated stress force
has the size of the leading stress force whatever the order of the cut.
Proof idea: the stress force at a plane point is at least the norm of the pair of weighted
divergences (`norm_divergence_le` of `NavierStokes.Robustness.StressForce`), which is the finite
sum of `divergence_prefix_plane`; split off its first term (`le_norm_sum_rpow_smul`). -/
theorem norm_prefixStressForce_ge {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (C : ℝ)
    {d : Coefficients} (hd : SmoothCoefficients d) (J : ℕ) {X q : ℝ} (hX : 0 < X) (hq : 0 < q)
    (hq1 : q ≤ 1) (θ : ℝ) :
    q ^ (-(3 / 2 + h)) * (‖orderDivergence d 0 X‖ -
        q ^ (2 * h) * ∑ n ∈ Finset.range J, ‖orderDivergence d (n + 1) X‖) ≤
      ‖prefixStressForce J h C d (planePoint X θ q)‖ := by
  have hle := norm_divergence_le (prefixStressTheta J h C d) (prefixStressAxial J h C d) hX hq θ
  rw [divergence_prefix_plane hh hh1 C hd J hq X] at hle
  exact (le_norm_sum_rpow_smul _ _ hh.le hq hq1 J).trans hle

/-- **The truncated stress force at a plane point, from above.** For `0 < h < 1/2`, smooth
coefficients `d`, `0 < X`, `0 < q ≤ 1` and every angle `θ` the stress force of the truncation
through the order `J` at `planePoint X θ q` has norm at most twice `q ^ (-(3/2 + h))` times
`∑ n ≤ J, ‖orderDivergence d n X‖`.

Why it matters: with the lower bound it shows that the truncated stress force has the size
`q ^ (-(3/2 + h))` on these circles, at a radius where the leading divergences are not both
zero.
Proof idea: the stress force at a plane point is at most twice the norm of the pair of weighted
divergences (`norm_stressForce_le` of `NavierStokes.Robustness.StressForce`), and every term of
the sum of `divergence_prefix_plane` is at most `q ^ (-(3/2 + h))` times its vector for
`q ≤ 1`. -/
theorem norm_prefixStressForce_le {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (C : ℝ)
    {d : Coefficients} (hd : SmoothCoefficients d) (J : ℕ) {X q : ℝ} (hX : 0 < X) (hq : 0 < q)
    (hq1 : q ≤ 1) (θ : ℝ) :
    ‖prefixStressForce J h C d (planePoint X θ q)‖ ≤
      2 * (q ^ (-(3 / 2 + h)) * ∑ n ∈ Finset.range (J + 1), ‖orderDivergence d n X‖) := by
  have hle := norm_stressForce_le (prefixStressTheta J h C d) (prefixStressAxial J h C d) hX hq θ
  rw [divergence_prefix_plane hh hh1 C hd J hq X] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (norm_sum_rpow_smul_le _ _ hh.le hq hq1 J)
    zero_le_two)

/-- **The truncated stress force on the circles, from below.** For `0 < h < 1/2`, smooth
coefficients `d`, every `J` and `X > 0` with `orderDivergence d 0 X ≠ 0`, the stress force of
the truncation through the order `J` at `planePoint X θ q` has norm at least
`‖orderDivergence d 0 X‖ / 2` times `q ^ (-(3/2 + h))` for all small `q > 0` and all angles
`θ`. How small `q` must be depends on `J` and is not computed. -/
theorem eventually_prefixStressForce_ge {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (C : ℝ)
    {d : Coefficients} (hd : SmoothCoefficients d) (J : ℕ) {X : ℝ} (hX : 0 < X)
    (hL : orderDivergence d 0 X ≠ 0) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      ‖orderDivergence d 0 X‖ / 2 * q ^ (-(3 / 2 + h)) ≤
        ‖prefixStressForce J h C d (planePoint X θ q)‖ := by
  have hLpos : 0 < ‖orderDivergence d 0 X‖ := norm_pos_iff.2 hL
  have h1 : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      q ^ (2 * h) * ∑ n ∈ Finset.range J, ‖orderDivergence d (n + 1) X‖ ≤
        ‖orderDivergence d 0 X‖ / 2 := by
    have hz : Tendsto (fun q : ℝ ↦ q ^ (2 * h)) (𝓝 0) (𝓝 (0 ^ (2 * h))) :=
      (Real.continuousAt_rpow_const 0 (2 * h) (Or.inr (by positivity))).tendsto
    rw [Real.zero_rpow (by positivity)] at hz
    have ht := (hz.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul_const
      (∑ n ∈ Finset.range J, ‖orderDivergence d (n + 1) X‖)
    rw [zero_mul] at ht
    exact ht.eventually_le_const (half_pos hLpos)
  filter_upwards [h1, Ioc_mem_nhdsGT zero_lt_one] with q hq1 hq2 θ
  have hE : 0 < q ^ (-(3 / 2 + h)) := Real.rpow_pos_of_pos hq2.1 _
  have hforce := norm_prefixStressForce_ge hh hh1 C hd J hX hq2.1 hq2.2 θ
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hq1 ‖orderDivergence d 0 X‖) hE.le
  linarith

end Coefficients

/-! ### The base flows of the family -/

section Family

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- The velocity of the base expansion of the profile `(H, v)` truncated after the order `N`:
the curl of the potentials of the orders `0, …, N`, without cutoffs. It is
`BaseResidual.prefixVelocity N h C d` with `h = F.data.h`, `C = W.axis.normalization` and
`d = AnnularSlowBase.coefficients H v`. -/
def velocity (N : ℕ) : VelocityField :=
  prefixVelocity N F.data.h W.axis.normalization (coefficients H v)

/-- The pressure of the base expansion of the profile `(H, v)` truncated after the order `N`:
the sum of the pressure terms of the orders `0, …, N`, without cutoffs
(`BaseResidual.prefixPressure`). -/
def pressure (N : ℕ) : PressureField :=
  prefixPressure N F.data.h W.axis.normalization (coefficients H v)

/-- The stress force of the base expansion of the profile `(H, v)` truncated after the order
`N`: the force `-(∂_r + 2/r) T_θ e_θ - (∂_r + 1/r) T_z e_z` of the stresses of the orders
`0, …, N`, without cutoffs (`BaseResidual.prefixStressForce`; `prefixStress_eq_sum` writes the
two stresses as finite sums of the stress coefficients, and
`BasePrefixIdentity.prefixStressForce_eq` identifies the force off the axis with the force of
the stress primitives of the slow profiles, for coefficients with
`BasePrefixIdentity.CoefficientMatches`). It is not small: on the circles of a radius `X > 0`
with `leadingDivergence H v X ≠ 0` it has the size `q ^ (-(3/2 + h))`
(`eventually_stressForce_ge`, `exists_stressForce_le`), and on a full true cone the active
annulus contains such a radius (`exists_stressForce_ge`). This is the size of the stress force
of the summed base flow, which the waves of the construction cancel. -/
def stressForce (N : ℕ) : SpaceTime → Space :=
  prefixStressForce N F.data.h W.axis.normalization (coefficients H v)

/-- The error of the base expansion truncated after the order `N`: its Navier–Stokes residual
minus its stress force. -/
def error (N : ℕ) : SpaceTime → Space := fun z ↦
  navierStokesResidual (velocity H v N) (pressure H v N) z.1 z.2 - stressForce H v N z

/-- The truncated velocity is smooth before time one, the axis included. -/
theorem velocity_smooth (N : ℕ) : ContDiffOn ℝ ∞ (velocity H v N) past :=
  prefixVelocity_smooth F.data.h_pos F.data.h_lt_half (coefficients_smooth H v) N
    W.axis.normalization

/-- The truncated pressure is smooth before time one. -/
theorem pressure_smooth (N : ℕ) : ContDiffOn ℝ ∞ (pressure H v N) past :=
  prefixPressure_smooth F.data.h_pos F.data.h_lt_half (coefficients_smooth H v) N
    W.axis.normalization

/-- The truncated velocity is divergence free: `div (velocity H v N) = 0` at every time `t < 1`
and every point, for every base flow of the family and every `N`. -/
theorem divergence_zero (N : ℕ) {t : ℝ} (ht : t < 1) (x : Space) :
    spatialDivergence (velocity H v N) t x = 0 :=
  prefixVelocity_divergence_zero N F.data.h_pos F.data.h_lt_half (coefficients_smooth H v)
    W.axis.normalization ht x

/-- The residual identity of the truncated base: at every point the Navier–Stokes residual of
`(velocity H v N, pressure H v N)` is `stressForce H v N` plus `error H v N`. The error is
defined as the difference; `error_finiteJetRate` bounds it. -/
theorem residual_identity (N : ℕ) (z : SpaceTime) :
    navierStokesResidual (velocity H v N) (pressure H v N) z.1 z.2 =
      stressForce H v N z + error H v N z := by
  unfold error
  abel

/-- **The error of the truncated base flow.** For every base flow of the family (every cone
certificate `H` and modulation `v`), all `N` and `M`, and every approach `l` to `q = 0` before
time one that stays in a compact set of space-time with `lo ≤ X ≤ hi`, the error `error H v N`
of the expansion truncated after the order `N` has finite jet rate `2 N h - 2 - M` up to the
order `M` in the similarity scale `q`. `eventually_error_jet_le` is the unfolded statement.
This is the estimate (5.25) of Proposition 5.3 of the paper for small `q` (eventually along the
approach; the paper states it for all `0 < q ≤ 1`), with the loss `K_M = 2 + 2 h + M`. It is an
upper bound for the error, the part of the residual of the truncated flow beyond its stress
force. The stress force is not small where `leadingDivergence H v X ≠ 0`
(`eventually_stressForce_ge`; on a full true cone such a radius exists,
`exists_stressForce_ge`), and for the summed base flow it is the term that the waves of the
construction cancel. The constant in the rate is existential. No cutoff scales enter, so there
is no upper bound for `hi` and `lo` need not be `0` (`PhysicalApproach` does not ask that the
filter is nontrivial; for `lo > hi` or `hi < 0` there is no nontrivial approach and the
statement is empty).

Why it matters: it says how small the residual of the base expansion is, once its stress force
is taken away, when the expansion is cut after the order `N`: a power of `q` whose exponent
grows linearly in `N`. It is a statement about the base flow only.
Proof idea: `repaired_finiteJetRate` for the coefficients of the base flow, whose finite
residual identities the default library proves
(`EntranceAlignedBase.modulated_finiteIdentities`). -/
@[answers truncation : family]
theorem error_finiteJetRate {l : Filter SpaceTime} {lo hi : ℝ}
    (P : PhysicalApproach l F.data.h lo hi) (N M : ℕ) :
    FiniteJetRate l (fun z ↦ (cartesianChart F.data.h z).1) (error H v N) M
      (2 * (N : ℝ) * F.data.h - 2 - M) :=
  repaired_finiteJetRate
    (EntranceAlignedBase.smallLocalization W H v.profiles v.finiteModification ld.after_initial)
    (EntranceAlignedBase.smallBaseAgreement W H v.profiles v.finiteModification ld.after_initial)
    (EntranceAlignedBase.smallZeroOrder W H v.profiles v.finiteModification ld.after_initial)
    v.finiteModification.contains F.data.h_pos F.data.h_lt_half P
    (EntranceAlignedBase.modulated_finiteIdentities H v) N M

/-- **The error of the truncated base flow, unfolded.** For every base flow of the family, all
`N` and `M`, and every approach `l` to `q = 0` before time one that stays in a compact set of
space-time with `lo ≤ X ≤ hi`: there is a constant `K ≥ 0` such that eventually along `l`, for
every `m ≤ M`, the derivative of order `m`, jointly in `(t, x)`, of the Navier–Stokes residual
of the truncated flow minus its stress force has norm at most `K q ^ (2 N h - 2 - M)`, with `q`
the similarity scale of the point. This is an upper bound for the error, the part of the
residual of the truncated flow beyond its stress force. The stress force is not small where
`leadingDivergence H v X ≠ 0` (`eventually_stressForce_ge`; on a full true cone such a radius
exists, `exists_stressForce_ge`), and for the summed base flow it is the term that the waves of
the construction cancel. `K` is existential and depends on `N`, `M` and the approach.

Why it matters: it is `error_finiteJetRate` without the definition of a finite jet rate, so it
can be read alone.
Proof idea: unfold the definition in `error_finiteJetRate`. -/
theorem eventually_error_jet_le {l : Filter SpaceTime} {lo hi : ℝ}
    (P : PhysicalApproach l F.data.h lo hi) (N M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in l, ∀ m ≤ M,
      ‖iteratedFDeriv ℝ m (fun y : SpaceTime ↦
          navierStokesResidual (velocity H v N) (pressure H v N) y.1 y.2 - stressForce H v N y)
        z‖ ≤ K * (cartesianChart F.data.h z).1 ^ (2 * (N : ℝ) * F.data.h - 2 - M) :=
  error_finiteJetRate H v P N M

/-- **The derivatives of the error on the circles.** For every base flow of the family, all
`N` and `M` and every `X ≥ 0` there is `K ≥ 0` such that for all small `q > 0`, all angles `θ`
and all `m ≤ M` the derivative of order `m`, jointly in `(t, x)`, of the error of the truncated
flow, evaluated at `planePoint X θ q` (time `1 - q`, distance `√(2 q X)` from the axis, `z = 0`;
not the derivative along the circle), has norm at most
`K q ^ (2 N h - 2 - M)`. This is an upper bound for the error, the part of the residual beyond
the stress force. The stress force is not small where `leadingDivergence H v X ≠ 0`
(`eventually_stressForce_ge`; on a full true cone such a radius exists,
`exists_stressForce_ge`), and for the summed base flow it is the term that the waves of the
construction cancel. `K` is existential.

Why it matters: the circles `t = 1 - q`, `r² / 2 = q X`, `z = 0` are where the lower bounds for
the stress force are stated, so this is the form of the error bound that can be compared with
them.
Proof idea: the circles of a fixed `X` form an approach of the kind of `error_finiteJetRate`
(`planeApproach` of `NavierStokes.Robustness.BaseForce`), with every angle reduced to
`[0, 2π]`. -/
theorem eventually_jet_le (N M : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ, ∀ m ≤ M,
      ‖iteratedFDeriv ℝ m (error H v N) (planePoint X θ q)‖ ≤
        K * q ^ (2 * (N : ℝ) * F.data.h - 2 - M) := by
  obtain ⟨K, hK, hb⟩ := error_finiteJetRate H v
    (planeApproach F.data.h_pos F.data.h_lt_half hX) N M
  refine ⟨K, hK, ?_⟩
  rw [eventually_map, eventually_prod_principal_iff] at hb
  filter_upwards [hb, self_mem_nhdsWithin] with q hq hq0 θ m hm
  obtain ⟨θ', hθ', he⟩ := exists_angle_Icc X q θ
  have hb' := hq θ' hθ' m hm
  rw [← he]
  simpa only [BaseForce.cartesianChart_planePoint F.data.h_pos F.data.h_lt_half hX hq0]
    using hb'

/-- **The error on the circles.** For every base flow of the family, every `N` and every
`X ≥ 0` there is `K ≥ 0` such that the error of the truncated flow at `planePoint X θ q` has
norm at most `K q ^ (2 N h - 2)` for all small `q > 0` and all angles `θ`; on these circles
`q = 1 - t`. This is an upper bound for the error, the part of the residual beyond the stress
force. The stress force is not small where `leadingDivergence H v X ≠ 0`
(`eventually_stressForce_ge`; on a full true cone such a radius exists,
`exists_stressForce_ge`), and for the summed base flow it is the term that the waves of the
construction cancel. `K` is existential.

Why it matters: this is the bound for the error that the lower bound for the residual uses.
Proof idea: the case `M = 0` of `eventually_jet_le`. -/
theorem eventually_error_le (N : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      ‖error H v N (planePoint X θ q)‖ ≤ K * q ^ (2 * (N : ℝ) * F.data.h - 2) := by
  obtain ⟨K, hK, hb⟩ := eventually_jet_le H v N 0 hX
  refine ⟨K, hK, hb.mono fun q hq θ ↦ ?_⟩
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] using hq θ 0 le_rfl

/-- For every profile of the family, the exponent `2 N h - 2 - M` of `error_finiteJetRate` is
nonnegative only if `N ≥ 1000 + 500 M`, because `h ≤ 1/1000`. The condition is necessary and
is not proved sufficient: no positive lower bound for `h` is used. This is a property of the
proved upper bound, not a threshold for the error itself.

Why it matters: the bound `h ≤ 1/1000` holds for every profile of the family, so the number
`1000 + 500 M` applies to every base flow of the family.
Proof idea: `order_ge_of_rate_nonneg` with the bound `h ≤ 1/1000` of the axis data of the
profile. -/
theorem witness_order_ge (W : NominalProfile.Witness F) {N M : ℕ}
    (hr : 0 ≤ 2 * (N : ℝ) * F.data.h - 2 - M) : 1000 + 500 * M ≤ N :=
  order_ge_of_rate_nonneg W.axis.small.h_le hr

/-- **Boundedness from the order `(2 + M) / (2 h)` on.** For every base flow of the family and
`N ≥ (2 + M) / (2 h)`, the derivatives of order at most `M` of the error of the truncated flow
are bounded along every approach `l` as in `error_finiteJetRate`: there is `K ≥ 0` with
`‖D^m (error H v N) z‖ ≤ K` eventually along `l`, for all `m ≤ M`. The condition is sufficient;
boundedness is not proved for smaller `N`. This is an upper bound for the error, the part of
the residual beyond the stress force. The stress force is not small where
`leadingDivergence H v X ≠ 0` (`eventually_stressForce_ge`; on a full true cone such a radius
exists, `exists_stressForce_ge`), and for the summed base flow it is the term that the waves of
the construction cancel. `K` is existential. -/
theorem eventually_error_bounded {l : Filter SpaceTime} {lo hi : ℝ}
    (P : PhysicalApproach l F.data.h lo hi) {N M : ℕ}
    (hN : (2 + (M : ℝ)) / (2 * F.data.h) ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in l, ∀ m ≤ M, ‖iteratedFDeriv ℝ m (error H v N) z‖ ≤ K := by
  obtain ⟨K, hK, hb⟩ := error_finiteJetRate H v P N M
  have hr := (rate_nonneg_iff F.data.h_pos N M).2 hN
  refine ⟨K, hK, ?_⟩
  filter_upwards [hb, P.positive_small F.data.h_pos F.data.h_lt_half] with z hz hq m hm
  exact (hz m hm).trans (mul_le_of_le_one_right hK (Real.rpow_le_one hq.1.le hq.2 hr))

/-- **The error tends to zero beyond the order `(2 + M) / (2 h)`.** For every base flow of the
family and `N > (2 + M) / (2 h)`, every derivative of order `m ≤ M` of the error of the
truncated flow tends to zero along every approach `l` as in `error_finiteJetRate`. The condition
is sufficient; the limit is not proved for smaller `N`. It holds from some order on
(`error_tendsto_zero_of_large`). This concerns the error, the part of the residual beyond the
stress force, through its upper bound, whose constant is existential. The stress force is not
small where `leadingDivergence H v X ≠ 0` (`eventually_stressForce_ge`; on a full true cone such
a radius exists, `exists_stressForce_ge`), and for the summed base flow it is the term that the
waves of the construction cancel. -/
theorem error_tendsto_zero {l : Filter SpaceTime} {lo hi : ℝ}
    (P : PhysicalApproach l F.data.h lo hi) {N M m : ℕ} (hm : m ≤ M)
    (hN : (2 + (M : ℝ)) / (2 * F.data.h) < N) :
    Tendsto (fun z ↦ ‖iteratedFDeriv ℝ m (error H v N) z‖) l (𝓝 0) := by
  obtain ⟨K, -, hb⟩ := error_finiteJetRate H v P N M
  have hr : 0 < 2 * (N : ℝ) * F.data.h - 2 - M := by
    have h2 := (div_lt_iff₀ (mul_pos two_pos F.data.h_pos)).mp hN
    linarith
  have hlim : Tendsto (fun z ↦ K * (cartesianChart F.data.h z).1 ^
      (2 * (N : ℝ) * F.data.h - 2 - M)) l (𝓝 0) := by
    simpa only [Real.zero_rpow hr.ne', mul_zero] using
      (P.scale.rpow_const (Or.inr hr.le)).const_mul K
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hb.mono fun z hz ↦ hz m hm)
    hlim

/-- **From some order on, the error tends to zero.** For every base flow of the family, every
approach `l` as in `error_finiteJetRate` and every `M` there is an order `N₀` such that for all
`N ≥ N₀` every derivative of order `m ≤ M` of the error of the truncated flow tends to zero
along `l`. The order is existential: in the proof it is a natural number
`N₀ > (2 + M) / (2 h)` given by `exists_order_forall_lt`, which is more than `1000 + 500 M` and
is not computed, because no positive lower bound for `h` is used.
This concerns the error, the part of the residual beyond the stress force, through its upper
bound. The stress force is not small where `leadingDivergence H v X ≠ 0`
(`eventually_stressForce_ge`; on a full true cone such a radius exists,
`exists_stressForce_ge`), and for the summed base flow it is the term that the waves of the
construction cancel. -/
theorem error_tendsto_zero_of_large {l : Filter SpaceTime} {lo hi : ℝ}
    (P : PhysicalApproach l F.data.h lo hi) (M : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ m ≤ M,
      Tendsto (fun z ↦ ‖iteratedFDeriv ℝ m (error H v N) z‖) l (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := exists_order_forall_lt F.data.h (2 + (M : ℝ))
  exact ⟨N₀, fun N hN _ hm ↦ error_tendsto_zero H v P hm (hN₀ N hN)⟩

/-- At the origin the truncated velocity is the base velocity, for every `N`, every `t < 1`
and all parameters `upper`, `B` of the base flow: the positive orders vanish on the axis.

Why it matters: at the origin the cut of the expansion and the cutoffs of the summed base flow
make no difference.
Proof idea: both velocities are the term of order zero at the origin (`prefixVelocity_origin`,
`BaseResidual.baseVelocity_at_origin`), because the axial coefficients of positive order vanish
there. -/
theorem velocity_origin_eq_base (N : ℕ) (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) :
    velocity H v N (t, 0) = AnnularSlowBase.velocity H v upper B (t, 0) := by
  have hz : ∀ j, 0 < j → (coefficients H v).axial j (0, 0) = 0 := fun _ hj ↦
    (EntranceAlignedBase.modulated_positive_axis H v hj (by norm_num : |(0 : ℝ)| ≤ 1)).2.1
  exact (prefixVelocity_origin N F.data.h_pos F.data.h_lt_half (coefficients_smooth H v)
    W.axis.normalization hz ht).trans
    (baseVelocity_at_origin (AnnularSlowBase.scales_strictMono H v upper B) F.data.h_pos
      F.data.h_lt_half (coefficients_smooth H v) W.axis.normalization hz ht).symm

/-- **Truncation keeps the velocity at the origin.** For every base flow of the family, every
`N` and every `t < 1` the velocity of the expansion truncated after the order `N` is
`(1 - t) ^ (-A) j e_z` at the origin, with `A = 1/2 + h` and the axis amplitude `j > 0`, as for
the base flow (`AnnularSlowBase.origin`).

Why it matters: the blowup of the velocity at the origin, with its exact rate and constant, is
left after every cut of the base expansion.
Proof idea: `velocity_origin_eq_base` and the value `AnnularSlowBase.origin` of the base flow
at the origin. -/
@[answers truncation : family]
theorem velocity_origin (N : ℕ) {t : ℝ} (ht : t < 1) :
    velocity H v N (t, 0) =
      ((1 - t) ^ (-CoordinateAlgebra.A F.data.h) * W.axis.j) • coordinateVector 2 :=
  (velocity_origin_eq_base H v N 0 0 ht).trans (AnnularSlowBase.origin H v 0 0 ht)

/-- **Truncation does not remove the blowup at the origin.** For every base flow of the family
and every `N` the speed `‖velocity H v N (t, 0)‖` of the truncated flow at the origin tends to
infinity as `t ↑ 1`.

Why it matters: the cut expansion still blows up at the singular point, for every order of the
cut.
Proof idea: the speed at the origin is that of the base flow (`velocity_origin_eq_base`), which
tends to infinity (`AnnularSlowBase.axis_tendsto`). -/
theorem velocity_axis_tendsto (N : ℕ) :
    Tendsto (fun t : ℝ ↦ ‖velocity H v N (t, 0)‖) (𝓝[<] 1) atTop := by
  refine (AnnularSlowBase.axis_tendsto H v 0 0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [velocity_origin_eq_base H v N 0 0 ht]

/-- The weighted radial divergences of the order zero of the coefficients of a profile are
those of its leading stress, `BaseForce.leadingDivergence`. -/
theorem orderDivergence_zero (X : ℝ) :
    orderDivergence (coefficients H v) 0 X = leadingDivergence H v X := rfl

/-- **The truncated stress force is not small.** For every base flow of the family, every `N`
and every `X > 0` at which the weighted radial divergences `leadingDivergence H v X` of the
leading stress are not both zero, the stress force of the truncated flow at `planePoint X θ q`
has norm at least `‖leadingDivergence H v X‖ / 2` times `q ^ (-(3/2 + h))` for all small `q > 0`
and all angles `θ`. The constant is that of the summed base flow
(`BaseForce.eventually_stressForce_ge`); how small `q` must be depends on `N` and is not
computed. On a full true cone such a radius exists in the active annulus
(`exists_stressForce_ge`).

Why it matters: no cut of the base expansion makes its stress force small; the lower bound has
the constant of the summed base flow.
Proof idea: `eventually_prefixStressForce_ge` for the coefficients of the base flow, whose
divergences of order zero are those of the leading stress. -/
theorem eventually_stressForce_ge (N : ℕ) {X : ℝ} (hX : 0 < X)
    (hL : leadingDivergence H v X ≠ 0) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      ‖leadingDivergence H v X‖ / 2 * q ^ (-(3 / 2 + F.data.h)) ≤
        ‖stressForce H v N (planePoint X θ q)‖ :=
  eventually_prefixStressForce_ge F.data.h_pos F.data.h_lt_half W.axis.normalization
    (coefficients_smooth H v) N hX hL

/-- **The truncated stress force on the circles, from above.** For every base flow of the
family, every `N` and every `X > 0` there is `C ≥ 0` such that the stress force of the
truncated flow at `planePoint X θ q` has norm at most `C q ^ (-(3/2 + h))` for `0 < q ≤ 1` and
all angles `θ`. The constant is existential (the proof takes twice the sum of the norms of the
weighted divergences of the orders `0, …, N` at `X`).

Why it matters: with `eventually_stressForce_ge` the truncated stress force has the size
`q ^ (-(3/2 + h))` on these circles, from both sides.
Proof idea: `norm_prefixStressForce_le` for the coefficients of the base flow. -/
theorem exists_stressForce_le (N : ℕ) {X : ℝ} (hX : 0 < X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ θ : ℝ,
      ‖stressForce H v N (planePoint X θ q)‖ ≤ C * q ^ (-(3 / 2 + F.data.h)) :=
  ⟨2 * ∑ n ∈ Finset.range (N + 1), ‖orderDivergence (coefficients H v) n X‖, by positivity,
    fun _ hq hq1 θ ↦ (norm_prefixStressForce_le F.data.h_pos F.data.h_lt_half
      W.axis.normalization (coefficients_smooth H v) N hX hq hq1 θ).trans_eq (by ring)⟩

/-- **The truncated stress force is at least of the size `q ^ (-(3/2 + h))`.** On a full true
cone there are a radius `X` in the active annulus `X_a < X < X_b` and `c > 0` such that for
every `N` the stress force of the truncated flow at `planePoint X θ q` has norm at least
`c q ^ (-(3/2 + h))` for all small `q > 0` and all angles `θ`. The radius and the constant are
existential and do not depend on `N`; how small `q` must be depends on `N`. These points have
`t = 1 - q < 1` and tend to the singular point.

Why it matters: the force that the waves of the construction cancel is still there after every
cut of the base expansion, with one radius and one constant for all orders.
Proof idea: on a full true cone the leading divergences are not both zero at some radius of the
active annulus (`BaseForce.exists_leadingDivergence_ne_zero`); apply
`eventually_stressForce_ge` there. -/
@[answers truncation : family]
theorem exists_stressForce_ge (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
        c * q ^ (-(3 / 2 + F.data.h)) ≤ ‖stressForce H v N (planePoint X θ q)‖ := by
  obtain ⟨X, hX, hL⟩ := BaseForce.exists_leadingDivergence_ne_zero H v hcone
  exact ⟨X, hX, ‖leadingDivergence H v X‖ / 2, half_pos (norm_pos_iff.2 hL), fun N ↦
    eventually_stressForce_ge H v N ((NominalConeAssembly.activeLeft_pos W).trans hX.1) hL⟩

/-- **The residual of the truncated flow on the circles, from below.** For every base flow of
the family, every `N` with `(2 N + 1) h > 1/2` and every `X > 0` with
`leadingDivergence H v X ≠ 0`, the Navier–Stokes residual of the truncated flow
`(velocity H v N, pressure H v N)` at `planePoint X θ q` has norm at least
`‖leadingDivergence H v X‖ / 4` times `q ^ (-(3/2 + h))` for all small `q > 0` and all angles
`θ`. The condition on `N` makes the proved bound `K q ^ (2 N h - 2)` for the error smaller than
the stress force: the exponent `2 N h - 2` is larger than `-(3/2 + h)` exactly when
`(2 N + 1) h > 1/2`. The condition is sufficient, and no lower bound for the residual
is proved for smaller `N`. With the exponent `2 h N - 3/2` of Lei and Ren the corresponding
condition would hold for every `N`. The statement is for the pressure `pressure H v N`.

Why it matters: the truncated flow alone, without waves and corrections, has a residual of the
size `q ^ (-(3/2 + h))` on these circles, so the cut does not remove the force.
Proof idea: the residual is the stress force plus the error (`residual_identity`). The stress
force is at least `‖leadingDivergence H v X‖ / 2` times `q ^ (-(3/2 + h))`
(`eventually_stressForce_ge`), and the error is at most `K q ^ (2 N h - 2)`
(`eventually_error_le`), which for small `q` is at most `‖leadingDivergence H v X‖ / 4` times
`q ^ (-(3/2 + h))`. -/
theorem eventually_residual_ge {N : ℕ} (hN : 1 / 2 < (2 * (N : ℝ) + 1) * F.data.h) {X : ℝ}
    (hX : 0 < X) (hL : leadingDivergence H v X ≠ 0) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      ‖leadingDivergence H v X‖ / 4 * q ^ (-(3 / 2 + F.data.h)) ≤
        ‖navierStokesResidual (velocity H v N) (pressure H v N) (planePoint X θ q).1
          (planePoint X θ q).2‖ := by
  have hLpos : 0 < ‖leadingDivergence H v X‖ := norm_pos_iff.2 hL
  obtain ⟨K, -, hK⟩ := eventually_error_le H v N hX.le
  -- The exponent of the error bound exceeds that of the stress force by a positive amount.
  have hgap : 0 < 2 * (N : ℝ) * F.data.h - 2 + (3 / 2 + F.data.h) := by linarith
  -- So for small `q` the error bound is at most a quarter of the leading divergence.
  have h1 : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      K * q ^ (2 * (N : ℝ) * F.data.h - 2 + (3 / 2 + F.data.h)) ≤
        ‖leadingDivergence H v X‖ / 4 := by
    have hz : Tendsto (fun q : ℝ ↦ q ^ (2 * (N : ℝ) * F.data.h - 2 + (3 / 2 + F.data.h)))
        (𝓝 0) (𝓝 (0 ^ (2 * (N : ℝ) * F.data.h - 2 + (3 / 2 + F.data.h)))) :=
      (Real.continuousAt_rpow_const 0 _ (Or.inr hgap.le)).tendsto
    rw [Real.zero_rpow hgap.ne'] at hz
    have ht := (hz.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul K
    rw [mul_zero] at ht
    exact ht.eventually_le_const (by positivity)
  -- Combine the lower bound for the stress force with the upper bound for the error.
  filter_upwards [h1, hK, eventually_stressForce_ge H v N hX hL, self_mem_nhdsWithin]
    with q hq1 hqK hqF hq0 θ
  have hq0' : (0 : ℝ) < q := hq0
  have hE : 0 < q ^ (-(3 / 2 + F.data.h)) := Real.rpow_pos_of_pos hq0' _
  have hsplit : q ^ (2 * (N : ℝ) * F.data.h - 2) =
      q ^ (2 * (N : ℝ) * F.data.h - 2 + (3 / 2 + F.data.h)) * q ^ (-(3 / 2 + F.data.h)) := by
    rw [← Real.rpow_add hq0']
    congr 1
    ring
  have herr := hqK θ
  rw [hsplit, ← mul_assoc] at herr
  have herr' := herr.trans (mul_le_mul_of_nonneg_right hq1 hE.le)
  have htri := norm_sub_le
    (stressForce H v N (planePoint X θ q) + error H v N (planePoint X θ q))
    (error H v N (planePoint X θ q))
  rw [add_sub_cancel_right] at htri
  rw [residual_identity H v N (planePoint X θ q)]
  have hF := hqF θ
  linarith

/-- **The residual of the truncated flow on the circles, from above.** For every base flow of
the family, every `N` with `(2 N + 1) h ≥ 1/2` and every `X > 0` there is `C ≥ 0` such that the
Navier–Stokes residual of the truncated flow `(velocity H v N, pressure H v N)` at
`planePoint X θ q` has norm at most `C q ^ (-(3/2 + h))` for all small `q > 0` and all angles
`θ`. With `eventually_residual_ge`: for `(2 N + 1) h > 1/2` the residual has the size
`q ^ (-(3/2 + h))` on the circles of a radius where `leadingDivergence H v X ≠ 0`. The constant
is existential; the condition on `N` is sufficient, a property of the proved bound for the
error. -/
theorem eventually_residual_le {N : ℕ} (hN : 1 / 2 ≤ (2 * (N : ℝ) + 1) * F.data.h) {X : ℝ}
    (hX : 0 < X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      ‖navierStokesResidual (velocity H v N) (pressure H v N) (planePoint X θ q).1
          (planePoint X θ q).2‖ ≤ C * q ^ (-(3 / 2 + F.data.h)) := by
  obtain ⟨C, hC, hF⟩ := exists_stressForce_le H v N hX
  obtain ⟨K, hK, hE⟩ := eventually_error_le H v N hX.le
  refine ⟨C + K, add_nonneg hC hK, ?_⟩
  filter_upwards [hE, Ioc_mem_nhdsGT zero_lt_one] with q hqE hq θ
  have hpow : q ^ (2 * (N : ℝ) * F.data.h - 2) ≤ q ^ (-(3 / 2 + F.data.h)) :=
    Real.rpow_le_rpow_of_exponent_ge hq.1 hq.2 (by linarith)
  rw [residual_identity H v N (planePoint X θ q)]
  calc ‖stressForce H v N (planePoint X θ q) + error H v N (planePoint X θ q)‖
      ≤ ‖stressForce H v N (planePoint X θ q)‖ + ‖error H v N (planePoint X θ q)‖ :=
        norm_add_le _ _
    _ ≤ C * q ^ (-(3 / 2 + F.data.h)) + K * q ^ (-(3 / 2 + F.data.h)) :=
        add_le_add (hF q hq.1 hq.2 θ) ((hqE θ).trans (mul_le_mul_of_nonneg_left hpow hK))
    _ = (C + K) * q ^ (-(3 / 2 + F.data.h)) := by ring

/-- **The truncated base expansion alone has an unbounded residual, for `(2 N + 1) h > 1/2`.** On
a full true cone there are a radius `X` in the active annulus and `c > 0` such that for every `N`
with `(2 N + 1) h > 1/2` the Navier–Stokes residual of the truncated flow
`(velocity H v N, pressure H v N)` at `planePoint X θ q` has norm at least `c q ^ (-(3/2 + h))`
for all small `q > 0` and all angles `θ`. These points have `t = 1 - q < 1` and tend to the
singular point. The radius and the constant are existential and do not depend on `N`; how
small `q` must be may depend on `N` and does not depend on the angle. The
condition on `N` is sufficient, a property of the proved bound for the error; it holds from
some order on (`exists_residual_ge_of_large`), and for `h ≤ 1/1000` only if `N ≥ 250`. No lower
bound for the residual is proved for smaller `N`, and nothing for other pressures.

Why it matters: the base expansion cut at a high order, taken alone with its own pressure,
needs a force that is unbounded near the singular point, of the size `q ^ (-(3/2 + h))`.
Proof idea: take the radius of `BaseForce.exists_leadingDivergence_ne_zero` and apply
`eventually_residual_ge`, in which the stress force dominates the error. -/
@[answers truncation : family]
theorem exists_residual_ge (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 / 2 < (2 * (N : ℝ) + 1) * F.data.h →
        ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
          c * q ^ (-(3 / 2 + F.data.h)) ≤
            ‖navierStokesResidual (velocity H v N) (pressure H v N) (planePoint X θ q).1
              (planePoint X θ q).2‖ := by
  obtain ⟨X, hX, hL⟩ := BaseForce.exists_leadingDivergence_ne_zero H v hcone
  exact ⟨X, hX, ‖leadingDivergence H v X‖ / 4, div_pos (norm_pos_iff.2 hL) (by norm_num),
    fun _ hN ↦ eventually_residual_ge H v hN
      ((NominalConeAssembly.activeLeft_pos W).trans hX.1) hL⟩

/-- **From some order on, the truncated flow alone has an unbounded residual.** On a full true
cone there are a radius `X` in the active annulus, `c > 0` and an order `N₀` such that for
every `N ≥ N₀` the Navier–Stokes residual of the truncated flow
`(velocity H v N, pressure H v N)` at `planePoint X θ q` has norm at least `c q ^ (-(3/2 + h))`
for all small `q > 0` and all angles `θ`. The radius, the constant and the order are
existential: in the proof `N₀` is an order above `1 / (4 h)` given by
`exists_order_forall_lt`, hence above `250`, and it is not computed, because no positive lower
bound for `h` is used. The statement is for the pressure `pressure H v N`; nothing is proved
for other pressures, and no lower bound for the residual for `N` with `(2 N + 1) h ≤ 1/2`
(`exists_residual_ge` covers every `N` with `(2 N + 1) h > 1/2`).

Why it matters: it states the lower bound for the residual without the condition on `N`, for
all orders from some order on.
Proof idea: `exists_residual_ge`, and `(2 N + 1) h > 1/2` for all `N` beyond `1 / (4 h)`
(`exists_order_forall_lt`). -/
theorem exists_residual_ge_of_large (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
          c * q ^ (-(3 / 2 + F.data.h)) ≤
            ‖navierStokesResidual (velocity H v N) (pressure H v N) (planePoint X θ q).1
              (planePoint X θ q).2‖ := by
  obtain ⟨X, hX, c, hc, hb⟩ := exists_residual_ge H v hcone
  obtain ⟨N₀, hN₀⟩ := exists_order_forall_lt F.data.h (1 / 2)
  refine ⟨X, hX, c, hc, N₀, fun N hN ↦ hb N ?_⟩
  have h1 := (div_lt_iff₀ (mul_pos two_pos F.data.h_pos)).mp (hN₀ N hN)
  linarith [F.data.h_pos]

end Family

/-! ### The selected profile -/

/-- **The error of the truncated base flow of the selected profile.** `error_finiteJetRate` for
the profile `SelectedPrimary` of the construction of Theorem 1.1: for all `N` and `M` and every
approach `l` to `q = 0` before time one in a compact set of space-time with `lo ≤ X ≤ hi`, the
error of its base expansion truncated after the order `N` has finite jet rate `2 N h - 2 - M`
up to the order `M`. This is an upper bound for the error, the part of the residual beyond the
stress force. The stress force is not small (`selected_exists_stressForce_ge`), and for the
summed base flow it is the term that the waves of the construction cancel. The constant is
existential.

Why it matters: it is the bound for the cut expansion of the base flow of Theorem 1.1.
Proof idea: `error_finiteJetRate` for the selected profile. -/
theorem selected_error_finiteJetRate {l : Filter SpaceTime} {lo hi : ℝ}
    (P : PhysicalApproach l SelectedPrimary.h lo hi) (N M : ℕ) :
    FiniteJetRate l (fun z ↦ (cartesianChart SelectedPrimary.h z).1)
      (error SelectedPrimary.certificate SelectedPrimary.modulation N) M
      (2 * (N : ℝ) * SelectedPrimary.h - 2 - M) :=
  error_finiteJetRate SelectedPrimary.certificate SelectedPrimary.modulation P N M

/-- **The error of the truncated base flow of the selected profile, unfolded.**
`eventually_error_jet_le` for the profile `SelectedPrimary` of the construction of Theorem 1.1:
there is `K ≥ 0` such that eventually along `l`, for every `m ≤ M`, the derivative of order `m`
of the residual of the truncated flow minus its stress force has norm at most
`K q ^ (2 N h - 2 - M)`. This is an upper bound for the error, the part of the residual beyond
the stress force. The stress force is not small (`selected_exists_stressForce_ge`), and for the
summed base flow it is the term that the waves of the construction cancel. `K` is
existential.

Why it matters: it is the same bound without the definition of a finite jet rate.
Proof idea: `eventually_error_jet_le` for the selected profile. -/
theorem selected_eventually_error_jet_le {l : Filter SpaceTime} {lo hi : ℝ}
    (P : PhysicalApproach l SelectedPrimary.h lo hi) (N M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in l, ∀ m ≤ M,
      ‖iteratedFDeriv ℝ m (fun y : SpaceTime ↦
          navierStokesResidual
              (velocity SelectedPrimary.certificate SelectedPrimary.modulation N)
              (pressure SelectedPrimary.certificate SelectedPrimary.modulation N) y.1 y.2 -
            stressForce SelectedPrimary.certificate SelectedPrimary.modulation N y) z‖ ≤
        K * (cartesianChart SelectedPrimary.h z).1 ^
          (2 * (N : ℝ) * SelectedPrimary.h - 2 - M) :=
  eventually_error_jet_le SelectedPrimary.certificate SelectedPrimary.modulation P N M

/-- **The error of the selected profile on the circles.** `eventually_error_le` for the profile
`SelectedPrimary` of the construction of Theorem 1.1: for every `N` and every `X ≥ 0` there is
`K ≥ 0` such that the error of the truncated flow at `planePoint X θ q` has norm at most
`K q ^ (2 N h - 2)` for all small `q > 0` and all angles. This is an upper bound for the error,
the part of the residual beyond the stress force. The stress force is not small
(`selected_exists_stressForce_ge`), and for the summed base flow it is the term that the waves
of the construction cancel. `K` is existential.

Why it matters: it is the bound for the error on the circles for the base flow of Theorem 1.1.
Proof idea: `eventually_error_le` for the selected profile. -/
theorem selected_eventually_error_le (N : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      ‖error SelectedPrimary.certificate SelectedPrimary.modulation N (planePoint X θ q)‖ ≤
        K * q ^ (2 * (N : ℝ) * SelectedPrimary.h - 2) :=
  eventually_error_le SelectedPrimary.certificate SelectedPrimary.modulation N hX

/-- For the selected profile the exponent `2 N h - 2 - M` of the proved bound is nonnegative
only if `N ≥ 1000 + 500 M`; for the error itself (`M = 0`) only if `N ≥ 1000`. Of the exponent
`h` of the selected profile this file uses only `0 < h ≤ 1/1000`, so the condition is necessary
and is not proved sufficient. This is a property of the proved upper bound, not a threshold for
the error itself; with the exponent `2 h N - 3/2 - m` of Lei and Ren the number would be
`750 + 500 m` (`order_ge_of_leiRen_nonneg`).

Why it matters: for the base flow of Theorem 1.1 the proved bound for the error of the cut
expansion stays bounded only from the order `1000 + 500 M` on, at the earliest.
Proof idea: `witness_order_ge` for the selected profile. -/
theorem selected_order_ge {N M : ℕ}
    (hr : 0 ≤ 2 * (N : ℝ) * SelectedPrimary.h - 2 - M) : 1000 + 500 * M ≤ N :=
  witness_order_ge SelectedPrimary.nominal hr

/-- **The truncated flow of the selected profile at the origin.** For every `N` and `t < 1` the
velocity of the base expansion of the selected profile truncated after the order `N` is
`(1 - t) ^ (-(1/2 + h)) j e_z` at the origin. This is a statement about the truncated base
expansion; that the compact velocity of the construction has the same value at the origin, at
viscosity one for `t` close to `1`, is a separate theorem
(`NavierStokes.CriticalNorms.exists_velocity_origin`).

Why it matters: the cut base expansion of the construction has the velocity of the flow of
Theorem 1.1 at the origin, for every order of the cut.
Proof idea: `velocity_origin` for the selected profile. -/
theorem selected_velocity_origin (N : ℕ) {t : ℝ} (ht : t < 1) :
    velocity SelectedPrimary.certificate SelectedPrimary.modulation N (t, 0) =
      ((1 - t) ^ (-CoordinateAlgebra.A SelectedPrimary.h) * SelectedPrimary.nominal.axis.j) •
        coordinateVector 2 :=
  velocity_origin SelectedPrimary.certificate SelectedPrimary.modulation N ht

/-- For the selected profile and every `N` the speed of the truncated flow at the origin tends
to infinity as `t ↑ 1`: truncating the expansion does not remove the blowup of the velocity.

Why it matters: it is the statement that the blowup is left after the cut, for the base flow of
the construction.
Proof idea: `velocity_axis_tendsto` for the selected profile. -/
theorem selected_velocity_axis_tendsto (N : ℕ) :
    Tendsto (fun t : ℝ ↦
      ‖velocity SelectedPrimary.certificate SelectedPrimary.modulation N (t, 0)‖)
      (𝓝[<] 1) atTop :=
  velocity_axis_tendsto SelectedPrimary.certificate SelectedPrimary.modulation N

/-- **The truncated stress force of the selected profile is not small.**
`exists_stressForce_ge` for the profile `SelectedPrimary` of the construction of Theorem 1.1,
whose full true cone is a field of `AnnularSlowBase.ProfileData`: there are a radius `X` in the
active annulus and `c > 0` such that for every `N` the stress force of the truncated flow at
`planePoint X θ q` has norm at least `c q ^ (-(3/2 + h))` for all small `q > 0` and all angles
`θ`. The radius and the constant are existential and do not depend on `N`.

Why it matters: the hypothesis of a full true cone holds for the profile of the construction,
so the lower bound for the stress force is a statement about the base flow of Theorem 1.1.
Proof idea: `exists_stressForce_ge` with the full true cone of the selected profile. -/
theorem selected_exists_stressForce_ge :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal),
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
        c * q ^ (-(3 / 2 + SelectedPrimary.h)) ≤
          ‖stressForce SelectedPrimary.certificate SelectedPrimary.modulation N
            (planePoint X θ q)‖ :=
  exists_stressForce_ge SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone

/-- **The truncated flow of the selected profile alone has an unbounded residual, for
`(2 N + 1) h > 1/2`.** `exists_residual_ge` for the profile `SelectedPrimary` of the
construction of Theorem 1.1: there are a radius `X` in the active annulus and `c > 0` such that
for every `N` with `(2 N + 1) h > 1/2` the Navier–Stokes residual of the truncated flow at
`planePoint X θ q` has norm at least `c q ^ (-(3/2 + h))` for all small `q > 0` and all angles
`θ`. The condition on `N` is sufficient, a property of the proved bound for the error; it needs
`N ≥ 250`, because `h ≤ 1/1000`, and holds from some order on
(`selected_exists_residual_ge_of_large`). The radius and the constant are existential; the
statement is for the pressure of the truncated flow.

Why it matters: for the profile of the construction the base expansion cut at a high order has
an unbounded residual near the singular point, with its own pressure.
Proof idea: `exists_residual_ge` with the full true cone of the selected profile. -/
theorem selected_exists_residual_ge :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal),
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 / 2 < (2 * (N : ℝ) + 1) * SelectedPrimary.h →
        ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
          c * q ^ (-(3 / 2 + SelectedPrimary.h)) ≤
            ‖navierStokesResidual
              (velocity SelectedPrimary.certificate SelectedPrimary.modulation N)
              (pressure SelectedPrimary.certificate SelectedPrimary.modulation N)
              (planePoint X θ q).1 (planePoint X θ q).2‖ :=
  exists_residual_ge SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone

/-- **From some order on, the truncated flow of the selected profile alone has an unbounded
residual.** `exists_residual_ge_of_large` for the profile `SelectedPrimary` of the construction
of Theorem 1.1: there are a radius `X` in the active annulus, `c > 0` and an order `N₀` such
that for every `N ≥ N₀` the Navier–Stokes residual of the truncated flow at `planePoint X θ q`
has norm at least `c q ^ (-(3/2 + h))` for all small `q > 0` and all angles `θ`. The radius,
the constant and the order are existential; in the proof the order is above `1 / (4 h)`, hence
above `250`, and it is not computed. The statement is for the pressure of the truncated
flow.

Why it matters: for the base flow of the construction, every cut of the expansion from some
order on has an unbounded residual near the singular point.
Proof idea: `exists_residual_ge_of_large` with the full true cone of the selected profile. -/
theorem selected_exists_residual_ge_of_large :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal),
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
          c * q ^ (-(3 / 2 + SelectedPrimary.h)) ≤
            ‖navierStokesResidual
              (velocity SelectedPrimary.certificate SelectedPrimary.modulation N)
              (pressure SelectedPrimary.certificate SelectedPrimary.modulation N)
              (planePoint X θ q).1 (planePoint X θ q).2‖ :=
  exists_residual_ge_of_large SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone

end NavierStokes.LeiRen.TruncatedBase

end
