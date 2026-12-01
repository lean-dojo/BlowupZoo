/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.LeiRen.RelativeStress
import NavierStokes.LeiRen.CompleteShear
import Questions.NavierStokes

/-!
# The admissible cone for the complete stress and the complete shear of the base flow

## Motivation

The default library has two cone conditions for a normalized swirl `F`, a shear
`S = (S^θ, S^z)` and a stress `T = (T^θ, T^z)`: the strict shear conditions
`PrimaryRepresentatives.ReferenceCone` and the target cone `PrimaryRepresentatives.TargetCone`
for the stress (in its docstrings, the condition (7.1) of Section 7.1 of the paper). It proves
them for the leading pair of the base flow, as strict inequalities at each point of the open
annulus. The base flow itself is the leading profile plus corrections of relative size
`q ^ (2 h)` in the similarity scale `q`. Does the complete base flow, with its complete stress
and its complete shear, lie in the cone too, with a margin that is uniform on the open annulus?
Lei and Ren state for their complete background, with its stress `T_B` (Part I,
Theorem 1.2 (iv) and Proposition 8.7), that there is `c` in `(0, 1)` such that on the open
annulus, for all small scales,

* `κ_B ≥ 2 + c`,
* `-T_B · S_B / |S_B| ≥ c |T_B|`,
* `√((κ_B - 2) / 2) |T_B · S_B^⊥| / |T_B · S_B| ≤ 1 - c`.

This module proves these three inequalities for the base flow of the default library. It
belongs to Question `perturbation` (Hou's first question: a small change of the force or of the
start), thought experiment `perturb`: the margin `c` and the explicit lemma
`Admissible.of_close` say how large a change of the swirl, the shear and the stress the cone
tolerates, and the step from the leading pair to the complete pair is such a change. It is a
statement about the base flow alone, not about a perturbed flow.

## The idea

On the reference cone the target cone of the default library is a pair of strict inequalities
between the stress and the shear. They hold for the unit direction of the leading stress at
each point of the closed annulus, and all the functions involved are continuous there, so they
hold with a margin; in the open annulus the leading stress is a positive multiple of this
direction. The complete swirl and shear are within `K q ^ (2 h)` of the leading ones on the
closed annulus, and the complete stress is within `C q ^ (2 h) ‖T₀‖` of the leading stress on
the open annulus, up to both edges. The six statements of the cone with a margin are stable
under such perturbations, because the last two are homogeneous in the stress. So for small `q`
the margin of the leading pair passes to the complete pair, with half of its size.

In components, with the cone speed `κ = -|S|² / (F S^θ)` and `S^⊥ = (-S^z, S^θ)`, the reference
cone is `F > 0`, `S^θ < 0`, `κ > 2` (`CompleteShear.referenceCone_iff`) and, when it holds, the
target cone is `T · S < 0`, `√((κ - 2) / 2) |T · S^⊥| < |T · S|` (`targetCone_iff`). The default
library proves them for the leading pair of the base flow, that is, for the swirl `f` and the
shear `S₀` of the leading profile and the leading stress `T₀`
(`AnnularSlowBase.leadingStress`), at each point of the open annulus `X_a < X < X_b`,
`|η| ≤ 1`, on a full true cone (`LeadingStressWeights.FullTrueCone`,
`ProfileSpectralCone.profile_spectral_cones`). The stress `T₀` vanishes at both edges of the
annulus. The default library extends its direction `T₀ / |T₀|` continuously to the closed annulus
and proves the two cones there (`exists_closed_direction`, a lemma of
`NavierStokes.Base.Construction.AlignedSpectralCone`; its form
`AlignedProfileSpectralCone.exists_reference_direction` is in the slow coordinates of the wave
charts).

The complete base flow (`NavierStokes.AnnularSlowBase`) adds to the leading profile the orders
`j ≥ 1` of an expansion in `q ^ (2 h)`. Its normalized stress `T̂`
(`AnnularSlowBase.normalizedStress`, the complete stress), its normalized swirl `F_B`, its shear
`S_B` and its cone speed `κ_B` (`CompleteShear.swirl`, `CompleteShear.shear`,
`CompleteShear.kappa`) are functions of the chart point `(q, w)`, `w = (X, η)`. Below, the
leading pair is `(S₀, T₀)` with its swirl `f`, and the complete pair is `(S_B, T̂)` with its swirl
`F_B`. The three inequalities of Lei and Ren are proved with `T̂` for `T_B`, together with
`F_B ≥ c`, `-S_B^θ ≥ c` and `T̂ ≠ 0`: for every base flow of the family with a full true cone
there is `c` in `(0, 1)`, and for every `upper` and `B` there is `q₀` in `(0, 1]`, such that
the six statements hold at `(q, w)` for `0 < q ≤ q₀` and every point `w` of the open annulus
(`exists_admissible`; `exists_stress_cone` writes out the speed, the nonzero stress and the
transverse inequality, with the inward inequality in its weaker form with sup norms). The first
of the three inequalities is `CompleteShear.exists_cone` of the sibling module, which has it on
the closed annulus. The other two are formal consequences for the complete base flow of
this library; Lei and Ren prove the corresponding cone preservation for their background in
their Proposition 8.7.

## Main results

The statements about the base flow hold for every base flow of the family of
`NavierStokes.AnnularSlowBase`: a cone certificate `H`, a finite modulation `v`, every `upper` and
every `B`. A hypothesis `hcone` is the full true cone of `v`
(`LeadingStressWeights.FullTrueCone`). Here `h` is the exponent `F.data.h` of the outgoing
profile (in the Lean statements about the base flow the letter `F` is this profile; in the
docstrings and in the statements about real numbers `F` is a swirl value),
`X_a = NominalConeAssembly.activeLeft W`, `X_b = NominalConeAssembly.activeRight W`, the open
annulus `X_a < X < X_b`, `|η| ≤ 1` is `AnnularSlowBase.annulus W`, and the closed annulus
`X_a ≤ X ≤ X_b`, `|η| ≤ 1` is `SlowBorelBase.innerBox X_a X_b`.

* **definition** `NavierStokes.LeiRen.CompleteCone.Admissible`: `Admissible c F S T` is the cone
  with margin `c` for a real number `F` and two pairs `S`, `T` of real numbers. It is the
  conjunction of `F ≥ c`, `-S^θ ≥ c`, `κ ≥ 2 + c`, `T ≠ 0`, `-T · S ≥ c |T| |S|` and
  `√((κ - 2) / 2) |T · S^⊥| ≤ (1 - c) |T · S|`, with `κ = CompleteShear.coneSpeed F S`.
* **family** `NavierStokes.LeiRen.CompleteCone.exists_admissible` (with `hcone`): there is `c`
  in `(0, 1)` such that for every `upper` and `B` there is `q₀` in `(0, 1]` such that
  `(F_B, S_B, T̂)` at `(q, w)` lies in the cone with margin `c` for `0 < q ≤ q₀` and every `w` of
  the open annulus. The margin is the same for every `upper` and `B`, and it is uniform inside
  the open annulus; at the two edges the stress vanishes.
* **family** `NavierStokes.LeiRen.CompleteCone.exists_targetCone` (with `hcone`): for every
  `upper` and `B` there is `q₀` in `(0, 1]` such that for `0 < q ≤ q₀` and every `w` of the open
  annulus the complete pair at `(q, w)` satisfies `PrimaryRepresentatives.ReferenceCone` and
  `PrimaryRepresentatives.TargetCone`.
* **general lemma** `NavierStokes.LeiRen.CompleteCone.Admissible.of_close`: a statement about real
  numbers with explicit constants. If `(F₀, S₀, T₀)` lies in the cone with margin `c > 0`, with
  `F₀`, `-S₀^θ`, `|S₀^z|` at most `M`, if `F`, `S^θ`, `S^z` are within `δ` of `F₀`, `S₀^θ`, `S₀^z`,
  if `‖T - T₀‖ ≤ ε ‖T₀‖`, and if `64 M ε ≤ c³` and `16384 M³ δ ≤ c⁷`, then `(F, S, T)` lies in the
  cone with margin `c / 2`.
* **family** `NavierStokes.LeiRen.CompleteCone.exists_stress_cone` (with `hcone`): the speed,
  the nonzero stress and the transverse inequality of `exists_admissible` written out with
  `CompleteShear.kappa`, and the inward inequality in its weaker form with the sup norms of
  Lean: `κ_B ≥ 2 + c`, `T̂ ≠ 0`, `-T̂ · S_B ≥ c ‖T̂‖ ‖S_B‖` and
  `√((κ_B - 2) / 2) |T̂ · S_B^⊥| ≤ (1 - c) |T̂ · S_B|`.
* **family** `NavierStokes.LeiRen.CompleteCone.exists_leading_direction` (with `hcone`): there
  are `c` in `(0, 1)` and a continuous field `d` of unit pairs on the closed annulus such that
  at every point of the closed annulus, both edges included, `(f, S₀, d)` lies in the cone with
  margin `c` and `T₀ = |T₀| d`.
* **family** `NavierStokes.LeiRen.CompleteCone.exists_leading_admissible` (with `hcone`): there
  is `c` in `(0, 1)` such that `(f, S₀, T₀)` lies in the cone with margin `c` at every point of
  the open annulus.
* **construction** `NavierStokes.LeiRen.CompleteCone.selected_exists_admissible`,
  `selected_exists_stress_cone`, `selected_exists_targetCone`: the statements
  `exists_admissible`, `exists_stress_cone` and `exists_targetCone` for the selected profile
  `SelectedPrimary.profile` of the construction, whose full true cone is a field of
  `NavierStokes.AnnularSlowBase.ProfileData`, with `upper = SelectedPrimary.upper` and every
  `B`. They have no hypothesis.
* **general lemma** `NavierStokes.LeiRen.CompleteCone.targetCone_iff`: the cones of the default
  library in components. On the reference cone, `PrimaryRepresentatives.TargetCone F S T` holds if
  and only if `T · S < 0` and `√((κ - 2) / 2) |T · S^⊥| < |T · S|`. For pairs `S`, `T` read as the
  vectors `!₂[S^θ, S^z]`, `!₂[T^θ, T^z]` of the Euclidean plane: `norm_plane_eq_sqrt` is the
  Euclidean norm of such a vector; `inner_normalDirection` and `inner_transverseDirection`
  compute the components of `T` along `PrimaryRepresentatives.normalDirection` and
  `PrimaryRepresentatives.transverseDirection` of `S`; on the reference cone, `c0_sq` is
  `c₀² = (κ - 2) / 2` and `targetRatio_eq` is
  `PrimaryRepresentatives.targetRatio F S T = √((κ - 2) / 2) |T · S^⊥| / |T · S|`.
* **general lemma** `NavierStokes.LeiRen.CompleteCone.Admissible.inner_normalDirection_le`,
  `NavierStokes.LeiRen.CompleteCone.Admissible.targetRatio_le`: the cone inequalities of Lei and
  Ren in the predicates of the default library. For `c > 0`, the margin in the variables of the
  default library: the component of `T` along the unit shear direction is at most `-c |T|`, and
  the target ratio is at most `1 - c`.
* **general lemma** `NavierStokes.LeiRen.CompleteCone.Admissible.referenceCone`,
  `NavierStokes.LeiRen.CompleteCone.Admissible.targetCone`: the cone with a margin. For `c > 0`
  the two cones of the default library hold. Further: `Admissible.pos_smul` (positive multiples
  of the stress), `Admissible.le_one` (`c ≤ 1`), `Admissible.dot_neg` (for `c > 0`,
  `T · S < 0`), `Admissible.inward_norm` (for `c ≥ 0`, the second inequality with the sup norm of
  `ℝ × ℝ`).
* **general lemma** `NavierStokes.LeiRen.CompleteCone.abs_dot_sub_le`,
  `NavierStokes.LeiRen.CompleteCone.abs_cross_sub_le`,
  `NavierStokes.LeiRen.CompleteCone.abs_sqrt_coneSpeed_sub_le`: the cone under a perturbation,
  statements about real numbers with explicit constants. If `‖T - T₀‖ ≤ ε ‖T₀‖` with `ε ≥ 0` and
  the components of `S` are within `δ` of those of `S₀`, then `T · S` and `T · S^⊥` differ from
  `T₀ · S₀` and `T₀ · S₀^⊥` by at most `2 |T₀| (ε |S| + δ)`. Under the hypotheses of
  `CompleteShear.coneSpeed_margin` and `c ≤ 1`, the factors `√((κ - 2) / 2)` differ by at most
  `1024 M³ δ / c⁵`.

## Relations

* What the module adds to the default library. The default library states the cone for the
  leading pair only. In the variables `(X, η)` its statements are strict inequalities at each
  point; it states margins on collars of the two edges
  (`ActiveAnnulusWeight.HasTrueDirectionCollar`, in
  `LeadingStressWeights.inner_direction_positive` and
  `LeadingStressWeights.outer_direction_positive`) and, in the slow coordinates of the wave
  charts, for the frozen representatives of the waves
  (`AlignedProfileSpectralCone.modulated_representative_bounds`, from the compactness lemma
  `PrimaryRepresentatives.compact_mixed_target_margin`, which is stated for slow points and
  with the margin in the form `ratio + η ≤ slopeRatio u`). This module adds the margin for the
  leading pair that is uniform on the annulus in the variables `(X, η)`, and the cone for the
  complete pair.
* The waves of the default library do not use the statements of this module. They are matched
  to the leading pair: the record `PrimaryGeometryAssembly.Prepared` asks for the reference
  cone of the leading frequency and shear at the frozen representatives (field `cone`), for a
  unit target that is the direction of the leading stress in the active region (field
  `target_normal`), and for the two target inequalities with a margin between this target and
  the frozen shear (field `target_margin`). The difference `T̂ - T₀` is carried as a remainder
  (`BaseStressClasses.higherStress_components`).
* Used here: `NavierStokes.LeiRen.RelativeStress.exists_relative_sub_le` (the complete stress
  against the leading stress, relative to the leading stress, up to both edges),
  `NavierStokes.LeiRen.CompleteShear.exists_shear_sub_le` (the complete swirl and shear against
  the leading ones), `NavierStokes.LeiRen.CompleteShear.exists_leading_ge` (the margin of the
  leading swirl, shear and cone speed), `NavierStokes.LeiRen.CompleteShear.coneSpeed_margin` and
  `NavierStokes.LeiRen.CompleteShear.abs_coneSpeed_sub_le` (the cone speed under a
  perturbation) and `NavierStokes.LeiRen.CompleteShear.referenceCone_iff`.
* Inside the module: `exists_leading_admissible` follows from `exists_leading_direction` by
  `Admissible.pos_smul`. `exists_admissible` follows from `exists_leading_admissible` by
  `Admissible.of_close`. `exists_stress_cone` and `exists_targetCone` are corollaries of
  `exists_admissible`, by `Admissible.inward_norm` and by `Admissible.referenceCone` and
  `Admissible.targetCone`. Each theorem with `selected_` is the corollary of the theorem without
  it for the selected profile.
* No later module uses this one.

## What stays open

* The margins `c` and the scales `q₀` are existential. The margin of the leading pair comes from
  the compactness of the closed annulus and from `CompleteShear.exists_leading_ge`. The margin
  of the complete pair is half of it, so it does not depend on `upper` and `B`. The scale `q₀`
  is chosen from the constants of `RelativeStress.exists_relative_sub_le` and
  `CompleteShear.exists_shear_sub_le`, which depend on `upper` and `B` and come from
  compactness. No number is computed. The only explicit constants are those of the four
  statements about real numbers, `abs_dot_sub_le`, `abs_cross_sub_le`,
  `abs_sqrt_coneSpeed_sub_le` and `Admissible.of_close`.
* The statements for the complete pair hold for `0 < q ≤ q₀` only, and `q₀` is not computed.
* They are in the chart variables: `q` and `w = (X, η)` are independent. They are not restated
  at space-time points, and no relation to the frequency and the shear in the slow coordinates
  of the wave charts is proved.
* The annulus is open in `X`. At the two edges `X = X_a` and `X = X_b` the leading stress
  vanishes (`LeadingStressWeights.stress_zero_before`, `LeadingStressWeights.stress_zero_after`),
  so the fourth statement fails there for the leading pair. The complete stress vanishes at
  both edges too: for `X ≤ X_a` by `AnnularSlowBase.normalizedStress_zero_left`, and at
  `X = X_b` because the leading stress and the terms of higher order both carry the flat factor
  of the outer edge, which is zero at distance zero (`RelativeStress.leadingStress_eq_flat_smul`,
  `RelativeStress.normalizedStress_sub_eq_flat_smul`; this consequence is not stated as a
  lemma). At the edges this file proves only the direction form `exists_leading_direction` for
  the leading pair; no direction form is proved for the complete stress. The first three
  statements for the complete pair hold on the closed annulus by `CompleteShear.exists_cone`.
* For the perturbation, Lipschitz bounds are stated for the cone speed (in the sibling module),
  for the factor `√((κ - 2) / 2)` and for the two products `T · S`, `T · S^⊥`. No Lipschitz bound
  is stated for the two quotients `-T · S / (|T| |S|)` and `√((κ - 2) / 2) |T · S^⊥| / |T · S|`;
  `Admissible.of_close` passes from the margin `c` to the margin `c / 2` directly.
* The statements are for the base flow of the default library. The background of Lei and Ren is
  not formalized here. Nothing is proved about a perturbed flow.

## Lemmas of other modules

The file uses these lemmas of the default library and of the sibling module `CompleteShear`:

* `exists_closed_direction` of `NavierStokes.Base.Construction.AlignedSpectralCone` (default
  library): on a full true cone there is a unit direction, continuous on the closed annulus in
  the variables `(η, log X)`, that is the direction of the leading stress in the open annulus;
  at every point of the closed annulus and for every frequency `ω > 0`, the shear
  `ω • (-a, -b)` of the leading profile satisfies the reference cone and the direction
  satisfies the target cone of the default library;
* `leading_continuousOn`, `exists_leading_le` and `exists_rate_le` of
  `NavierStokes.LeiRen.CompleteShear` (sibling module): the swirl and the two components of
  the shear of the leading profile are continuous and bounded on boxes `lo ≤ X ≤ hi`,
  `|η| ≤ 1` with `0 ≤ lo`; a rate `K q ^ (2 h)` is below a given positive number for all small
  `q`.

A private lemma of the default library is restated: `c0_sq` is the identity of
`c0_sq_signedShear` of `NavierStokes.Profiles.Cone.Spectral`, which is stated there for shears
written as `F • !₂[-a, -c]`. It is proved here for every pair on the reference cone, from
the public lemmas `PrimaryRepresentatives.ReferenceCone.lambda0_sq`,
`PrimaryRepresentatives.coupling_eq` and `PrimaryRepresentatives.ReferenceCone.coupling_neg`.

## Implementation notes

The first component of every pair is the angular one and the second the axial one, for the
stresses (`BaseResidual.stressPair`, `LeadingStressWeights.stress`) and for the shears
(`CompleteShear.shear`, `CompleteShear.leadingShear`). The norm of a pair of real numbers in
Lean is the larger absolute value. The Euclidean length `|T|` of the cone conditions is written
out as `Real.sqrt (T.1 ^ 2 + T.2 ^ 2)`, as the sibling module writes `|S|²`; since the sup norm
is at most the Euclidean length, the second inequality also holds with the norms of Lean
(`Admissible.inward_norm`). The hypothesis `‖T - T₀‖ ≤ ε ‖T₀‖` of `Admissible.of_close` is in
the sup norm, the form in which `RelativeStress.exists_relative_sub_le` provides it; a bound
`|T - T₀| ≤ ε |T₀|` with Euclidean lengths gives it with `√2 ε` in place of `ε`. In the
docstrings, `T · S = T^θ S^θ + T^z S^z` and `T · S^⊥ = -T^θ S^z + T^z S^θ`.

## References

* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part I*,
  arXiv:2609.35406v3, Theorem 1.2 (iv) and Proposition 8.7: the cone conditions for the complete
  background on the open annulus.
* OpenAI, *Finite time blowup for Navier–Stokes*, Section 7.1: the frame of the leading shear
  and the cone (7.1) for the leading stress; Proposition C.3 (iii): the direction of the leading
  stress through both edges. These are the places that the docstrings of the default library
  cite for the declarations used here.
-/

noncomputable section

open Set
open scoped InnerProductSpace

namespace NavierStokes.LeiRen.CompleteCone

open SlowBorelBase AnnularSlowBase CorrectionInitialization CompleteShear PrimaryRepresentatives

open NavierStokes.AlignedProfileSpectralCone (exists_closed_direction)

/-! ### Euclidean lengths of pairs -/

/-- The first of two real numbers is at most their Euclidean length in absolute value. -/
private theorem abs_le_sqrt_left (a b : ℝ) : |a| ≤ Real.sqrt (a ^ 2 + b ^ 2) :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))

/-- The second of two real numbers is at most their Euclidean length in absolute value. -/
private theorem abs_le_sqrt_right (a b : ℝ) : |b| ≤ Real.sqrt (a ^ 2 + b ^ 2) :=
  Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg a))

/-- The sup norm of a pair of real numbers is at most its Euclidean length. -/
private theorem norm_le_sqrt (T : ℝ × ℝ) : ‖T‖ ≤ Real.sqrt (T.1 ^ 2 + T.2 ^ 2) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le_sqrt_left _ _) (abs_le_sqrt_right _ _)

/-- A pair of real numbers that is not zero has positive Euclidean length. -/
private theorem sqrt_pos_of_ne_zero {T : ℝ × ℝ} (hT : T ≠ 0) :
    0 < Real.sqrt (T.1 ^ 2 + T.2 ^ 2) := by
  refine Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) fun h0 ↦ hT (Prod.ext ?_ ?_))
  · exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg T.1, sq_nonneg T.2])
  · exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg T.1, sq_nonneg T.2])

/-- The Euclidean length of `(a, b)` is at most that of `(a₀, b₀)` plus `|a - a₀| + |b - b₀|`. -/
private theorem sqrt_le_add (a b a₀ b₀ : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (a₀ ^ 2 + b₀ ^ 2) + |a - a₀| + |b - b₀| := by
  have hr := Real.sqrt_nonneg (a₀ ^ 2 + b₀ ^ 2)
  have hr2 : Real.sqrt (a₀ ^ 2 + b₀ ^ 2) ^ 2 = a₀ ^ 2 + b₀ ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : a₀ * (a - a₀) ≤ Real.sqrt (a₀ ^ 2 + b₀ ^ 2) * |a - a₀| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (abs_le_sqrt_left a₀ b₀) (abs_nonneg _)))
  have h2 : b₀ * (b - b₀) ≤ Real.sqrt (a₀ ^ 2 + b₀ ^ 2) * |b - b₀| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (abs_le_sqrt_right a₀ b₀) (abs_nonneg _)))
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [sq_abs (a - a₀), sq_abs (b - b₀),
    mul_nonneg (abs_nonneg (a - a₀)) (abs_nonneg (b - b₀))]

/-- The Cauchy–Schwarz inequality for two pairs of real numbers:
`|a p + b q| ≤ √(a² + b²) √(p² + q²)`. -/
private theorem abs_dot_le (a b p q : ℝ) :
    |a * p + b * q| ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (p ^ 2 + q ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (a * q - b * p)])

/-- The Cauchy–Schwarz inequality for a pair and the quarter turn of a pair:
`|-a q + b p| ≤ √(a² + b²) √(p² + q²)`. -/
private theorem abs_cross_le (a b p q : ℝ) :
    |a * -q + b * p| ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (p ^ 2 + q ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (a * p + b * q)])

/-! ### The cones of the default library in components -/

/-- The Euclidean norm of the vector `!₂[S^θ, S^z]` of the plane is `√((S^θ)² + (S^z)²)`.

Why it matters: the default library takes shears and stresses as vectors of the Euclidean
plane, and this file writes their lengths as square roots of sums of two squares.
Proof idea: the square of the norm is the sum of the squares of the two coordinates. -/
theorem norm_plane_eq_sqrt (S : ℝ × ℝ) :
    ‖(!₂[S.1, S.2] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (S.1 ^ 2 + S.2 ^ 2) := by
  have hn : ‖(!₂[S.1, S.2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = S.1 ^ 2 + S.2 ^ 2 :=
    EuclideanSpace.norm_sq_fin_two _
  rw [← hn, Real.sqrt_sq (norm_nonneg _)]

/-- For two pairs `S`, `T` of real numbers, read as the vectors `!₂[S^θ, S^z]`, `!₂[T^θ, T^z]` of
the Euclidean plane, the inner product of `T` with the unit direction
`PrimaryRepresentatives.normalDirection S = S / |S|` of the default library is `(T · S) / |S|`.
For `S = 0` both sides are zero by the division of Lean.

Why it matters: this inner product is the quantity of the first target inequality of the
default library, so that inequality becomes `T · S < 0`.
Proof idea: unfold the direction and compute the two coordinates. -/
theorem inner_normalDirection (S T : ℝ × ℝ) :
    ⟪(!₂[T.1, T.2] : EuclideanSpace ℝ (Fin 2)), normalDirection !₂[S.1, S.2]⟫_ℝ =
      (T.1 * S.1 + T.2 * S.2) / Real.sqrt (S.1 ^ 2 + S.2 ^ 2) := by
  rw [← norm_plane_eq_sqrt]
  simp [normalDirection, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- For two pairs `S`, `T` of real numbers, read as vectors of the Euclidean plane, the inner
product of `T` with the direction `PrimaryRepresentatives.transverseDirection S = (S^z, -S^θ) / |S|`
of the default library is `-(T · S^⊥) / |S|`, where `S^⊥ = (-S^z, S^θ)`. For `S = 0` both sides
are zero by the division of Lean.

Why it matters: this inner product is the transverse quantity in the target ratio of the
default library.
Proof idea: unfold the direction, which is a quarter turn of the normal direction, and compute
the two coordinates. -/
theorem inner_transverseDirection (S T : ℝ × ℝ) :
    ⟪(!₂[T.1, T.2] : EuclideanSpace ℝ (Fin 2)), transverseDirection !₂[S.1, S.2]⟫_ℝ =
      -(T.1 * -S.2 + T.2 * S.1) / Real.sqrt (S.1 ^ 2 + S.2 ^ 2) := by
  rw [← norm_plane_eq_sqrt]
  simp [transverseDirection, normalDirection, MovingFrameODE.quarterTurn, PiLp.inner_apply,
    Fin.sum_univ_two]
  ring

/-- On the reference cone `PrimaryRepresentatives.ReferenceCone F !₂[S^θ, S^z]` of the default
library the slope `c₀ = PrimaryRepresentatives.c0 F !₂[S^θ, S^z]` satisfies `c₀² = (κ - 2) / 2`,
with the cone speed `κ = coneSpeed F S`. The default library has this identity for shears written
as `F • !₂[-a, -c]`, in the private lemma `c0_sq_signedShear` of
`NavierStokes.Profiles.Cone.Spectral`; here it is proved for every pair on the reference cone,
from the public lemmas `ReferenceCone.lambda0_sq`, `coupling_eq` and `ReferenceCone.coupling_neg`
of `PrimaryRepresentatives`.

Why it matters: it turns the slope `c₀` in the target ratio of the default library into the
factor `√((κ - 2) / 2)` of the third cone inequality of Lei and Ren.
Proof idea: on the reference cone `c₀² = -(coupling + |S|) / coupling`, and the coupling is
`2 F S^θ / |S|`; the rest is algebra with `|S|² = (S^θ)² + (S^z)²`. -/
theorem c0_sq {F : ℝ} {S : ℝ × ℝ} (hr : ReferenceCone F !₂[S.1, S.2]) :
    c0 F !₂[S.1, S.2] ^ 2 = (coneSpeed F S - 2) / 2 := by
  have hn0 : ‖(!₂[S.1, S.2] : EuclideanSpace ℝ (Fin 2))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hr.shear_ne_zero
  have hn : ‖(!₂[S.1, S.2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = S.1 ^ 2 + S.2 ^ 2 :=
    EuclideanSpace.norm_sq_fin_two _
  have hF : F ≠ 0 := hr.frequency_pos.ne'
  have hS : S.1 ≠ 0 := (show S.1 < 0 from hr.theta_neg).ne
  have he : c0 F !₂[S.1, S.2] ^ 2 =
      -(coupling F !₂[S.1, S.2] + ‖(!₂[S.1, S.2] : EuclideanSpace ℝ (Fin 2))‖) /
        coupling F !₂[S.1, S.2] := by
    rw [c0, div_pow, hr.lambda0_sq]
    field_simp [hr.coupling_neg.ne]
  rw [he, coupling_eq]
  change -((2 * F * S.1) / ‖(!₂[S.1, S.2] : EuclideanSpace ℝ (Fin 2))‖ +
    ‖(!₂[S.1, S.2] : EuclideanSpace ℝ (Fin 2))‖) /
      ((2 * F * S.1) / ‖(!₂[S.1, S.2] : EuclideanSpace ℝ (Fin 2))‖) = _
  rw [coneSpeed]
  field_simp
  rw [hn]
  ring

/-- On the reference cone `PrimaryRepresentatives.ReferenceCone F !₂[S^θ, S^z]` the target ratio
`PrimaryRepresentatives.targetRatio` of the default library, for a pair `T` read as the vector
`!₂[T^θ, T^z]`, is `√((κ - 2) / 2) |T · S^⊥| / |T · S|`, with `κ = coneSpeed F S` and
`S^⊥ = (-S^z, S^θ)`. Where `T · S = 0` both sides are zero by the division of Lean.

Why it matters: the target ratio of the default library is the quotient of the third cone
inequality of Lei and Ren.
Proof idea: the two inner products in components (`inner_normalDirection`,
`inner_transverseDirection`), and `c0_sq` for the slope. -/
theorem targetRatio_eq {F : ℝ} {S : ℝ × ℝ} (hr : ReferenceCone F !₂[S.1, S.2]) (T : ℝ × ℝ) :
    targetRatio F !₂[S.1, S.2] !₂[T.1, T.2] =
      Real.sqrt ((coneSpeed F S - 2) / 2) * |T.1 * -S.2 + T.2 * S.1| /
        |T.1 * S.1 + T.2 * S.2| := by
  have hs : Real.sqrt (S.1 ^ 2 + S.2 ^ 2) ≠ 0 := by
    rw [← norm_plane_eq_sqrt]
    exact norm_ne_zero_iff.mpr hr.shear_ne_zero
  rw [targetRatio, inner_normalDirection, inner_transverseDirection, ← mul_div_assoc,
    div_div_div_cancel_right₀ hs, abs_div, abs_mul, abs_neg, ← Real.sqrt_sq_eq_abs, c0_sq hr]

/-- **The target cone of the default library in components.** On the reference cone
`PrimaryRepresentatives.ReferenceCone F !₂[S^θ, S^z]`, a pair `T` read as the vector
`!₂[T^θ, T^z]` satisfies the target cone `PrimaryRepresentatives.TargetCone` if and only if
`T · S < 0` and `√((κ - 2) / 2) |T · S^⊥| < |T · S|`, with `κ = coneSpeed F S` and
`S^⊥ = (-S^z, S^θ)`. On the reference cone these are the two strict stress inequalities of the
admissible cone (3.21) of Lei and Ren, Part I, the cone conditions of their Theorem 1.2 (iv)
without a margin. The companion for the reference cone is
`CompleteShear.referenceCone_iff`.

Why it matters: the target cone becomes two inequalities between real numbers, which can be
given a margin (`Admissible`) and followed under a perturbation.
Proof idea: the first inequality by `inner_normalDirection`; the second by `targetRatio_eq`,
after multiplication by `|T · S| > 0`. -/
theorem targetCone_iff {F : ℝ} {S : ℝ × ℝ} (hr : ReferenceCone F !₂[S.1, S.2]) (T : ℝ × ℝ) :
    TargetCone F !₂[S.1, S.2] !₂[T.1, T.2] ↔
      T.1 * S.1 + T.2 * S.2 < 0 ∧
        Real.sqrt ((coneSpeed F S - 2) / 2) * |T.1 * -S.2 + T.2 * S.1| <
          |T.1 * S.1 + T.2 * S.2| := by
  have hs : 0 < Real.sqrt (S.1 ^ 2 + S.2 ^ 2) := by
    rw [← norm_plane_eq_sqrt]
    exact norm_pos_iff.mpr hr.shear_ne_zero
  have hin : ⟪(!₂[T.1, T.2] : EuclideanSpace ℝ (Fin 2)), normalDirection !₂[S.1, S.2]⟫_ℝ < 0 ↔
      T.1 * S.1 + T.2 * S.2 < 0 := by
    rw [inner_normalDirection, div_lt_iff₀ hs, zero_mul]
  constructor
  · rintro ⟨h1, h2⟩
    have hd := hin.mp h1
    rw [targetRatio_eq hr, div_lt_one (abs_pos.mpr hd.ne)] at h2
    exact ⟨hd, h2⟩
  · rintro ⟨hd, h2⟩
    refine ⟨hin.mpr hd, ?_⟩
    rw [targetRatio_eq hr, div_lt_one (abs_pos.mpr hd.ne)]
    exact h2

/-! ### The cone with a margin -/

/-- **The admissible cone with margin `c`.** For real numbers `c`, `F` and two pairs
`S = (S^θ, S^z)`, `T = (T^θ, T^z)` of real numbers (a swirl value, a shear and a stress; the first
component is the angular one), with the cone speed `κ = coneSpeed F S = -|S|² / (F S^θ)`: the
six statements `F ≥ c`, `-S^θ ≥ c`, `κ ≥ 2 + c`, `T ≠ 0`, `-T · S ≥ c |T| |S|` and
`√((κ - 2) / 2) |T · S^⊥| ≤ (1 - c) |T · S|`. Here `T · S = T^θ S^θ + T^z S^z`,
`S^⊥ = (-S^z, S^θ)`, and `|T|`, `|S|` are the Euclidean lengths, written out as square roots of
sums of two squares. The predicate is defined for every real `c` and is used for `c > 0`. Then
`F > 0`, `S^θ < 0`, `κ > 2` and `T · S < 0`, so no division by zero and no square root of a
negative number occurs, and the third, fifth and sixth statements are equivalent to the cone
conditions of Lei and Ren, Part I, Theorem 1.2 (iv), with the margin `c` (the last two
multiplied by `|S|` and by `|T · S|`). The first two statements, `F ≥ c` and `-S^θ ≥ c`, are
extra lower bounds: at a fixed margin they strengthen the cone, and they can be had by
decreasing the margin when `F` and `-S^θ` have uniform positive lower bounds. The default
library has a predicate with a similar name,
`TrueConeLoop.InAdmissibleCone` (in its docstring, the admissible stress cone of Lemma 4.5 of the
paper): a condition without a margin on the two stocks and the two shear coordinates, which
implies the two cones of the default library (`ProfileSpectralCone.profile_spectral_cones`). -/
structure Admissible (c F : ℝ) (S T : ℝ × ℝ) : Prop where
  /-- The swirl value is at least `c`. -/
  swirl_ge : c ≤ F
  /-- The angular component of the shear is at most `-c`. -/
  angular_ge : c ≤ -S.1
  /-- The cone speed is at least `2 + c`. -/
  speed_ge : 2 + c ≤ coneSpeed F S
  /-- The stress is not zero. -/
  stress_ne_zero : T ≠ 0
  /-- The stress points against the shear: `-T · S ≥ c |T| |S|`, with Euclidean lengths. -/
  inward : c * (Real.sqrt (T.1 ^ 2 + T.2 ^ 2) * Real.sqrt (S.1 ^ 2 + S.2 ^ 2)) ≤
    -(T.1 * S.1 + T.2 * S.2)
  /-- The transverse part of the stress is small:
  `√((κ - 2) / 2) |T · S^⊥| ≤ (1 - c) |T · S|`. -/
  ratio : Real.sqrt ((coneSpeed F S - 2) / 2) * |T.1 * -S.2 + T.2 * S.1| ≤
    (1 - c) * |T.1 * S.1 + T.2 * S.2|

namespace Admissible

variable {c F : ℝ} {S T : ℝ × ℝ}

/-- The cone with margin `c` is invariant under multiplication of the stress by a positive
number `a`: the last two inequalities are homogeneous in the stress.

Why it matters: in the open annulus the leading stress is a positive multiple of its unit
direction, so the cone of the direction gives the cone of the stress
(`exists_leading_admissible`).
Proof idea: the length of the stress and the two products `T · S`, `T · S^⊥` are multiplied by
`a`, so both sides of the last two inequalities are. -/
theorem pos_smul (h : Admissible c F S T) {a : ℝ} (ha : 0 < a) :
    Admissible c F S (a • T) := by
  have he : Real.sqrt ((a * T.1) ^ 2 + (a * T.2) ^ 2) = a * Real.sqrt (T.1 ^ 2 + T.2 ^ 2) := by
    rw [show (a * T.1) ^ 2 + (a * T.2) ^ 2 = a ^ 2 * (T.1 ^ 2 + T.2 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hd : a * T.1 * S.1 + a * T.2 * S.2 = a * (T.1 * S.1 + T.2 * S.2) := by ring
  have hx : a * T.1 * -S.2 + a * T.2 * S.1 = a * (T.1 * -S.2 + T.2 * S.1) := by ring
  refine ⟨h.swirl_ge, h.angular_ge, h.speed_ge, smul_ne_zero ha.ne' h.stress_ne_zero, ?_, ?_⟩
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [he, hd]
    have := mul_le_mul_of_nonneg_left h.inward ha.le
    linarith
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [hx, hd, abs_mul, abs_mul, abs_of_pos ha]
    have := mul_le_mul_of_nonneg_left h.ratio ha.le
    linarith

/-- A margin is at most one: if `(F, S, T)` lies in the cone with margin `c`, then `c ≤ 1`, by
the Cauchy–Schwarz inequality `|T · S| ≤ |T| |S|`.

Why it matters: `Admissible.of_close` needs `c ≤ 1` and takes it from the cone itself, so it
has no such hypothesis.
Proof idea: for `c > 0` the lengths `|T|` and `|S|` are positive and
`c |T| |S| ≤ -T · S ≤ |T| |S|`. -/
theorem le_one (h : Admissible c F S T) : c ≤ 1 := by
  rcases le_or_gt c 0 with h0 | h0
  · linarith
  · have he := sqrt_pos_of_ne_zero h.stress_ne_zero
    have hs : 0 < Real.sqrt (S.1 ^ 2 + S.2 ^ 2) :=
      (h0.trans_le h.angular_ge).trans_le ((neg_le_abs _).trans (abs_le_sqrt_left _ _))
    have hcs := (neg_le_abs _).trans (abs_dot_le T.1 T.2 S.1 S.2)
    refine le_of_mul_le_mul_right ?_ (mul_pos he hs)
    linarith [h.inward]

/-- In the cone with a margin `c > 0` the stress points against the shear: `T · S < 0`.

Why it matters: this is the first target inequality of the default library in components, and
it makes `|T · S|` positive in the second.
Proof idea: `-T · S ≥ c |T| |S| > 0`, because `T ≠ 0` and `|S| ≥ -S^θ ≥ c > 0`. -/
theorem dot_neg (h : Admissible c F S T) (hc : 0 < c) : T.1 * S.1 + T.2 * S.2 < 0 := by
  have he := sqrt_pos_of_ne_zero h.stress_ne_zero
  have hs : 0 < Real.sqrt (S.1 ^ 2 + S.2 ^ 2) :=
    (hc.trans_le h.angular_ge).trans_le ((neg_le_abs _).trans (abs_le_sqrt_left _ _))
  linarith [h.inward, mul_pos hc (mul_pos he hs)]

/-- The second cone inequality with the norms of Lean: in the cone with a margin `c ≥ 0`,
`-T · S ≥ c ‖T‖ ‖S‖`, where `‖·‖` is the sup norm of `ℝ × ℝ`, which is at most the Euclidean
length.

Why it matters: this is the inward inequality in the norms of Lean, the form that
`exists_stress_cone` states.
Proof idea: replace the two Euclidean lengths in the inward inequality by the smaller sup
norms. -/
theorem inward_norm (h : Admissible c F S T) (hc : 0 ≤ c) :
    c * ‖T‖ * ‖S‖ ≤ -(T.1 * S.1 + T.2 * S.2) := by
  refine le_trans ?_ h.inward
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (norm_le_sqrt T) (norm_le_sqrt S) (norm_nonneg _) (Real.sqrt_nonneg _)) hc

/-- In the cone with a margin `c > 0` the swirl value and the shear satisfy the reference cone
`PrimaryRepresentatives.ReferenceCone F !₂[S^θ, S^z]` of the default library.

Why it matters: the first three statements of the cone with a margin imply the predicate of
the default library for a frequency and a shear.
Proof idea: `CompleteShear.referenceCone_iff`, with `F ≥ c > 0`, `S^θ ≤ -c < 0` and
`κ ≥ 2 + c > 2`. -/
theorem referenceCone (h : Admissible c F S T) (hc : 0 < c) : ReferenceCone F !₂[S.1, S.2] :=
  (referenceCone_iff F S).mpr
    ⟨hc.trans_le h.swirl_ge, by linarith [h.angular_ge], by linarith [h.speed_ge]⟩

/-- In the cone with a margin `c > 0` the stress, read as the vector `!₂[T^θ, T^z]`, satisfies
the target cone `PrimaryRepresentatives.TargetCone F !₂[S^θ, S^z] !₂[T^θ, T^z]` of the default
library.

Why it matters: the cone with a margin implies the target cone of the default library, so
`exists_admissible` gives `exists_targetCone`.
Proof idea: `targetCone_iff` on the reference cone. `T · S < 0` is `dot_neg`, and the ratio
inequality with the factor `1 - c < 1` is strict because `|T · S| > 0`. -/
theorem targetCone (h : Admissible c F S T) (hc : 0 < c) :
    TargetCone F !₂[S.1, S.2] !₂[T.1, T.2] := by
  have hd := abs_pos.mpr (h.dot_neg hc).ne
  exact (targetCone_iff (h.referenceCone hc) T).mpr
    ⟨h.dot_neg hc, h.ratio.trans_lt (by nlinarith)⟩

/-- The second cone inequality in the variables of the default library: in the cone with a
margin `c > 0` the component of the stress `!₂[T^θ, T^z]` along the unit shear direction
`PrimaryRepresentatives.normalDirection !₂[S^θ, S^z]` is at most `-c` times the Euclidean norm of
the stress. -/
theorem inner_normalDirection_le (h : Admissible c F S T) (hc : 0 < c) :
    ⟪(!₂[T.1, T.2] : EuclideanSpace ℝ (Fin 2)), normalDirection !₂[S.1, S.2]⟫_ℝ ≤
      -c * ‖(!₂[T.1, T.2] : EuclideanSpace ℝ (Fin 2))‖ := by
  have hs : 0 < Real.sqrt (S.1 ^ 2 + S.2 ^ 2) :=
    (hc.trans_le h.angular_ge).trans_le ((neg_le_abs _).trans (abs_le_sqrt_left _ _))
  rw [inner_normalDirection, norm_plane_eq_sqrt, div_le_iff₀ hs]
  linarith [h.inward]

/-- The third cone inequality in the variables of the default library: in the cone with a
margin `c > 0` the target ratio `PrimaryRepresentatives.targetRatio` of the stress
`!₂[T^θ, T^z]` is at most `1 - c`. -/
theorem targetRatio_le (h : Admissible c F S T) (hc : 0 < c) :
    targetRatio F !₂[S.1, S.2] !₂[T.1, T.2] ≤ 1 - c := by
  rw [targetRatio_eq (h.referenceCone hc), div_le_iff₀ (abs_pos.mpr (h.dot_neg hc).ne)]
  exact h.ratio

end Admissible

/-! ### The cone under a perturbation -/

/-- The difference of two bilinear expressions: if `|a₀|, |b₀| ≤ e` and `|p|, |q| ≤ s`, if `a`,
`b` are within `ε e` of `a₀`, `b₀` and `p`, `q` within `δ` of `p₀`, `q₀`, then
`|a p + b q - (a₀ p₀ + b₀ q₀)| ≤ 2 e (ε s + δ)`. -/
private theorem abs_bilinear_sub_le {a b a₀ b₀ p q p₀ q₀ e s ε δ : ℝ}
    (ha₀ : |a₀| ≤ e) (hb₀ : |b₀| ≤ e) (hp : |p| ≤ s) (hq : |q| ≤ s)
    (hda : |a - a₀| ≤ ε * e) (hdb : |b - b₀| ≤ ε * e) (hdp : |p - p₀| ≤ δ)
    (hdq : |q - q₀| ≤ δ) :
    |a * p + b * q - (a₀ * p₀ + b₀ * q₀)| ≤ 2 * e * (ε * s + δ) := by
  have he : 0 ≤ e := (abs_nonneg _).trans ha₀
  have hεe : 0 ≤ ε * e := (abs_nonneg _).trans hda
  have h1 : |(a - a₀) * p| ≤ ε * e * s := by
    rw [abs_mul]
    exact mul_le_mul hda hp (abs_nonneg _) hεe
  have h2 : |(b - b₀) * q| ≤ ε * e * s := by
    rw [abs_mul]
    exact mul_le_mul hdb hq (abs_nonneg _) hεe
  have h3 : |a₀ * (p - p₀)| ≤ e * δ := by
    rw [abs_mul]
    exact mul_le_mul ha₀ hdp (abs_nonneg _) he
  have h4 : |b₀ * (q - q₀)| ≤ e * δ := by
    rw [abs_mul]
    exact mul_le_mul hb₀ hdq (abs_nonneg _) he
  have key : a * p + b * q - (a₀ * p₀ + b₀ * q₀) =
      (a - a₀) * p + (b - b₀) * q + a₀ * (p - p₀) + b₀ * (q - q₀) := by ring
  have h5 := abs_add_le ((a - a₀) * p + (b - b₀) * q + a₀ * (p - p₀)) (b₀ * (q - q₀))
  have h6 := abs_add_three ((a - a₀) * p) ((b - b₀) * q) (a₀ * (p - p₀))
  rw [key]
  linarith

/-- The square root is Lipschitz away from zero: for `m > 0`, `x₀ ≥ m²` and `x ≥ 0`,
`|√x - √x₀| m ≤ |x - x₀|`. -/
private theorem abs_sqrt_sub_le {x x₀ m : ℝ} (hm : 0 < m) (hx₀ : m ^ 2 ≤ x₀) (hx : 0 ≤ x) :
    |Real.sqrt x - Real.sqrt x₀| * m ≤ |x - x₀| := by
  have ha₀ : m ≤ Real.sqrt x₀ := (Real.le_sqrt' hm).mpr hx₀
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt ((sq_nonneg m).trans hx₀)
  have key : x - x₀ = (Real.sqrt x - Real.sqrt x₀) * (Real.sqrt x + Real.sqrt x₀) := by
    linear_combination h2 - h1
  rw [key, abs_mul, abs_of_nonneg (by linarith [Real.sqrt_nonneg x] :
    0 ≤ Real.sqrt x + Real.sqrt x₀)]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg x]) (abs_nonneg _)

/-- The components of a pair under a relative perturbation in the sup norm: if
`‖T - T₀‖ ≤ ε ‖T₀‖` with `ε ≥ 0`, then each component of `T` is within `ε |T₀|` of that of `T₀`,
with the Euclidean length `|T₀|`. -/
private theorem abs_component_sub_le {ε : ℝ} {T T₀ : ℝ × ℝ} (hε : 0 ≤ ε)
    (hT : ‖T - T₀‖ ≤ ε * ‖T₀‖) :
    |T.1 - T₀.1| ≤ ε * Real.sqrt (T₀.1 ^ 2 + T₀.2 ^ 2) ∧
      |T.2 - T₀.2| ≤ ε * Real.sqrt (T₀.1 ^ 2 + T₀.2 ^ 2) := by
  have hb := hT.trans (mul_le_mul_of_nonneg_left (norm_le_sqrt T₀) hε)
  have h1 : |T.1 - T₀.1| ≤ ‖T - T₀‖ := by
    simpa only [Prod.fst_sub, Real.norm_eq_abs] using norm_fst_le (T - T₀)
  have h2 : |T.2 - T₀.2| ≤ ‖T - T₀‖ := by
    simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (T - T₀)
  exact ⟨h1.trans hb, h2.trans hb⟩

/-- **The product `T · S` under a perturbation.** If the stress `T` satisfies
`‖T - T₀‖ ≤ ε ‖T₀‖` in the sup norm of `ℝ × ℝ`, with `ε ≥ 0`, and the two components of the shear
`S` are within `δ` of those of `S₀`, then `|T · S - T₀ · S₀| ≤ 2 |T₀| (ε |S| + δ)`, with the
Euclidean lengths `|T₀|` and `|S|`. A statement about real numbers.

Why it matters: it is one of the bounds behind `Admissible.of_close`. The error is a multiple
of `|T₀|`, so it stays small against the stress where the stress is small.
Proof idea: write the difference as `(T - T₀) · S + T₀ · (S - S₀)` and bound each coordinate
of `T₀` and of `S` by the Euclidean length. -/
theorem abs_dot_sub_le {ε δ : ℝ} {S S₀ T T₀ : ℝ × ℝ} (hε : 0 ≤ ε) (hT : ‖T - T₀‖ ≤ ε * ‖T₀‖)
    (hd₁ : |S.1 - S₀.1| ≤ δ) (hd₂ : |S.2 - S₀.2| ≤ δ) :
    |T.1 * S.1 + T.2 * S.2 - (T₀.1 * S₀.1 + T₀.2 * S₀.2)| ≤
      2 * Real.sqrt (T₀.1 ^ 2 + T₀.2 ^ 2) * (ε * Real.sqrt (S.1 ^ 2 + S.2 ^ 2) + δ) :=
  abs_bilinear_sub_le (abs_le_sqrt_left T₀.1 T₀.2) (abs_le_sqrt_right T₀.1 T₀.2)
    (abs_le_sqrt_left S.1 S.2) (abs_le_sqrt_right S.1 S.2) (abs_component_sub_le hε hT).1
    (abs_component_sub_le hε hT).2 hd₁ hd₂

/-- **The product `T · S^⊥` under a perturbation.** Under the hypotheses of `abs_dot_sub_le`,
`|T · S^⊥ - T₀ · S₀^⊥| ≤ 2 |T₀| (ε |S| + δ)`, where `S^⊥ = (-S^z, S^θ)` and `|T₀|`, `|S|` are
Euclidean lengths. A statement about real numbers.

Why it matters: it is the bound for the transverse product that `Admissible.of_close` needs
for the last cone inequality.
Proof idea: the same expansion as in `abs_dot_sub_le`, with `S^⊥` in place of `S`. -/
theorem abs_cross_sub_le {ε δ : ℝ} {S S₀ T T₀ : ℝ × ℝ} (hε : 0 ≤ ε) (hT : ‖T - T₀‖ ≤ ε * ‖T₀‖)
    (hd₁ : |S.1 - S₀.1| ≤ δ) (hd₂ : |S.2 - S₀.2| ≤ δ) :
    |T.1 * -S.2 + T.2 * S.1 - (T₀.1 * -S₀.2 + T₀.2 * S₀.1)| ≤
      2 * Real.sqrt (T₀.1 ^ 2 + T₀.2 ^ 2) * (ε * Real.sqrt (S.1 ^ 2 + S.2 ^ 2) + δ) :=
  abs_bilinear_sub_le (p := -S.2) (p₀ := -S₀.2) (abs_le_sqrt_left T₀.1 T₀.2)
    (abs_le_sqrt_right T₀.1 T₀.2) ((abs_neg _).le.trans (abs_le_sqrt_right S.1 S.2))
    (abs_le_sqrt_left S.1 S.2) (abs_component_sub_le hε hT).1 (abs_component_sub_le hε hT).2
    (by rwa [neg_sub_neg, abs_sub_comm]) hd₁

/-- The last two cone inequalities under a perturbation, for real numbers. The numbers `e₀`, `e`
stand for the lengths of the two stresses, `s₀`, `s` for the lengths of the two shears, `d₀`, `d`
for the products `T · S`, `x₀`, `x` for the products `T · S^⊥`, and `A₀`, `A` for the factors
`√((κ - 2) / 2)`. Let `0 < c ≤ 1`, `c ≤ M`, `ε, δ ≥ 0`, `64 M ε ≤ c³` and `16384 M³ δ ≤ c⁷`,
with their consequences `ε ≤ c / 64` and `δ ≤ c² / 16384`. If the reference numbers satisfy
`e₀ ≥ 0`, `s₀ ≥ c`, `0 ≤ A₀`, `A₀ c ≤ M`, `c e₀ s₀ ≤ -d₀` and `A₀ |x₀| ≤ (1 - c) |d₀|`, and the
perturbed numbers satisfy `0 ≤ e ≤ (1 + 2 ε) e₀`, `0 ≤ s ≤ s₀ + 2 δ`, `|x| ≤ e s`,
`|d - d₀| ≤ 2 e₀ (ε s + δ)`, `|x - x₀| ≤ 2 e₀ (ε s + δ)` and `|A - A₀| c⁵ ≤ 1024 M³ δ`, then
`(c / 2) e s ≤ -d` and `A |x| ≤ (1 - c / 2) |d|`. -/
private theorem cone_core {c M ε δ e₀ e s₀ s d₀ d x₀ x A₀ A : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hcM : c ≤ M) (hε0 : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hε : 64 * M * ε ≤ c ^ 3)
    (hδ : 16384 * M ^ 3 * δ ≤ c ^ 7) (hε1 : ε ≤ c / 64) (hδ1 : δ ≤ c ^ 2 / 16384)
    (he₀ : 0 ≤ e₀) (he0 : 0 ≤ e) (he : e ≤ e₀ + 2 * ε * e₀) (hs₀ : c ≤ s₀) (hs0 : 0 ≤ s)
    (hs : s ≤ s₀ + 2 * δ) (h2 : c * (e₀ * s₀) ≤ -d₀) (h3 : A₀ * |x₀| ≤ (1 - c) * |d₀|)
    (hd : |d - d₀| ≤ 2 * e₀ * (ε * s + δ)) (hx : |x - x₀| ≤ 2 * e₀ * (ε * s + δ))
    (hxQ : |x| ≤ e * s) (hA₀ : 0 ≤ A₀) (hA₀M : A₀ * c ≤ M)
    (hAA : |A - A₀| * c ^ 5 ≤ 1024 * M ^ 3 * δ) :
    c / 2 * (e * s) ≤ -d ∧ A * |x| ≤ (1 - c / 2) * |d| := by
  have hM0 : 0 ≤ M := hc.le.trans hcM
  have hs₀0 : 0 ≤ s₀ := hc.le.trans hs₀
  have hP : 0 ≤ e₀ * s₀ := mul_nonneg he₀ hs₀0
  have hcc : c ^ 2 ≤ c := by nlinarith
  have hs2 : s ≤ 2 * s₀ := by linarith
  have he2 : e ≤ 2 * e₀ := by
    have h1 : ε * e₀ ≤ 1 / 64 * e₀ := mul_le_mul_of_nonneg_right (by linarith) he₀
    linarith
  have hΘ0 : 0 ≤ 2 * e₀ * (ε * s + δ) := by positivity
  have hεs : ε * s ≤ c / 64 * (2 * s₀) := mul_le_mul hε1 hs2 hs0 (by positivity)
  have hcs : c * c ≤ c * s₀ := mul_le_mul_of_nonneg_left hs₀ hc.le
  have hd₀ : d₀ ≤ 0 := by linarith [mul_nonneg hc.le hP]
  constructor
  -- the inward inequality: the loss of `-d` and the growth of `e s` use at most half of `c`
  · have key : c / 2 * ((1 + 2 * ε) * s) + 2 * (ε * s + δ) ≤ c * s₀ := by
      have h1 : c * (ε * s) ≤ 1 * (c / 64 * (2 * s₀)) :=
        mul_le_mul hc1 hεs (by positivity) zero_le_one
      linarith [mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ c / 2),
        mul_le_mul_of_nonneg_right hc1 hδ0, mul_nonneg hc.le hs₀0]
    have h4 := mul_le_mul_of_nonneg_left key he₀
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hs0)
      (by positivity : (0 : ℝ) ≤ c / 2)
    linarith [(abs_le.mp hd).2]
  -- the ratio inequality: two errors, each at most `(c² / 4) e₀ s₀`, against `(c / 2) |d₀|`;
  -- first the error of the two products, with the weight `A₀ + 1`
  · have hΘ : (A₀ + 1) * (2 * e₀ * (ε * s + δ)) ≤ c ^ 2 / 4 * (e₀ * s₀) := by
      have h1 : (A₀ + 1) * c ≤ 2 * M := by linarith
      have h2 : c * (ε * s + δ) ≤ s₀ * (2 * c * ε + δ) := by
        linarith [mul_le_mul_of_nonneg_left hs2 (mul_nonneg hc.le hε0),
          mul_le_mul_of_nonneg_right hs₀ hδ0]
      have h3 : (A₀ + 1) * c * (c * (ε * s + δ)) ≤ 2 * M * (s₀ * (2 * c * ε + δ)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have hMδ : M * δ ≤ c ^ 5 / 16384 := by
        have h5 : c ^ 2 * (16384 * (M * δ)) ≤ c ^ 2 * c ^ 5 := by
          linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hcM 2)
            (by positivity : (0 : ℝ) ≤ 16384 * (M * δ))]
        linarith [le_of_mul_le_mul_left h5 (pow_pos hc 2)]
      have h4 : 2 * M * (2 * c * ε + δ) ≤ c ^ 4 / 8 := by
        linarith [mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ c / 16),
          (pow_le_pow_of_le_one hc.le hc1 (by norm_num) : c ^ 5 ≤ c ^ 4), pow_pos hc 4]
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * e₀)
      have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * (e₀ * s₀))
      refine le_of_mul_le_mul_left ?_ (pow_pos hc 2)
      linarith
    -- the error of the factor `A`, times the bound `e s` for `|x|`
    have hB : |A - A₀| * (e * s) ≤ c ^ 2 / 4 * (e₀ * s₀) := by
      have h1 : |A - A₀| * c ^ 5 * (e * s) ≤ 1024 * M ^ 3 * δ * (2 * e₀ * (2 * s₀)) :=
        mul_le_mul hAA (mul_le_mul he2 hs2 hs0 (by positivity)) (mul_nonneg he0 hs0)
          (by positivity)
      have h2 := mul_le_mul_of_nonneg_right hδ hP
      refine le_of_mul_le_mul_left ?_ (pow_pos hc 5)
      linarith
    -- the perturbed products against the reference ones, and the reference margin
    have hx1 : |x| ≤ |x₀| + 2 * e₀ * (ε * s + δ) := by
      linarith [abs_sub_abs_le_abs_sub x x₀]
    have hd1 : |d₀| - 2 * e₀ * (ε * s + δ) ≤ |d| := by
      have h1 := abs_sub_abs_le_abs_sub d₀ d
      rw [abs_sub_comm] at h1
      linarith
    have hAx : (A - A₀) * |x| ≤ |A - A₀| * (e * s) :=
      mul_le_mul (le_abs_self _) hxQ (abs_nonneg _) (abs_nonneg _)
    have hA₀x := mul_le_mul_of_nonneg_left hx1 hA₀
    have hcd : c / 2 * (c * (e₀ * s₀)) ≤ c / 2 * |d₀| :=
      mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos hd₀]; exact h2) (by positivity)
    have hlow := mul_le_mul_of_nonneg_left hd1 (by linarith : (0 : ℝ) ≤ 1 - c / 2)
    have hcΘ := mul_nonneg (by positivity : (0 : ℝ) ≤ c / 2) hΘ0
    linarith

/-- The smallness conditions `64 M ε ≤ c³` and `16384 M³ δ ≤ c⁷`, with `0 < c ≤ 1`, `c ≤ M`,
`ε ≥ 0` and `δ ≥ 0`, give `ε ≤ c / 64` and `δ ≤ c² / 16384`. -/
private theorem small_of_le {c M ε δ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hcM : c ≤ M)
    (hε0 : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hε : 64 * M * ε ≤ c ^ 3) (hδ : 16384 * M ^ 3 * δ ≤ c ^ 7) :
    ε ≤ c / 64 ∧ δ ≤ c ^ 2 / 16384 := by
  constructor
  · have h1 : c * (64 * ε) ≤ c * c ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hcM (by positivity : (0 : ℝ) ≤ 64 * ε)]
    have h2 := le_of_mul_le_mul_left h1 hc
    have h3 : c ^ 2 ≤ c := by nlinarith
    linarith
  · have h1 : c ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hc.le hcM 3
    have h2 : c ^ 3 * (16384 * δ) ≤ c ^ 3 * c ^ 4 := by
      linarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 16384 * δ)]
    have h3 := le_of_mul_le_mul_left h2 (pow_pos hc 3)
    have h4 : c ^ 4 ≤ c ^ 2 := pow_le_pow_of_le_one hc.le hc1 (by norm_num)
    linarith

/-- An upper bound for the factor `√((κ - 2) / 2)` of the third cone inequality: if `c > 0`,
`F ≥ c`, `c ≤ -S^θ ≤ M` and `|S^z| ≤ M`, then `√((κ - 2) / 2) c ≤ M`, with `κ = coneSpeed F S`. -/
private theorem sqrt_speed_mul_le {c M F : ℝ} {S : ℝ × ℝ} (hc : 0 < c) (hF : c ≤ F)
    (hS : c ≤ -S.1) (hSM : -S.1 ≤ M) (hzM : |S.2| ≤ M) :
    Real.sqrt ((coneSpeed F S - 2) / 2) * c ≤ M := by
  have hFp : 0 < F := hc.trans_le hF
  have hSp : 0 < -S.1 := hc.trans_le hS
  have h1 : c * c ≤ F * -S.1 := mul_le_mul hF hS hc.le hFp.le
  have h2 : S.1 ^ 2 ≤ M ^ 2 := by
    simpa only [neg_sq] using pow_le_pow_left₀ hSp.le hSM 2
  have h3 : S.2 ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg S.2) hzM 2
  have h4 : (M / c) ^ 2 * (c * c) = M ^ 2 := by
    field_simp
  have hκM : coneSpeed F S ≤ 2 * (M / c) ^ 2 := by
    rw [coneSpeed_eq, div_le_iff₀ (mul_pos hFp hSp)]
    linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (M / c))]
  rw [← le_div_iff₀ hc]
  exact (Real.sqrt_le_left (div_nonneg (hSp.le.trans hSM) hc.le)).mpr (by linarith)

/-- The factor `√((κ - 2) / 2)` of the third cone inequality under a change of the cone speed:
if `0 < c ≤ 1`, `κ₀ ≥ 2 + c`, `κ ≥ 2` and `|κ - κ₀| c⁴ ≤ R`, then
`|√((κ - 2) / 2) - √((κ₀ - 2) / 2)| c⁵ ≤ R`. -/
private theorem abs_sqrt_speed_sub_le {c κ κ₀ R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hκ₀ : 2 + c ≤ κ₀) (hκ : 2 ≤ κ) (hd : |κ - κ₀| * c ^ 4 ≤ R) :
    |Real.sqrt ((κ - 2) / 2) - Real.sqrt ((κ₀ - 2) / 2)| * c ^ 5 ≤ R := by
  have h0 : (c / 2) ^ 2 ≤ (κ₀ - 2) / 2 := by nlinarith
  have h1 := abs_sqrt_sub_le (x := (κ - 2) / 2) (x₀ := (κ₀ - 2) / 2) (half_pos hc) h0
    (by linarith)
  rw [show (κ - 2) / 2 - (κ₀ - 2) / 2 = (κ - κ₀) / 2 by ring, abs_div, abs_two] at h1
  linarith [mul_le_mul_of_nonneg_right h1 (pow_pos hc 4).le]

/-- **The factor `√((κ - 2) / 2)` under a perturbation.** Let `0 < c ≤ 1` and let the reference
values satisfy `c ≤ F₀ ≤ M`, `c ≤ -S₀^θ ≤ M`, `|S₀^z| ≤ M` and `coneSpeed F₀ S₀ ≥ 2 + c`. If `F`,
`S^θ`, `S^z` are within `δ` of `F₀`, `S₀^θ`, `S₀^z`, where `δ ≤ c / 2` and `2048 M³ δ ≤ c⁵`, then
the factors `√((κ - 2) / 2)` of the third cone inequality, for `κ = coneSpeed F S` and for
`κ₀ = coneSpeed F₀ S₀`, differ by at most `1024 M³ δ / c⁵`. The hypotheses are those of
`CompleteShear.coneSpeed_margin` and `c ≤ 1`. A statement about real numbers with explicit
constants.

Why it matters: the factor of the last cone inequality moves by an explicit amount when the
swirl and the shear move by `δ`; `Admissible.of_close` uses this.
Proof idea: the cone speeds differ by at most `1024 M³ δ / c⁴`
(`CompleteShear.abs_coneSpeed_sub_le` with the margin `c / 2` and the bound `2 M`), and the
square root is Lipschitz with constant `1 / c` where `(κ₀ - 2) / 2 ≥ (c / 2)²`. -/
theorem abs_sqrt_coneSpeed_sub_le {c M δ F F₀ : ℝ} {S S₀ : ℝ × ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hF₀ : c ≤ F₀) (hS₀ : c ≤ -S₀.1) (hF₀M : F₀ ≤ M) (hS₀M : -S₀.1 ≤ M) (hz₀M : |S₀.2| ≤ M)
    (hκ : 2 + c ≤ coneSpeed F₀ S₀)
    (hdF : |F - F₀| ≤ δ) (hd₁ : |S.1 - S₀.1| ≤ δ) (hd₂ : |S.2 - S₀.2| ≤ δ)
    (hδ : δ ≤ c / 2) (hsmall : 2048 * M ^ 3 * δ ≤ c ^ 5) :
    |Real.sqrt ((coneSpeed F S - 2) / 2) - Real.sqrt ((coneSpeed F₀ S₀ - 2) / 2)| ≤
      1024 * M ^ 3 * δ / c ^ 5 := by
  have hcM : c ≤ M := hF₀.trans hF₀M
  obtain ⟨hF, hS, hκ'⟩ := coneSpeed_margin hc hF₀ hS₀ hF₀M hS₀M hz₀M hκ hdF hd₁ hd₂ hδ hsmall
  have hκd : |coneSpeed F S - coneSpeed F₀ S₀| * c ^ 4 ≤ 1024 * M ^ 3 * δ := by
    have hb := abs_coneSpeed_sub_le (half_pos hc) (by linarith) hF (by linarith) hS
      (by linarith : F₀ ≤ 2 * M) (by linarith : -S₀.1 ≤ 2 * M)
      (by linarith [(abs_le.mp hd₁).1] : -S.1 ≤ 2 * M) (by linarith : |S₀.2| ≤ 2 * M)
      (by linarith [abs_sub_abs_le_abs_sub S.2 S₀.2] : |S.2| ≤ 2 * M) hdF hd₁ hd₂
    rw [le_div_iff₀ (pow_pos (half_pos hc) 4)] at hb
    linarith
  rw [le_div_iff₀ (pow_pos hc 5)]
  exact abs_sqrt_speed_sub_le hc hc1 hκ (by linarith) hκd

/-- **The cone margin survives a small relative perturbation.** Let `c > 0` and let the reference
triple `(F₀, S₀, T₀)` lie in the cone with margin `c`, with `F₀ ≤ M`, `-S₀^θ ≤ M` and
`|S₀^z| ≤ M`. If `F`, `S^θ`, `S^z` are within `δ` of `F₀`, `S₀^θ`, `S₀^z`, if the stress `T`
satisfies `‖T - T₀‖ ≤ ε ‖T₀‖` in the sup norm of `ℝ × ℝ`, and if `64 M ε ≤ c³` and
`16384 M³ δ ≤ c⁷`, then `(F, S, T)` lies in the cone with margin `c / 2`. A statement about real
numbers with explicit constants. The perturbation of the stress is relative, so no lower bound
for `‖T₀‖` is needed.

Why it matters: this is the stability of the admissible cone in numbers. It says how large a
change of the swirl, the shear and the stress costs at most half of the margin, and
`exists_admissible` applies it to the step from the leading pair to the complete pair.
Proof idea: the proof uses `CompleteShear.coneSpeed_margin` for the first three statements and
the bounds `abs_dot_sub_le`, `abs_cross_sub_le` and `abs_sqrt_coneSpeed_sub_le` for the last
two. The stress stays nonzero because `‖T - T₀‖ ≤ ε ‖T₀‖` with `ε ≤ 1/64`. -/
@[answers perturbation : lemma]
theorem Admissible.of_close {c M ε δ F F₀ : ℝ} {S S₀ T T₀ : ℝ × ℝ} (hc : 0 < c)
    (h : Admissible c F₀ S₀ T₀) (hFM : F₀ ≤ M) (hSM : -S₀.1 ≤ M) (hzM : |S₀.2| ≤ M)
    (hdF : |F - F₀| ≤ δ) (hd₁ : |S.1 - S₀.1| ≤ δ) (hd₂ : |S.2 - S₀.2| ≤ δ)
    (hT : ‖T - T₀‖ ≤ ε * ‖T₀‖)
    (hε : 64 * M * ε ≤ c ^ 3) (hδ : 16384 * M ^ 3 * δ ≤ c ^ 7) :
    Admissible (c / 2) F S T := by
  have hc1 : c ≤ 1 := h.le_one
  have hcM : c ≤ M := h.swirl_ge.trans hFM
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hdF
  have hT₀ : 0 < ‖T₀‖ := norm_pos_iff.mpr h.stress_ne_zero
  have hε0 : 0 ≤ ε := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) hT₀
    linarith [norm_nonneg (T - T₀)]
  obtain ⟨hε1, hδ1⟩ := small_of_le hc hc1 hcM hε0 hδ0 hε hδ
  have hc2 : c ^ 2 ≤ c := by nlinarith
  have hδ2 : δ ≤ c / 2 := by linarith
  have hδ5 : 2048 * M ^ 3 * δ ≤ c ^ 5 := by
    linarith [(pow_le_pow_of_le_one hc.le hc1 (by norm_num) : c ^ 7 ≤ c ^ 5), pow_pos hc 5]
  -- the swirl, the angular shear, the cone speed and the factor `√((κ - 2) / 2)`
  obtain ⟨hF, hS1, hκ⟩ := coneSpeed_margin hc h.swirl_ge h.angular_ge hFM hSM hzM h.speed_ge
    hdF hd₁ hd₂ hδ2 hδ5
  have hAA := (le_div_iff₀ (pow_pos hc 5)).mp (abs_sqrt_coneSpeed_sub_le hc hc1 h.swirl_ge
    h.angular_ge hFM hSM hzM h.speed_ge hdF hd₁ hd₂ hδ2 hδ5)
  -- the Euclidean lengths of the stresses and of the shears
  have he₀ := sqrt_pos_of_ne_zero h.stress_ne_zero
  have hs₀c : c ≤ Real.sqrt (S₀.1 ^ 2 + S₀.2 ^ 2) :=
    h.angular_ge.trans ((neg_le_abs _).trans (abs_le_sqrt_left _ _))
  obtain ⟨hT1, hT2⟩ := abs_component_sub_le hε0 hT
  have he : Real.sqrt (T.1 ^ 2 + T.2 ^ 2) ≤ Real.sqrt (T₀.1 ^ 2 + T₀.2 ^ 2) +
      2 * ε * Real.sqrt (T₀.1 ^ 2 + T₀.2 ^ 2) := by
    linarith [sqrt_le_add T.1 T.2 T₀.1 T₀.2]
  have hs : Real.sqrt (S.1 ^ 2 + S.2 ^ 2) ≤ Real.sqrt (S₀.1 ^ 2 + S₀.2 ^ 2) + 2 * δ := by
    linarith [sqrt_le_add S.1 S.2 S₀.1 S₀.2]
  obtain ⟨hin, hrat⟩ := cone_core hc hc1 hcM hε0 hδ0 hε hδ hε1 hδ1 he₀.le
    (Real.sqrt_nonneg _) he hs₀c (Real.sqrt_nonneg _) hs h.inward h.ratio
    (abs_dot_sub_le hε0 hT hd₁ hd₂) (abs_cross_sub_le hε0 hT hd₁ hd₂)
    (abs_cross_le T.1 T.2 S.1 S.2) (Real.sqrt_nonneg _)
    (sqrt_speed_mul_le hc h.swirl_ge h.angular_ge hSM hzM) hAA
  refine ⟨hF, hS1, hκ, fun h0 ↦ ?_, hin, hrat⟩
  rw [h0, zero_sub, norm_neg] at hT
  linarith [mul_le_mul_of_nonneg_right (by linarith : ε ≤ 1 / 64) hT₀.le]

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-! ### The leading pair -/

/-- The direction of the leading stress on the closed annulus, in the variables `(X, η)` and in
components. For every finite modulation `v` with a full true cone there is a map `d` from
profile points to pairs of real numbers, continuous on the closed annulus `X_a ≤ X ≤ X_b`,
`|η| ≤ 1`, such that at every point of the closed annulus `d` has Euclidean length one,
`T₀ = |T₀| d`, `d · S₀ < 0` and `√((κ₀ - 2) / 2) |d · S₀^⊥| < |d · S₀|`, with the shear `S₀` and
the cone speed `κ₀` of the leading profile. At the two edges `T₀ = 0`, and the second statement
reads `0 = 0` there. This is `exists_closed_direction` of the default library, which is stated
in the variables `(η, log X)` with the cones `PrimaryRepresentatives.ReferenceCone` and
`PrimaryRepresentatives.TargetCone`, read through `targetCone_iff`. -/
private theorem exists_direction (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ d : Inner → ℝ × ℝ,
      ContinuousOn d
        (innerBox (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) ∧
      (∀ w ∈ innerBox (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
        (d w).1 ^ 2 + (d w).2 ^ 2 = 1) ∧
      (∀ w ∈ innerBox (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
        leadingStress v w =
          Real.sqrt ((leadingStress v w).1 ^ 2 + (leadingStress v w).2 ^ 2) • d w) ∧
      ∀ w ∈ innerBox (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
        (d w).1 * (leadingShear v.profiles w).1 + (d w).2 * (leadingShear v.profiles w).2 < 0 ∧
        Real.sqrt ((coneSpeed (v.profiles.f w) (leadingShear v.profiles w) - 2) / 2) *
            |(d w).1 * -(leadingShear v.profiles w).2 +
              (d w).2 * (leadingShear v.profiles w).1| <
          |(d w).1 * (leadingShear v.profiles w).1 +
            (d w).2 * (leadingShear v.profiles w).2| := by
  have hXa := NominalConeAssembly.activeLeft_pos W
  -- the direction of the default library, a field of unit vectors in the variables `(η, log X)`
  obtain ⟨D, hDc, hDn, hDi, hDs⟩ := exists_closed_direction v hcone
  -- the point `(η, log X)` of the logarithmic chart
  have hmem : ∀ w ∈ innerBox (NominalConeAssembly.activeLeft W)
      (NominalConeAssembly.activeRight W), ((w.2, Real.log w.1) : ℝ × ℝ) ∈ Icc (-1 : ℝ) 1 ×ˢ
        Icc (LeadingStressWeights.leftEdge W) (LeadingStressWeights.rightEdge W) :=
    fun w hw ↦ ⟨hw.2, Real.log_le_log hXa hw.1.1,
      Real.log_le_log (hXa.trans_le hw.1.1) hw.1.2⟩
  have hlog : ∀ w : Inner, 0 < w.1 → LeadingStressWeights.logPoint (w.2, Real.log w.1) = w :=
    fun w hX ↦ Prod.ext (Real.exp_log hX) rfl
  -- the change of variables is continuous on the closed annulus, so the two components of the
  -- direction are continuous functions of `(X, η)` there
  have hp : ContinuousOn (fun w : Inner ↦ ((w.2, Real.log w.1) : ℝ × ℝ))
      (innerBox (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) :=
    continuousOn_snd.prodMk (Real.continuousOn_log.comp continuousOn_fst
      fun w hw ↦ (hXa.trans_le hw.1.1).ne')
  have hDw := hDc.comp hp hmem
  have hd1 : ContinuousOn (fun w : Inner ↦ D (w.2, Real.log w.1) 0)
      (innerBox (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn hDw
  have hd2 : ContinuousOn (fun w : Inner ↦ D (w.2, Real.log w.1) 1)
      (innerBox (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) :=
    (PiLp.continuous_apply 2 _ 1).comp_continuousOn hDw
  refine ⟨fun w ↦ (D (w.2, Real.log w.1) 0, D (w.2, Real.log w.1) 1), hd1.prodMk hd2,
    fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  -- the direction has Euclidean length one
  · have h := EuclideanSpace.norm_sq_fin_two (D (w.2, Real.log w.1))
    rw [hDn _ (hmem w hw), one_pow] at h
    exact h.symm
  -- `T₀ = |T₀| d`: at the two edges both sides vanish
  · have hX := hXa.trans_le hw.1.1
    rcases hw.1.1.eq_or_lt with hl | hl
    · have h0 : leadingStress v w = 0 :=
        LeadingStressWeights.stress_zero_before v hX.le hl.ge hw.2
      rw [h0]
      simp
    rcases hw.1.2.eq_or_lt with hr | hr
    · have h0 : leadingStress v w = 0 := LeadingStressWeights.stress_zero_after v hr.ge hw.2
      rw [h0]
      simp
    -- in the open annulus the stress is not zero and the direction is `T₀ / |T₀|`
    have hne : leadingStress v w ≠ 0 := LeadingStressWeights.stress_ne_zero v hcone hl hr hw.2
    have he := sqrt_pos_of_ne_zero hne
    have hstress : LeadingStressWeights.logStress v.profiles F.data.h (w.2, Real.log w.1) =
        leadingStress v w := by
      unfold LeadingStressWeights.logStress leadingStress
      rw [Function.comp_apply, hlog w hX]
    have hD : D (w.2, Real.log w.1) =
        (Real.sqrt ((leadingStress v w).1 ^ 2 + (leadingStress v w).2 ^ 2))⁻¹ •
          (!₂[(leadingStress v w).1, (leadingStress v w).2] : EuclideanSpace ℝ (Fin 2)) := by
      rw [hDi (w.2, Real.log w.1) ⟨hw.2, Real.log_lt_log hXa hl, Real.log_lt_log hX hr⟩,
        hstress, ← norm_plane_eq_sqrt]
      rfl
    have h0 : D (w.2, Real.log w.1) 0 =
        (Real.sqrt ((leadingStress v w).1 ^ 2 + (leadingStress v w).2 ^ 2))⁻¹ *
          (leadingStress v w).1 := by
      rw [hD]
      rfl
    have h1 : D (w.2, Real.log w.1) 1 =
        (Real.sqrt ((leadingStress v w).1 ^ 2 + (leadingStress v w).2 ^ 2))⁻¹ *
          (leadingStress v w).2 := by
      rw [hD]
      rfl
    apply Prod.ext
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [h0, mul_inv_cancel_left₀ he.ne']
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [h1, mul_inv_cancel_left₀ he.ne']
  -- the two strict cone inequalities: the target cone of the default library for the shear of
  -- the leading profile, read in components
  · have hX := hXa.trans_le hw.1.1
    have hfw := v.positive_f hX hw.2
    obtain ⟨hr, ht⟩ := hDs _ (hmem w hw) _ hfw
    have hshear : AlignedProfileSpectralCone.logShear v (v.profiles.f w) (w.2, Real.log w.1) =
        !₂[(leadingShear v.profiles w).1, (leadingShear v.profiles w).2] := by
      rw [leadingShear_eq v.profiles hX hfw.ne']
      unfold AlignedProfileSpectralCone.logShear LeadingStressWeights.logShearA
        LeadingStressWeights.logShearB
      rw [hlog w hX]
      ext i
      fin_cases i <;> simp
    have hD : D (w.2, Real.log w.1) =
        !₂[D (w.2, Real.log w.1) 0, D (w.2, Real.log w.1) 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hshear] at hr ht
    rw [hD] at ht
    exact (targetCone_iff hr (D (w.2, Real.log w.1) 0, D (w.2, Real.log w.1) 1)).mp ht

/-- **The direction of the leading stress on the closed annulus, with a uniform margin.** For
every finite modulation `v` with a full true cone there are `c` in `(0, 1)` and a map `d` from
profile points to pairs of real numbers, continuous on the closed annulus `X_a ≤ X ≤ X_b`,
`|η| ≤ 1`, such that at every point `w` of the closed annulus, both edges included, `d w` has
Euclidean length one, the swirl `f w`, the shear `S₀ w` of the leading profile `v.profiles` and
`d w` lie in the cone with margin `c`, and `T₀ w = |T₀ w| d w`. So `d` is the direction
`T₀ / |T₀|` of the leading stress in the open annulus, extended continuously to the two edges,
where `T₀` vanishes and the last identity reads `0 = 0`. The default library constructs this
direction and proves the strict cone conditions at each point of the closed annulus; the margin
`c` comes from the compactness of the closed annulus and from `CompleteShear.exists_leading_ge`.
The number `c` and the map `d` are existential; no number is given.

Why it matters: the margin holds up to both edges of the annulus, where the leading stress
vanishes and only its direction is left. This is what makes the margin of
`exists_leading_admissible` uniform on the open annulus.
Proof idea: on the compact closed annulus the two continuous functions `-d · S₀` and
`|d · S₀| - √((κ₀ - 2) / 2) |d · S₀^⊥|` are positive, so they have positive lower bounds.
Dividing by a bound for the length of the shear turns them into a margin; the first three
statements are `CompleteShear.exists_leading_ge`. -/
theorem exists_leading_direction (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ (c : ℝ) (d : Inner → ℝ × ℝ), 0 < c ∧ c < 1 ∧
      ContinuousOn d
        (innerBox (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) ∧
      ∀ w ∈ innerBox (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
        (d w).1 ^ 2 + (d w).2 ^ 2 = 1 ∧
        Admissible c (v.profiles.f w) (leadingShear v.profiles w) (d w) ∧
        leadingStress v w =
          Real.sqrt ((leadingStress v w).1 ^ 2 + (leadingStress v w).2 ^ 2) • d w := by
  have hXa := NominalConeAssembly.activeLeft_pos W
  -- the margin of the swirl, the angular shear and the cone speed; the direction with its
  -- strict inequalities; continuity and a bound `M` for the leading swirl and shear
  obtain ⟨c₁, hc₁, hge⟩ := exists_leading_ge v hcone
  obtain ⟨d, hd, hunit, hT, hpos⟩ := exists_direction v hcone
  obtain ⟨hf, h1, h2⟩ := leading_continuousOn v hXa.le (NominalConeAssembly.activeRight W)
  obtain ⟨M, hM, hle⟩ := exists_leading_le v hXa.le (NominalConeAssembly.activeRight W)
  have hK := innerBox_isCompact (NominalConeAssembly.activeLeft W)
    (NominalConeAssembly.activeRight W)
  -- the cone speed, the factor `√((κ₀ - 2) / 2)` and the two products are continuous
  have hκ : ContinuousOn (fun w ↦ coneSpeed (v.profiles.f w) (leadingShear v.profiles w))
      (innerBox (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) :=
    ((h1.pow 2).add (h2.pow 2)).neg.div (hf.mul h1) fun w hw ↦
      mul_ne_zero (hc₁.trans_le (hge w hw.1 hw.2).1).ne'
        (neg_pos.mp (hc₁.trans_le (hge w hw.1 hw.2).2.1)).ne
  have hA := ((hκ.sub (continuousOn_const (c := (2 : ℝ)))).div_const 2).sqrt
  have hdot := (hd.fst.mul h1).add (hd.snd.mul h2)
  have hcross := (hd.fst.mul h2.neg).add (hd.snd.mul h1)
  -- positive lower bounds `m₁`, `m₂` on the compact annulus for the two strict inequalities
  obtain ⟨m₁, hm₁, hb₁⟩ := hK.exists_forall_le' hdot.neg (a := 0)
    fun w hw ↦ neg_pos.mpr (hpos w hw).1
  obtain ⟨m₂, hm₂, hb₂⟩ := hK.exists_forall_le' (hdot.abs.sub (hA.mul hcross.abs)) (a := 0)
    fun w hw ↦ sub_pos.mpr (hpos w hw).2
  have hden : 0 < 2 * M + 1 := by linarith
  have hc₂ : 0 < min m₁ m₂ / (2 * M + 1) := div_pos (lt_min hm₁ hm₂) hden
  -- the margin: the smallest of `c₁`, `min m₁ m₂ / (2 M + 1)` and `1/2`
  refine ⟨min (min c₁ (min m₁ m₂ / (2 * M + 1))) (1 / 2), d,
    lt_min (lt_min hc₁ hc₂) one_half_pos, (min_le_right _ _).trans_lt one_half_lt_one, hd,
    fun w hw ↦ ⟨hunit w hw, ?_, hT w hw⟩⟩
  obtain ⟨hg1, hg2, hg3⟩ := hge w hw.1 hw.2
  obtain ⟨-, hsM, hzM⟩ := hle w hw
  have hcc₁ : min (min c₁ (min m₁ m₂ / (2 * M + 1))) (1 / 2) ≤ c₁ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hc0 : 0 ≤ min (min c₁ (min m₁ m₂ / (2 * M + 1))) (1 / 2) :=
    (lt_min (lt_min hc₁ hc₂) one_half_pos).le
  have hcm : min (min c₁ (min m₁ m₂ / (2 * M + 1))) (1 / 2) * (2 * M + 1) ≤ min m₁ m₂ :=
    (le_div_iff₀ hden).mp ((min_le_left _ _).trans (min_le_right _ _))
  have hmul : min (min c₁ (min m₁ m₂ / (2 * M + 1))) (1 / 2) * (2 * M) ≤ min m₁ m₂ :=
    (mul_le_mul_of_nonneg_left (by linarith) hc0).trans hcm
  -- the length of the shear is at most `2 M`, and `|d · S₀|` is at most that length
  have hs : Real.sqrt ((leadingShear v.profiles w).1 ^ 2 + (leadingShear v.profiles w).2 ^ 2) ≤
      2 * M := by
    have h := sqrt_le_add (leadingShear v.profiles w).1 (leadingShear v.profiles w).2 0 0
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_zero, zero_add] at h
    linarith
  have hdS := abs_dot_le (d w).1 (d w).2 (leadingShear v.profiles w).1
    (leadingShear v.profiles w).2
  rw [hunit w hw, Real.sqrt_one, one_mul] at hdS
  have h₁ : m₁ ≤ -((d w).1 * (leadingShear v.profiles w).1 +
      (d w).2 * (leadingShear v.profiles w).2) := hb₁ w hw
  have h₂ : m₂ ≤ |(d w).1 * (leadingShear v.profiles w).1 +
      (d w).2 * (leadingShear v.profiles w).2| -
      Real.sqrt ((coneSpeed (v.profiles.f w) (leadingShear v.profiles w) - 2) / 2) *
        |(d w).1 * -(leadingShear v.profiles w).2 + (d w).2 * (leadingShear v.profiles w).1| :=
    hb₂ w hw
  -- the six statements of the cone for `(f, S₀, d)`
  refine ⟨hcc₁.trans hg1, hcc₁.trans hg2, by linarith, fun h0 ↦ ?_, ?_, ?_⟩
  · have h := hunit w hw
    rw [h0] at h
    norm_num at h
  · rw [hunit w hw, Real.sqrt_one, one_mul]
    have h3 := mul_le_mul_of_nonneg_left hs hc0
    linarith [min_le_left m₁ m₂]
  · have h3 := mul_le_mul_of_nonneg_left (hdS.trans hs) hc0
    linarith [min_le_right m₁ m₂]

/-- **The cone of the leading pair with a uniform margin.** For every finite modulation `v` with
a full true cone there is `c` in `(0, 1)` such that at every point `w = (X, η)` of the open
annulus `X_a < X < X_b`, `|η| ≤ 1`, the swirl `f w` and the shear `S₀ w` of the leading profile
`v.profiles` and the leading stress `T₀ w` lie in the cone with margin `c`: `f ≥ c`,
`-S₀^θ ≥ c`, `κ₀ ≥ 2 + c`, `T₀ ≠ 0`, `-T₀ · S₀ ≥ c |T₀| |S₀|` and
`√((κ₀ - 2) / 2) |T₀ · S₀^⊥| ≤ (1 - c) |T₀ · S₀|`. The margin is uniform up to both edges of the
annulus, where `T₀` tends to zero. The default library has the last two as strict inequalities at
each point. The number `c` is that of `exists_leading_direction`; it is existential (compactness)
and no number is given.

Why it matters: this is the reference triple of `Admissible.of_close`: the cone of the leading
pair with one margin for the whole open annulus, which the complete pair then inherits.
Proof idea: in the open annulus `T₀ = |T₀| d` with `|T₀| > 0`, and the cone is invariant under
positive multiples of the stress (`Admissible.pos_smul`). -/
theorem exists_leading_admissible (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ w ∈ annulus W,
      Admissible c (v.profiles.f w) (leadingShear v.profiles w) (leadingStress v w) := by
  obtain ⟨c, d, hc, hc1, -, hadm⟩ := exists_leading_direction v hcone
  refine ⟨c, hc, hc1, fun w hw ↦ ?_⟩
  have hne : leadingStress v w ≠ 0 :=
    LeadingStressWeights.stress_ne_zero v hcone hw.1.1 hw.1.2 hw.2
  obtain ⟨-, ha, hT⟩ := hadm w ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2⟩
  have h := ha.pos_smul (sqrt_pos_of_ne_zero hne)
  rwa [← hT] at h

/-! ### The complete pair -/

/-- **The admissible cone for the complete stress and the complete shear, with a uniform
margin.** For every base flow of the family on a full true cone (a cone certificate `H` and a
finite modulation `v` with `hcone`) there is `c` in `(0, 1)` such that for every `upper` and
every `B` there is `q₀` in `(0, 1]` such that for `0 < q ≤ q₀` and every point `w = (X, η)` of the
open annulus `X_a < X < X_b`, `|η| ≤ 1`, the complete normalized swirl `F_B`, the complete shear
`S_B` and the complete stress `T̂` at `(q, w)` lie in the cone with margin `c`: `F_B ≥ c`,
`-S_B^θ ≥ c`, `κ_B ≥ 2 + c`, `T̂ ≠ 0`, `-T̂ · S_B ≥ c |T̂| |S_B|` and
`√((κ_B - 2) / 2) |T̂ · S_B^⊥| ≤ (1 - c) |T̂ · S_B|`, with Euclidean lengths. Here
`coneSpeed (swirl H v upper B (q, w)) (shear H v upper B (q, w))` is
`CompleteShear.kappa H v upper B (q, w)` by definition. The third, fifth and sixth statements
are the three inequalities that Lei and Ren state for their complete background (Part I,
Theorem 1.2 (iv) and Proposition 8.7), here for the base flow of the default library. The numbers
`c` and `q₀` are existential. The margin is uniform inside the open annulus; at the two edges
the stress vanishes.

Why it matters: the default library has the cone for the leading pair only, as strict
inequalities at each point. Here the complete base flow, the leading pair changed by the terms
of higher order, keeps the cone with one margin on the whole open annulus, for all small `q`.
It is a statement about the base flow, not about a perturbed flow.
Proof idea: the proof takes for `c` half the margin of the leading pair
(`exists_leading_admissible`), which does not depend on `upper` and `B`, and chooses `q₀` from
the constants of `RelativeStress.exists_relative_sub_le` and
`CompleteShear.exists_shear_sub_le`; these come from compactness and no number is computed.
For `q ≤ q₀` the two distances are small enough for `Admissible.of_close`. -/
@[answers perturbation : family]
theorem exists_admissible (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (upper : ℝ) (B : ℕ), ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧
      ∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ w ∈ annulus W,
        Admissible c (swirl H v upper B (q, w)) (shear H v upper B (q, w))
          (normalizedStress H v upper B (q, w)) := by
  obtain ⟨c, hc, hc1, hlead⟩ := exists_leading_admissible v hcone
  obtain ⟨M, hM, hle⟩ := exists_leading_le v (NominalConeAssembly.activeLeft_pos W).le
    (NominalConeAssembly.activeRight W)
  refine ⟨c / 2, half_pos hc, by linarith, fun upper B ↦ ?_⟩
  obtain ⟨C, hC, hrel⟩ := RelativeStress.exists_relative_sub_le H v hcone upper B
  obtain ⟨K, hK, hsub⟩ := exists_shear_sub_le H v upper B
  have hM1 : 0 < M + 1 := by linarith
  obtain ⟨q₁, hq₁, hq₁1, hr₁⟩ := exists_rate_le F.data.h_pos hC
    (δ := c ^ 3 / (64 * (M + 1))) (by positivity)
  obtain ⟨q₂, hq₂, -, hr₂⟩ := exists_rate_le F.data.h_pos hK
    (δ := c ^ 7 / (16384 * (M + 1) ^ 3)) (by positivity)
  refine ⟨min q₁ q₂, lt_min hq₁ hq₂, (min_le_left _ _).trans hq₁1, fun q hq hqq w hw ↦ ?_⟩
  have hbox : w.1 ∈ Icc (NominalConeAssembly.activeLeft W)
      (NominalConeAssembly.activeRight W) := ⟨hw.1.1.le, hw.1.2.le⟩
  obtain ⟨hfM, hsM, hzM⟩ := hle w ⟨hbox, hw.2⟩
  obtain ⟨hdF, hd₁, hd₂⟩ := hsub q hq ((hqq.trans (min_le_left _ _)).trans hq₁1) w hbox hw.2
  have hε := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (M + 1))).mp
    (hr₁ q hq (hqq.trans (min_le_left _ _)))
  have hδ := (le_div_iff₀ (by positivity : (0 : ℝ) < 16384 * (M + 1) ^ 3)).mp
    (hr₂ q hq (hqq.trans (min_le_right _ _)))
  exact (hlead w hw).of_close hc (M := M + 1) (by linarith [le_abs_self (v.profiles.f w)])
    (by linarith [neg_le_abs (leadingShear v.profiles w).1]) (hzM.trans (by linarith))
    hdF hd₁ hd₂ (hrel q hq w hw) (by linarith) (by linarith)

/-- **The cone conditions for the complete stress and the complete shear, written out.** For
every base flow of the family on a full true cone there is `c` in `(0, 1)` such that for every
`upper` and every `B` there is `q₀` in `(0, 1]` such that for `0 < q ≤ q₀` and every point
`w = (X, η)` of the open annulus `X_a < X < X_b`, `|η| ≤ 1`, the complete stress
`T = normalizedStress H v upper B (q, w)`, the complete shear `S = shear H v upper B (q, w)` and
the cone speed `κ = kappa H v upper B (q, w)` satisfy `κ ≥ 2 + c`, `T ≠ 0`,
`-(T^θ S^θ + T^z S^z) ≥ c ‖T‖ ‖S‖` and
`√((κ - 2) / 2) |-T^θ S^z + T^z S^θ| ≤ (1 - c) |T^θ S^θ + T^z S^z|`. The norms are the norms of
Lean for pairs of real numbers, the larger absolute value. This corollary of `exists_admissible`
retains the speed (with `kappa` in place of `coneSpeed`), the nonzero stress and the transverse
inequality, and replaces the inward inequality by its weaker consequence with sup norms
(`Admissible.inward_norm`); the inequality `-T · S ≥ c |T| |S|` with Euclidean lengths and the
bounds `F_B ≥ c`, `-S_B^θ ≥ c` are in `exists_admissible`. The numbers `c` and `q₀` are
existential (compactness); no number is given.

Why it matters: the statement can be read without the predicate `Admissible`: it names the
functions of the base flow and uses the norms of Lean.
Proof idea: the speed, the nonzero stress and the transverse inequality are three of the six
statements of `exists_admissible`, and `Admissible.inward_norm` gives the inward inequality. -/
theorem exists_stress_cone (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (upper : ℝ) (B : ℕ), ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧
      ∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ w ∈ annulus W,
        2 + c ≤ kappa H v upper B (q, w) ∧ normalizedStress H v upper B (q, w) ≠ 0 ∧
        c * ‖normalizedStress H v upper B (q, w)‖ * ‖shear H v upper B (q, w)‖ ≤
          -((normalizedStress H v upper B (q, w)).1 * (shear H v upper B (q, w)).1 +
            (normalizedStress H v upper B (q, w)).2 * (shear H v upper B (q, w)).2) ∧
        Real.sqrt ((kappa H v upper B (q, w) - 2) / 2) *
            |(normalizedStress H v upper B (q, w)).1 * -(shear H v upper B (q, w)).2 +
              (normalizedStress H v upper B (q, w)).2 * (shear H v upper B (q, w)).1| ≤
          (1 - c) * |(normalizedStress H v upper B (q, w)).1 * (shear H v upper B (q, w)).1 +
            (normalizedStress H v upper B (q, w)).2 * (shear H v upper B (q, w)).2| := by
  obtain ⟨c, hc, hc1, hex⟩ := exists_admissible H v hcone
  refine ⟨c, hc, hc1, fun upper B ↦ ?_⟩
  obtain ⟨q₀, hq₀, hq₀1, hb⟩ := hex upper B
  exact ⟨q₀, hq₀, hq₀1, fun q hq hqq w hw ↦ ⟨(hb q hq hqq w hw).speed_ge,
    (hb q hq hqq w hw).stress_ne_zero, (hb q hq hqq w hw).inward_norm hc.le,
    (hb q hq hqq w hw).ratio⟩⟩

/-- **The cones of the default library for the complete pair.** For every base flow of the
family on a full true cone, every `upper` and every `B` there is `q₀` in `(0, 1]` such that for
`0 < q ≤ q₀` and every point `w` of the open annulus `X_a < X < X_b`, `|η| ≤ 1`, the complete
normalized swirl `F_B`, the complete shear `S_B` and the complete stress `T̂` at `(q, w)` satisfy
the predicates `PrimaryRepresentatives.ReferenceCone F_B !₂[S_B^θ, S_B^z]` and
`PrimaryRepresentatives.TargetCone F_B !₂[S_B^θ, S_B^z] !₂[T̂^θ, T̂^z]` of the default library.
This is `exists_admissible` without its margin; the margin in these variables is
`Admissible.inner_normalDirection_le` and `Admissible.targetRatio_le`. It is a statement in the
variables `(q, X, η)`: the default library applies the two predicates to the leading frequency,
the leading shear and the direction of the leading stress in the slow coordinates of the wave
charts, and no relation to those is proved here. The number `q₀` is existential; no number is
given.

Why it matters: the two spectral cone conditions that the default library proves for the
leading pair hold for the complete pair too, for all small `q`.
Proof idea: `exists_admissible` gives the cone with a margin `c > 0`, and
`Admissible.referenceCone` and `Admissible.targetCone` give the two predicates. -/
@[answers perturbation : family]
theorem exists_targetCone (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ w ∈ annulus W,
      ReferenceCone (swirl H v upper B (q, w))
          !₂[(shear H v upper B (q, w)).1, (shear H v upper B (q, w)).2] ∧
        TargetCone (swirl H v upper B (q, w))
          !₂[(shear H v upper B (q, w)).1, (shear H v upper B (q, w)).2]
          !₂[(normalizedStress H v upper B (q, w)).1,
            (normalizedStress H v upper B (q, w)).2] := by
  obtain ⟨c, hc, -, hex⟩ := exists_admissible H v hcone
  obtain ⟨q₀, hq₀, hq₀1, hb⟩ := hex upper B
  exact ⟨q₀, hq₀, hq₀1, fun q hq hqq w hw ↦
    ⟨(hb q hq hqq w hw).referenceCone hc, (hb q hq hqq w hw).targetCone hc⟩⟩

end Base

/-! ### The profile of the construction -/

/-- **The admissible cone for the complete stress and shear of the base flow of the
construction.** The statement `exists_admissible` for the selected profile
`SelectedPrimary.profile` of the construction of the default library, whose full true cone is a
field of `NavierStokes.AnnularSlowBase.ProfileData`, with `upper = SelectedPrimary.upper`: there
is `c` in `(0, 1)` such that for every `B` there is `q₀` in `(0, 1]` such that for `0 < q ≤ q₀`
and every point `w` of the open annulus `X_a < X < X_b`, `|η| ≤ 1`, the complete normalized
swirl, the complete shear and the complete stress at `(q, w)` lie in the cone with margin `c`
(`Admissible`). `selected_exists_stress_cone` writes out the speed, the nonzero stress and the
transverse inequality, with the inward inequality in its weaker form with sup norms.
This is a statement about the base flow alone, in the chart variables. The numbers `c` and `q₀`
are existential; no number is given.

Why it matters: the cone with a margin holds for the base flow of the construction itself,
with no hypothesis: the full true cone is part of the data of the selected profile.
Proof idea: `exists_admissible` for `SelectedPrimary.certificate` and
`SelectedPrimary.modulation`, with the full true cone `SelectedPrimary.profile.fullTrueCone`. -/
theorem selected_exists_admissible :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ B : ℕ, ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧
      ∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ w ∈ annulus SelectedPrimary.nominal,
        Admissible c
          (swirl SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
            (q, w))
          (shear SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
            (q, w))
          (normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (q, w)) := by
  obtain ⟨c, hc, hc1, hex⟩ := exists_admissible SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.profile.fullTrueCone
  exact ⟨c, hc, hc1, fun B ↦ hex SelectedPrimary.upper B⟩

/-- **The cone conditions for the complete stress and shear of the base flow of the
construction, written out.** The statement `exists_stress_cone` for the selected profile
`SelectedPrimary.profile` of the construction of the default library, with
`upper = SelectedPrimary.upper`: there is `c` in `(0, 1)` such that for every `B` there is `q₀`
in `(0, 1]` such that for `0 < q ≤ q₀` and every point `w = (X, η)` of the open annulus
`X_a < X < X_b`, `|η| ≤ 1`, the complete stress `T`, the complete shear `S` and the cone speed
`κ` of the base flow at `(q, w)` satisfy `κ ≥ 2 + c`, `T ≠ 0`,
`-(T^θ S^θ + T^z S^z) ≥ c ‖T‖ ‖S‖` and
`√((κ - 2) / 2) |-T^θ S^z + T^z S^θ| ≤ (1 - c) |T^θ S^θ + T^z S^z|`, with the norms of Lean for
pairs of real numbers. The theorem has no hypothesis. It is a statement about the base flow
alone, in the chart variables. The numbers `c` and `q₀` are existential (compactness); no number
is given.

Why it matters: it is the written-out cone for the base flow of the construction, readable
without the predicate `Admissible`.
Proof idea: `exists_stress_cone` for the selected profile, with the full true cone
`SelectedPrimary.profile.fullTrueCone`. -/
theorem selected_exists_stress_cone :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ B : ℕ, ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧
      ∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ w ∈ annulus SelectedPrimary.nominal,
        2 + c ≤ kappa SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (q, w) ∧
        normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (q, w) ≠ 0 ∧
        c * ‖normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
              SelectedPrimary.upper B (q, w)‖ *
            ‖shear SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
              (q, w)‖ ≤
          -((normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
                SelectedPrimary.upper B (q, w)).1 *
              (shear SelectedPrimary.certificate SelectedPrimary.modulation
                SelectedPrimary.upper B (q, w)).1 +
            (normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
                SelectedPrimary.upper B (q, w)).2 *
              (shear SelectedPrimary.certificate SelectedPrimary.modulation
                SelectedPrimary.upper B (q, w)).2) ∧
        Real.sqrt ((kappa SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (q, w) - 2) / 2) *
            |(normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
                  SelectedPrimary.upper B (q, w)).1 *
                -(shear SelectedPrimary.certificate SelectedPrimary.modulation
                  SelectedPrimary.upper B (q, w)).2 +
              (normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
                  SelectedPrimary.upper B (q, w)).2 *
                (shear SelectedPrimary.certificate SelectedPrimary.modulation
                  SelectedPrimary.upper B (q, w)).1| ≤
          (1 - c) *
            |(normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
                  SelectedPrimary.upper B (q, w)).1 *
                (shear SelectedPrimary.certificate SelectedPrimary.modulation
                  SelectedPrimary.upper B (q, w)).1 +
              (normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
                  SelectedPrimary.upper B (q, w)).2 *
                (shear SelectedPrimary.certificate SelectedPrimary.modulation
                  SelectedPrimary.upper B (q, w)).2| := by
  obtain ⟨c, hc, hc1, hex⟩ := exists_stress_cone SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.profile.fullTrueCone
  exact ⟨c, hc, hc1, fun B ↦ hex SelectedPrimary.upper B⟩

/-- **The cones of the default library for the complete pair of the construction.** The
statement `exists_targetCone` for the selected profile `SelectedPrimary.profile`, with
`upper = SelectedPrimary.upper` and every `B`: there is `q₀` in `(0, 1]` such that for
`0 < q ≤ q₀` and every point `w` of the open annulus the complete normalized swirl, the complete
shear and the complete stress at `(q, w)` satisfy the predicates
`PrimaryRepresentatives.ReferenceCone` and `PrimaryRepresentatives.TargetCone` of the default
library, in the variables `(q, X, η)`. The number `q₀` is existential; no number is given.

Why it matters: the two spectral cone conditions hold for the complete pair of the base flow
of the construction, with no hypothesis.
Proof idea: `exists_targetCone` for the selected profile, with the full true cone
`SelectedPrimary.profile.fullTrueCone`. -/
theorem selected_exists_targetCone (B : ℕ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ →
      ∀ w ∈ annulus SelectedPrimary.nominal,
        ReferenceCone
            (swirl SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper
              B (q, w))
            !₂[(shear SelectedPrimary.certificate SelectedPrimary.modulation
                SelectedPrimary.upper B (q, w)).1,
              (shear SelectedPrimary.certificate SelectedPrimary.modulation
                SelectedPrimary.upper B (q, w)).2] ∧
          TargetCone
            (swirl SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper
              B (q, w))
            !₂[(shear SelectedPrimary.certificate SelectedPrimary.modulation
                SelectedPrimary.upper B (q, w)).1,
              (shear SelectedPrimary.certificate SelectedPrimary.modulation
                SelectedPrimary.upper B (q, w)).2]
            !₂[(normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
                SelectedPrimary.upper B (q, w)).1,
              (normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
                SelectedPrimary.upper B (q, w)).2] :=
  exists_targetCone SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B

end NavierStokes.LeiRen.CompleteCone

end
