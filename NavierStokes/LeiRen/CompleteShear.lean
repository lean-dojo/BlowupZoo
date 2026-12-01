/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Base
import NavierStokes.Iteration.Correction.Initialization.CommonWindow
import Questions.NavierStokes

/-!
# The shear of the complete base flow on the closed annulus

## Motivation

The cone conditions of the construction are strict inequalities for the swirl and the shear of
the leading profile of the base flow. The base flow itself is this profile plus corrections of
relative size `q ^ (2 h)` in the similarity scale `q`. Do the swirl, the shear and the cone
speed of the complete base flow keep the cone for small `q`, with a margin that is uniform on
the active annulus? Lei and Ren state for their complete background that `F_B` and `-S_B^θ` lie
in `[1 / C, C]` on the closed annulus and that `κ_B ≥ 2 + c_cone` on the open annulus, for all
small scales (Theorem 1.2 (iv), first part). This module proves the three bounds for the base
flow of the default library on a full true cone (`LeadingStressWeights.FullTrueCone`), all
three on the closed annulus, for all `0 < q ≤ q₀`. This belongs to Question `perturbation`
(Hou's first question: a small change of the force or of the start), thought experiment
`perturb`: a margin says how large a change of the swirl and the shear the cone tolerates, and
the step from the leading profile to the complete flow is such a change. It is no statement
about a perturbed flow.

## The idea

The argument has three steps. First a comparison: on a compact set of profile points, a series
in powers of `q ^ (2 h)` whose terms are cut off in `q` differs from its first coefficient by a
multiple of `q ^ (2 h)`, and so does its derivative in `X`. The first coefficients of the swirl
and of the axial velocity of the base flow are those of the leading profile, so the complete
swirl and shear are within `K q ^ (2 h)` of the leading ones. Second a margin for the leading
profile: on a full true cone its swirl, its negated angular shear and its cone speed minus two
are positive at each point of the closed annulus, they are continuous, and the closed annulus
is compact, so one margin `c > 0` serves all points. Third a statement about real numbers: a
cone margin `c` survives every change of size `ε` of the swirl and of the two components of the
shear, if `ε ≤ c / 2` and `2048 M³ ε ≤ c⁵`, where `M` bounds the reference values; the margin
becomes `c / 2`. For small `q` the distance `K q ^ (2 h)` is such an `ε`.

In detail, the leading profile of the default library has a normalized swirl `f (X, η)`,
positive for `X > 0` and `|η| ≤ 1`, and an axial velocity `U (X, η)`. Its shear is
`S₀ = (2X ∂_X f, √(2X) ∂_X U)` and its cone speed is `κ₀ = -|S₀|² / (f S₀^θ)`. In the shear
coordinates `a = -2X ∂_X f / f` and `b = -2X ∂_X U / (√(2X) f)` of the default library
(`ActivationContinuation.shearA`, `shearB`) one has, for `X > 0` and `|η| ≤ 1`,
`S₀ = f • (-a, -b)` and `κ₀ = a (1 + (b / a)²)`, the speed
`ActivationContinuation.shearSize a b`. On the closed annulus `X_a ≤ X ≤ X_b`, `|η| ≤ 1` the
default library proves `f > 0` (`ModulatedProfileAssembly.Witness.positive_f`) and, on a full
true cone, `a > 0` and `κ₀ > 2` (`LeadingStressWeights.closed_shear_positive`). These theorems
state strict inequalities at each point; their conclusions do not name a margin that is uniform
on the annulus (compactness gives one, `exists_leading_ge`).

The complete base flow (`NavierStokes.AnnularSlowBase`) adds to the leading profile the orders
`j ≥ 1` of an expansion in `q ^ (2 h)`, each with a cutoff in the similarity scale `q`. In chart
variables `(q, X, η)` its normalized swirl `F_B` is the cut series of the swirl coefficients
divided by the axis normalization `C`, and its normalized axial velocity `U_B` is the cut series
of the axial coefficients. The default library bounds every blown-up jet of a cut series minus
its order-zero coefficient by a multiple of `q ^ (2 h)` at the chart points `(q, w)` with
`0 < q ≤ 1` and `w` in a compact set on which the cutoff scales are admissible
(`SlowBorelBase.normalized_correction_bound`; for `√(2X) F_B` and `U_B` on boxes away from the
axis, `SlowBorelBase.normalized_tangential_bounds`). This module adds what the shear
`S_B = (2X ∂_X F_B, √(2X) ∂_X U_B)` of the complete flow needs: the step from the blown-up jet
of order one to the derivative in `X`, the identification of the order-zero coefficients and of
their derivatives in `X` with those of `f` and `U` up to the lines `η = ±1` and the axis
`X = 0`, the comparison of `S_B` with `S₀`, and a lower bound for the cone speed
`κ_B = -|S_B|² / (F_B S_B^θ)`.

## Main results

The statements about the base flow hold for every base flow of the family of
`NavierStokes.AnnularSlowBase`: a cone certificate `H`, a finite modulation `v`, every `upper` and
every `B`. Here `h = F.data.h`, `X_a = NominalConeAssembly.activeLeft W`,
`X_b = NominalConeAssembly.activeRight W`, and the profile rectangle is `0 ≤ X ≤ X_max`,
`|η| ≤ 1` with `X_max = AnnularSlowBase.boxRadius W upper ≥ X_b`. The leading profile is
`v.profiles`. The theorems with the hypothesis `hcone` need a full true cone
(`LeadingStressWeights.FullTrueCone v`). The constants `K`, `C`, `c` and the scales `q₀` are
existential; they come from compactness.

* **definition** `NavierStokes.LeiRen.CompleteShear.coneSpeed`: the cone speed
  `-|S|² / (F S^θ)` of a real number `F` and a pair `S = (S^θ, S^z)` of real numbers, with
  `|S|² = (S^θ)² + (S^z)²`. `leadingShear P` is the shear `(2X ∂_X f, √(2X) ∂_X U)` of a
  profile `P`.
* **definition** `NavierStokes.LeiRen.CompleteShear.swirl`,
  `NavierStokes.LeiRen.CompleteShear.axial`: the complete normalized swirl `F_B` and the
  complete normalized axial velocity `U_B` of the base flow, as functions of the chart point
  `(q, X, η)`. The normalized tangential velocity `SlowBorelBase.normalizedSwirl` of the default
  library is `√(2X)` times `swirl`. `shear` and `kappa` are the complete shear `S_B` and its
  cone speed `κ_B`.
* **general lemma** `NavierStokes.LeiRen.CompleteShear.coneSpeed_margin`: a statement about real
  numbers with explicit constants. Let `c > 0`. If `c ≤ F₀ ≤ M`, `c ≤ -S₀^θ ≤ M`, `|S₀^z| ≤ M`,
  `coneSpeed F₀ S₀ ≥ 2 + c` and `(F, S)` is within `ε` of `(F₀, S₀)` in each of the three
  coordinates, with `ε ≤ c / 2` and `2048 M³ ε ≤ c⁵`, then `F ≥ c / 2`, `-S^θ ≥ c / 2` and
  `coneSpeed F S ≥ 2 + c / 2`.
* **general lemma** `NavierStokes.LeiRen.CompleteShear.abs_coneSpeed_sub_le`: a statement about real
  numbers with an explicit constant. Let `c > 0` and let `(F, S)` be within `ε` of `(F₀, S₀)`
  in each of the three coordinates. If `F, F₀ ≥ c`, `-S^θ, -S₀^θ ≥ c` and all of
  `F₀, -S₀^θ, -S^θ, |S₀^z|, |S^z|` are at most `M`, then the cone speeds differ by at most
  `8 M³ ε / c⁴`.
* **general lemma** `NavierStokes.LeiRen.CompleteShear.referenceCone_iff`: the reference cone
  `PrimaryRepresentatives.ReferenceCone F !₂[S^θ, S^z]` of the default library holds if and
  only if `F > 0`, `S^θ < 0` and `coneSpeed F S > 2`.
* **general lemma** `NavierStokes.LeiRen.CompleteShear.exists_slowSum_sub_le`: for `h > 0` and every
  cut slow series with smooth coefficients and scales that are admissible on a compact set `K`,
  the value and the radial derivative differ from those of the order-zero coefficient by at
  most `C q ^ (2 h)` for `0 < q ≤ 1` on `K`.
* **family** `NavierStokes.LeiRen.CompleteShear.exists_sub_le`: for every base flow of the
  family there is `K` such that for `0 < q ≤ 1` the four numbers `F_B`, `∂_X F_B`, `U_B`,
  `∂_X U_B` at `(q, w)` differ from `f`, `∂_X f`, `U`, `∂_X U` at `w` by at most
  `K q ^ (2 h)`, for every `w` of the closed annulus. This needs no cone. `exists_sub_le_box`
  is the same for every `w` in the profile rectangle. Here and in the next two items the
  theorem without `_box` is the restriction of the theorem with `_box` to the closed annulus.
* **family** `NavierStokes.LeiRen.CompleteShear.exists_shear_sub_le`, `exists_shear_sub_le_box`:
  the same for `F_B - f` and the two components of `S_B - S₀`.
* **family** `NavierStokes.LeiRen.CompleteShear.exists_le`, `exists_le_box`: `|F_B|`, `|S_B^θ|`,
  `|S_B^z|` are at most `C` for `0 < q ≤ 1` on the closed annulus and on the profile rectangle.
* **family** `NavierStokes.LeiRen.CompleteShear.exists_leading_ge`: on a full true cone there
  is `c > 0` with `f ≥ c`, `-S₀^θ ≥ c` and `κ₀ ≥ 2 + c` on the closed annulus.
* **family** `NavierStokes.LeiRen.CompleteShear.exists_cone_of_margin`: for every `c > 0` there
  is `q₀` in `(0, 1]` such that for `0 < q ≤ q₀` and every point `w` of the profile rectangle
  with `f w ≥ c`, `-S₀^θ w ≥ c` and `κ₀ w ≥ 2 + c`, the complete flow has `F_B ≥ c / 2`,
  `-S_B^θ ≥ c / 2` and `κ_B ≥ 2 + c / 2` at `(q, w)`.
* **family** `NavierStokes.LeiRen.CompleteShear.exists_cone`: for every base flow of the family
  on a full true cone there are `c > 0` and `q₀` in `(0, 1]` such that for `0 < q ≤ q₀` and
  every `w` in the closed annulus `F_B ≥ c`, `-S_B^θ ≥ c` and `κ_B ≥ 2 + c` at `(q, w)`.
* **family** `NavierStokes.LeiRen.CompleteShear.exists_cone_bounds`: on a full true cone there
  are `C > 0`, `c > 0` and `q₀` in `(0, 1]` such that for `0 < q ≤ q₀` and every `w` in the
  closed annulus `F_B` and `-S_B^θ` lie in `[1 / C, C]`, `|S_B^z| ≤ C` and `κ_B ≥ 2 + c`.
* **family** `NavierStokes.LeiRen.CompleteShear.exists_referenceCone`: on a full true cone
  there is `q₀` in `(0, 1]` such that for `0 < q ≤ q₀` and every `w` in the closed annulus the
  pair `(F_B, S_B)` at `(q, w)` satisfies the predicate `PrimaryRepresentatives.ReferenceCone`
  of the default library.
* **construction** `NavierStokes.LeiRen.CompleteShear.selected_exists_cone`: the statement
  `exists_cone` for the selected profile `SelectedPrimary.profile` of the construction, whose
  full true cone is a field of `NavierStokes.AnnularSlowBase.ProfileData`, with
  `upper = SelectedPrimary.upper` and every `B`. It has no hypothesis. `selected_exists_sub_le`,
  `selected_exists_le`, `selected_exists_cone_bounds` and `selected_exists_referenceCone` are
  the statements `exists_sub_le`, `exists_le`, `exists_cone_bounds` and `exists_referenceCone`
  for the same profile.
* **family** `NavierStokes.LeiRen.CompleteShear.velocity_angular_eq`,
  `NavierStokes.LeiRen.CompleteShear.velocity_axial_eq`: what the chart functions are. Before
  time `1` the axial component of the base velocity is `q ^ (-A) U_B`, and at the points with
  `x 1 = 0`, `0 < x 0` its component `1` is `q ^ (-A) √(2X) F_B`, at the chart point
  `(q, X, η)` of the space-time point.
* **family** `NavierStokes.LeiRen.CompleteShear.shear_eq_deriv`, with `swirl_hasDerivAt` and
  `axial_hasDerivAt`: what the radial derivatives are. For `q > 0` the radial derivatives in
  the statements above are ordinary derivatives of `X ↦ F_B (q, X, η)` and
  `X ↦ U_B (q, X, η)`.

## Relations

* From the default library the module uses the bound
  `NavierStokes.SlowBorelBase.normalized_correction_bound` for the blown-up jets of a cut
  series, the order-zero fields `NavierStokes.EntranceAlignedBase.modulated_zero_fields`, the
  strict inequalities `NavierStokes.ModulatedProfileAssembly.Witness.positive_f` and
  `NavierStokes.LeadingStressWeights.closed_shear_positive` of the leading profile, and the
  predicate `NavierStokes.PrimaryRepresentatives.ReferenceCone`.
* Inside the module: `coneSpeed_margin` follows from `abs_coneSpeed_sub_le`.
  `exists_sub_le_box` follows from `exists_slowSum_sub_le` and `zero_fields_radialPartial`,
  and gives `exists_shear_sub_le_box` and `exists_le_box`. `exists_cone_of_margin` follows from
  `exists_shear_sub_le_box` and `coneSpeed_margin`. `exists_cone` follows from
  `exists_leading_ge` and `exists_cone_of_margin`. `exists_cone_bounds` follows from
  `exists_cone` and `exists_le`, and `exists_referenceCone` from `exists_cone` and
  `referenceCone_iff`. Each theorem with `selected_` is the corollary of the theorem without it
  for the selected profile.
* Used later: `NavierStokes.LeiRen.CompleteCone.Admissible.of_close` uses `coneSpeed_margin`
  for its first three statements, `NavierStokes.LeiRen.CompleteCone.abs_sqrt_coneSpeed_sub_le`
  uses `abs_coneSpeed_sub_le`, and `NavierStokes.LeiRen.CompleteCone.exists_admissible` uses
  `exists_shear_sub_le`. `NavierStokes.LeiRen.CompleteCone.exists_leading_direction` uses
  `exists_leading_ge`. That module also uses the lemmas `leading_continuousOn`,
  `exists_leading_le` and `exists_rate_le` of this one.

## What stays open

* No constant of the profile is evaluated. `K`, `C`, `c` and `q₀` are existential: they come
  from the compactness of the profile rectangle and of the closed annulus and from the constants
  of `SlowBorelBase.normalized_correction_bound`. Only the two lemmas about real numbers have
  explicit constants (`8` and `2048`).
* The lower bounds and the bound for `κ_B` are proved for `0 < q ≤ q₀` only. For `q₀ < q ≤ 1` the
  file has the comparison with the leading profile and the upper bounds. No comparison and no
  cone bound is stated for `q > 1` (there the blown-up jets of the two differences vanish,
  `BaseChartJets.correction_blownJet_eq_zero`; this is not used here). The smoothness statements
  and the identities for the radial derivatives hold for every `q > 0`.
* The file is about the shear. It has no statement about the complete stress of the base flow or
  about its direction relative to the shear; these are in `NavierStokes.LeiRen.CompleteCone`.
  It states no upper bound for `κ_B`; the bounds of `exists_cone_bounds` imply `κ_B ≤ 2 C⁴`.
* `exists_referenceCone` is about the pair `(F_B, S_B)` in the variables `(q, X, η)`. The default
  library applies `PrimaryRepresentatives.ReferenceCone` to the leading frequency and shear in
  the slow coordinates of the wave charts (`PrimaryGeometryAssembly.Prepared.cone`). This file
  proves no relation between `(F_B, S_B)` and the frequency and shear of those charts.
* Only values and first derivatives in `X` are compared quantitatively. No quantitative
  comparison of derivatives in `q` or `η` or of higher derivatives is stated; the fields are
  smooth for `q > 0` (`swirl_contDiffAt`, `axial_contDiffAt`).
* The statements are in the chart variables: `q` and `w = (X, η)` are independent. The chart
  point of a space-time point with `t < 1` has `q > 0` and `|η| < 1`
  (`SlowBorelBase.physicalChart_positive`, `PhysicalCoordinateBounds.physicalEta_abs_lt_one`);
  the inequalities are not restated at space-time points.
* Nothing is proved about a perturbed flow.

## Implementation notes

The order-zero coefficients of the base flow are `C f` and `U` for `X ≥ 0`, `|η| ≤ 1` only
(`EntranceAlignedBase.modulated_zero_fields`). This determines their derivatives in `X` at every
point with `X ≥ 0` and `|η| ≤ 1`, the lines `η = ±1` and the axis `X = 0` included, because the
coefficients and the profile are differentiable there and agree on the half line `X ≥ 0` at fixed
`η` (`zero_fields_radialPartial`). No derivative in `η` is taken. The radial derivative of a
function of the chart point is written `fderiv ℝ _ (q, w) (0, (1, 0))`, as in
`NavierStokes.StressComparison`; that of a profile field is `ProfileHistories.radialPartial`.
The norm of a pair of real numbers in Lean is the larger absolute value, so `|S|²` is written out
as the sum of the two squares. The reference cone of the default library takes the shear as a
vector of the Euclidean plane; `referenceCone_iff` uses the vector `!₂[S^θ, S^z]`. This file
uses no private lemma of the default library.

## References

* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part I*,
  arXiv:2609.35406v3, Theorem 1.2 (iv), first part: the bounds for `F_B` and `-S_B^θ` on the
  closed annulus and the bound for `κ_B` on the open annulus.
-/

noncomputable section

open Set
open scoped ContDiff

namespace NavierStokes.LeiRen.CompleteShear

open SlowBorelBase AnnularSlowBase CorrectionInitialization ProfileHistories

/-! ### The cone speed of a swirl and a shear -/

/-- The cone speed `κ = -|S|² / (F S^θ)` of a swirl value `F` and a shear `S = (S^θ, S^z)`, where
`|S|² = (S^θ)² + (S^z)²` is the square of the Euclidean length of the pair. It is defined for all
real numbers; where `F S^θ = 0` the division of Lean gives the value `0`. -/
def coneSpeed (F : ℝ) (S : ℝ × ℝ) : ℝ := -(S.1 ^ 2 + S.2 ^ 2) / (F * S.1)

/-- The cone speed is `|S|² / (F · (-S^θ))`, for all real `F` and all pairs `S`. -/
theorem coneSpeed_eq (F : ℝ) (S : ℝ × ℝ) :
    coneSpeed F S = (S.1 ^ 2 + S.2 ^ 2) / (F * -S.1) := by
  rw [coneSpeed, neg_div, mul_neg, div_neg]

/-- For `F ≠ 0` the cone speed of the shear `S = F • (-a, -b)` is `a (1 + (b / a)²)`, which is
the speed `ActivationContinuation.shearSize a b` of the default library. For `a = 0` both sides
are `0` by the division of Lean. -/
theorem coneSpeed_smul {F : ℝ} (hF : F ≠ 0) (a b : ℝ) :
    coneSpeed F (F • (-a, -b)) = ActivationContinuation.shearSize a b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [coneSpeed, ActivationContinuation.shearSize]
  · simp only [coneSpeed, ActivationContinuation.shearSize, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    field_simp

/-- The difference of two quotients `(a² + z²) / (F a)` with `F, a ≥ c > 0`: if `F₀, a₀, a` and
`|z₀|, |z|` are at most `M` and `F, a, z` are within `ε` of `F₀, a₀, z₀`, then the quotients
differ by at most `8 M³ ε / c⁴`. -/
private theorem abs_ratio_sub_le {c M ε F F₀ a a₀ z z₀ : ℝ} (hc : 0 < c)
    (hF₀ : c ≤ F₀) (hF : c ≤ F) (ha₀ : c ≤ a₀) (ha : c ≤ a)
    (hF₀M : F₀ ≤ M) (ha₀M : a₀ ≤ M) (haM : a ≤ M) (hz₀M : |z₀| ≤ M) (hzM : |z| ≤ M)
    (hdF : |F - F₀| ≤ ε) (hda : |a - a₀| ≤ ε) (hdz : |z - z₀| ≤ ε) :
    |(a ^ 2 + z ^ 2) / (F * a) - (a₀ ^ 2 + z₀ ^ 2) / (F₀ * a₀)| ≤ 8 * M ^ 3 * ε / c ^ 4 := by
  have hM : 0 < M := hc.trans_le (hF₀.trans hF₀M)
  have hε : 0 ≤ ε := (abs_nonneg _).trans hdF
  have hFp : 0 < F := hc.trans_le hF
  have hF₀p : 0 < F₀ := hc.trans_le hF₀
  have hap : 0 < a := hc.trans_le ha
  have ha₀p : 0 < a₀ := hc.trans_le ha₀
  have hD : 0 < F * a * (F₀ * a₀) := mul_pos (mul_pos hFp hap) (mul_pos hF₀p ha₀p)
  -- the difference over the common denominator `F a F₀ a₀`
  have key : (a ^ 2 + z ^ 2) / (F * a) - (a₀ ^ 2 + z₀ ^ 2) / (F₀ * a₀) =
      (((a - a₀) * (a + a₀) + (z - z₀) * (z + z₀)) * (F₀ * a₀) +
        (a₀ ^ 2 + z₀ ^ 2) * (F₀ * (a₀ - a) + (F₀ - F) * a)) / (F * a * (F₀ * a₀)) := by
    field_simp
    ring
  -- the five pieces of the numerator
  have h1 : |(a - a₀) * (a + a₀)| ≤ ε * (2 * M) := by
    rw [abs_mul, abs_of_pos (add_pos hap ha₀p)]
    exact mul_le_mul hda (by linarith) (add_pos hap ha₀p).le hε
  have h2 : |(z - z₀) * (z + z₀)| ≤ ε * (2 * M) := by
    rw [abs_mul]
    exact mul_le_mul hdz ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) hε
  have h3 : |F₀ * a₀| ≤ M * M := by
    rw [abs_of_pos (mul_pos hF₀p ha₀p)]
    exact mul_le_mul hF₀M ha₀M ha₀p.le hM.le
  have h4 : |a₀ ^ 2 + z₀ ^ 2| ≤ 2 * M ^ 2 := by
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hz : z₀ ^ 2 ≤ M ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z₀) hz₀M 2
    have ha' : a₀ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ha₀p.le ha₀M 2
    linarith
  have h5 : |F₀ * (a₀ - a) + (F₀ - F) * a| ≤ M * ε + ε * M := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hF₀p, abs_sub_comm]
      exact mul_le_mul hF₀M hda (abs_nonneg _) hM.le
    · rw [abs_mul, abs_sub_comm, abs_of_pos hap]
      exact mul_le_mul hdF haM hap.le hε
  -- the numerator is at most `8 M³ ε`
  have hN : |((a - a₀) * (a + a₀) + (z - z₀) * (z + z₀)) * (F₀ * a₀) +
      (a₀ ^ 2 + z₀ ^ 2) * (F₀ * (a₀ - a) + (F₀ - F) * a)| ≤ 8 * M ^ 3 * ε := by
    have h12 : |(a - a₀) * (a + a₀) + (z - z₀) * (z + z₀)| ≤ ε * (2 * M) + ε * (2 * M) :=
      (abs_add_le _ _).trans (add_le_add h1 h2)
    have hA : |((a - a₀) * (a + a₀) + (z - z₀) * (z + z₀)) * (F₀ * a₀)| ≤
        (ε * (2 * M) + ε * (2 * M)) * (M * M) := by
      rw [abs_mul]
      exact mul_le_mul h12 h3 (abs_nonneg _) (by positivity)
    have hB : |(a₀ ^ 2 + z₀ ^ 2) * (F₀ * (a₀ - a) + (F₀ - F) * a)| ≤
        2 * M ^ 2 * (M * ε + ε * M) := by
      rw [abs_mul]
      exact mul_le_mul h4 h5 (abs_nonneg _) (by positivity)
    calc _ ≤ (ε * (2 * M) + ε * (2 * M)) * (M * M) + 2 * M ^ 2 * (M * ε + ε * M) :=
          (abs_add_le _ _).trans (add_le_add hA hB)
      _ = 8 * M ^ 3 * ε := by ring
  -- the denominator is at least `c⁴`
  have hDc : c ^ 4 ≤ F * a * (F₀ * a₀) := by
    calc c ^ 4 = c * c * (c * c) := by ring
      _ ≤ F * a * (F₀ * a₀) :=
        mul_le_mul (mul_le_mul hF ha hc.le hFp.le) (mul_le_mul hF₀ ha₀ hc.le hF₀p.le)
          (mul_pos hc hc).le (mul_pos hFp hap).le
  rw [key, abs_div, abs_of_pos hD, div_le_div_iff₀ hD (pow_pos hc 4)]
  exact mul_le_mul hN hDc (pow_pos hc 4).le (by positivity)

/-- **A Lipschitz bound for the cone speed.** Let `c > 0`. If the swirl values `F₀, F` and the
negated angular shears `-S₀^θ, -S^θ` are at least `c`, if `F₀`, `-S₀^θ`, `-S^θ`, `|S₀^z|` and
`|S^z|` are at most `M`, and if `F`, `S^θ`, `S^z` are within `ε` of `F₀`, `S₀^θ`, `S₀^z`, then the
cone speeds `coneSpeed F S` and `coneSpeed F₀ S₀` differ by at most `8 M³ ε / c⁴`. A statement
about real numbers; no upper bound for `F` is needed.

Why it matters: closeness of the swirl and of the shear becomes closeness of the cone speed,
with an explicit constant. `coneSpeed_margin` and `CompleteCone.abs_sqrt_coneSpeed_sub_le` use
it.
Proof idea: the cone speed is `(a² + z²) / (F a)` with `a = -S^θ` and `z = S^z`. The difference
of two such quotients, over the common denominator, has a numerator of size at most `8 M³ ε`
and a denominator of size at least `c⁴`. -/
theorem abs_coneSpeed_sub_le {c M ε F F₀ : ℝ} {S S₀ : ℝ × ℝ} (hc : 0 < c)
    (hF₀ : c ≤ F₀) (hF : c ≤ F) (hS₀ : c ≤ -S₀.1) (hS : c ≤ -S.1)
    (hF₀M : F₀ ≤ M) (hS₀M : -S₀.1 ≤ M) (hSM : -S.1 ≤ M) (hz₀M : |S₀.2| ≤ M) (hzM : |S.2| ≤ M)
    (hdF : |F - F₀| ≤ ε) (hd₁ : |S.1 - S₀.1| ≤ ε) (hd₂ : |S.2 - S₀.2| ≤ ε) :
    |coneSpeed F S - coneSpeed F₀ S₀| ≤ 8 * M ^ 3 * ε / c ^ 4 := by
  have hda : |-S.1 - -S₀.1| ≤ ε := by
    rw [neg_sub_neg, abs_sub_comm]
    exact hd₁
  have h := abs_ratio_sub_le hc hF₀ hF hS₀ hS hF₀M hS₀M hSM hz₀M hzM hdF hda hd₂
  rwa [neg_sq, neg_sq, ← coneSpeed_eq, ← coneSpeed_eq] at h

/-- **The cone margin survives a small perturbation.** Let `c > 0` and let the reference values
satisfy `c ≤ F₀ ≤ M`, `c ≤ -S₀^θ ≤ M`, `|S₀^z| ≤ M` and `coneSpeed F₀ S₀ ≥ 2 + c`. If `F`, `S^θ`,
`S^z` are within `ε` of `F₀`, `S₀^θ`, `S₀^z`, where `ε ≤ c / 2` and `2048 M³ ε ≤ c⁵`, then
`F ≥ c / 2`, `-S^θ ≥ c / 2` and `coneSpeed F S ≥ 2 + c / 2`. A statement about real numbers with
explicit constants.

Why it matters: this is the stability of the cone of the shear in numbers. A change of size `ε`
of the swirl and of the shear costs at most half of the margin. `exists_cone_of_margin` applies
it to the complete base flow, and `CompleteCone.Admissible.of_close` uses it for the first
three statements of the admissible cone.
Proof idea: `F` and `-S^θ` lose at most `ε ≤ c / 2`. By `abs_coneSpeed_sub_le`, with the margin
`c / 2` and the bound `2 M`, the cone speeds differ by at most `1024 M³ ε / c⁴ ≤ c / 2`. -/
@[answers perturbation : lemma]
theorem coneSpeed_margin {c M ε F F₀ : ℝ} {S S₀ : ℝ × ℝ} (hc : 0 < c)
    (hF₀ : c ≤ F₀) (hS₀ : c ≤ -S₀.1) (hF₀M : F₀ ≤ M) (hS₀M : -S₀.1 ≤ M) (hz₀M : |S₀.2| ≤ M)
    (hκ : 2 + c ≤ coneSpeed F₀ S₀)
    (hdF : |F - F₀| ≤ ε) (hd₁ : |S.1 - S₀.1| ≤ ε) (hd₂ : |S.2 - S₀.2| ≤ ε)
    (hε : ε ≤ c / 2) (hsmall : 2048 * M ^ 3 * ε ≤ c ^ 5) :
    c / 2 ≤ F ∧ c / 2 ≤ -S.1 ∧ 2 + c / 2 ≤ coneSpeed F S := by
  have hM : c ≤ M := hF₀.trans hF₀M
  have hF : c / 2 ≤ F := by linarith [(abs_le.mp hdF).1]
  have hS : c / 2 ≤ -S.1 := by linarith [(abs_le.mp hd₁).2]
  have hSM : -S.1 ≤ 2 * M := by linarith [(abs_le.mp hd₁).1]
  have hzM : |S.2| ≤ 2 * M := by linarith [abs_sub_abs_le_abs_sub S.2 S₀.2]
  have hb := abs_coneSpeed_sub_le (half_pos hc) (by linarith) hF (by linarith) hS
    (by linarith) (by linarith) hSM (by linarith) hzM hdF hd₁ hd₂
  have hle : 8 * (2 * M) ^ 3 * ε / (c / 2) ^ 4 ≤ c / 2 := by
    rw [div_le_iff₀ (pow_pos (half_pos hc) 4)]
    linarith
  exact ⟨hF, hS, by linarith [(abs_le.mp (hb.trans hle)).1]⟩

/-- **The cone speed and the reference cone of the default library.** For a real number `F` and a
pair `S = (S^θ, S^z)` the reference cone `PrimaryRepresentatives.ReferenceCone F !₂[S^θ, S^z]`
(positive frequency `F`, negative angular shear `S^θ` and positive opening `2 F S^θ + |S|²`)
holds if and only if `F > 0`, `S^θ < 0` and `coneSpeed F S > 2`.

Why it matters: the bounds of this file for `F`, `S^θ` and the cone speed are then statements
about the predicate that the default library uses for a frequency and a shear.
Proof idea: for `F > 0` and `S^θ < 0` the opening `2 F S^θ + |S|²` is positive if and only if
`|S|² / (F · (-S^θ)) > 2`. -/
theorem referenceCone_iff (F : ℝ) (S : ℝ × ℝ) :
    PrimaryRepresentatives.ReferenceCone F !₂[S.1, S.2] ↔
      0 < F ∧ S.1 < 0 ∧ 2 < coneSpeed F S := by
  have hn : ‖(!₂[S.1, S.2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = S.1 ^ 2 + S.2 ^ 2 :=
    EuclideanSpace.norm_sq_fin_two _
  constructor
  · rintro ⟨hF, hs, ho⟩
    have hs' : S.1 < 0 := hs
    have ho' : 0 < 2 * F * S.1 + ‖(!₂[S.1, S.2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := ho
    rw [hn] at ho'
    refine ⟨hF, hs', ?_⟩
    rw [coneSpeed_eq, lt_div_iff₀ (mul_pos hF (neg_pos.mpr hs'))]
    linarith
  · rintro ⟨hF, hs, hκ⟩
    rw [coneSpeed_eq, lt_div_iff₀ (mul_pos hF (neg_pos.mpr hs))] at hκ
    refine ⟨hF, hs, ?_⟩
    change 0 < 2 * F * S.1 + ‖(!₂[S.1, S.2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2
    rw [hn]
    linarith

/-- A rate `K q ^ (2 h)` with `h > 0` and `K ≥ 0` is below a given `δ > 0` for all small `q`:
there is `q₀` in `(0, 1]` with `K q ^ (2 h) ≤ δ` for `0 < q ≤ q₀`. -/
theorem exists_rate_le {h K δ : ℝ} (hh : 0 < h) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → K * q ^ (2 * h) ≤ δ := by
  have h2 : 0 < 2 * h := by positivity
  have hK1 : 0 < K + 1 := by linarith
  have hr : 0 < δ / (K + 1) := div_pos hδ hK1
  refine ⟨min 1 ((δ / (K + 1)) ^ (2 * h)⁻¹), lt_min one_pos (Real.rpow_pos_of_pos hr _),
    min_le_left _ _, fun q hq hq₀ ↦ ?_⟩
  have hle : q ^ (2 * h) ≤ δ / (K + 1) :=
    calc q ^ (2 * h) ≤ ((δ / (K + 1)) ^ (2 * h)⁻¹) ^ (2 * h) :=
          Real.rpow_le_rpow hq.le (hq₀.trans (min_le_right _ _)) h2.le
      _ = δ / (K + 1) := Real.rpow_inv_rpow hr.le h2.ne'
  calc K * q ^ (2 * h) ≤ K * (δ / (K + 1)) := mul_le_mul_of_nonneg_left hle hK
    _ = δ * (K / (K + 1)) := by ring
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hK1).mpr (by linarith)) hδ.le
    _ = δ := mul_one δ

/-! ### Values and radial derivatives of a cut slow series -/

section Jets

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The value and the radial derivative of a cut slow series.** For `h > 0`, smooth coefficients
`f j`, a compact set `K` of profile points and cutoff scales `a` that are admissible on `K`,
there is `C > 0` such that for `0 < q ≤ 1` and `w ∈ K` the cut series `slowSum a h f (q, w)`
differs from its order-zero coefficient `f 0 w` by at most `C q ^ (2 h)`, and their derivatives
in the radial variable `X` differ by at most `C q ^ (2 h)`. These are the blown-up jets of orders
zero and one of `SlowBorelBase.normalized_correction_bound`. The constant `C` is existential.

Why it matters: the default library bounds blown-up jets; the shear needs the value and the
derivative in `X` in ordinary variables, and this lemma makes the step for every cut series.
Proof idea: the blown-up jet of order zero is the value. The blown-up jet of order one is the
derivative after a rescaling of `q`; applied to the unit direction of `X`, which the rescaling
fixes, it is the radial derivative of the difference. -/
theorem exists_slowSum_sub_le {a : ℕ → ℕ} {h : ℝ} (hh : 0 < h) {f : ℕ → Inner → V}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) {K : Set Inner} (hK : IsCompact K)
    (ha : AdmissibleScales h f K a) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ K,
      ‖slowSum a h f (q, w) - f 0 w‖ ≤ C * q ^ (2 * h) ∧
      ‖fderiv ℝ (slowSum a h f) (q, w) (0, (1, 0)) - fderiv ℝ (f 0) w (1, 0)‖ ≤
        C * q ^ (2 * h) := by
  obtain ⟨C₀, hC₀, h₀⟩ := normalized_correction_bound hh hf hK ha 0
  obtain ⟨C₁, -, h₁⟩ := normalized_correction_bound hh hf hK ha 1
  refine ⟨max C₀ C₁, lt_max_of_lt_left hC₀, fun q hq hq1 w hw ↦ ⟨?_, ?_⟩⟩
  -- the value: the blown-up jet of order zero
  · have hb := h₀ q hq hq1 w hw
    simp only [blownJet, norm_iteratedFDeriv_zero, Function.comp_apply, scaleMap_apply,
      mul_one] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hq.le _))
  -- the radial derivative: the blown-up jet of order one in the direction of `X`
  · have hN : DifferentiableAt ℝ (slowSum a h f) (q, w) :=
      (slowSum_smoothAt ha.strictMono hf h (y := (q, w)) hq).differentiableAt (by simp)
    have hT : DifferentiableAt ℝ (f 0) w := (hf 0).differentiable (by simp) w
    -- the derivative of the difference, and of its composition with the rescaling of `q`
    have hG : HasFDerivAt (fun y : Chart ↦ slowSum a h f y - f 0 y.2)
        (fderiv ℝ (slowSum a h f) (q, w) -
          (fderiv ℝ (f 0) w).comp (ContinuousLinearMap.snd ℝ ℝ Inner)) (scaleMap q (1, w)) := by
      have hpt : scaleMap q (1, w) = (q, w) := by simp
      rw [hpt]
      exact hN.hasFDerivAt.sub (hT.hasFDerivAt.comp (f := Prod.snd) (q, w) hasFDerivAt_snd)
    have hcomp := hG.comp (1, w) (scaleMap q).hasFDerivAt
    -- the rescaling fixes the direction of `X`, so the two radial derivatives agree
    have hs : scaleMap q ((0, (1, 0)) : Chart) = (0, (1, 0)) := by simp
    have he : fderiv ℝ (slowSum a h f) (q, w) (0, (1, 0)) - fderiv ℝ (f 0) w (1, 0) =
        fderiv ℝ ((fun y : Chart ↦ slowSum a h f y - f 0 y.2) ∘ scaleMap q) (1, w)
          (0, (1, 0)) := by
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, hs, _root_.sub_apply,
        ContinuousLinearMap.coe_snd']
    have hn : ‖((0, (1, 0)) : Chart)‖ = 1 := by simp [Prod.norm_def]
    -- the direction has norm one, so the operator norm of the jet bounds the derivative
    have hb := h₁ q hq hq1 w hw
    rw [blownJet, norm_iteratedFDeriv_one] at hb
    rw [he]
    calc ‖fderiv ℝ ((fun y : Chart ↦ slowSum a h f y - f 0 y.2) ∘ scaleMap q) (1, w)
          (0, (1, 0))‖
        ≤ ‖fderiv ℝ ((fun y : Chart ↦ slowSum a h f y - f 0 y.2) ∘ scaleMap q) (1, w)‖ *
          ‖((0, (1, 0)) : Chart)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ ((fun y : Chart ↦ slowSum a h f y - f 0 y.2) ∘ scaleMap q) (1, w)‖ := by
          rw [hn, mul_one]
      _ ≤ C₁ * q ^ (2 * h) := hb
      _ ≤ max C₀ C₁ * q ^ (2 * h) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hq.le _)

end Jets

/-- A function `G` of the chart point that is differentiable at `(q, X, η)` has, as a function of
`X` alone, the derivative `fderiv ℝ G (q, X, η) (0, (1, 0))` at `X`. -/
private theorem hasDerivAt_radial {G : Chart → ℝ} {q X η : ℝ}
    (hG : DifferentiableAt ℝ G (q, (X, η))) :
    HasDerivAt (fun x ↦ G (q, (x, η))) (fderiv ℝ G (q, (X, η)) (0, (1, 0))) X :=
  hG.hasFDerivAt.comp_hasDerivAt X
    ((hasDerivAt_const X q).prodMk ((hasDerivAt_id X).prodMk (hasDerivAt_const X η)))

/-! ### The shear of a profile -/

/-- The shear `S₀ = (2X ∂_X f, √(2X) ∂_X U)` of a profile `P` with swirl `f = P.f` and axial
velocity `U = P.U`, at the profile point `w = (X, η)`. The derivative `∂_X` is
`ProfileHistories.radialPartial`. -/
def leadingShear {D : RadialDomain} (P : Profiles D) (w : Point) : ℝ × ℝ :=
  (2 * w.1 * radialPartial P.f w, Real.sqrt (2 * w.1) * radialPartial P.U w)

/-- For `X > 0` and `f ≠ 0` the shear of a profile is `f • (-a, -b)`, with the two shear
components `a = ActivationContinuation.shearA` and `b = ActivationContinuation.shearB` of the
default library. -/
theorem leadingShear_eq {D : RadialDomain} (P : Profiles D) {w : Point} (hX : 0 < w.1)
    (hf : P.f w ≠ 0) :
    leadingShear P w =
      P.f w • (-ActivationContinuation.shearA P w, -ActivationContinuation.shearB P w) := by
  have hr : Real.sqrt (2 * w.1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : Real.sqrt (2 * w.1) * Real.sqrt (2 * w.1) = 2 * w.1 :=
    Real.mul_self_sqrt (by positivity)
  apply Prod.ext
  · simp only [leadingShear, ActivationContinuation.shearA, Prod.smul_fst, smul_eq_mul]
    field_simp
  · simp only [leadingShear, ActivationContinuation.shearB, Profiles.E, Prod.smul_snd,
      smul_eq_mul]
    field_simp
    linear_combination radialPartial P.U w * hsq

/-- For `X > 0` and `f ≠ 0` the cone speed of the shear of a profile is the speed
`ActivationContinuation.shearSize a b = a (1 + (b / a)²)` of the default library, with
`a = ActivationContinuation.shearA` and `b = ActivationContinuation.shearB`. -/
theorem coneSpeed_leadingShear {D : RadialDomain} (P : Profiles D) {w : Point} (hX : 0 < w.1)
    (hf : P.f w ≠ 0) :
    coneSpeed (P.f w) (leadingShear P w) =
      ActivationContinuation.shearSize (ActivationContinuation.shearA P w)
        (ActivationContinuation.shearB P w) := by
  rw [leadingShear_eq P hX hf, coneSpeed_smul hf]

/-! ### The complete base flow -/

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- The complete normalized swirl `F_B` of the base flow at the chart point `y = (q, X, η)`: the
cut series of the swirl coefficients divided by the axis normalization `C`. Its order-zero term
is the swirl `f` of the leading profile for `X ≥ 0`, `|η| ≤ 1`. The normalized tangential
velocity `SlowBorelBase.normalizedSwirl` of the default library is `√(2X)` times this function. -/
def swirl (upper : ℝ) (B : ℕ) (y : Chart) : ℝ :=
  slowSum (scales H v upper B) F.data.h (coefficients H v).phi y / W.axis.normalization

/-- The complete normalized axial velocity `U_B` of the base flow at the chart point
`y = (q, X, η)`: the cut series of the axial coefficients. Its order-zero term is the axial
velocity `U` of the leading profile for `X ≥ 0`, `|η| ≤ 1`. -/
def axial (upper : ℝ) (B : ℕ) (y : Chart) : ℝ :=
  slowSum (scales H v upper B) F.data.h (coefficients H v).axial y

/-- The complete shear `S_B = (2X ∂_X F_B, √(2X) ∂_X U_B)` of the base flow at the chart point
`y = (q, X, η)`, with the complete normalized swirl `F_B = swirl` and axial velocity
`U_B = axial`. The derivative `∂_X` is the derivative at `y` in the direction `(0, (1, 0))`; for
`q > 0` it is the ordinary derivative in `X` (`shear_eq_deriv`). -/
def shear (upper : ℝ) (B : ℕ) (y : Chart) : ℝ × ℝ :=
  (2 * y.2.1 * fderiv ℝ (swirl H v upper B) y (0, (1, 0)),
    Real.sqrt (2 * y.2.1) * fderiv ℝ (axial H v upper B) y (0, (1, 0)))

/-- The cone speed `κ_B = -|S_B|² / (F_B S_B^θ)` of the complete base flow at a chart point. -/
def kappa (upper : ℝ) (B : ℕ) (y : Chart) : ℝ :=
  coneSpeed (swirl H v upper B y) (shear H v upper B y)

/-- For `q > 0` the complete normalized swirl is smooth at the chart point `(q, X, η)`. -/
theorem swirl_contDiffAt (upper : ℝ) (B : ℕ) {y : Chart} (hy : 0 < y.1) :
    ContDiffAt ℝ ∞ (swirl H v upper B) y :=
  (slowSum_smoothAt (scales_strictMono H v upper B) (coefficients_smooth H v).phi F.data.h
    hy).div_const _

/-- For `q > 0` the complete normalized axial velocity is smooth at the chart point
`(q, X, η)`. -/
theorem axial_contDiffAt (upper : ℝ) (B : ℕ) {y : Chart} (hy : 0 < y.1) :
    ContDiffAt ℝ ∞ (axial H v upper B) y :=
  slowSum_smoothAt (scales_strictMono H v upper B) (coefficients_smooth H v).axial F.data.h hy

/-- For `q > 0` the function `X ↦ F_B (q, X, η)` has at `X` the derivative
`fderiv ℝ (swirl H v upper B) (q, X, η) (0, (1, 0))`, the radial derivative used in this file. -/
theorem swirl_hasDerivAt (upper : ℝ) (B : ℕ) {q : ℝ} (hq : 0 < q) (X η : ℝ) :
    HasDerivAt (fun x ↦ swirl H v upper B (q, (x, η)))
      (fderiv ℝ (swirl H v upper B) (q, (X, η)) (0, (1, 0))) X :=
  hasDerivAt_radial
    ((swirl_contDiffAt H v upper B (y := (q, (X, η))) hq).differentiableAt (by simp))

/-- For `q > 0` the function `X ↦ U_B (q, X, η)` has at `X` the derivative
`fderiv ℝ (axial H v upper B) (q, X, η) (0, (1, 0))`, the radial derivative used in this file. -/
theorem axial_hasDerivAt (upper : ℝ) (B : ℕ) {q : ℝ} (hq : 0 < q) (X η : ℝ) :
    HasDerivAt (fun x ↦ axial H v upper B (q, (x, η)))
      (fderiv ℝ (axial H v upper B) (q, (X, η)) (0, (1, 0))) X :=
  hasDerivAt_radial
    ((axial_contDiffAt H v upper B (y := (q, (X, η))) hq).differentiableAt (by simp))

/-- For `q > 0` the complete shear at `(q, X, η)` is
`(2X d/dX F_B (q, X, η), √(2X) d/dX U_B (q, X, η))` with ordinary derivatives in `X`. -/
theorem shear_eq_deriv (upper : ℝ) (B : ℕ) {q : ℝ} (hq : 0 < q) (X η : ℝ) :
    shear H v upper B (q, (X, η)) =
      (2 * X * deriv (fun x ↦ swirl H v upper B (q, (x, η))) X,
        Real.sqrt (2 * X) * deriv (fun x ↦ axial H v upper B (q, (x, η))) X) := by
  rw [(swirl_hasDerivAt H v upper B hq X η).deriv, (axial_hasDerivAt H v upper B hq X η).deriv]
  rfl

/-- Let `t < 1` and let `x` be a point of space with `x 1 = 0` and `0 < x 0`. At such a point the
angular unit vector is the coordinate vector `1`, and the component `1` of the base velocity is
`q ^ (-A) √(2X) F_B (q, X, η)`, where `(q, X, η)` is the chart point of `(t, x)` and
`A = 1/2 + h`. -/
theorem velocity_angular_eq (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1)
    (x : ProblemStatement.Space) (hx1 : x 1 = 0) (hx0 : 0 < x 0) :
    velocity H v upper B (t, x) 1 =
      (cartesianChart F.data.h (t, x)).1 ^ (-CoordinateAlgebra.A F.data.h) *
        (Real.sqrt (2 * (cartesianChart F.data.h (t, x)).2.1) *
          swirl H v upper B (cartesianChart F.data.h (t, x))) := by
  have he := baseVelocity_one_eq_normalizedSwirl (scales_strictMono H v upper B) F.data.h_pos
    F.data.h_lt_half (coefficients_smooth H v) W.axis.normalization ht x hx1 hx0
  rw [velocity, he, normalizedSwirl, swirl]
  ring

/-- For `t < 1` and every point `x` of space the axial component (component `2`) of the base
velocity is `q ^ (-A) U_B (q, X, η)`, where `(q, X, η)` is the chart point of `(t, x)` and
`A = 1/2 + h`. -/
theorem velocity_axial_eq (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1)
    (x : ProblemStatement.Space) :
    velocity H v upper B (t, x) 2 =
      (cartesianChart F.data.h (t, x)).1 ^ (-CoordinateAlgebra.A F.data.h) *
        axial H v upper B (cartesianChart F.data.h (t, x)) :=
  baseVelocity_axial (scales_strictMono H v upper B) F.data.h_pos F.data.h_lt_half
    (coefficients_smooth H v) W.axis.normalization ht x

/-- For `q > 0` the radial derivative of the complete swirl is that of the cut swirl series
divided by the axis normalization. -/
private theorem fderiv_swirl (upper : ℝ) (B : ℕ) {y : Chart} (hy : 0 < y.1) :
    fderiv ℝ (swirl H v upper B) y (0, (1, 0)) =
      fderiv ℝ (slowSum (scales H v upper B) F.data.h (coefficients H v).phi) y (0, (1, 0)) /
        W.axis.normalization := by
  have hN : DifferentiableAt ℝ
      (slowSum (scales H v upper B) F.data.h (coefficients H v).phi) y :=
    (slowSum_smoothAt (scales_strictMono H v upper B) (coefficients_smooth H v).phi F.data.h
      hy).differentiableAt (by simp)
  have he : swirl H v upper B = fun z ↦
      slowSum (scales H v upper B) F.data.h (coefficients H v).phi z *
        W.axis.normalization⁻¹ := by
    funext z
    rw [swirl, div_eq_mul_inv]
  rw [he, fderiv_mul_const hN, _root_.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- For `X ≥ 0` and `|η| ≤ 1` the radial derivatives of the order-zero swirl and axial
coefficients of the base flow are `C ∂_X f` and `∂_X U`, with `f` and `U` the swirl and the axial
velocity of the leading profile `v.profiles` and `C` the axis normalization. The coefficients
equal `C f` and `U` for `X ≥ 0`, `|η| ≤ 1` only; this is enough because both sides are
differentiable and agree on the half line `X ≥ 0` at fixed `η`. -/
theorem zero_fields_radialPartial {w : Inner} (hX : 0 ≤ w.1) (heta : w.2 ∈ Icc (-1 : ℝ) 1) :
    fderiv ℝ ((coefficients H v).phi 0) w (1, 0) =
        W.axis.normalization * radialPartial v.profiles.f w ∧
      fderiv ℝ ((coefficients H v).axial 0) w (1, 0) = radialPartial v.profiles.U w := by
  have hp : w ∈ ld.domain.carrier := ld.domain_nonnegative hX (ld.parameters_contains heta)
  have hab : |w.2| ≤ 1 := abs_le.mpr heta
  have hd := coefficients_smooth H v
  have hf := radialPartial_hasDerivAt ld.domain v.profiles.f_smooth hp
  have hU := radialPartial_hasDerivAt ld.domain v.profiles.U_smooth hp
  have hphi := radialPartial_hasDerivAt globalRadialDomain (hd.phi 0).contDiffOn (mem_univ w)
  have hax := radialPartial_hasDerivAt globalRadialDomain (hd.axial 0).contDiffOn (mem_univ w)
  have key : ∀ {φ φ₀ : ℝ → ℝ} {d d₀ : ℝ}, HasDerivAt φ d w.1 → HasDerivAt φ₀ d₀ w.1 →
      (∀ x ∈ Ici (0 : ℝ), φ x = φ₀ x) → d = d₀ := fun hg hg₀ he ↦
    (uniqueDiffOn_Ici 0 w.1 hX).eq_deriv _ hg.hasDerivWithinAt
      (hg₀.hasDerivWithinAt.congr_of_mem he hX)
  exact ⟨key hphi (hf.const_mul W.axis.normalization) fun x hx ↦
      (EntranceAlignedBase.modulated_zero_fields H v (p := (x, w.2)) hx hab).1,
    key hax hU fun x hx ↦
      (EntranceAlignedBase.modulated_zero_fields H v (p := (x, w.2)) hx hab).2.1⟩

/-! ### The profile rectangle -/

/-- **The complete base flow against the leading profile on the profile rectangle.** For every
base flow of the family (a cone certificate `H`, a finite modulation `v`, every `upper` and `B`)
there is `K ≥ 0` such that for `0 < q ≤ 1` and every point `w = (X, η)` with
`0 ≤ X ≤ boxRadius W upper` and `|η| ≤ 1` the complete normalized swirl `F_B (q, w)`, its radial
derivative, the complete normalized axial velocity `U_B (q, w)` and its radial derivative differ
from `f w`, `∂_X f w`, `U w`, `∂_X U w` of the leading profile by at most `K q ^ (2 h)`. The
constant `K` is existential (compactness); no number is given.

Why it matters: every later bound of the file follows from this comparison. It needs no cone.
Proof idea: `exists_slowSum_sub_le` for the swirl series and for the axial series on the
compact profile rectangle. There the order-zero coefficients are `C f` and `U`, with radial
derivatives `C ∂_X f` and `∂_X U` (`zero_fields_radialPartial`), and the swirl series is
divided by the axis normalization `C`. -/
theorem exists_sub_le_box (upper : ℝ) (B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ innerBox 0 (boxRadius W upper),
      |swirl H v upper B (q, w) - v.profiles.f w| ≤ K * q ^ (2 * F.data.h) ∧
      |fderiv ℝ (swirl H v upper B) (q, w) (0, (1, 0)) - radialPartial v.profiles.f w| ≤
        K * q ^ (2 * F.data.h) ∧
      |axial H v upper B (q, w) - v.profiles.U w| ≤ K * q ^ (2 * F.data.h) ∧
      |fderiv ℝ (axial H v upper B) (q, w) (0, (1, 0)) - radialPartial v.profiles.U w| ≤
        K * q ^ (2 * F.data.h) := by
  have hd := coefficients_smooth H v
  have ha := scales_admissible H v upper B
  -- the cutoff scales are admissible for the swirl series and for the axial series
  have hphi : AdmissibleScales F.data.h (coefficients H v).phi (innerBox 0 (boxRadius W upper))
      (scales H v upper B) := admissible_component hd ha 6
  have hax : AdmissibleScales F.data.h (coefficients H v).axial
      (innerBox 0 (boxRadius W upper)) (scales H v upper B) := admissible_component hd ha 5
  -- each series against its order-zero coefficient, in value and in radial derivative
  obtain ⟨C₁, hC₁, h₁⟩ := exists_slowSum_sub_le F.data.h_pos hd.phi
    (innerBox_isCompact 0 (boxRadius W upper)) hphi
  obtain ⟨C₂, hC₂, h₂⟩ := exists_slowSum_sub_le F.data.h_pos hd.axial
    (innerBox_isCompact 0 (boxRadius W upper)) hax
  have hC := W.axis.normalization_pos
  have hK₁ : C₁ / W.axis.normalization ≤ C₁ / W.axis.normalization + C₂ :=
    le_add_of_nonneg_right hC₂.le
  have hK₂ : C₂ ≤ C₁ / W.axis.normalization + C₂ := le_add_of_nonneg_left (div_pos hC₁ hC).le
  refine ⟨C₁ / W.axis.normalization + C₂, (div_pos hC₁ hC).le.trans hK₁,
    fun q hq hq1 w hw ↦ ?_⟩
  have hX : 0 ≤ w.1 := hw.1.1
  have hQ : 0 ≤ q ^ (2 * F.data.h) := Real.rpow_nonneg hq.le _
  -- the order-zero coefficients are `C f` and `U`, with radial derivatives `C ∂_X f`, `∂_X U`
  have hz := EntranceAlignedBase.modulated_zero_fields H v hX (abs_le.mpr hw.2)
  have hz₁ : (coefficients H v).phi 0 w = W.axis.normalization * v.profiles.f w := hz.1
  have hz₂ : (coefficients H v).axial 0 w = v.profiles.U w := hz.2.1
  obtain ⟨hr₁, hr₂⟩ := zero_fields_radialPartial H v hX hw.2
  obtain ⟨hv₁, hx₁⟩ := h₁ q hq hq1 w hw
  obtain ⟨hv₂, hx₂⟩ := h₂ q hq hq1 w hw
  rw [Real.norm_eq_abs] at hv₁ hx₁ hv₂ hx₂
  -- a bound for the swirl series passes to its quotient by the axis normalization `C`
  have hdiv : ∀ {x : ℝ}, |x| ≤ C₁ * q ^ (2 * F.data.h) → |x / W.axis.normalization| ≤
      (C₁ / W.axis.normalization + C₂) * q ^ (2 * F.data.h) := by
    intro x hx
    rw [abs_div, abs_of_pos hC]
    calc |x| / W.axis.normalization ≤ C₁ * q ^ (2 * F.data.h) / W.axis.normalization :=
          div_le_div_of_nonneg_right hx hC.le
      _ = C₁ / W.axis.normalization * q ^ (2 * F.data.h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK₁ hQ
  -- the four differences: swirl, its radial derivative, axial velocity, its radial derivative
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : swirl H v upper B (q, w) - v.profiles.f w =
        (slowSum (scales H v upper B) F.data.h (coefficients H v).phi (q, w) -
          (coefficients H v).phi 0 w) / W.axis.normalization := by
      rw [swirl, hz₁, sub_div, mul_div_cancel_left₀ _ hC.ne']
    rw [he]
    exact hdiv hv₁
  · have he : fderiv ℝ (swirl H v upper B) (q, w) (0, (1, 0)) - radialPartial v.profiles.f w =
        (fderiv ℝ (slowSum (scales H v upper B) F.data.h (coefficients H v).phi) (q, w)
          (0, (1, 0)) - fderiv ℝ ((coefficients H v).phi 0) w (1, 0)) /
            W.axis.normalization := by
      rw [fderiv_swirl H v upper B (y := (q, w)) hq, hr₁, sub_div,
        mul_div_cancel_left₀ _ hC.ne']
    rw [he]
    exact hdiv hx₁
  · rw [← hz₂]
    exact hv₂.trans (mul_le_mul_of_nonneg_right hK₂ hQ)
  · rw [← hr₂]
    exact hx₂.trans (mul_le_mul_of_nonneg_right hK₂ hQ)

/-- **The complete shear against the leading shear on the profile rectangle.** For every base
flow of the family there is `K ≥ 0` such that for `0 < q ≤ 1` and every point `w = (X, η)` with
`0 ≤ X ≤ boxRadius W upper` and `|η| ≤ 1` the complete normalized swirl `F_B (q, w)` and the two
components of the complete shear `S_B (q, w)` differ from the swirl `f w` and the components of
the shear `S₀ w` of the leading profile by at most `K q ^ (2 h)`. The constant `K` is existential
(compactness); no number is given.

Why it matters: the cone speed is a function of the swirl and of the shear, so this is the
input of `exists_cone_of_margin` and of `CompleteCone.exists_admissible`.
Proof idea: the components of the shear are `2X` and `√(2X)` times the radial derivatives of
`exists_sub_le_box`, and `X` is bounded on the rectangle, so the bound holds with a larger
constant. -/
theorem exists_shear_sub_le_box (upper : ℝ) (B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ innerBox 0 (boxRadius W upper),
      |swirl H v upper B (q, w) - v.profiles.f w| ≤ K * q ^ (2 * F.data.h) ∧
      |(shear H v upper B (q, w)).1 - (leadingShear v.profiles w).1| ≤
        K * q ^ (2 * F.data.h) ∧
      |(shear H v upper B (q, w)).2 - (leadingShear v.profiles w).2| ≤
        K * q ^ (2 * F.data.h) := by
  obtain ⟨K, hK, hb⟩ := exists_sub_le_box H v upper B
  have hR : 0 ≤ boxRadius W upper :=
    (LeadingStressWeights.activeRight_pos W).le.trans (le_max_right upper _)
  have hr := Real.sqrt_nonneg (2 * boxRadius W upper)
  have hL : 1 ≤ 1 + 2 * boxRadius W upper + Real.sqrt (2 * boxRadius W upper) := by linarith
  refine ⟨K * (1 + 2 * boxRadius W upper + Real.sqrt (2 * boxRadius W upper)),
    mul_nonneg hK (zero_le_one.trans hL), fun q hq hq1 w hw ↦ ?_⟩
  obtain ⟨h1, h2, -, h4⟩ := hb q hq hq1 w hw
  have hX : 0 ≤ w.1 := hw.1.1
  have hXR : w.1 ≤ boxRadius W upper := hw.1.2
  -- a factor `s` between `0` and `1 + 2 X_max + √(2 X_max)` enlarges the constant by that number
  have hmul : ∀ {s x : ℝ}, 0 ≤ s →
      s ≤ 1 + 2 * boxRadius W upper + Real.sqrt (2 * boxRadius W upper) →
      |x| ≤ K * q ^ (2 * F.data.h) → |s * x| ≤
        K * (1 + 2 * boxRadius W upper + Real.sqrt (2 * boxRadius W upper)) *
          q ^ (2 * F.data.h) := by
    intro s x hs hsL hx
    rw [abs_mul, abs_of_nonneg hs]
    calc s * |x| ≤ (1 + 2 * boxRadius W upper + Real.sqrt (2 * boxRadius W upper)) *
          (K * q ^ (2 * F.data.h)) := mul_le_mul hsL hx (abs_nonneg x) (zero_le_one.trans hL)
      _ = _ := by ring
  -- the three differences, with the factors `1`, `2X` and `√(2X)`
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul] using hmul zero_le_one hL h1
  · have he : (shear H v upper B (q, w)).1 - (leadingShear v.profiles w).1 = 2 * w.1 *
        (fderiv ℝ (swirl H v upper B) (q, w) (0, (1, 0)) - radialPartial v.profiles.f w) := by
      simp only [shear, leadingShear]
      ring
    rw [he]
    exact hmul (by positivity) (by linarith) h2
  · have he : (shear H v upper B (q, w)).2 - (leadingShear v.profiles w).2 =
        Real.sqrt (2 * w.1) *
          (fderiv ℝ (axial H v upper B) (q, w) (0, (1, 0)) - radialPartial v.profiles.U w) := by
      simp only [shear, leadingShear]
      ring
    rw [he]
    exact hmul (Real.sqrt_nonneg _)
      (by linarith [Real.sqrt_le_sqrt (show 2 * w.1 ≤ 2 * boxRadius W upper by linarith)]) h4

/-- The swirl and the two components of the shear of the leading profile are continuous on every
box `lo ≤ X ≤ hi`, `|η| ≤ 1` with `0 ≤ lo`. -/
theorem leading_continuousOn {lo : ℝ} (hlo : 0 ≤ lo) (hi : ℝ) :
    ContinuousOn v.profiles.f (innerBox lo hi) ∧
      ContinuousOn (fun w ↦ (leadingShear v.profiles w).1) (innerBox lo hi) ∧
      ContinuousOn (fun w ↦ (leadingShear v.profiles w).2) (innerBox lo hi) := by
  have hsub : innerBox lo hi ⊆ ld.domain.carrier := fun w hw ↦
    ld.domain_nonnegative (hlo.trans hw.1.1) (ld.parameters_contains hw.2)
  have hdf := (radialPartial_smooth ld.domain v.profiles.f_smooth).continuousOn.mono hsub
  have hdU := (radialPartial_smooth ld.domain v.profiles.U_smooth).continuousOn.mono hsub
  have h1 : ContinuousOn (fun w : Point ↦ 2 * w.1 * radialPartial v.profiles.f w)
      (innerBox lo hi) := (continuousOn_const.mul continuousOn_fst).mul hdf
  have h2 : ContinuousOn (fun w : Point ↦ Real.sqrt (2 * w.1) * radialPartial v.profiles.U w)
      (innerBox lo hi) :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul continuousOn_fst)).mul hdU
  exact ⟨v.profiles.f_smooth.continuousOn.mono hsub, h1, h2⟩

/-- The swirl and the two components of the shear of the leading profile are bounded on every
box `lo ≤ X ≤ hi`, `|η| ≤ 1` with `0 ≤ lo`. The bound comes from compactness. -/
theorem exists_leading_le {lo : ℝ} (hlo : 0 ≤ lo) (hi : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ innerBox lo hi, |v.profiles.f w| ≤ M ∧
      |(leadingShear v.profiles w).1| ≤ M ∧ |(leadingShear v.profiles w).2| ≤ M := by
  obtain ⟨hf, h1, h2⟩ := leading_continuousOn v hlo hi
  obtain ⟨C₀, hC₀⟩ := (innerBox_isCompact lo hi).exists_bound_of_continuousOn hf
  obtain ⟨C₁, hC₁⟩ := (innerBox_isCompact lo hi).exists_bound_of_continuousOn h1
  obtain ⟨C₂, hC₂⟩ := (innerBox_isCompact lo hi).exists_bound_of_continuousOn h2
  refine ⟨|C₀| + |C₁| + |C₂|, by positivity, fun w hw ↦ ⟨?_, ?_, ?_⟩⟩
  · have h := (Real.norm_eq_abs _).symm.le.trans (hC₀ w hw)
    linarith [le_abs_self C₀, abs_nonneg C₁, abs_nonneg C₂]
  · have h := (Real.norm_eq_abs _).symm.le.trans (hC₁ w hw)
    linarith [abs_nonneg C₀, le_abs_self C₁, abs_nonneg C₂]
  · have h := (Real.norm_eq_abs _).symm.le.trans (hC₂ w hw)
    linarith [abs_nonneg C₀, abs_nonneg C₁, le_abs_self C₂]

/-- **Upper bounds for the complete swirl and shear on the profile rectangle.** For every base
flow of the family there is `C ≥ 0` such that for `0 < q ≤ 1` and every point `w = (X, η)` with
`0 ≤ X ≤ boxRadius W upper` and `|η| ≤ 1` the complete normalized swirl `F_B (q, w)` and the two
components of the complete shear `S_B (q, w)` are at most `C` in absolute value. The hypothesis
`FullTrueCone v` is not needed. The constant `C` is existential (compactness); no number is
given.

Why it matters: with the lower bounds of `exists_cone` these upper bounds give the two-sided
bounds of `exists_cone_bounds`.
Proof idea: the swirl and the shear of the leading profile are continuous on the compact
rectangle, hence bounded, and the complete ones differ from them by at most
`K q ^ (2 h) ≤ K` (`exists_shear_sub_le_box`). -/
theorem exists_le_box (upper : ℝ) (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ innerBox 0 (boxRadius W upper),
      |swirl H v upper B (q, w)| ≤ C ∧ |(shear H v upper B (q, w)).1| ≤ C ∧
      |(shear H v upper B (q, w)).2| ≤ C := by
  obtain ⟨M, hM, hle⟩ := exists_leading_le v le_rfl (boxRadius W upper)
  obtain ⟨K, hK, hsub⟩ := exists_shear_sub_le_box H v upper B
  refine ⟨M + K, add_nonneg hM hK, fun q hq hq1 w hw ↦ ?_⟩
  obtain ⟨hfM, hsM, hzM⟩ := hle w hw
  obtain ⟨hdF, hd₁, hd₂⟩ := hsub q hq hq1 w hw
  have hQ : K * q ^ (2 * F.data.h) ≤ K :=
    mul_le_of_le_one_right hK (Real.rpow_le_one hq.le hq1 (by linarith [F.data.h_pos]))
  have hadd : ∀ {x x₀ : ℝ}, |x₀| ≤ M → |x - x₀| ≤ K * q ^ (2 * F.data.h) → |x| ≤ M + K := by
    intro x x₀ h0 hd
    have h := abs_add_le x₀ (x - x₀)
    rw [add_sub_cancel] at h
    linarith
  exact ⟨hadd hfM hdF, hadd hsM hd₁, hadd hzM hd₂⟩

/-- **A cone margin of the leading profile passes to the complete base flow.** For every base
flow of the family and every `c > 0` there is `q₀` in `(0, 1]` such that for `0 < q ≤ q₀` and
every point `w = (X, η)` with `0 ≤ X ≤ boxRadius W upper` and `|η| ≤ 1`: if the leading profile
has `f w ≥ c`, `-S₀^θ w ≥ c` and cone speed `κ₀ w ≥ 2 + c`, then the complete base flow has
`F_B ≥ c / 2`, `-S_B^θ ≥ c / 2` and `κ_B ≥ 2 + c / 2` at `(q, w)`. The global hypothesis
`FullTrueCone v` is not needed: the margin of the leading profile is assumed at the point. The
number `q₀` depends on `c` and is existential; no number is given.

Why it matters: it separates the two inputs of the cone of the complete flow, a margin of the
leading profile at a point and the smallness of `q`.
Proof idea: choose `q₀` such that the distance `K q ^ (2 h)` of `exists_shear_sub_le_box` is at
most `c / 2` and at most `c⁵ / (2048 (M + 1)³)`, where `M` bounds the leading swirl and shear,
and apply `coneSpeed_margin`. -/
theorem exists_cone_of_margin (upper : ℝ) (B : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ →
      ∀ w ∈ innerBox 0 (boxRadius W upper), c ≤ v.profiles.f w →
      c ≤ -(leadingShear v.profiles w).1 →
      2 + c ≤ coneSpeed (v.profiles.f w) (leadingShear v.profiles w) →
      c / 2 ≤ swirl H v upper B (q, w) ∧ c / 2 ≤ -(shear H v upper B (q, w)).1 ∧
        2 + c / 2 ≤ kappa H v upper B (q, w) := by
  obtain ⟨M, hM, hle⟩ := exists_leading_le v le_rfl (boxRadius W upper)
  obtain ⟨K, hK, hsub⟩ := exists_shear_sub_le_box H v upper B
  have hden : 0 < 2048 * (M + 1) ^ 3 := by positivity
  obtain ⟨q₀, hq₀, hq₀1, hrate⟩ := exists_rate_le F.data.h_pos hK
    (lt_min (half_pos hc) (div_pos (pow_pos hc 5) hden))
  refine ⟨q₀, hq₀, hq₀1, fun q hq hqq w hw hf hs hκ ↦ ?_⟩
  obtain ⟨hfM, hsM, hzM⟩ := hle w hw
  obtain ⟨hdF, hd₁, hd₂⟩ := hsub q hq (hqq.trans hq₀1) w hw
  have hε := hrate q hq hqq
  have hsmall : 2048 * (M + 1) ^ 3 * (K * q ^ (2 * F.data.h)) ≤ c ^ 5 := by
    have h := (le_div_iff₀ hden).mp (hε.trans (min_le_right _ _))
    linarith
  exact coneSpeed_margin hc hf hs (by linarith [le_abs_self (v.profiles.f w)])
    (by linarith [neg_le_abs (leadingShear v.profiles w).1]) (hzM.trans (by linarith)) hκ
    hdF hd₁ hd₂ (hε.trans (min_le_left _ _)) hsmall

/-! ### The closed annulus -/

/-- The closed annulus `X_a ≤ X ≤ X_b`, `|η| ≤ 1` lies in the profile rectangle. -/
private theorem mem_box (upper : ℝ) {w : Inner}
    (hw : w.1 ∈ Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W))
    (hη : w.2 ∈ Icc (-1 : ℝ) 1) : w ∈ innerBox 0 (boxRadius W upper) :=
  ⟨⟨(NominalConeAssembly.activeLeft_pos W).le.trans hw.1, hw.2.trans (le_max_right upper _)⟩,
    hη⟩

/-- **The complete base flow against the leading profile on the closed annulus.** For every base
flow of the family (a cone certificate `H`, a finite modulation `v`, every `upper` and `B`) there
is `K ≥ 0` such that for `0 < q ≤ 1`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the complete normalized swirl
`F_B (q, w)`, its radial derivative, the complete normalized axial velocity `U_B (q, w)` and its
radial derivative, at `w = (X, η)`, differ from `f w`, `∂_X f w`, `U w`, `∂_X U w` of the leading
profile by at most `K q ^ (2 h)`. The constant `K` is existential (compactness); no number is
given.

Why it matters: it measures the step from the leading profile to the complete base flow in the
four numbers that enter the shear, with the rate `q ^ (2 h)`. No cone is needed.
Proof idea: the restriction of `exists_sub_le_box` to the closed annulus, which lies in the
profile rectangle. -/
@[answers perturbation : family]
theorem exists_sub_le (upper : ℝ) (B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      |swirl H v upper B (q, w) - v.profiles.f w| ≤ K * q ^ (2 * F.data.h) ∧
      |fderiv ℝ (swirl H v upper B) (q, w) (0, (1, 0)) - radialPartial v.profiles.f w| ≤
        K * q ^ (2 * F.data.h) ∧
      |axial H v upper B (q, w) - v.profiles.U w| ≤ K * q ^ (2 * F.data.h) ∧
      |fderiv ℝ (axial H v upper B) (q, w) (0, (1, 0)) - radialPartial v.profiles.U w| ≤
        K * q ^ (2 * F.data.h) := by
  obtain ⟨K, hK, hb⟩ := exists_sub_le_box H v upper B
  exact ⟨K, hK, fun q hq hq1 w hw hη ↦ hb q hq hq1 w (mem_box upper hw hη)⟩

/-- **The complete shear against the leading shear on the closed annulus.** For every base flow
of the family there is `K ≥ 0` such that for `0 < q ≤ 1`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the
complete normalized swirl `F_B (q, w)` and the two components of the complete shear `S_B (q, w)`,
at `w = (X, η)`, differ from the swirl `f w` and the components of the shear `S₀ w` of the leading
profile by at most `K q ^ (2 h)`. The constant `K` is existential (compactness); no number is
given.

Why it matters: this is the closeness of the swirl and of the shear that
`CompleteCone.exists_admissible` puts into `CompleteCone.Admissible.of_close`.
Proof idea: the restriction of `exists_shear_sub_le_box` to the closed annulus. -/
theorem exists_shear_sub_le (upper : ℝ) (B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      |swirl H v upper B (q, w) - v.profiles.f w| ≤ K * q ^ (2 * F.data.h) ∧
      |(shear H v upper B (q, w)).1 - (leadingShear v.profiles w).1| ≤
        K * q ^ (2 * F.data.h) ∧
      |(shear H v upper B (q, w)).2 - (leadingShear v.profiles w).2| ≤
        K * q ^ (2 * F.data.h) := by
  obtain ⟨K, hK, hb⟩ := exists_shear_sub_le_box H v upper B
  exact ⟨K, hK, fun q hq hq1 w hw hη ↦ hb q hq hq1 w (mem_box upper hw hη)⟩

/-- **Upper bounds for the complete swirl and shear on the closed annulus.** For every base flow
of the family there is `C ≥ 0` such that for `0 < q ≤ 1`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the
complete normalized swirl `F_B (q, w)` and the two components of the complete shear `S_B (q, w)`
are at most `C` in absolute value; in particular `F_B ≤ C`, `-S_B^θ ≤ C` and `|S_B^z| ≤ C`. The
hypothesis `FullTrueCone v` is not needed. The constant `C` is existential (compactness); no
number is given.

Why it matters: these are the upper halves of the two-sided bounds of `exists_cone_bounds`.
Proof idea: the restriction of `exists_le_box` to the closed annulus. -/
theorem exists_le (upper : ℝ) (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      |swirl H v upper B (q, w)| ≤ C ∧ |(shear H v upper B (q, w)).1| ≤ C ∧
      |(shear H v upper B (q, w)).2| ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_le_box H v upper B
  exact ⟨C, hC, fun q hq hq1 w hw hη ↦ hb q hq hq1 w (mem_box upper hw hη)⟩

/-- **The leading profile on the closed annulus, with a uniform margin.** For every finite
modulation `v` with a full true cone there is `c > 0` such that for `X_a ≤ X ≤ X_b` and `|η| ≤ 1`
the swirl `f`, the angular shear `S₀^θ = 2X ∂_X f` and the cone speed `κ₀` of the leading profile
`v.profiles` satisfy `f ≥ c`, `-S₀^θ ≥ c` and `κ₀ ≥ 2 + c`. The strict inequalities at each point
are `Witness.positive_f` and `LeadingStressWeights.closed_shear_positive` of the default library;
the margin `c` comes from the compactness of the closed annulus and is not computed.

Why it matters: the default library has the three inequalities at each point; the cone of the
complete flow needs one margin for all points of the closed annulus.
Proof idea: the three functions are continuous on the closed annulus, which is compact. At each
point the first two are positive and the third is above `2`. So each has a lower bound with
the same property, and `c` is the smallest of the three margins. -/
theorem exists_leading_ge (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      c ≤ v.profiles.f w ∧ c ≤ -(leadingShear v.profiles w).1 ∧
      2 + c ≤ coneSpeed (v.profiles.f w) (leadingShear v.profiles w) := by
  have hXa := NominalConeAssembly.activeLeft_pos W
  obtain ⟨hf, h1, h2⟩ := leading_continuousOn v hXa.le (NominalConeAssembly.activeRight W)
  have hK := innerBox_isCompact (NominalConeAssembly.activeLeft W)
    (NominalConeAssembly.activeRight W)
  -- the strict inequalities of the default library at each point of the closed annulus
  have hpos : ∀ w ∈ innerBox (NominalConeAssembly.activeLeft W)
      (NominalConeAssembly.activeRight W), 0 < v.profiles.f w ∧
        0 < -(leadingShear v.profiles w).1 ∧
        2 < coneSpeed (v.profiles.f w) (leadingShear v.profiles w) := by
    intro w hw
    have hX : 0 < w.1 := hXa.trans_le hw.1.1
    have hfw := v.positive_f hX hw.2
    have hs := LeadingStressWeights.closed_shear_positive v hcone hw.2 (y := Real.log w.1)
      ⟨Real.log_le_log hXa hw.1.1, Real.log_le_log hX hw.1.2⟩
    simp only [LeadingStressWeights.logSpeed, LeadingStressWeights.logShearA,
      LeadingStressWeights.logShearB, LeadingStressWeights.logPoint, Real.exp_log hX,
      Prod.mk.eta] at hs
    refine ⟨hfw, ?_, ?_⟩
    · rw [leadingShear_eq v.profiles hX hfw.ne']
      simpa only [Prod.smul_fst, smul_eq_mul, mul_neg, neg_neg] using mul_pos hfw hs.1
    · rw [coneSpeed_leadingShear v.profiles hX hfw.ne']
      exact hs.2
  -- the cone speed is continuous on the closed annulus, where its denominator does not vanish
  have hκ : ContinuousOn (fun w ↦ coneSpeed (v.profiles.f w) (leadingShear v.profiles w))
      (innerBox (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) :=
    ((h1.pow 2).add (h2.pow 2)).neg.div (hf.mul h1)
      fun w hw ↦ mul_ne_zero (hpos w hw).1.ne' (neg_pos.mp (hpos w hw).2.1).ne
  -- on the compact annulus each of the three functions has a lower bound of the same kind
  obtain ⟨c₁, hc₁, hb₁⟩ := hK.exists_forall_le' hf (a := 0) fun w hw ↦ (hpos w hw).1
  obtain ⟨c₂, hc₂, hb₂⟩ := hK.exists_forall_le' h1.neg (a := 0) fun w hw ↦ (hpos w hw).2.1
  obtain ⟨c₃, hc₃, hb₃⟩ := hK.exists_forall_le' hκ (a := 2) fun w hw ↦ (hpos w hw).2.2
  refine ⟨min c₁ (min c₂ (c₃ - 2)), lt_min hc₁ (lt_min hc₂ (sub_pos.mpr hc₃)),
    fun w hw hη ↦ ?_⟩
  have hmem : w ∈ innerBox (NominalConeAssembly.activeLeft W)
      (NominalConeAssembly.activeRight W) := ⟨hw, hη⟩
  have h3 := (min_le_right c₁ _).trans (min_le_right c₂ (c₃ - 2))
  exact ⟨(min_le_left _ _).trans (hb₁ w hmem),
    ((min_le_right _ _).trans (min_le_left _ _)).trans (hb₂ w hmem),
    by linarith [hb₃ w hmem]⟩

/-- **The cone of the complete shear on the closed annulus.** For every base flow of the family
on a full true cone there are `c > 0` and `q₀` in `(0, 1]` such that for `0 < q ≤ q₀`,
`X_a ≤ X ≤ X_b` and `|η| ≤ 1` the complete normalized swirl, the angular component of the
complete shear and the cone speed `κ_B = -|S_B|² / (F_B S_B^θ)`, at `(q, X, η)`, satisfy
`F_B ≥ c`, `-S_B^θ ≥ c` and `κ_B ≥ 2 + c`. The numbers `c` and `q₀` are existential: they come
from the compactness of the closed annulus (`exists_leading_ge`) and from the constant of
`exists_shear_sub_le_box`, and are not computed.

Why it matters: the swirl, the shear and the cone speed of the complete base flow keep the
cone of the leading profile, with a margin that is uniform on the closed annulus, for all
small `q`. The default library has the strict inequalities for the leading profile only.
Proof idea: the margin of the leading profile (`exists_leading_ge`) passes to the complete flow
for small `q`, with half of its size (`exists_cone_of_margin`). -/
@[answers perturbation : family]
theorem exists_cone (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      c ≤ swirl H v upper B (q, w) ∧ c ≤ -(shear H v upper B (q, w)).1 ∧
      2 + c ≤ kappa H v upper B (q, w) := by
  obtain ⟨c, hc, hge⟩ := exists_leading_ge v hcone
  obtain ⟨q₀, hq₀, hq₀1, hb⟩ := exists_cone_of_margin H v upper B hc
  refine ⟨c / 2, half_pos hc, q₀, hq₀, hq₀1, fun q hq hqq w hw hη ↦ ?_⟩
  obtain ⟨hf, hs, hκ⟩ := hge w hw hη
  exact hb q hq hqq w (mem_box upper hw hη) hf hs hκ

/-- **The swirl and the shear of the complete base flow on the closed annulus, two-sided.** For
every base flow of the family on a full true cone there are `C > 0`, `c > 0` and `q₀` in `(0, 1]`
such that for `0 < q ≤ q₀`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the complete normalized swirl `F_B` and
the negated angular shear `-S_B^θ` lie in `[1 / C, C]`, the axial shear satisfies `|S_B^z| ≤ C`,
and the cone speed satisfies `κ_B ≥ 2 + c`, at `(q, X, η)`. The bounds for `F_B`, `-S_B^θ` and
`κ_B` are the three that Lei and Ren state in the first part of their Theorem 1.2 (iv) (the first
two on the closed annulus, the third on the open annulus), here for the base flow of the default
library, on the closed annulus and for `0 < q ≤ q₀`. The numbers `C`, `c`, `q₀` are existential
(compactness); no number is given.

Why it matters: this is the form in which Lei and Ren state the bounds, with one constant `C`
for the two sides.
Proof idea: the lower bounds of `exists_cone` and the upper bounds of `exists_le`, with the
constant `max C (1 / c)`. -/
theorem exists_cone_bounds (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ) :
    ∃ C c q₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < q₀ ∧ q₀ ≤ 1 ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      swirl H v upper B (q, w) ∈ Icc (1 / C) C ∧
      -(shear H v upper B (q, w)).1 ∈ Icc (1 / C) C ∧
      |(shear H v upper B (q, w)).2| ≤ C ∧ 2 + c ≤ kappa H v upper B (q, w) := by
  obtain ⟨c, hc, q₀, hq₀, hq₀1, hlow⟩ := exists_cone H v hcone upper B
  obtain ⟨C, -, hup⟩ := exists_le H v upper B
  have hC : 0 < max C (1 / c) := lt_max_of_lt_right (one_div_pos.mpr hc)
  have hCc : 1 / max C (1 / c) ≤ c := by
    rw [div_le_iff₀ hC]
    calc 1 = c * (1 / c) := (mul_one_div_cancel hc.ne').symm
      _ ≤ c * max C (1 / c) := mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
  refine ⟨max C (1 / c), c, q₀, hC, hc, hq₀, hq₀1, fun q hq hqq w hw hη ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hlow q hq hqq w hw hη
  obtain ⟨u1, u2, u3⟩ := hup q hq (hqq.trans hq₀1) w hw hη
  exact ⟨⟨hCc.trans h1, (le_abs_self _).trans (u1.trans (le_max_left _ _))⟩,
    ⟨hCc.trans h2, (neg_le_abs _).trans (u2.trans (le_max_left _ _))⟩,
    u3.trans (le_max_left _ _), h3⟩

/-- **The reference cone for the complete swirl and shear on the closed annulus.** For every base
flow of the family on a full true cone there is `q₀` in `(0, 1]` such that for `0 < q ≤ q₀`,
`X_a ≤ X ≤ X_b` and `|η| ≤ 1` the complete normalized swirl `F_B` and the complete shear `S_B` at
`(q, X, η)` satisfy the predicate `PrimaryRepresentatives.ReferenceCone F_B !₂[S_B^θ, S_B^z]` of
the default library. This is `exists_cone` without its margin, through `referenceCone_iff`. It
is a statement in the variables `(q, X, η)`; no relation to the frequency and the shear in the
slow coordinates of the wave charts is proved. The number `q₀` is existential; no number is
given.

Why it matters: the cone of the complete swirl and shear is stated with the predicate that the
default library uses for a frequency and a shear.
Proof idea: `exists_cone` gives `F_B > 0`, `S_B^θ < 0` and `κ_B > 2`, and `referenceCone_iff`
translates them. -/
theorem exists_referenceCone (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      PrimaryRepresentatives.ReferenceCone (swirl H v upper B (q, w))
        !₂[(shear H v upper B (q, w)).1, (shear H v upper B (q, w)).2] := by
  obtain ⟨c, hc, q₀, hq₀, hq₀1, hb⟩ := exists_cone H v hcone upper B
  refine ⟨q₀, hq₀, hq₀1, fun q hq hqq w hw hη ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hb q hq hqq w hw hη
  have h3' : 2 + c ≤ coneSpeed (swirl H v upper B (q, w)) (shear H v upper B (q, w)) := h3
  exact (referenceCone_iff _ _).mpr ⟨hc.trans_le h1, by linarith, by linarith⟩

end Base

/-! ### The profile of the construction -/

/-- **The complete base flow of the construction against its leading profile.** The comparison
`exists_sub_le` for the selected profile `SelectedPrimary.profile` of the construction of the
default library, with `upper = SelectedPrimary.upper` and every `B`: there is `K ≥ 0` such that
for `0 < q ≤ 1`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the complete normalized swirl, the complete
normalized axial velocity and their radial derivatives differ from those of the leading profile
by at most `K q ^ (2 h)`. The constant `K` is existential; no number is given.

Why it matters: the comparison holds for the profile that the construction selects, with no
hypothesis.
Proof idea: `exists_sub_le` for `SelectedPrimary.certificate` and
`SelectedPrimary.modulation`. -/
theorem selected_exists_sub_le (B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      |swirl SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
          (q, w) - SelectedPrimary.modulation.profiles.f w| ≤ K * q ^ (2 * SelectedPrimary.h) ∧
      |fderiv ℝ (swirl SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B) (q, w) (0, (1, 0)) -
          radialPartial SelectedPrimary.modulation.profiles.f w| ≤
        K * q ^ (2 * SelectedPrimary.h) ∧
      |axial SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
          (q, w) - SelectedPrimary.modulation.profiles.U w| ≤ K * q ^ (2 * SelectedPrimary.h) ∧
      |fderiv ℝ (axial SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B) (q, w) (0, (1, 0)) -
          radialPartial SelectedPrimary.modulation.profiles.U w| ≤
        K * q ^ (2 * SelectedPrimary.h) :=
  exists_sub_le SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B

/-- **Upper bounds for the complete swirl and shear of the construction.** The bounds `exists_le`
for the selected profile `SelectedPrimary.profile`, with `upper = SelectedPrimary.upper` and
every `B`: there is `C ≥ 0` such that for `0 < q ≤ 1`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the complete
normalized swirl and the two components of the complete shear are at most `C` in absolute value.
The constant `C` is existential; no number is given.

Why it matters: the upper bounds hold for the profile that the construction selects, with no
hypothesis.
Proof idea: `exists_le` for `SelectedPrimary.certificate` and `SelectedPrimary.modulation`. -/
theorem selected_exists_le (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      |swirl SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
          (q, w)| ≤ C ∧
      |(shear SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
          (q, w)).1| ≤ C ∧
      |(shear SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
          (q, w)).2| ≤ C :=
  exists_le SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B

/-- **The cone of the complete shear of the construction.** The statement `exists_cone` for the
selected profile `SelectedPrimary.profile` of the construction of the default library, whose full
true cone is a field of `NavierStokes.AnnularSlowBase.ProfileData`, with
`upper = SelectedPrimary.upper` and every `B`: there are `c > 0` and `q₀` in `(0, 1]` such that
for `0 < q ≤ q₀`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the complete base flow has `F_B ≥ c`,
`-S_B^θ ≥ c` and `κ_B ≥ 2 + c` at `(q, X, η)`. The numbers `c` and `q₀` are existential; no
number is given.

Why it matters: the cone of the complete shear holds for the base flow of the construction
itself, with no hypothesis: the full true cone is part of the data of the selected profile.
It is a statement about the base flow in the chart variables, not about a perturbed flow.
Proof idea: `exists_cone` for `SelectedPrimary.certificate` and `SelectedPrimary.modulation`,
with the full true cone `SelectedPrimary.profile.fullTrueCone`. -/
@[answers perturbation : construction]
theorem selected_exists_cone (B : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      c ≤ swirl SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
          (q, w) ∧
      c ≤ -(shear SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
          (q, w)).1 ∧
      2 + c ≤ kappa SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
          (q, w) :=
  exists_cone SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B

/-- **The swirl and the shear of the complete base flow of the construction, two-sided.** The
statement `exists_cone_bounds` for the selected profile `SelectedPrimary.profile`, with
`upper = SelectedPrimary.upper` and every `B`: there are `C > 0`, `c > 0` and `q₀` in `(0, 1]`
such that for `0 < q ≤ q₀`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the complete base flow has `F_B` and
`-S_B^θ` in `[1 / C, C]`, `|S_B^z| ≤ C` and `κ_B ≥ 2 + c` at `(q, X, η)`. The numbers `C`, `c`,
`q₀` are existential; no number is given.

Why it matters: the two-sided bounds hold for the profile that the construction selects, with
no hypothesis.
Proof idea: `exists_cone_bounds` for the selected profile, with the full true cone
`SelectedPrimary.profile.fullTrueCone`. -/
theorem selected_exists_cone_bounds (B : ℕ) :
    ∃ C c q₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < q₀ ∧ q₀ ≤ 1 ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      swirl SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
          (q, w) ∈ Icc (1 / C) C ∧
      -(shear SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
          (q, w)).1 ∈ Icc (1 / C) C ∧
      |(shear SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
          (q, w)).2| ≤ C ∧
      2 + c ≤ kappa SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
          (q, w) :=
  exists_cone_bounds SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B

/-- **The reference cone for the complete swirl and shear of the construction.** The statement
`exists_referenceCone` for the selected profile `SelectedPrimary.profile`, with
`upper = SelectedPrimary.upper` and every `B`: there is `q₀` in `(0, 1]` such that for
`0 < q ≤ q₀`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the complete normalized swirl and the complete shear
at `(q, X, η)` satisfy the predicate `PrimaryRepresentatives.ReferenceCone` of the default
library, in the variables `(q, X, η)`. The number `q₀` is existential; no number is given.

Why it matters: the reference cone holds for the complete swirl and shear of the profile that
the construction selects, with no hypothesis.
Proof idea: `exists_referenceCone` for the selected profile, with the full true cone
`SelectedPrimary.profile.fullTrueCone`. -/
theorem selected_exists_referenceCone (B : ℕ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      PrimaryRepresentatives.ReferenceCone
        (swirl SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
          (q, w))
        !₂[(shear SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
            (q, w)).1,
          (shear SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
            (q, w)).2] :=
  exists_referenceCone SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B

end NavierStokes.LeiRen.CompleteShear

end
