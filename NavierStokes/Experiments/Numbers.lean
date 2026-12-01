/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Constants.Propagate
import NavierStokes.Experiments.BandCut
import NavierStokes.Experiments.Cycles
import NavierStokes.Quantitative.ForceThreshold
import NavierStokes.Robustness.FirstBand

/-!
# The numbers of the forced blowup in the web of constants

## Motivation

The forced Navier–Stokes blowup of level 7 (`NavierStokesR3.breakdown`) carries numbers that
depend on each other. The exponent `h` of the selected profile fixes the number of correction
cycles after which the bound for the stage residual has a positive exponent, the Lebesgue class
of the residual of the base flow, and the mixed norms in which its force diverges. The radius of
the slots fixes the common bound `M` of the prepared geometry, which fixes the first pulse band
and the time at which the waves start. A better value of one of these numbers gives better values
of the others. This module registers them in the web of constants of `Constants.Web`, so that
`propagate_constants` proves the best values in Lean and the site shows what depends on what.

## The idea

Each number is a registered constant whose meaning is a statement of this library about the
selected construction: a bound for `SelectedPrimary.h`, a lower bound for every number of cycles
with a positive exponent, a class `L^p` or a divergence for every pair of exponents, a bound for
every budget and threshold. Each link is a theorem of the library with its input as a real
variable:
`StageResidual.lt_of_exponent_pos`, `StageResidual.stage_residual_tendsto_zero`,
`ForceThreshold.selected_memLp_residual_iff`,
`BandCut.selected_lintegral_rpow_residual_eq_top`, `FirstBand.scale_lower_of_le` and the bound
`length_bound` of the prepared geometry. The propagation at the end of the module proves the
values that follow from the proved values of the inputs.

## Main results

The constants: `forced.h` (upper bounds of `h`, proved `1/1000`), `forced.hlow` (lower bounds
of `h`, proved `0`), `forced.cycles` (proved `15013`, `StageResidual.selected_le_of_exponent_pos`
in the form of the web, `cycles_gt`), `forced.enough`, `forced.threshold`, `forced.line`,
`forced.radius` (upper bounds of the slot radius, proved `9 / (17,503,776 (16 - 8 √2))`),
`forced.M`, `forced.band` and `forced.start`.

The derivations, each for every value of its input:
* `cycles_lt`: if `h ≤ h₀`, every `J` with a positive exponent has `J > 15 / h₀ + 13`.
* `enough_lt`: if `0 < h₁ ≤ h`, the stage residual tends to zero at the singular point after
  every `J > 15 / h₁ + 13` cycles.
* `threshold_lt`: if `h ≤ h₀`, the residual of the base flow is in `L^p` near the singular point
  for every `0 < p < (5/2 - h₀) / (3/2 + h₀)`.
* `line_le`: if `h₁ ≤ h`, the force diverges in `L^a_t L^b_x` near the singular point for every
  `a > 0`, `b ≥ 1` with `2 / a + 3 / b ≤ 3 + 2 h₁`.
* `M_ge`: a slot radius at most `r` gives `M ≥ 1 / (2 r)`.
* `band_ge`: `1 ≤ M₀ ≤ M` gives a first band at least `√(4 √M₀ (512 F³ + 256 F⁴))` with
  `F = BasePhaseGeometry.frequencyBound M₀`.
* `start_le`: a first band at least `b` gives `qbig ≤ 2^(-b)`.

`propagate_constants` at the end of the module proves, in the namespace
`NavierStokes.Experiments.Numbers.certified`: `forced.threshold` at `2499/1501`, `forced.line`
at `3`, `forced.M` at `455709981/100` and `forced.band` at `571094148 × 10⁶¹`, the last two
rounded outward to nine digits, and `forced.start` at the same `571094148 × 10⁶¹` as the band.
The command stands under `#guard_msgs`, so the build checks this list.

## Relations

The constants are those of `NavierStokes.StageResidual`, `NavierStokes.ForceThreshold`,
`NavierStokes.Experiments.BandCut`, `NavierStokes.SlotRadius` and `NavierStokes.FirstBand`.
The proved `forced.cycles` is `StageResidual.selected_le_of_exponent_pos`. The certified
`forced.band` is above `FirstBand.firstBand_lower` (`5 × 10⁶⁹`) because that theorem rounds its
bound, about `5.7087 × 10⁶⁹` for `M ≥ 4,557,000`, down to a round number; the exact radius
bound of `SlotRadius.radius_lt` adds only about `1.3 × 10⁶⁶`. No module of the library imports
this one; `scripts/ConstantsWeb.lean` reads its record.

## What stays open

No positive lower bound of `h` is evaluated, so `forced.enough` has no value and `forced.line`
stays at the critical line `3`; `#constants_whatif forced.hlow := v` shows what a value `v > 0`
would give. `forced.cycles` is a necessary count, for the exponent of an upper bound; the count
that suffices is `forced.enough`, which needs a positive lower bound of `h`. The counts for the
derivatives (`Cycles.jet_count_le`) are not registered, because their order is a natural number.
`forced.start` bounds `qbig`; `NavierStokesR3.RefinedProperties` keeps the rest until the fixed
time `1 - 2^(-5 × 10⁶⁹)`. No upper bound of the first band is proved.
-/

noncomputable section

namespace NavierStokes.Experiments.Numbers

open Set Filter MeasureTheory
open scoped Topology ENNReal
open ProblemStatement CorrectionInitialization StageResidual
open NavierStokesR3.ResidualLine (selectedBaseVelocity)

/-- The residual of the base flow, at viscosity one, is in `L^p` of a small cylinder
`(T₀, 1) × B(0, ρ₀)` at the singular point, for every budget `B`. -/
def InLp (p : ℝ) : Prop :=
  ∀ B : ℕ, ∃ T₀ : ℝ, T₀ < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    MemLp (fun z : SpaceTime ↦ navierStokesResidual
        (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B)
        (AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B) z.1 z.2) (ENNReal.ofReal p)
      (volume.restrict (Ioo T₀ 1 ×ˢ Metric.closedBall (0 : Space) ρ₀))

/-- Every field `(u, p)` that is the base velocity of a budget `B` near the singular point, with
a pressure whose space slices are `C¹` there, has a force whose quantity `L^a` in time of `L^b`
in space over `(T₀, 1)` is infinite, for every `T₀ < 1` (viscosity one, lower integrals). -/
def Diverges (a b : ℝ) : Prop :=
  ∀ (B : ℕ) (U : Set SpaceTime) (u : VelocityField) (p : PressureField),
    U ∈ 𝓝 ((1 : ℝ), (0 : Space)) → (∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] selectedBaseVelocity B) →
    (∀ z ∈ U, z.1 < 1 → ContDiffAt ℝ 1 (fun y : Space ↦ p (z.1, y)) z.2) → ∀ T₀ : ℝ, T₀ < 1 →
    ∫⁻ t in Ioo T₀ 1, ((∫⁻ x in {x : Space | (t, x) ∈ U},
      ‖navierStokesResidual u p t x‖ₑ ^ b) ^ (1 / b)) ^ a = ∞

/-! ## The exponent and the cycles -/

register_constant forced.h "the exponent h of the selected profile: the speed at the origin grows \
  like (1 - t)^(-(1/2 + h))" upper := SelectedPrimary.h
register_constant forced.hlow "a lower bound for the exponent h of the selected profile" lower
  := SelectedPrimary.h
register_constant forced.cycles "a lower bound for every number of correction cycles after which \
  the bound for the stage residual has a positive exponent: a necessary count (forced.enough is a \
  count that suffices)" lower
  := fun v ↦ ∀ J : ℕ, 0 < exponent SelectedPrimary.h J → v < J
register_constant forced.enough "a number of correction cycles above which the residual of the \
  stage field tends to zero at the singular point" upper
  mono (fun _ _ hv hvw B N0 hN J hJ ↦ hv B N0 hN J (hvw.trans_lt hJ))
  := fun v ↦ ∀ (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ),
    v < J → Tendsto (stageResidual B N0 hN J) GlobalBaseError.originPast (𝓝 0)

constant_source forced.h "OpenAI, Theorem 3.1: 0 < h < 1/100" printed := 1 / 100
constant_source forced.cycles "OpenAI, (9.18): the class of the residual after j cycles"

/-- The exponent `h` of the selected profile is at most `1/1000`. -/
@[bounds forced.h] theorem h_le : SelectedPrimary.h ≤ 1 / 1000 :=
  SelectedPrimary.nominal.axis.small.h_le

/-- The exponent `h` of the selected profile is not negative. -/
@[bounds forced.hlow] theorem zero_le_h : 0 ≤ SelectedPrimary.h :=
  SelectedPrimary.outgoing.data.h_pos.le

/-- At least `15014` cycles are needed for a positive exponent: the existing
`StageResidual.selected_le_of_exponent_pos`, in the form of the web. -/
@[bounds forced.cycles] theorem cycles_gt : forced.cycles.holds 15013 := fun J hJ ↦ by
  exact_mod_cast (selected_le_of_exponent_pos hJ : 15013 < J)

/-- **The cycles from an upper bound of `h`.** If `SelectedPrimary.h ≤ h₀`, every number of
cycles `J` after which the exponent of the bound for the stage residual is positive has
`J > 15 / h₀ + 13`. This is `StageResidual.lt_of_exponent_pos` for the selected profile. -/
@[derives forced.cycles] theorem cycles_lt (h₀ : ℝ) (hh : SelectedPrimary.h ≤ h₀) :
    ∀ J : ℕ, 0 < exponent SelectedPrimary.h J → 15 / h₀ + 13 < J := fun _ hJ ↦
  lt_of_exponent_pos SelectedPrimary.outgoing.data.h_pos hh hJ

/-- **Enough cycles from a lower bound of `h`.** If `0 < h₁ ≤ SelectedPrimary.h`, then above the
geometric threshold the residual of the uncut stage-`J` field tends to zero at the singular point
for every `J > 15 / h₁ + 13`. This is `StageResidual.stage_residual_tendsto_zero`, with
`15 / h ≤ 15 / h₁`. -/
@[derives forced.enough] theorem enough_lt (h₁ : ℝ) (hh : h₁ ≤ SelectedPrimary.h)
    (hpos : 0 < h₁) :
    ∀ (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ),
      15 / h₁ + 13 < J → Tendsto (stageResidual B N0 hN J) GlobalBaseError.originPast (𝓝 0) := by
  intro B N0 hN J hJ
  refine stage_residual_tendsto_zero hN (lt_of_le_of_lt ?_ hJ)
  have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 15) hpos hh
  linarith

/-! ## The norms of the force -/

register_constant forced.threshold "the Lebesgue exponent below which the residual of the base \
  flow is p-integrable near the singular point" lower
  mono (fun _ _ hv hwv p hp hpw ↦ hv p hp (hpw.trans_le hwv))
  := fun v ↦ ∀ p : ℝ, 0 < p → p < v → InLp p
register_constant forced.line "the line 2/a + 3/b = s of mixed norms of the force, at and below \
  which the force of the base flow diverges near the singular point" lower
  mono (fun _ _ hv hwv a b ha hb hs ↦ hv a b ha hb (hs.trans hwv))
  := fun s ↦ ∀ a b : ℝ, 0 < a → 1 ≤ b → 2 / a + 3 / b ≤ s → Diverges a b

/-- **The Lebesgue class of the base residual from an upper bound of `h`.** If
`SelectedPrimary.h ≤ h₀`, the residual of the base flow is in `L^p` of a small cylinder at the
singular point for every `0 < p < (5/2 - h₀) / (3/2 + h₀)` and every budget. This is
`ForceThreshold.selected_memLp_residual_iff`, because `(5/2 - x) / (3/2 + x)` decreases. -/
@[derives forced.threshold] theorem threshold_lt (h₀ : ℝ) (hh : SelectedPrimary.h ≤ h₀) :
    ∀ p : ℝ, 0 < p → p < (5 / 2 - h₀) / (3 / 2 + h₀) → InLp p := by
  intro p hp hlt B
  obtain ⟨T₀, hT₀, ρ₀, hρ₀, H⟩ := ForceThreshold.selected_memLp_residual_iff B
  refine ⟨T₀, hT₀, ρ₀, hρ₀, (H T₀ le_rfl hT₀ ρ₀ hρ₀ le_rfl p hp).2 (hlt.trans_le ?_)⟩
  have h0 := SelectedPrimary.outgoing.data.h_pos
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **The divergent mixed norms from a lower bound of `h`.** If `h₁ ≤ SelectedPrimary.h`, then
for all `a > 0` and `b ≥ 1` with `2 / a + 3 / b ≤ 3 + 2 h₁` the force of every field that is the
base velocity near the singular point diverges in `L^a_t L^b_x` there (`Diverges a b`). This is
`BandCut.selected_lintegral_rpow_residual_eq_top`, whose condition
`a ((3/2 + h) - (3/2 - h) / b) ≥ 1` holds because `2 / a + 3 / b ≤ 3 + 2 h + 2 h / b`. -/
@[derives forced.line] theorem line_le (h₁ : ℝ) (hh : h₁ ≤ SelectedPrimary.h) :
    ∀ a b : ℝ, 0 < a → 1 ≤ b → 2 / a + 3 / b ≤ 3 + 2 * h₁ → Diverges a b := by
  intro a b ha hb hs B U u p hU hu hp T₀ hT₀
  refine BandCut.selected_lintegral_rpow_residual_eq_top B hU hu hp ha hb ?_ hT₀
  have h0 := SelectedPrimary.outgoing.data.h_pos
  have hhb : 0 ≤ SelectedPrimary.h / b := div_nonneg h0.le (zero_le_one.trans hb)
  have e : 2 * (3 / 2 + SelectedPrimary.h - (3 / 2 - SelectedPrimary.h) / b) =
      3 + 2 * SelectedPrimary.h - 3 / b + 2 * (SelectedPrimary.h / b) := by ring
  have key : 2 / a ≤ 2 * (3 / 2 + SelectedPrimary.h - (3 / 2 - SelectedPrimary.h) / b) := by
    rw [e]
    linarith
  have := (div_le_iff₀ ha).1 key
  linarith

/-! ## The depth of the waves -/

register_constant forced.radius "the radius of the slots of the pulses of the selected \
  construction" upper := SelectedPrimary.slots.radius
register_constant forced.M "the common bound M of the prepared geometry of the selected \
  construction, for every budget and threshold" lower
  mono (fun _ _ hv hwv B N0 ↦ hwv.trans (hv B N0))
  := fun v ↦ ∀ B N0 : ℕ, v ≤ (SelectedPrimary.choice B N0).prepared.M
register_constant forced.band "the first pulse band of the selected construction, for every \
  budget and threshold" lower
  mono (fun _ _ hv hwv B N0 ↦ hwv.trans (hv B N0))
  := fun v ↦ ∀ B N0 : ℕ, v ≤ (SelectedCandidateConstruction.firstBand B N0 : ℝ)
register_constant forced.start "the binary digits of the start of the waves: the stages of the \
  construction live where the similarity scale is below q_big, and q_big ≤ 2^(-v)" lower
  mono (fun _ _ hv hwv B N0 ↦
    (hv B N0).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hwv)))
  := fun v ↦ ∀ B N0 : ℕ, SelectedCandidateConstruction.qbig B N0 ≤ (2 : ℝ) ^ (-v)

constant_source forced.radius "OpenAI, Lemma 6.1: the slots of the pulses"

/-- The slot radius of the selected construction is at most `9 / (17,503,776 (16 - 8 √2))`
(`SlotRadius.radius_lt`). -/
@[bounds forced.radius] theorem radius_le :
    SelectedPrimary.slots.radius ≤ 9 / (17503776 * (16 - 8 * Real.sqrt 2)) :=
  (SlotRadius.radius_lt SelectedPrimary.outgoing.data.h_pos.le SelectedPrimary.slots).le

/-- **`M` from an upper bound of the slot radius.** If the slot radius is at most `r`, the common
bound of the prepared geometry is at least `1 / (2 r)` for every budget and threshold. This is the
bound `length_bound` of the prepared geometry. -/
@[derives forced.M] theorem M_ge (r : ℝ) (hr : SelectedPrimary.slots.radius ≤ r) :
    ∀ B N0 : ℕ, 1 / (2 * r) ≤ (SelectedPrimary.choice B N0).prepared.M := fun B N0 ↦
  (one_div_le_one_div_of_le (by linarith [SelectedPrimary.slots.radius_pos]) (by linarith)).trans
    (SelectedPrimary.choice B N0).prepared.length_bound

/-- **The first band from a lower bound of `M`.** If `1 ≤ M₀` and `M₀ ≤ M` for every budget and
threshold, the first pulse band is at least `√(4 √M₀ (512 F³ + 256 F⁴))` with
`F = M₀ + M₀ (M₀ + M₀⁴) + (M₀ + M₀⁴) + M₀² + 4 = BasePhaseGeometry.frequencyBound M₀`, for
every budget and threshold. This is `FirstBand.scale_lower_of_le` at the threshold of the
prepared geometry, with `s₀ = √M₀`. -/
@[derives forced.band] theorem band_ge (M₀ : ℝ)
    (hM : ∀ B N0 : ℕ, M₀ ≤ (SelectedPrimary.choice B N0).prepared.M) (h1 : 1 ≤ M₀) :
    ∀ B N0 : ℕ, Real.sqrt (4 * Real.sqrt M₀ *
      (512 * (M₀ + M₀ * (M₀ + M₀ ^ 4) + (M₀ + M₀ ^ 4) + M₀ ^ 2 + 4) ^ 3 +
        256 * (M₀ + M₀ * (M₀ + M₀ ^ 4) + (M₀ + M₀ ^ 4) + M₀ ^ 2 + 4) ^ 4)) ≤
      (SelectedCandidateConstruction.firstBand B N0 : ℝ) := by
  intro B N0
  have hS := FirstBand.scale_lower_of_le ((SelectedPrimary.choice B N0).prepared.large _ le_rfl)
    h1 (Real.sq_sqrt (zero_le_one.trans h1)).le (hM B N0)
  have hN : ((SelectedPrimary.choice B N0).prepared.N : ℝ) ≤
      SelectedCandidateConstruction.firstBand B N0 := Nat.cast_le.2 (le_max_right _ _)
  refine (Real.sqrt_le_sqrt hS).trans ?_
  rw [Real.sqrt_sq (Nat.cast_nonneg _)]
  exact hN

/-- **The start of the waves from a lower bound of the first band.** If the first band is at
least `b` for every budget and threshold, then `qbig ≤ 2^(-b)`, because `qbig = 2^(-firstBand)`.
`FirstBand.qbig_le` is the case `b = 5 × 10⁶⁹`. -/
@[derives forced.start] theorem start_le (b : ℝ)
    (hb : ∀ B N0 : ℕ, b ≤ (SelectedCandidateConstruction.firstBand B N0 : ℝ)) :
    ∀ B N0 : ℕ, SelectedCandidateConstruction.qbig B N0 ≤ (2 : ℝ) ^ (-b) := fun B N0 ↦
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (hb B N0))

/--
info: forced.threshold: NavierStokes.Experiments.Numbers.certified.forced.threshold : ∀ (p : ℝ),
  0 < p → p < 2499 / 1501 → InLp p
forced.line: NavierStokes.Experiments.Numbers.certified.forced.line : ∀ (a b : ℝ),
  0 < a → 1 ≤ b → 2 / a + 3 / b ≤ 3 → Diverges a b
forced.M: NavierStokes.Experiments.Numbers.certified.forced.M : ∀ (B N0 : ℕ),
  455709981 / 100 ≤ (SelectedPrimary.choice B N0).prepared.M
forced.band: NavierStokes.Experiments.Numbers.certified.forced.band : ∀ (B N0 : ℕ),
  5710941480000000000000000000000000000000000000000000000000000000000000 ≤
    ↑(SelectedCandidateConstruction.firstBand B N0)
forced.start: NavierStokes.Experiments.Numbers.certified.forced.start : ∀ (B N0 : ℕ),
  SelectedCandidateConstruction.qbig B N0 ≤
    2 ^ (-5710941480000000000000000000000000000000000000000000000000000000000000)
-/
#guard_msgs in
propagate_constants

end NavierStokes.Experiments.Numbers
