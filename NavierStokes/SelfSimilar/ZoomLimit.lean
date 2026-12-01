/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.SelfSimilar.BaseZoom
import Questions.NavierStokes

/-!
# The zoom limit of the flow of the construction, off the active annulus

## Motivation

To what does the velocity converge under a zoom into the singular point, and where? This is a
part of question `zoom` (Hou's fifth question) and of the thought experiment `zoom` of the site
(zoom into the singular point). This file states the positive half of the answer in one
theorem: at the length `√(1 - t)` and the speed `(1 - t)^(-(1/2 + h))` the velocity of the
forced Navier–Stokes blowup converges, as `t ↑ 1`, to a fixed columnar profile, with the rate
`(1 - t)^h`, uniformly on bounded sets in the core that the active annulus encloses and on
bounded sets at a positive distance outside the annulus. On the annulus itself nothing is
proved.

## The idea

Let `u` be the velocity of the construction, `Y = (y₀² + y₁²) / 2`, and `[X_a, X_b]` the active
annulus, where the waves are. (It is the active cone `X_a ≤ X ≤ X_b` of `BaseZoom.lean`, in the
similarity radius `X`; in the zoom variable `y` the cone becomes the annulus `X_a ≤ Y ≤ X_b` in
the limit.) Off the annulus the velocity is the base velocity near the singular point, and
beyond `K = e^(1/5) X_b` it is the heat swirl. Three results cover the complement of the
annulus:

* for `Y < X_a` and for `X_b < κ ≤ Y ≤ 2 X_b` the zoom `τ^(1/2 + h) • u (1 - τ, √τ • y)` is
  within `C τ^h` of the limit profile `V₀` of the base flow
  (`BaseZoom.exists_norm_zoom_fields_core`, `BaseZoom.exists_norm_zoom_fields_collar`);
* for `Y ≥ 2 X_b` it equals the heat profile `𝓗` at late times (`zoom_exterior`, since
  `K < 2 X_b`).

The limit `zoomLimit` is `V₀` for `Y ≤ 2 X_b` and `𝓗` beyond. The two agree where both
statements apply (`limitProfile_eq_heatProfile`), so the value `2 X_b` of the switch plays no
role. The limit does not depend on `y₂`, by its definition: it is a columnar vortex with an
axial jet, with the value `j e_z` on the axis (`zoomLimit_axis`).

## Main results

The named velocity is `StageWindow.velocity B N0 hN a` at viscosity one, for every budget `B`,
every threshold `N0` that is at least the geometric threshold and every strictly increasing
schedule `a` with `a₀ > 0`, or `NavierStokesR3.scheduleVelocity ν a` where a viscosity
appears. The zoom is `zoom (1/2 + h) (1/2) u τ y`, and `Y = (y₀² + y₁²) / 2`.

* **definition** `NavierStokes.SelfSimilar.zoomLimit`: the limit profile: `V₀` for
  `Y ≤ 2 X_b` and the heat profile beyond. Its values on the active annulus are not a limit of
  anything that is proved.
* **construction** `NavierStokes.SelfSimilar.zoomLimit_axis`: on the axis `zoomLimit` is
  `j e_z`, so with `j > 0` it is not zero.
* **family** `NavierStokes.SelfSimilar.exists_norm_zoom_sub_zoomLimit_le`: for the named
  velocity at viscosity one, every `κ > X_b` and every `R` there are `C, τ₀ > 0` with
  `‖zoom (1/2 + h) (1/2) u τ y - zoomLimit y‖ ≤ C τ^h` for `0 < τ ≤ τ₀`, `‖y‖ ≤ R` and
  `Y < X_a` or `κ ≤ Y`. Nothing is said for the active annulus `X_a ≤ Y ≤ X_b`, and the bound
  is not uniform as `κ` decreases to `X_b`.
* **family** `NavierStokes.SelfSimilar.tendsto_zoom_fields`: for the same field and every `y`
  with `Y < X_a` or `X_b < Y`, the zoom at `y` tends to `zoomLimit y` as `τ ↓ 0`.
* **family** `NavierStokes.SelfSimilar.tendsto_zoom_sub_zoomLimit_slope`: for the same field,
  at the axis points `(0, 0, s)`, `s ≠ 0`, the difference of the zoom and its limit, divided
  by `τ^h s`, tends to `4 e_z`. So the rate `τ^h` is attained there.
* **construction** `NavierStokes.SelfSimilar.limitProfile_eq_heatProfile`: for
  `K < Y ≤ 2 X_b` the limit profile of the base flow of the construction is the heat profile.
* **family** `NavierStokes.SelfSimilar.exists_norm_zoom_scheduleVelocity_sub_le`: for
  `NavierStokesR3.scheduleVelocity ν a` at every viscosity `ν > 0`, with the region taken at
  `y / √ν`: the limit is `√ν • zoomLimit (y / √ν)` and the bound `√ν C τ^h`, with `C` and `τ₀`
  chosen before `ν`.

## Relations

* `exists_norm_zoom_sub_zoomLimit_le` is `BaseZoom.exists_norm_zoom_fields_core`,
  `BaseZoom.exists_norm_zoom_fields_collar` and `zoom_exterior` of
  `NavierStokes/SelfSimilar/Zoom.lean` in one statement; `tendsto_zoom_fields` is its
  consequence at one point (`tendsto_of_norm_sub_le_rpow`); the viscosity version
  `exists_norm_zoom_scheduleVelocity_sub_le` is its corollary by `zoom_rescale`.
* `zoomLimit_axis` is `tendsto_zoom_fields`, `tendsto_zoom_axis` and the uniqueness of limits;
  `tendsto_zoom_sub_zoomLimit_slope` is `tendsto_zoom_axis_slope` and `zoomLimit_axis`.
* Supporting lemmas: `zoomLimit_zero` (the axial component of `zoomLimit` at the origin is
  `j`) and `swirlThreshold_lt` (`K = e^(1/5) X_b < 2 X_b`, so the heat form of the flow begins
  before the switch of `zoomLimit`).
* Extends the growth (3.6) of Theorem 3.1 of the paper
  (`NavierStokes.LocalPaper.AngularRayGrowth`: the swirl at one point of one ray, with the
  rate `τ^(2h)`) to all three components, with the bound `C τ^h`, on bounded sets in the core
  and on bounded sets at a positive distance outside the active annulus.
* By `zoom_eq_parabolic` the zoom is `τ^h` times the parabolic zoom
  `NavierStokesR3.ParabolicScaling.velocity` (defined in
  `NavierStokes/R3/Scaling/Parabolic/Definitions.lean`); the parabolic zoom is unbounded at the
  origin (`tendsto_norm_parabolic_origin`).
* The convergence does not make the flow self-similar: by `scheduleVelocity_not_selfSimilarOn`,
  `scheduleVelocity_not_discreteOn` and `scheduleVelocity_not_modulatedOn` of
  `NavierStokes/SelfSimilar/OriginGradient.lean` the velocity `scheduleVelocity ν a`, `ν > 0`, has
  on no cylinder a power-law form, a discrete form, or a modulated form whose invertible
  rescalings keep the line of `e_x`.

## What stays open

Nothing is proved for `X_a ≤ Y ≤ X_b`, the active annulus: there the velocity contains the
waves, and no estimate of the waves relative to `(1 - t)^(-(1/2 + h))` is available. So this is
not a statement on all bounded sets, and "the zoom of the flow converges" is proved off the
annulus only. Outside the annulus the bound is uniform only at a positive distance from it
(`Y ≥ κ > X_b`). The rate `τ^h` is shown to be attained on the axis only. Only the velocity is
treated: no derivative of the zoom, no pressure, no vorticity. No equation for the limit
profile is proved. The value of `zoomLimit` on the annulus is not determined by the theorems.
The constants `C` and `τ₀` are existential and depend on `κ`, `R`, the budget, the threshold
and the schedule; with `h ≤ 1/1000` the bound `C τ^h` gives a limit and an exponent, not a
usable size of the error.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.SelfSimilar

open ProblemStatement AxisymmetricFields CorrectionInitialization
open NavierStokesR3 (scheduleVelocity)
open NavierStokesR3.ViscosityScaling (scaledVelocity)

/-- **The limit of the zoom of the flow of the construction, off the active annulus.** With
`Y = (y₀² + y₁²) / 2` and `X_b` the right end of the active annulus: the limit profile
`BaseZoom.limitProfile` of the base flow of the construction for `Y ≤ 2 X_b`, and the heat
profile `heatProfile` beyond. The two agree for `e^(1/5) X_b < Y ≤ 2 X_b`
(`limitProfile_eq_heatProfile`). The value on the active annulus `X_a ≤ Y ≤ X_b` is not claimed
to be a limit of anything. -/
def zoomLimit (y : ℝ^3) : ℝ^3 :=
  if radialEnergy y ≤ 2 * NominalConeAssembly.activeRight SelectedPrimary.nominal then
    BaseZoom.limitProfile SelectedPrimary.certificate SelectedPrimary.modulation y
  else
    heatProfile (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
      SelectedPrimary.h y

/-- The limit profile at the origin has the axial component `j`, the axis amplitude of the
profile of the construction. With `j > 0` the limit is not zero. For the whole vector on the
axis see `zoomLimit_axis`. -/
theorem zoomLimit_zero : zoomLimit 0 2 = SelectedPrimary.nominal.axis.j := by
  have hR := LeadingStressWeights.activeRight_pos SelectedPrimary.nominal
  have h0 : radialEnergy (0 : ℝ^3) ≤
      2 * NominalConeAssembly.activeRight SelectedPrimary.nominal := by
    have : radialEnergy (0 : ℝ^3) = 0 := by simp [radialEnergy]
    rw [this]
    positivity
  rw [zoomLimit, ite_eq_left h0]
  exact BaseZoom.limitProfile_zero_apply_two _ _

/-- The heat form of the flow begins before twice the right end of the active annulus:
`AnalyticCore.swirlThreshold = e^(1/5) X_b < 2 X_b`. -/
theorem swirlThreshold_lt :
    AnalyticCore.swirlThreshold <
      2 * NominalConeAssembly.activeRight SelectedPrimary.nominal := by
  have hR := LeadingStressWeights.activeRight_pos SelectedPrimary.nominal
  have he : Real.exp (1 / 5) < 2 := by
    have h1 := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 5) (by norm_num) (by norm_num)
    norm_num at h1
    linarith
  rw [LeiRen.HeatExterior.swirlThreshold_eq, mul_comm]
  exact mul_lt_mul_of_pos_right he hR

section Fields

variable (B : ℕ) {N0 : ℕ} (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {a : ℕ → ℕ}

/-- **The zoom limit of the flow of the construction, off the active annulus.** Named field:
the compact velocity `u = StageWindow.velocity B N0 hN a`, for a strictly increasing schedule
`a` with `a₀ > 0`. Let `[X_a, X_b]` be the active annulus, `κ > X_b` and `R` real. There are
`C > 0` and `τ₀ > 0` such that for `0 < τ ≤ τ₀` and every `y` with `‖y‖ ≤ R` and
`(y₀² + y₁²) / 2 < X_a` or `κ ≤ (y₀² + y₁²) / 2`,

`‖τ^(1/2 + h) • u (1 - τ, √τ • y) - zoomLimit y‖ ≤ C τ^h`.

Nothing is claimed on the active annulus `X_a ≤ (y₀² + y₁²) / 2 ≤ X_b`, and no bound that is
uniform as `κ` decreases to `X_b`.

Why it matters: this is the sense in which the velocity is asymptotically self-similar off the
active annulus. Seen at the length `√(1 - t)` and the speed `(1 - t)^(-(1/2 + h))` it converges
to a fixed columnar profile at the rate `(1 - t)^h`, uniformly on bounded sets in the core
that the annulus encloses and on bounded sets at a positive distance outside it, and at every
point off the closed annulus (`tendsto_zoom_fields`). Only the velocity is treated.

Idea of the proof: off the annulus the velocity is the base velocity, whose zoom converges
(`BaseZoom.exists_norm_zoom_fields_core`, `exists_norm_zoom_fields_collar`); beyond `2 X_b` it
is the heat swirl, whose zoom does not move (`zoom_exterior`). `C` and `τ₀` are existential and
depend on `κ`, `R`, the budget, the threshold and the schedule. -/
@[answers zoom : family]
theorem exists_norm_zoom_sub_zoomLimit_le (hmono : StrictMono a) (ha0 : 0 < a 0) {κ : ℝ}
    (hκ : NominalConeAssembly.activeRight SelectedPrimary.nominal < κ) (R : ℝ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y : ℝ^3, ‖y‖ ≤ R →
      (radialEnergy y < NominalConeAssembly.activeLeft SelectedPrimary.nominal ∨
        κ ≤ radialEnergy y) →
      ‖zoom (1 / 2 + SelectedPrimary.h) (1 / 2) (StageWindow.velocity B N0 hN a) τ y -
        zoomLimit y‖ ≤ C * τ ^ SelectedPrimary.h := by
  obtain ⟨C₁, τ₁, hC₁, hτ₁, h1⟩ := BaseZoom.exists_norm_zoom_fields_core B hN hmono ha0 R
  obtain ⟨C₂, τ₂, hC₂, hτ₂, h2⟩ := BaseZoom.exists_norm_zoom_fields_collar B hN hmono ha0 hκ R
  obtain ⟨τ₃, hτ₃, h3⟩ := zoom_exterior B hN hmono ha0 swirlThreshold_lt R
  refine ⟨max C₁ C₂, min (min τ₁ τ₂) (τ₃ / 2), lt_max_of_lt_left hC₁,
    lt_min (lt_min hτ₁ hτ₂) (by positivity), fun τ hτ hτle y hy hY ↦ ?_⟩
  have hτ1 : τ ≤ τ₁ := hτle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ2 : τ ≤ τ₂ := hτle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ3 : τ < τ₃ := (hτle.trans (min_le_right _ _)).trans_lt (by linarith)
  have hpow : 0 ≤ τ ^ SelectedPrimary.h := Real.rpow_nonneg hτ.le _
  by_cases hle : radialEnergy y ≤ 2 * NominalConeAssembly.activeRight SelectedPrimary.nominal
  · -- the base velocity: the core and the collar
    rw [zoomLimit, ite_eq_left hle]
    rcases hY with hY | hY
    · exact (h1 τ hτ hτ1 y hy hY).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
    · exact (h2 τ hτ hτ2 y hy hY hle).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)
  · -- the heat swirl: the zoom is the heat profile
    rw [zoomLimit, ite_eq_right hle, h3 τ hτ hτ3 y hy (not_le.1 hle).le, sub_self, norm_zero]
    exact mul_nonneg (lt_max_of_lt_left hC₁).le hpow

/-- **The zoom converges at every point off the active annulus.** Named field: the compact
velocity `u = StageWindow.velocity B N0 hN a`, for a strictly increasing schedule `a` with
`a₀ > 0`. For every `y` with `(y₀² + y₁²) / 2 < X_a` or `X_b < (y₀² + y₁²) / 2`,

`τ^(1/2 + h) • u (1 - τ, √τ • y) → zoomLimit y` as `τ ↓ 0`.

Nothing is said for `y` in the active annulus.

Why it matters: the zoom has a limit at every point off the closed annulus, also at points
close to it, where the uniform bound is not available.
Idea of the proof: `exists_norm_zoom_sub_zoomLimit_le` at one point, with the distance of the
point to the annulus as `κ`, and `tendsto_of_norm_sub_le_rpow`. -/
theorem tendsto_zoom_fields (hmono : StrictMono a) (ha0 : 0 < a 0) {y : ℝ^3}
    (hy : radialEnergy y < NominalConeAssembly.activeLeft SelectedPrimary.nominal ∨
      NominalConeAssembly.activeRight SelectedPrimary.nominal < radialEnergy y) :
    Tendsto (fun τ : ℝ ↦ zoom (1 / 2 + SelectedPrimary.h) (1 / 2)
        (StageWindow.velocity B N0 hN a) τ y) (𝓝[>] 0) (𝓝 (zoomLimit y)) := by
  -- outside the annulus the point itself gives the distance `κ` to it
  obtain ⟨κ, hκ, hyκ⟩ : ∃ κ : ℝ, NominalConeAssembly.activeRight SelectedPrimary.nominal < κ ∧
      (radialEnergy y < NominalConeAssembly.activeLeft SelectedPrimary.nominal ∨
        κ ≤ radialEnergy y) := by
    rcases hy with hy | hy
    · exact ⟨_, lt_add_one _, Or.inl hy⟩
    · exact ⟨_, hy, Or.inr le_rfl⟩
  obtain ⟨C, τ₀, -, hτ₀, hb⟩ := exists_norm_zoom_sub_zoomLimit_le B hN hmono ha0 hκ ‖y‖
  exact tendsto_of_norm_sub_le_rpow (h := SelectedPrimary.h) SelectedPrimary.outgoing.data.h_pos
    hτ₀ fun τ hτ hτle ↦ hb τ hτ hτle y le_rfl hyκ

/-- **The two limit profiles agree where both apply.** For every `y` with
`e^(1/5) X_b < (y₀² + y₁²) / 2 ≤ 2 X_b`, the limit profile of the base flow of the construction
at `y` is the heat profile at `y`.

Why it matters: the definition of `zoomLimit` does not depend on where between `e^(1/5) X_b`
and `2 X_b` one switches from one profile to the other.
Idea of the proof: both are the limit of the zoom of the velocity of the construction
(`BaseZoom.exists_norm_zoom_fields_collar`, `zoom_exterior`), and limits are unique. -/
theorem limitProfile_eq_heatProfile {y : ℝ^3}
    (hK : AnalyticCore.swirlThreshold < radialEnergy y)
    (h2 : radialEnergy y ≤ 2 * NominalConeAssembly.activeRight SelectedPrimary.nominal) :
    BaseZoom.limitProfile SelectedPrimary.certificate SelectedPrimary.modulation y =
      heatProfile (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
        SelectedPrimary.h y := by
  -- any admissible schedule will do: the natural numbers shifted by one
  have hmono : StrictMono fun n : ℕ ↦ n + 1 := fun m n hmn ↦ Nat.add_lt_add_right hmn 1
  have ha0 : 0 < (fun n : ℕ ↦ n + 1) 0 := Nat.one_pos
  have hR := LeadingStressWeights.activeRight_pos SelectedPrimary.nominal
  have hXb : NominalConeAssembly.activeRight SelectedPrimary.nominal < radialEnergy y := by
    have h1 : NominalConeAssembly.activeRight SelectedPrimary.nominal ≤
        AnalyticCore.swirlThreshold := by
      rw [LeiRen.HeatExterior.swirlThreshold_eq]
      exact le_mul_of_one_le_right hR.le (Real.one_le_exp (by norm_num))
    exact h1.trans_lt hK
  have hlim := tendsto_zoom_fields SelectedCandidateConstruction.selectedBudget
    SelectedCandidateConstruction.selectedThreshold_geometry hmono ha0 (y := y) (Or.inr hXb)
  rw [zoomLimit, ite_eq_left h2] at hlim
  obtain ⟨τ₃, hτ₃, h3⟩ := zoom_exterior SelectedCandidateConstruction.selectedBudget
    SelectedCandidateConstruction.selectedThreshold_geometry hmono ha0 hK ‖y‖
  have hconst : Tendsto (fun τ : ℝ ↦ zoom (1 / 2 + SelectedPrimary.h) (1 / 2)
      (StageWindow.velocity SelectedCandidateConstruction.selectedBudget
        SelectedCandidateConstruction.selectedThreshold
        SelectedCandidateConstruction.selectedThreshold_geometry fun n : ℕ ↦ n + 1) τ y)
      (𝓝[>] 0)
      (𝓝 (heatProfile (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
        SelectedPrimary.h y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hτ₃)] with τ hτ hτlt
    exact (h3 τ hτ hτlt y le_rfl le_rfl).symm
  exact tendsto_nhds_unique hlim hconst

/-- **The limit profile on the axis.** For every real `s`, `zoomLimit (0, 0, s) = j e_z`, with
`j` the axis amplitude of the profile of the construction. Why it matters: with `j > 0` the
limit profile is not zero. Idea of the proof: the zoom at an axis point tends to `zoomLimit`
there (`tendsto_zoom_fields`: the axis lies in the core that the annulus encloses) and to
`j e_z` (`tendsto_zoom_axis`), and limits are unique. -/
theorem zoomLimit_axis (s : ℝ) :
    zoomLimit (s • (coordinateVector 2 : ℝ^3)) =
      SelectedPrimary.nominal.axis.j • (coordinateVector 2 : ℝ^3) := by
  -- any admissible schedule will do: the natural numbers shifted by one
  have hmono : StrictMono fun n : ℕ ↦ n + 1 := fun m n hmn ↦ Nat.add_lt_add_right hmn 1
  have ha0 : 0 < (fun n : ℕ ↦ n + 1) 0 := Nat.one_pos
  have hXa := NominalConeAssembly.activeLeft_pos SelectedPrimary.nominal
  have hre : radialEnergy (s • (coordinateVector 2 : ℝ^3)) = 0 := by
    simp [radialEnergy, coordinateVector]
  exact tendsto_nhds_unique
    (tendsto_zoom_fields SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold_geometry hmono ha0
      (y := s • (coordinateVector 2 : ℝ^3)) (Or.inl (hre ▸ hXa)))
    (tendsto_zoom_axis SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold_geometry hmono ha0 s)

/-- **The rate `τ^h` of the zoom limit is attained on the axis.** Named field: the compact
velocity `u = StageWindow.velocity B N0 hN a`, for a strictly increasing schedule `a` with
`a₀ > 0`. For every real `s ≠ 0`, as `τ ↓ 0`,

`(τ^h s)⁻¹ • (τ^(1/2 + h) • u (1 - τ, (0, 0, √τ s)) - zoomLimit (0, 0, s)) → 4 e_z`.

The statement is pointwise in `s`.

Why it matters: at the axis points other than the origin the distance of the zoom to its
limit is `4 |s| τ^h + o(τ^h)`, so the rate of `exists_norm_zoom_sub_zoomLimit_le` cannot be
improved there.
Idea of the proof: `tendsto_zoom_axis_slope` and `zoomLimit_axis`. -/
theorem tendsto_zoom_sub_zoomLimit_slope (hmono : StrictMono a) (ha0 : 0 < a 0) {s : ℝ}
    (hs : s ≠ 0) :
    Tendsto (fun τ : ℝ ↦ (τ ^ SelectedPrimary.h * s)⁻¹ •
        (zoom (1 / 2 + SelectedPrimary.h) (1 / 2) (StageWindow.velocity B N0 hN a) τ
            (s • coordinateVector 2) - zoomLimit (s • coordinateVector 2)))
      (𝓝[>] 0) (𝓝 ((4 : ℝ) • (coordinateVector 2 : ℝ^3))) := by
  rw [zoomLimit_axis]
  exact tendsto_zoom_axis_slope B hN hmono ha0 hs

end Fields

/-! ## Every viscosity -/

open SelectedCandidateConstruction in
/-- **The zoom limit at a viscosity `ν > 0`.** Named field:
`u = NavierStokesR3.scheduleVelocity ν a`, for a strictly increasing schedule `a` with
`a₀ > 0`. Let `κ > X_b` and `R` real. There are `C > 0` and `τ₀ > 0`, the same for all `ν`, such
that for every `ν > 0`, `0 < τ ≤ τ₀` and every `y` whose rescaled point `y' = y / √ν` has
`‖y'‖ ≤ R` and `(y'₀² + y'₁²) / 2 < X_a` or `κ ≤ (y'₀² + y'₁²) / 2`,

`‖τ^(1/2 + h) • u (1 - τ, √τ • y) - √ν • zoomLimit (y / √ν)‖ ≤ √ν C τ^h`.

Why it matters: the zoom limit holds at every viscosity, with constants that do not depend on
it. Idea of the proof: `exists_norm_zoom_sub_zoomLimit_le` carried through the rescaling
(10.22) by `zoom_rescale`. -/
@[answers zoom : family]
theorem exists_norm_zoom_scheduleVelocity_sub_le {a : ℕ → ℕ} (hmono : StrictMono a)
    (ha0 : 0 < a 0) {κ : ℝ}
    (hκ : NominalConeAssembly.activeRight SelectedPrimary.nominal < κ) (R : ℝ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ ∀ ν : ℝ, 0 < ν → ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y : ℝ^3,
      ‖(Real.sqrt ν)⁻¹ • y‖ ≤ R →
      (radialEnergy ((Real.sqrt ν)⁻¹ • y) <
          NominalConeAssembly.activeLeft SelectedPrimary.nominal ∨
        κ ≤ radialEnergy ((Real.sqrt ν)⁻¹ • y)) →
      ‖zoom (1 / 2 + SelectedPrimary.h) (1 / 2) (scheduleVelocity ν a) τ y -
        Real.sqrt ν • zoomLimit ((Real.sqrt ν)⁻¹ • y)‖ ≤
        Real.sqrt ν * C * τ ^ SelectedPrimary.h := by
  obtain ⟨C, τ₀, hC, hτ₀, hb⟩ := exists_norm_zoom_sub_zoomLimit_le selectedBudget
    selectedThreshold_geometry hmono ha0 hκ R
  refine ⟨C, τ₀, hC, hτ₀, fun ν hν τ hτ hτle y hy hY ↦ ?_⟩
  have hs : 0 ≤ Real.sqrt ν := Real.sqrt_nonneg ν
  have hz : zoom (1 / 2 + SelectedPrimary.h) (1 / 2) (scheduleVelocity ν a) τ y =
      Real.sqrt ν • zoom (1 / 2 + SelectedPrimary.h) (1 / 2)
        (StageWindow.velocity selectedBudget selectedThreshold selectedThreshold_geometry a) τ
        ((Real.sqrt ν)⁻¹ • y) :=
    zoom_rescale _ _ _ (Real.sqrt ν) (Real.sqrt ν)⁻¹ τ y
  rw [hz, ← smul_sub, norm_smul, Real.norm_of_nonneg hs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb τ hτ hτle _ hy hY) hs

end NavierStokes.SelfSimilar
