/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedNodes
public import NavierStokes.Unforced.Cert.HeldMetric
import PDE.Analysis.Complex.Definitions

/-!
# The closed set and the distance of the iteration, extended certificate

The contraction principle that finds the fixed point of the held problem asks four things of the set
`heldSet` and the distance `heldDist`. `Breakdown.Cert.extendedHeldMetricHolds_of` checks them for
every extended certificate: the set is closed, `c ‖x - y‖ ≤ heldDist x y` on it with `c > 0`, the
triangle inequality holds, and `heldDist` is lower semicontinuous in its second argument. The
statement carries the hypotheses `GraphClosedHolds` and `ReadingEnergyHolds`, which the proof does
not use. `Breakdown.extended_certificate_orbit_proved` passes it to the chain, where
`Breakdown.Cert.extendedHeldExistsUniqueHolds_of` consumes it.

## Motivation

The fixed point of the held problem is found by a contraction principle with two distances. It
asks four things of the set `heldSet` and the distance `heldDist`: the set is closed, the
distance dominates the norm, it satisfies the triangle inequality, and it is lower
semicontinuous in its second argument. This module checks the four for the data of an extended
certificate. It serves the fixed point argument that leads from an extended certificate to a
weak profile (question `unforced`); the chains certificate and cell reach it.

## The idea

For pairs `x = (u, κ)` the distance is
`heldDist x y = max (sizeZ (x - y)) ((2ε/M) · supGrad (u_x - u_y))`. Here `sizeZ (u, κ)` is the
square root of `‖Δu‖² + ∫ w |∇u|² + |κ|²` over one period, and `supGrad u` is the essential
supremum in time of the `L²` norm of `∇u`. The weight `w` lies between `w_* > 0` and `w_max`,
so `sizeZ` is a continuous norm with `√(min(1, w_*)) ‖(u, κ)‖ ≤ sizeZ (u, κ)`. The set is the
intersection of a closed subspace, a sublevel set of `sizeZ` and a ball of `L^∞` in time, which
is closed in `L²`. The last fact also gives the lower semicontinuity of the second term of the
distance.

## Main results

* **all** `Breakdown.Cert.extendedHeldMetricHolds_of`: the proposition `ExtendedHeldMetricHolds`.
  For every extended certificate `d`: the set `heldSet d.toCertificateData` is closed in
  `XX × ℝᵏ`; there is `c > 0` with `c ‖x - y‖ ≤ heldDist x y` on the set; `heldDist` satisfies
  the triangle inequality on the set; and if `uₙ → y` in the set and `heldDist x uₙ ≤ ε` for
  all large `n`, then `heldDist x y ≤ ε`. The statement carries the hypotheses
  `GraphClosedHolds` and `ReadingEnergyHolds`; the proof does not use them.

This is the only declaration of the module.

## Relations

The proof uses the lemmas of `NavierStokes.Unforced.Cert.HeldMetric`, among them
`Breakdown.Cert.Internal.HeldMetric.continuous_sizeZ`,
`Breakdown.Cert.Internal.HeldMetric.sizeZ_lower`,
`Breakdown.Cert.Internal.HeldMetric.sizeZ_add_le` and
`Breakdown.Cert.Internal.HeldMetric.isClosed_supGrad_le`.
`Breakdown.extended_certificate_orbit_proved` passes the theorem to the assembly, where
`Breakdown.Cert.extendedHeldExistsUniqueHolds_of` consumes it.

## What stays open

Nothing beyond the hypothesis on the data. Of `IsExtendedCertificate d` the proof uses the
bounds of the weight, `0 ≤ ε` and `0 < M`.
-/

@[expose] public section

open scoped ENNReal Topology NNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Internal.HeldMetric in
/-- The held set of an extended certificate is closed, and `heldDist` is a distance on it that fits
the contraction principle. This is `ExtendedHeldMetricHolds`: on the set there is `c > 0` with
`c ‖x - y‖ ≤ heldDist x y`, `heldDist` satisfies the triangle inequality, and it is lower
semicontinuous in its second argument. The proof takes `c = √(min 1 weight)` from
`HeldMetric.sizeZ_lower`, uses `HeldMetric.continuous_sizeZ`, `HeldMetric.sizeZ_add_le` and
`HeldMetric.isClosed_supGrad_le`, and does not use the hypotheses `GraphClosedHolds` and
`ReadingEnergyHolds`. -/
theorem extendedHeldMetricHolds_of (_h1 : GraphClosedHolds) (_h2 : ReadingEnergyHolds) :
    ExtendedHeldMetricHolds := by
  intro k d hd
  have hw : IsAdmissibleWeight d.weightFn d.weight :=
    ⟨hd.weight_pos, hd.weightFn_measurable, hd.weightFn_lower, d.weightMax, hd.weightFn_upper⟩
  have hwm : Measurable d.weightFn := hd.weightFn_measurable
  have hC : ∀ y, d.weightFn y ≤ d.weightMax := hd.weightFn_upper
  have hw0 : ∀ y, 0 ≤ d.weightFn y := fun y => hd.weight_pos.le.trans (hd.weightFn_lower y)
  have hS := continuous_sizeZ (k := k) hwm hC hw0
  have hc0 : 0 ≤ 2 * d.sizeBound / d.supBound :=
    div_nonneg (mul_nonneg zero_le_two hd.sizeBound_nonneg) hd.supBound_pos.le
  refine ⟨?_, ⟨Real.sqrt (min 1 d.weight), Real.sqrt_pos.2 (lt_min one_pos hd.weight_pos),
    fun x _ y _ => (sizeZ_lower hw hC (x.1 - y.1) (x.2 - y.2)).trans (le_max_left _ _)⟩, ?_, ?_⟩
  · have c1 : IsClosed {x : XX × (Fin k → ℝ) | gradCLM x.1 ∈ invariantHH d.symmetries} :=
      (isClosed_invariant d.symmetries).preimage (gradCLM.continuous.comp continuous_fst)
    have c2 : IsClosed {x : XX × (Fin k → ℝ) | sizeZ d.weightFn x.1 x.2 ≤ 2 * d.sizeBound} :=
      isClosed_le hS continuous_const
    have c3 : IsClosed {x : XX × (Fin k → ℝ) | supGrad x.1 ≤ ENNReal.ofReal d.supBound} :=
      (isClosed_supGrad_le _).preimage continuous_fst
    exact c1.inter (c2.inter c3)
  · intro x hx y hy z hz
    have e1 : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := (sub_add_sub_cancel x.1 y.1 z.1).symm
    have e2 : x.2 - z.2 = (x.2 - y.2) + (y.2 - z.2) := (sub_add_sub_cancel x.2 y.2 z.2).symm
    have hsz : sizeZ d.weightFn (x.1 - z.1) (x.2 - z.2) ≤
        sizeZ d.weightFn (x.1 - y.1) (x.2 - y.2) + sizeZ d.weightFn (y.1 - z.1) (y.2 - z.2) :=
      (congrArg₂ (sizeZ d.weightFn) e1 e2).trans_le (sizeZ_add_le hwm hC hw0 _ _ _ _)
    have hxy := supGrad_sub_ne_top hx.2.2 hy.2.2
    have hyz := supGrad_sub_ne_top hy.2.2 hz.2.2
    have hsup : (supGrad (x.1 - z.1)).toReal ≤
        (supGrad (x.1 - y.1)).toReal + (supGrad (y.1 - z.1)).toReal :=
      (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hxy, hyz⟩)
        ((congrArg supGrad e1).trans_le (supGrad_add_le _ _))).trans_eq
        (ENNReal.toReal_add hxy hyz)
    refine max_le ?_ ?_
    · exact hsz.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · calc 2 * d.sizeBound / d.supBound * (supGrad (x.1 - z.1)).toReal
          ≤ 2 * d.sizeBound / d.supBound * ((supGrad (x.1 - y.1)).toReal +
            (supGrad (y.1 - z.1)).toReal) := mul_le_mul_of_nonneg_left hsup hc0
        _ = 2 * d.sizeBound / d.supBound * (supGrad (x.1 - y.1)).toReal +
            2 * d.sizeBound / d.supBound * (supGrad (y.1 - z.1)).toReal := mul_add _ _ _
        _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)
  · intro x hx y hy u hu hlim ε hev
    have hT : Tendsto (fun n => x - u n) atTop (𝓝 (x - y)) := tendsto_const_nhds.sub hlim
    have hε : 0 ≤ ε := by
      obtain ⟨n, hn⟩ := hev.exists
      exact (Real.sqrt_nonneg _).trans ((le_max_left _ _).trans hn)
    refine max_le ?_ ?_
    · exact le_of_tendsto ((hS.tendsto (x - y)).comp hT)
        (hev.mono fun n hn => (le_max_left _ _).trans hn)
    · exact sup_part_le hc0 hε (fun n => x.1 - (u n).1) (x.1 - y.1)
        (tendsto_const_nhds.sub ((continuous_fst.tendsto y).comp hlim))
        (fun n => supGrad_sub_ne_top hx.2.2 (hu n).2.2)
        (hev.mono fun n hn => (le_max_right _ _).trans hn)

end Breakdown.Cert
