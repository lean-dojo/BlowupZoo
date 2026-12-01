/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Experiments.CircleMean
import NavierStokes.Quantitative.ForceThreshold
import Questions.NavierStokes

/-!
# The residual of the base velocity with every `C¹` pressure: divergent moments above a threshold

## Motivation

Question `truncation` (Hou's fourth question), thought experiment `truncate`: can another
pressure give the base velocity `u_B` of Proposition 5.5, the flow of the construction without
its waves and corrections, a force in a Lebesgue class? `NavierStokes.ForceClass` proves that
the Navier-Stokes residual of the base flow `(u_B, p_B)`, at viscosity one, has infinite `a`-th
moment near the singular point for `a ≥ (5/2 - h) / (3/2 + h)`. This module removes the
pressure from that statement: for every pressure `p` whose space slices are `C¹` near the
singular point, the residual of `(u_B, p)` has infinite `a`-th moment for the same exponents.
So no such pressure gives the base velocity a force in these Lebesgue classes.

## The idea

The curl does not see the pressure. `NavierStokes.Experiments.CircleMean` proves the part of
the argument that holds for every velocity field. On a horizontal circle about the vertical
axis the mean of the angular component of the residual does not depend on the pressure
(`integral_angular_residual_eq`). Let the space slices of two pressures be `C¹` on a
measurable set that is invariant under the rotations about the axis, and let the angular
component of the residual with the first pressure, times a fixed sign, be at least `L` on the
set. Then by Jensen's inequality on each circle and the average over the rotations the
integral over the set of the `a`-th power of the norm of the residual with the second pressure
is at least `(max L 0) ^ a` times the volume of the set, for `a ≥ 1` (`lintegral_residual_ge`).

This module proves such a lower bound for the base flow `(u_B, p_B)`, whose pressure has `C¹`
space slices before time one, and integrates the result in time. The angular component of the
residual of `(u_B, p_B)` is `-q ^ (-(3/2 + h))` times the angular weighted divergence of the
normalized stress, plus an error. There is one fixed sign `s = ±1` such that `s` times the
angular component is at least `c q ^ (-(3/2 + h))` throughout a region that is invariant under
the rotations about the axis (`exists_region_angular_ge`, from
`BaseForce.exists_angularDivergence_ne_zero` as in `ForceClass.exists_region_residual_ge`), and
so on rings that contain boxes of the form of `ForceClass.exists_box_residual_ge`
(`exists_ring_angular_ge`). This gives a lower bound for the integral over a ring, for every
pressure with `C¹` slices (`exists_slice_ge`). The rings have volume at least
`V (1 - t) ^ (3/2 - h)`, so the time integral diverges. The argument is elementary once the
lower bound for `(u_B, p_B)` is known for the angular component on a region.

## Main results

`frame θ` is the rotation by `θ` about the vertical axis, `angular x V` is the component of `V`
along the angular unit vector at `x` (zero on the axis), and `ring lo hi w` is the set
`lo ≤ r² / 2 ≤ hi`, `|z| ≤ w`. `R(u, p)` is the Navier-Stokes residual.

`angular` and `ring` are defined in `NavierStokes.Experiments.CircleMean`, in the namespace of
this module. An integral over a circle is an integral over the angle `θ` of the points
`frame θ x`. In each statement `A_t` is the ring with `(X₀ - δ) τ ≤ r² / 2 ≤ (X₀ + δ) τ` and
`|z| ≤ c₂ τ ^ D`, where `τ = 1 - t`, `D = 1/2 - h`, and `X₀`, `δ`, `c₂` are constants of the
statement: a radius of the active annulus, `0 < δ < X₀` and `c₂ > 0`.

* **family** `NavierStokes.Experiments.Circulation.exists_ring_angular_ge`,
  `exists_region_angular_ge`: on a full true cone there are `c₁, c > 0` and a sign `s = ±1`
  such that for `t` close to one `s` times the angular component of `R(u_B, p_B)` is at least
  `c (1 - t) ^ (-(3/2 + h))` on `A_t`, and `A_t` contains the box with half-widths `c₁ √τ`,
  `c₁ √τ`, `c₂ τ ^ D` around `(√(2 X₀ τ), 0, 0)`. The second statement, from which the first
  follows, is the bound `c q ^ (-(3/2 + h))`, with constants of its own, at the points with
  `t < 1`, similarity scale `q ≤ q₀`, radial similarity variable within `δ` of `X₀` and axial
  similarity variable at most `η₀` in absolute value. Viscosity one.
* **family** `NavierStokes.Experiments.Circulation.exists_circle_ge`: on a full true cone, for
  every pressure `p` whose space slice is `C¹` on the circle through a point of `A_t`, `t`
  close to one, the integral over the circle of the angular component of `R(u_B, p)` is at
  least `2π c (1 - t) ^ (-(3/2 + h))` in absolute value, and for `a ≥ 1` the integral over
  the circle of `‖R(u_B, p)‖ ^ a` is at least `2π (c (1 - t) ^ (-(3/2 + h))) ^ a`. Viscosity
  one.
* **family** `NavierStokes.Experiments.Circulation.exists_slice_ge`: on a full true cone, for
  every pressure `p` with `C¹` space slices on the ring `A_t`, `t` close to one, and `a ≥ 1`,
  the integral of `‖R(u_B, p)‖ ^ a` over `A_t` is at least
  `(c (1 - t) ^ (-(3/2 + h))) ^ a V (1 - t) ^ (3/2 - h)`. Viscosity one.
* **family** `NavierStokes.Experiments.Circulation.lintegral_residual_eq_top`,
  `lintegral_slice_residual_eq_top`, `lintegral_slice_residual_eq_top_of_eventuallyEq`: on a full
  true cone, for every pressure with `C¹` space slices near the singular point the iterated
  lower integral of `‖R(u_B, p)‖ ^ a`, over `ℝ³` or over the slices of a neighbourhood, is
  infinite for `a ≥ (5/2 - h) / (3/2 + h)`; the same for every velocity that agrees with `u_B`
  near the points with `t < 1` of a neighbourhood of the singular point. Viscosity one.
* **family** `NavierStokes.Experiments.Circulation.lintegral_rpow_slice_residual_eq_top`: the
  norms `L^a` in time of `L^b` in space, `b ≥ 1`, `a ((3/2 + h) - (3/2 - h) / b) ≥ 1`, in
  particular on the line `2/a + 3/b = 3`.
* **one example** `NavierStokes.Experiments.Circulation.selected_lintegral_residual_zero_pressure`,
  `selected_lintegral_eLpNorm_zero_pressure`: the profile `SelectedPrimary` of the construction
  with the pressure zero, for `a = 5/3` and for `a = 4/3`, `b = 2`.

## Relations

Earlier results used: `NavierStokes.BaseForce.exists_angularDivergence_ne_zero`,
`NavierStokes.ForceClass.exists_error_le` and `NavierStokes.AnnularSlowBase.residual_identity`
in `exists_region_angular_ge`, `NavierStokes.ForceClass.divergence_line` in
`angular_stressForce`, and `NavierStokes.ForceThreshold.continuousOn_residual` in
`exists_circle_ge`.

From `NavierStokes.Experiments.CircleMean`, whose declarations are in the namespace of this
module: `angular` and `ring` in the statements; `angular_add` and `abs_angular_le` in
`exists_region_angular_ge`; `ring_subset_box` in `exists_ring_angular_ge`;
`integral_angular_residual_eq`, `continuous_angular_frame`, `frame_mem_ring` and
`lintegral_circle_residual_ge` in `exists_circle_ge`; `lintegral_residual_ge`,
`measurableSet_ring` and `frame_mem_ring` in `exists_slice_ge`; and `exists_ring_subset` in
`lintegral_slice_residual_eq_top` and `lintegral_rpow_slice_residual_eq_top`.

Generalized: `NavierStokes.ForceClass.lintegral_residual_eq_top` is the case `p = p_B` of
`lintegral_residual_eq_top`; the earlier theorem keeps its own proof.

Corollaries: `exists_circle_ge` and `exists_slice_ge` follow from `exists_ring_angular_ge`;
`lintegral_residual_five_thirds_eq_top` and `selected_lintegral_residual_eq_top` are the cases
`a = 5/3` and `SelectedPrimary` of `lintegral_residual_eq_top`;
`lintegral_eLpNorm_residual_eq_top` follows from `lintegral_rpow_slice_residual_eq_top`, and
`lintegral_eLpNorm_residual_critical_eq_top` is its case on the line `2/a + 3/b = 3`.

Used later: `NavierStokes.Experiments.BandCut` applies
`lintegral_slice_residual_eq_top_of_eventuallyEq` and `lintegral_rpow_slice_residual_eq_top`.

## What stays open

* Nothing about the flow of Theorem 1.1. Its velocity contains the waves and the corrections,
  and all derivatives of its force vanish at the singular point
  (`NavierStokesR3.breakdown_refined`). These are statements about the base velocity alone.
* Nothing for a pressure whose space slices are not `C¹` near the rings, for instance a
  pressure that is only weakly differentiable. Nothing is assumed about its dependence on time.
* These are lower bounds, for the stated exponents only. For `(u_B, p_B)` the other direction
  is in `NavierStokes.ForceThreshold`; for another pressure no upper bound is proved.
* The constants, the radius `X₀` and the sign `s` are not computed; the base flow is at
  viscosity one. The integrals are iterated lower integrals. The functional `eLpNorm` is `∞`
  by convention for a slice that is not almost everywhere strongly measurable.

## References

* OpenAI, *Finite time blowup for Navier-Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Sections 2 and 2.2: the residual of the background alone becomes unbounded as `t ↑ 1`;
  Section 3.3: the scale `q^(-3/2-h)` of the radial stress divergence; Proposition 5.5: the
  residual identity (5.41) and the comparison (5.43).
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace NavierStokes.Experiments.Circulation

open ProblemStatement SlowBorelBase AnnularSlowBase CorrectionInitialization AxisymmetricFields
open CylindricalResidual (frame frame_apply frame_inverse frame_inverse' connection
  connection_apply)
open AxisymmetricResidual (pack pack_zero pack_one pack_two)

open BaseForce (divergencePair leadingDivergenceAt physTheta physAxial
  continuousAt_leadingDivergenceAt exists_leadingDivergenceAt_sub_le)
open CriticalNorms (box widths boxAt abs_sub_le_of_mem_boxAt)
open NavierStokesR3.ProblemStatement (residual_at_viscosity_one)

open NavierStokes.ForceClass (radial_window scale_window rpow_neg_scale_ge)
open NavierStokes.CriticalNorms (lintegral_Ioo_eq_top)

/-! ### The divergence of a time integral -/

/-- If `Φ t ≥ (c (1 - t) ^ (-α)) ^ a V (1 - t) ^ β` for `T < t < 1`, with `c, V > 0`, `a ≥ 0`
and `a α - β ≥ 1`, then the lower integral of `Φ` over `(T₀, 1)` is infinite. -/
private theorem lintegral_eq_top_of_slice {Φ : ℝ → ℝ≥0∞} {α β c V T a : ℝ} (hc : 0 < c)
    (hV : 0 < V) (hT : T < 1) (ha : 0 ≤ a) (hcrit : 1 ≤ a * α - β)
    (hΦ : ∀ t : ℝ, T < t → t < 1 →
      ENNReal.ofReal (c * (1 - t) ^ (-α)) ^ a * ENNReal.ofReal (V * (1 - t) ^ β) ≤ Φ t)
    {T₀ : ℝ} (hT₀ : T₀ < 1) : ∫⁻ t in Ioo T₀ 1, Φ t = ∞ := by
  have hM : 0 < c ^ a * V := mul_pos (Real.rpow_pos_of_pos hc _) hV
  refine lintegral_Ioo_eq_top hT hM (fun t hTt ht0 ht ↦ ?_) hT₀
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hτ1 : 1 - t ≤ 1 := by linarith
  have h0 : 0 ≤ c * (1 - t) ^ (-α) := mul_nonneg hc.le (Real.rpow_nonneg hτ.le _)
  have hid : (c * (1 - t) ^ (-α)) ^ a * (V * (1 - t) ^ β) =
      c ^ a * V * (1 - t) ^ (β - a * α) := by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le,
      show β - a * α = -α * a + β by ring, Real.rpow_add hτ]
    ring
  calc ENNReal.ofReal (c ^ a * V * (1 - t)⁻¹)
      ≤ ENNReal.ofReal (c ^ a * V * (1 - t) ^ (β - a * α)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.rpow_neg_one (1 - t)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (by linarith)) hM.le
    _ = ENNReal.ofReal (c * (1 - t) ^ (-α)) ^ a * ENNReal.ofReal (V * (1 - t) ^ β) := by
        rw [ENNReal.ofReal_rpow_of_nonneg h0 ha, ← ENNReal.ofReal_mul (Real.rpow_nonneg h0 _),
          hid]
    _ ≤ Φ t := hΦ t hTt ht

/-- The `L^b` functional `eLpNorm` is at least the `b`-th root of the lower integral of the
`b`-th power, for `0 < b < ∞`. For a function that is not almost everywhere strongly measurable
`eLpNorm` is `∞` by convention. -/
private theorem lintegral_rpow_le_eLpNorm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {b : ℝ≥0∞} (hb0 : b ≠ 0) (hb : b ≠ ∞) (f : α → E) :
    (∫⁻ x, ‖f x‖ₑ ^ b.toReal ∂μ) ^ (1 / b.toReal) ≤ eLpNorm f b μ := by
  by_cases hmeas : AEStronglyMeasurable f μ
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hb0 hb hmeas]
  · rw [eLpNorm_of_not_aestronglyMeasurable hmeas]
    exact le_top

/-- From a lower bound `l ^ b v` for a lower integral `I` to the lower bound
`l ^ a v ^ (a / b)` for `(I ^ (1 / b)) ^ a`, for `v, a ≥ 0` and `b > 0`. -/
private theorem rpow_mul_le_rpow_rpow {I : ℝ≥0∞} {l v a b : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a)
    (hb : 0 < b) (h : ENNReal.ofReal l ^ b * ENNReal.ofReal v ≤ I) :
    ENNReal.ofReal l ^ a * ENNReal.ofReal (v ^ (a / b)) ≤ (I ^ (1 / b)) ^ a := by
  have hb' : 0 ≤ 1 / b := one_div_nonneg.2 hb.le
  calc ENNReal.ofReal l ^ a * ENNReal.ofReal (v ^ (a / b))
      = (ENNReal.ofReal l * ENNReal.ofReal v ^ (1 / b)) ^ a := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul, one_div_mul_eq_div,
          ENNReal.ofReal_rpow_of_nonneg hv (div_nonneg ha hb.le)]
    _ = ((ENNReal.ofReal l ^ b * ENNReal.ofReal v) ^ (1 / b)) ^ a := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hb', ← ENNReal.rpow_mul, mul_one_div_cancel hb.ne',
          ENNReal.rpow_one]
    _ ≤ (I ^ (1 / b)) ^ a := ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow h hb') ha

/-! ### The angular component of the residual of the base flow on a region -/

/-- Off the axis the angular component of the tangential stress force is minus the angular
weighted radial divergence of the stress. -/
private theorem angular_stressForce_eq (theta axial : Chart → ℝ) {z : SpaceTime}
    (hs : 0 < radialEnergy z.2) :
    angular z.2 (BaseResidual.stressForce theta axial z) =
      -LeadingStress.radialDivergence 2 theta (profilePoint z.1 z.2) := by
  have hρ : 0 < Real.sqrt (2 * radialEnergy z.2) := Real.sqrt_pos.2 (mul_pos two_pos hs)
  have hρ2 : Real.sqrt (2 * radialEnergy z.2) ^ 2 = z.2 0 ^ 2 + z.2 1 ^ 2 := by
    rw [Real.sq_sqrt (mul_pos two_pos hs).le]
    unfold radialEnergy
    ring
  have he : BaseResidual.stressForce theta axial z =
      pack
        (z.2 1 / Real.sqrt (2 * radialEnergy z.2) *
          LeadingStress.radialDivergence 2 theta (profilePoint z.1 z.2))
        (-z.2 0 / Real.sqrt (2 * radialEnergy z.2) *
          LeadingStress.radialDivergence 2 theta (profilePoint z.1 z.2))
        (-LeadingStress.radialDivergence 1 axial (profilePoint z.1 z.2)) := rfl
  rw [angular, he, pack_zero, pack_one]
  generalize LeadingStress.radialDivergence 2 theta (profilePoint z.1 z.2) = a
  generalize Real.sqrt (2 * radialEnergy z.2) = ρ at hρ hρ2
  rw [div_eq_iff hρ.ne']
  have h1 : -z.2 1 * (z.2 1 / ρ * a) + z.2 0 * (-z.2 0 / ρ * a) =
      -((z.2 0 ^ 2 + z.2 1 ^ 2) / ρ * a) := by ring
  rw [h1, ← hρ2, pow_two, mul_div_assoc, div_self hρ.ne', mul_one]
  ring

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- The space slices of the base pressure are `C¹` before time one. -/
private theorem pressure_slice_contDiffAt (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (x : ℝ^3) :
    ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ AnnularSlowBase.pressure H v upper B (t, y)) x := by
  have hmem : ((t, x) : SpaceTime) ∈ BaseResidual.past := ⟨ht, mem_univ _⟩
  have hd : ContDiffAt ℝ 1 (AnnularSlowBase.pressure H v upper B) (t, x) :=
    ((pressure_smooth H v upper B).contDiffAt
      (BaseResidual.past_isOpen.mem_nhds hmem)).of_le (by simp)
  exact hd.comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- The residual of the base flow `(u_B, p_B)` is continuous in space before time one
(`ForceThreshold.continuousOn_residual` at a fixed time). -/
private theorem continuous_residual (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) :
    Continuous fun y : ℝ^3 ↦ navierStokesResidual (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) t y := by
  have hpair : Continuous fun y : ℝ^3 ↦ ((t, y) : SpaceTime) :=
    continuous_const.prodMk continuous_id
  have h : Continuous ((fun z : SpaceTime ↦ navierStokesResidual
      (AnnularSlowBase.velocity H v upper B) (AnnularSlowBase.pressure H v upper B) z.1 z.2) ∘
        fun y : ℝ^3 ↦ ((t, y) : SpaceTime)) :=
    (ForceThreshold.continuousOn_residual H v upper B).comp_continuous hpair
      fun _ ↦ ⟨ht, mem_univ _⟩
  simpa only [Function.comp_def] using h

/-- **The angular component of the stress force off the axis.** At a point `(t, x)` with
`t < 1` off the axis the angular component of the stress force of the base flow is minus
`q ^ (-(3/2 + h))` times the angular weighted radial divergence of the normalized stress
`T̂ (q, ·)` at `(X, η)`, where `q`, `X = r² / (2 q)` and `η` are the similarity scale and the
radial and axial similarity variables of the point. -/
theorem angular_stressForce (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) {x : ℝ^3}
    (hs : 0 < radialEnergy x) :
    angular x (AnnularSlowBase.stressForce H v upper B (t, x)) =
      -(PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h)) *
        (divergencePair (radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x))
          (normalizedStress H v upper B (PhysicalWaveSum.physicalQ F.data.h (t, x),
            (radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x),
              SimilarityProfile.eta F.data.h (profilePoint t x))))
          (fderiv ℝ (normalizedStress H v upper B) (PhysicalWaveSum.physicalQ F.data.h (t, x),
            (radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x),
              SimilarityProfile.eta F.data.h (profilePoint t x))) (0, (1, 0)))).1) := by
  have hq : 0 < ForceClass.lineQ F.data.h t (x 2) :=
    ForceClass.lineQ_pos F.data.h_pos F.data.h_lt_half ht (x 2)
  have ha : angular x (BaseResidual.stressForce (physTheta H v upper B)
      (physAxial H v upper B) (t, x)) =
      -LeadingStress.radialDivergence 2 (physTheta H v upper B) (profilePoint t x) :=
    angular_stressForce_eq (physTheta H v upper B) (physAxial H v upper B) (z := (t, x)) hs
  have hmul : ForceClass.lineQ F.data.h t (x 2) *
      (radialEnergy x / ForceClass.lineQ F.data.h t (x 2)) = radialEnergy x := by
    field_simp
  have hpt : profilePoint t x =
      (t, (ForceClass.lineQ F.data.h t (x 2) *
        (radialEnergy x / ForceClass.lineQ F.data.h t (x 2)), x 2)) := by
    rw [hmul]
    rfl
  have hd := congrArg Prod.fst (ForceClass.divergence_line H v upper B ht (x 2)
    (radialEnergy x / ForceClass.lineQ F.data.h t (x 2)))
  simp only [Prod.smul_fst, smul_eq_mul] at hd
  rw [hpt, hd] at ha
  exact ha

/-- **The angular component of the residual of the base flow on a region.** On a full true cone
there are a radius `X₀` and `δ, η₀, q₀, c > 0`, with `[X₀ - δ, X₀ + δ]` inside the active
annulus, and a sign `s = ±1` (stated as `|s| = 1`) such that at every point `(t, x)` with
`t < 1`, similarity scale `q ≤ q₀`, radial similarity variable `X = r² / (2 q)` within `δ` of
`X₀` and axial similarity variable `|η| ≤ η₀` the angular component of the Navier-Stokes
residual of the base flow `(u_B, p_B)`, times `s`, is at least `c q ^ (-(3/2 + h))`. So the
angular component has one sign on the region. This is a statement about the base flow alone,
with its pressure `p_B` and at viscosity one. The constants and the sign are not computed. -/
theorem exists_region_angular_ge (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) :
    ∃ X₀ ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ δ η₀ q₀ c s : ℝ, 0 < δ ∧ NominalConeAssembly.activeLeft W < X₀ - δ ∧
        X₀ + δ < NominalConeAssembly.activeRight W ∧ 0 < η₀ ∧ 0 < q₀ ∧ 0 < c ∧
        |s| = 1 ∧ ∀ t : ℝ, t < 1 →
        ∀ x : ℝ^3, PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ q₀ →
        |radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x) - X₀| ≤ δ →
        |SimilarityProfile.eta F.data.h (profilePoint t x)| ≤ η₀ →
        c * PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h)) ≤
          s * angular x (navierStokesResidual (AnnularSlowBase.velocity H v upper B)
            (AnnularSlowBase.pressure H v upper B) t x) := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  -- a radius `X₀` where the leading angular divergence `L₀` is not zero, and the sign of `-L₀`
  obtain ⟨X₀, hX₀, hL⟩ := BaseForce.exists_angularDivergence_ne_zero H v hcone
  have hXa := NominalConeAssembly.activeLeft_pos W
  have hX₀pos : 0 < X₀ := hXa.trans hX₀.1
  obtain ⟨L₀, hL₀def⟩ : ∃ L₀ : ℝ, L₀ = (leadingDivergenceAt H v (X₀, 0)).1 := ⟨_, rfl⟩
  have hL₀ : L₀ ≠ 0 := by
    rw [hL₀def]
    exact hL
  have hc₀ : 0 < |L₀| := abs_pos.2 hL₀
  obtain ⟨s, hs, hsL⟩ : ∃ s : ℝ, |s| = 1 ∧ s * L₀ = -|L₀| := by
    rcases lt_or_gt_of_ne hL₀ with h | h
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_neg h, neg_neg]⟩
    · exact ⟨-1, by rw [abs_neg, abs_one], by rw [abs_of_pos h, neg_one_mul]⟩
  -- the window around `(X₀, 0)`, the comparison with the leading part, the error, small `q`
  obtain ⟨ε, hε, hcont⟩ := Metric.continuousAt_iff.1
    (continuousAt_leadingDivergenceAt H v (w := (X₀, 0)) hX₀pos) (|L₀| / 2) (half_pos hc₀)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ε / 2)
      (min ((X₀ - NominalConeAssembly.activeLeft W) / 2)
        ((NominalConeAssembly.activeRight W - X₀) / 2)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (half_pos hε) (lt_min (half_pos (sub_pos.2 hX₀.1)) (half_pos (sub_pos.2 hX₀.2)))
  have hδε : δ ≤ ε / 2 := hδdef.le.trans (min_le_left _ _)
  have hδa : δ ≤ (X₀ - NominalConeAssembly.activeLeft W) / 2 :=
    hδdef.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδb : δ ≤ (NominalConeAssembly.activeRight W - X₀) / 2 :=
    hδdef.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1 : NominalConeAssembly.activeLeft W < X₀ - δ := by linarith [hX₀.1]
  have h2 : X₀ + δ < NominalConeAssembly.activeRight W := by linarith [hX₀.2]
  have hX₁pos : 0 < X₀ - δ := hXa.trans h1
  have hη₀ : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
  obtain ⟨K, hK, hcomp⟩ := exists_leadingDivergenceAt_sub_le H v upper B
  obtain ⟨CE, -, q₁, hq₁, herr⟩ := ForceClass.exists_error_le H v upper B
    (Real.sqrt (2 * (X₀ + δ) + 1)) (Xmax := X₀ + δ) (h2.le.trans (le_max_right _ _))
  have hr : -(3 / 2 + F.data.h) < 0 := by linarith
  have e1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), K * q ^ F.data.h ≤ |L₀| / 4 := by
    have hz : Tendsto (fun q : ℝ ↦ q ^ F.data.h) (𝓝 0) (𝓝 (0 ^ F.data.h)) :=
      (Real.continuousAt_rpow_const 0 F.data.h (Or.inr hh.le)).tendsto
    rw [Real.zero_rpow hh.ne'] at hz
    have ht := (hz.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul K
    rw [mul_zero] at ht
    exact ht.eventually_le_const (div_pos hc₀ (by norm_num))
  have e2 : ∀ᶠ q in 𝓝[>] (0 : ℝ), CE ≤ |L₀| / 8 * q ^ (-(3 / 2 + F.data.h)) :=
    ((tendsto_rpow_neg_nhdsGT_zero hr).const_mul_atTop
      (div_pos hc₀ (by norm_num))).eventually_ge_atTop CE
  have e3 : ∀ᶠ q in 𝓝[>] (0 : ℝ), q < q₁ ∧ q ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT hq₁, Ioc_mem_nhdsGT zero_lt_one] with q hq hq'
    exact ⟨hq.2, hq'.2⟩
  obtain ⟨q₀, hq₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (e1.and (e2.and e3))
  refine ⟨X₀, hX₀, δ, min (ε / 2) (1 / 2), q₀, |L₀| / 8, s, hδ, h1, h2, hη₀, hq₀,
    div_pos hc₀ (by norm_num), hs, fun t ht x hq hX hη ↦ ?_⟩
  -- a point of the region: its similarity variables lie in the window, and it stays bounded
  have hqpos : 0 < PhysicalWaveSum.physicalQ F.data.h (t, x) :=
    PhysicalWaveSum.physicalQ_pos hh hh1 (w := (t, x)) ht
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hsub ⟨hqpos, hq⟩
  have hang := angular_stressForce H v upper B ht (x := x)
  generalize hqdef : PhysicalWaveSum.physicalQ F.data.h (t, x) = q at *
  generalize hηdef : SimilarityProfile.eta F.data.h (profilePoint t x) = η at *
  obtain ⟨hXlo, hXhi⟩ := abs_le.1 hX
  have hXI : radialEnergy x / q ∈ Icc (X₀ - δ) (X₀ + δ) := ⟨by linarith, by linarith⟩
  have hXpos : 0 < radialEnergy x / q := hX₁pos.trans_le hXI.1
  have hηabs : |η| ≤ 1 / 2 := hη.trans (min_le_right _ _)
  have hηI : η ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hηabs.trans (by norm_num))
  have hs' : 0 < radialEnergy x := by
    have h := mul_pos hXpos hqpos
    rwa [div_mul_cancel₀ _ hqpos.ne'] at h
  have hdist : dist ((radialEnergy x / q, η) : Inner) (X₀, 0) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (by linarith [half_lt_self hε])
      (by linarith [hη.trans (min_le_left _ _), half_lt_self hε])
  have hlead : |(leadingDivergenceAt H v (radialEnergy x / q, η)).1 - L₀| ≤ |L₀| / 2 := by
    have h := hcont hdist
    rw [dist_eq_norm] at h
    have h' := (norm_fst_le _).trans h.le
    rwa [Prod.fst_sub, ← hL₀def, Real.norm_eq_abs] at h'
  have hdiv : |(divergencePair (radialEnergy x / q)
      (normalizedStress H v upper B (q, (radialEnergy x / q, η)))
      (fderiv ℝ (normalizedStress H v upper B) (q, (radialEnergy x / q, η)) (0, (1, 0)))).1 -
      (leadingDivergenceAt H v (radialEnergy x / q, η)).1| ≤ |L₀| / 4 := by
    have h := (norm_fst_le _).trans (hcomp q hqpos hq4 (radialEnergy x / q, η)
      ⟨h1.le.trans hXI.1, hXI.2.trans h2.le⟩ hηI)
    rw [Prod.fst_sub, Real.norm_eq_abs] at h
    linarith
  have ht0 : 0 ≤ t := by
    have h := LocalScaleGeometry.time_dist_le hh hh1 (w := (t, x)) ht
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 ht), hqdef] at h
    linarith
  have hx2 : x 2 ^ 2 ≤ 1 := by
    have hD : 0 ≤ (1 - 2 * F.data.h) / 2 := by linarith
    have hqD : 0 < q ^ ((1 - 2 * F.data.h) / 2) := Real.rpow_pos_of_pos hqpos _
    have hqD1 : q ^ ((1 - 2 * F.data.h) / 2) ≤ 1 := Real.rpow_le_one hqpos.le hq4 hD
    have he : η = x 2 / q ^ ((1 - 2 * F.data.h) / 2) := by
      rw [← hηdef, ← hqdef]
      rfl
    have hx : x 2 = η * q ^ ((1 - 2 * F.data.h) / 2) := by
      rw [he, div_mul_cancel₀ _ hqD.ne']
    have habs : |x 2| ≤ 1 := by
      rw [hx, abs_mul, abs_of_pos hqD]
      calc |η| * q ^ ((1 - 2 * F.data.h) / 2) ≤ 1 / 2 * 1 :=
            mul_le_mul hηabs hqD1 hqD.le (by norm_num)
        _ ≤ 1 := by norm_num
    have h := pow_le_pow_left₀ (abs_nonneg (x 2)) habs 2
    rwa [sq_abs, one_pow] at h
  have hnorm : ‖x‖ ≤ Real.sqrt (2 * (X₀ + δ) + 1) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    refine Real.sqrt_le_sqrt ?_
    have hrad : radialEnergy x ≤ X₀ + δ := by
      have h := (div_le_iff₀ hqpos).1 hXI.2
      linarith [mul_le_mul_of_nonneg_left hq4 (show 0 ≤ X₀ + δ by linarith)]
    have he : x 0 ^ 2 + x 1 ^ 2 = 2 * radialEnergy x := by
      unfold radialEnergy
      ring
    linarith
  have hE : ‖AnnularSlowBase.error H v upper B (t, x)‖ ≤ CE := by
    refine herr t x ht ht0 hnorm ?_ ?_
    · rw [hqdef]
      exact ⟨hXpos.le, hXI.2⟩
    · rw [hqdef]
      exact hq3
  have hEa : |angular x (AnnularSlowBase.error H v upper B (t, x))| ≤ CE :=
    (abs_angular_le _ _).trans hE
  -- the residual is the stress force plus the error; `s` times its angular part is large
  have hid : navierStokesResidual (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) t x =
      AnnularSlowBase.stressForce H v upper B (t, x) +
        AnnularSlowBase.error H v upper B (t, x) := residual_identity H v upper B (t, x)
  rw [hid, angular_add, hang hs']
  generalize (divergencePair (radialEnergy x / q)
      (normalizedStress H v upper B (q, (radialEnergy x / q, η)))
      (fderiv ℝ (normalizedStress H v upper B) (q, (radialEnergy x / q, η)) (0, (1, 0)))).1 =
      d at hdiv ⊢
  generalize (leadingDivergenceAt H v (radialEnergy x / q, η)).1 = l at hlead hdiv
  generalize angular x (AnnularSlowBase.error H v upper B (t, x)) = e at hEa ⊢
  have hpow : 0 < q ^ (-(3 / 2 + F.data.h)) := Real.rpow_pos_of_pos hqpos _
  generalize q ^ (-(3 / 2 + F.data.h)) = E at hq2 hpow ⊢
  have hsd : s * d ≤ -(|L₀| / 4) := by
    have h3 : s * (d - L₀) ≤ |d - L₀| := by
      have h := le_abs_self (s * (d - L₀))
      rwa [abs_mul, hs, one_mul] at h
    have h4 : |d - L₀| ≤ |d - l| + |l - L₀| := by
      have h := abs_add_le (d - l) (l - L₀)
      rwa [sub_add_sub_cancel] at h
    have h5 : s * d = s * L₀ + s * (d - L₀) := by ring
    linarith
  have hse : -CE ≤ s * e := by
    have h := neg_abs_le (s * e)
    rw [abs_mul, hs, one_mul] at h
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsd hpow.le
  have hgoal : s * (-(E * d) + e) = -(E * (s * d)) + s * e := by ring
  rw [hgoal]
  linarith

/-- **The angular component of the residual of the base flow on rings.** On a full true cone
there are a radius `X₀` of the active annulus, `0 < δ < X₀`, `c₁, c₂, c > 0`, `T < 1` and a sign
`s = ±1` (stated as `|s| = 1`) such that for `T < t < 1`, with `τ = 1 - t` and `D = 1/2 - h`:
the ring with `(X₀ - δ) τ ≤ r² / 2 ≤ (X₀ + δ) τ` and `|z| ≤ c₂ τ ^ D` contains the box with
half-widths `c₁ √τ`, `c₁ √τ`, `c₂ τ ^ D` around `(√(2 X₀ τ), 0, 0)`, and at every point of the
ring the angular component of the Navier-Stokes residual of the base flow `(u_B, p_B)`, times
`s`, is at least `c τ ^ (-(3/2 + h))`. The constants and the sign are not computed. -/
theorem exists_ring_angular_ge (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) :
    ∃ X₀ ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ δ c₁ c₂ c T s : ℝ, 0 < δ ∧ δ < X₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c ∧ T < 1 ∧
        |s| = 1 ∧ ∀ t : ℝ, T < t → t < 1 →
          boxAt (pack (Real.sqrt (2 * X₀) * Real.sqrt (1 - t)) 0 0)
              (widths c₁ c₂ (CoordinateAlgebra.D F.data.h) (1 - t)) ⊆
            ring ((X₀ - δ) * (1 - t)) ((X₀ + δ) * (1 - t))
              (c₂ * (1 - t) ^ CoordinateAlgebra.D F.data.h) ∧
          ∀ x ∈ ring ((X₀ - δ) * (1 - t)) ((X₀ + δ) * (1 - t))
              (c₂ * (1 - t) ^ CoordinateAlgebra.D F.data.h),
            c * (1 - t) ^ (-(3 / 2 + F.data.h)) ≤
              s * angular x (navierStokesResidual (AnnularSlowBase.velocity H v upper B)
                (AnnularSlowBase.pressure H v upper B) t x) := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  obtain ⟨X₀, hX₀, δ, η₀, q₀, c, s, hδ, hδa, -, hη₀, hq₀, hc, hs, hreg⟩ :=
    exists_region_angular_ge H v hcone upper B
  have hδX : δ < X₀ := by linarith [NominalConeAssembly.activeLeft_pos W]
  have hX₀pos : 0 < X₀ := hδ.trans hδX
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = Real.sqrt (2 * X₀) := ⟨_, rfl⟩
  have ha : 0 < a := by
    rw [hadef]
    exact Real.sqrt_pos.2 (mul_pos two_pos hX₀pos)
  have ha2 : a ^ 2 = 2 * X₀ := by
    rw [hadef, Real.sq_sqrt (mul_pos two_pos hX₀pos).le]
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ, c₁ = min (min a 1) (δ / (2 * (a + 1))) := ⟨_, rfl⟩
  have ha1 : 0 < 2 * (a + 1) := by linarith
  have hc₁ : 0 < c₁ := by
    rw [hc₁def]
    exact lt_min (lt_min ha one_pos) (div_pos hδ ha1)
  have hc₁a : c₁ ≤ a := hc₁def.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc₁1 : c₁ ≤ 1 := hc₁def.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc₁δ : c₁ * (a + 1) ≤ δ / 2 := by
    have h := hc₁def.le.trans (min_le_right _ _)
    rw [le_div_iff₀ ha1] at h
    linarith
  obtain ⟨c₂, hc₂def⟩ : ∃ c₂ : ℝ, c₂ = min (min η₀ (1 / 2)) (δ / (2 * X₀)) := ⟨_, rfl⟩
  have hX2 : 0 < 2 * X₀ := by linarith
  have hc₂ : 0 < c₂ := by
    rw [hc₂def]
    exact lt_min (lt_min hη₀ (by norm_num)) (div_pos hδ hX2)
  have hc₂η : c₂ ≤ η₀ := hc₂def.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc₂h : c₂ ≤ 1 / 2 := hc₂def.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc₂δ : c₂ * X₀ ≤ δ / 2 := by
    have h := hc₂def.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hX2] at h
    linarith
  refine ⟨X₀, hX₀, δ / 2, c₁, c₂, c / 4, 1 - q₀ / 2, s, half_pos hδ, by linarith, hc₁, hc₂,
    div_pos hc (by norm_num), by linarith, hs, fun t hT ht ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · -- the box lies in the ring
    have hτ : 0 < 1 - t := sub_pos.2 ht
    have hsτ : 0 ≤ Real.sqrt (1 - t) := Real.sqrt_nonneg _
    have hsτ2 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt hτ.le
    have hx0 : |x 0 - a * Real.sqrt (1 - t)| ≤ c₁ * Real.sqrt (1 - t) := by
      have h := abs_sub_le_of_mem_boxAt hx 0
      rwa [pack_zero, ← hadef] at h
    have hx1 : |x 1| ≤ c₁ * Real.sqrt (1 - t) := by
      have h := abs_sub_le_of_mem_boxAt hx 1
      rwa [pack_one, sub_zero] at h
    have hx2 : |x 2| ≤ c₂ * (1 - t) ^ CoordinateAlgebra.D F.data.h := by
      have h := abs_sub_le_of_mem_boxAt hx 2
      rwa [pack_two, sub_zero] at h
    have hrad := radial_window ha2 hc₁.le hc₁a hc₁1 hc₁δ hsτ hx0 hx1
    rw [hsτ2] at hrad
    exact ⟨hrad.1, hrad.2, hx2⟩
  · -- the points of the ring lie in the region
    have hτ : 0 < 1 - t := sub_pos.2 ht
    have hκ : 0 ≤ X₀ + δ / 2 := by linarith
    have hbox := ring_subset_box hκ hx
    obtain ⟨hlo, hhi, -⟩ := hx
    obtain ⟨hqτ, hqle, -, hη⟩ := CriticalNorms.box_similarity hh hh1
      (mul_nonneg zero_le_two hκ) (hc₂h.trans_lt (by norm_num)) ht hbox
    have hq2 : PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ 2 * (1 - t) :=
      hqle.trans (CriticalNorms.div_one_sub_sq_le hτ.le (by nlinarith))
    have hqpos : 0 < PhysicalWaveSum.physicalQ F.data.h (t, x) := hτ.trans_le hqτ
    have hid : 1 - t = PhysicalWaveSum.physicalQ F.data.h (t, x) *
        (1 - SimilarityProfile.eta F.data.h (profilePoint t x) ^ 2) :=
      SimilarityCoordinates.tau_coordinate_identity (a := 2 * F.data.h) (by linarith)
        (by linarith) (p := (1 - t, x 2)) hτ
    obtain ⟨hlower, hupper⟩ := scale_window hδ.le hδX.le hc₂.le (hc₂h.trans (by norm_num)) hc₂δ
      hqpos.le hη hid hlo hhi
    have hX : |radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x) - X₀| ≤ δ := by
      have h1 : X₀ - δ ≤ radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x) :=
        (le_div_iff₀ hqpos).2 hlower
      have h2 : radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ X₀ + δ :=
        (div_le_iff₀ hqpos).2 hupper
      rw [abs_le]
      constructor <;> linarith
    have hres := hreg t ht x (by linarith) hX (hη.trans hc₂η)
    have hpow := rpow_neg_scale_ge hqpos hτ hq2 (r := 3 / 2 + F.data.h) (by linarith)
      (by linarith)
    have h5 := mul_le_mul_of_nonneg_left hpow hc.le
    linarith

/-! ### Every pressure -/

/-- **Every pressure: the circles of the rings.** On a full true cone there are a radius `X₀` of
the active annulus and `0 < δ < X₀`, `c₂, c > 0`, `T < 1` such that for every pressure `p`,
every time `T < t < 1` and every point `x` of the ring `A_t` with
`(X₀ - δ) τ ≤ r² / 2 ≤ (X₀ + δ) τ` and `|z| ≤ c₂ τ ^ D` (`τ = 1 - t`, `D = 1/2 - h`): if the
space slice `y ↦ p (t, y)` is `C¹` at every point `frame θ x` of the horizontal circle through
`x`, then the integral over `θ ∈ [0, 2π]` of the angular component of the Navier-Stokes
residual of the base velocity `u_B` with the pressure `p` at `frame θ x` is at least
`2π c τ ^ (-(3/2 + h))` in absolute value, and for `a ≥ 1` the lower integral over
`0 < θ ≤ 2π` of the `a`-th power of the norm of that residual is at least
`2π (c τ ^ (-(3/2 + h))) ^ a`. The constants do not depend on `p` and are not computed. -/
theorem exists_circle_ge (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ) :
    ∃ X₀ ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ δ c₂ c T : ℝ, 0 < δ ∧ δ < X₀ ∧ 0 < c₂ ∧ 0 < c ∧ T < 1 ∧
        ∀ (p : PressureField) (t : ℝ), T < t → t < 1 →
          ∀ x ∈ ring ((X₀ - δ) * (1 - t)) ((X₀ + δ) * (1 - t))
              (c₂ * (1 - t) ^ CoordinateAlgebra.D F.data.h),
            (∀ θ : ℝ, ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (t, y)) (frame θ x)) →
            c * (1 - t) ^ (-(3 / 2 + F.data.h)) * (2 * Real.pi) ≤
                |∫ θ in (0 : ℝ)..2 * Real.pi, angular (frame θ x) (navierStokesResidual
                  (AnnularSlowBase.velocity H v upper B) p t (frame θ x))| ∧
              ∀ a : ℝ, 1 ≤ a →
                ENNReal.ofReal (2 * Real.pi) *
                    ENNReal.ofReal (c * (1 - t) ^ (-(3 / 2 + F.data.h))) ^ a ≤
                  ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖navierStokesResidual
                    (AnnularSlowBase.velocity H v upper B) p t (frame θ x)‖ₑ ^ a := by
  obtain ⟨X₀, hX₀, δ, c₁, c₂, c, T, s, hδ, hδX, -, hc₂, hc, hT, hs, hring⟩ :=
    exists_ring_angular_ge H v hcone upper B
  refine ⟨X₀, hX₀, δ, c₂, c, T, hδ, hδX, hc₂, hc, hT, fun p t hTt ht x hx hp ↦ ?_⟩
  obtain ⟨-, hang⟩ := hring t hTt ht
  have hB : ∀ θ : ℝ, ContDiffAt ℝ 1
      (fun y : ℝ^3 ↦ AnnularSlowBase.pressure H v upper B (t, y)) (frame θ x) :=
    fun θ ↦ pressure_slice_contDiffAt H v upper B ht _
  have hL : ∀ θ : ℝ, c * (1 - t) ^ (-(3 / 2 + F.data.h)) ≤ s * angular (frame θ x)
      (navierStokesResidual (AnnularSlowBase.velocity H v upper B)
        (AnnularSlowBase.pressure H v upper B) t (frame θ x)) :=
    fun θ ↦ hang _ (frame_mem_ring hx θ)
  constructor
  · have heq := integral_angular_residual_eq 1 (AnnularSlowBase.velocity H v upper B) p
      (AnnularSlowBase.pressure H v upper B) t x hp hB
    simp only [residual_at_viscosity_one] at heq
    rw [heq]
    have hcs : Continuous fun θ : ℝ ↦ s * angular (frame θ x)
        (navierStokesResidual (AnnularSlowBase.velocity H v upper B)
          (AnnularSlowBase.pressure H v upper B) t (frame θ x)) :=
      continuous_const.mul (continuous_angular_frame (continuous_residual H v upper B ht) x)
    have hmono := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (intervalIntegrable_const (μ := volume) (c := c * (1 - t) ^ (-(3 / 2 + F.data.h))))
      (hcs.intervalIntegrable 0 (2 * Real.pi)) (fun θ _ ↦ hL θ)
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
      smul_eq_mul] at hmono
    have habs := le_abs_self (s * ∫ θ in (0 : ℝ)..2 * Real.pi, angular (frame θ x)
      (navierStokesResidual (AnnularSlowBase.velocity H v upper B)
        (AnnularSlowBase.pressure H v upper B) t (frame θ x)))
    rw [abs_mul, hs, one_mul] at habs
    linarith
  · intro a ha
    have h := lintegral_circle_residual_ge 1 (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) p t x hB hp hs
      (fun θ ↦ (residual_at_viscosity_one _ _ t _).symm ▸ hL θ) ha
    simpa only [residual_at_viscosity_one] using h

/-- **The slice bound, for every pressure.** On a full true cone there are a radius `X₀` of the
active annulus and `0 < δ < X₀`, `c₂, c, V > 0`, `T < 1` such that for every pressure `p`, every
time `T < t < 1` and every `a ≥ 1`: if the space slice `y ↦ p (t, y)` is `C¹` at every point of
the ring `A_t` with `(X₀ - δ) τ ≤ r² / 2 ≤ (X₀ + δ) τ` and `|z| ≤ c₂ τ ^ D` (`τ = 1 - t`,
`D = 1/2 - h`), then the integral over `A_t` of the `a`-th power of the Navier-Stokes residual
of the base velocity `u_B` with the pressure `p`, at viscosity one, is at least
`(c τ ^ (-(3/2 + h))) ^ a V τ ^ (3/2 - h)`. The constants do not depend on the pressure, the
time or `a`, and are not computed. Nothing is assumed about the dependence of `p` on time.
Why it matters: the integral in time of this bound gives the divergent moments for every
pressure (`lintegral_slice_residual_eq_top`). Proof idea: `lintegral_residual_ge` on the ring,
with the bound of `exists_ring_angular_ge`; the ring contains a box of volume `V τ ^ (3/2 - h)`. -/
@[answers truncation : family]
theorem exists_slice_ge (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ) :
    ∃ X₀ ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ δ c₂ c V T : ℝ, 0 < δ ∧ δ < X₀ ∧ 0 < c₂ ∧ 0 < c ∧ 0 < V ∧ T < 1 ∧
        ∀ (p : PressureField) (t : ℝ), T < t → t < 1 →
          (∀ x ∈ ring ((X₀ - δ) * (1 - t)) ((X₀ + δ) * (1 - t))
              (c₂ * (1 - t) ^ CoordinateAlgebra.D F.data.h),
            ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (t, y)) x) →
          ∀ a : ℝ, 1 ≤ a →
            ENNReal.ofReal (c * (1 - t) ^ (-(3 / 2 + F.data.h))) ^ a *
                ENNReal.ofReal (V * (1 - t) ^ (3 / 2 - F.data.h)) ≤
              ∫⁻ x in ring ((X₀ - δ) * (1 - t)) ((X₀ + δ) * (1 - t))
                  (c₂ * (1 - t) ^ CoordinateAlgebra.D F.data.h),
                ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B) p t x‖ₑ ^ a := by
  obtain ⟨X₀, hX₀, δ, c₁, c₂, c, T, s, hδ, hδX, hc₁, hc₂, hc, hT, hs, hring⟩ :=
    exists_ring_angular_ge H v hcone upper B
  refine ⟨X₀, hX₀, δ, c₂, c, 8 * c₁ ^ 2 * c₂, T, hδ, hδX, hc₂, hc,
    mul_pos (mul_pos (by norm_num) (pow_pos hc₁ 2)) hc₂, hT, fun p t hTt ht hp a ha ↦ ?_⟩
  obtain ⟨hsub, hang⟩ := hring t hTt ht
  have hvol : ENNReal.ofReal (8 * c₁ ^ 2 * c₂ * (1 - t) ^ (3 / 2 - F.data.h)) ≤
      volume (ring ((X₀ - δ) * (1 - t)) ((X₀ + δ) * (1 - t))
        (c₂ * (1 - t) ^ CoordinateAlgebra.D F.data.h)) := by
    have hβ : 1 + CoordinateAlgebra.D F.data.h = 3 / 2 - F.data.h := by
      unfold CoordinateAlgebra.D
      ring
    rw [← hβ, ← CriticalNorms.volume_box_widths hc₁.le (sub_pos.2 ht) c₂,
      ← CriticalNorms.volume_boxAt (pack (Real.sqrt (2 * X₀) * Real.sqrt (1 - t)) 0 0)]
    exact measure_mono hsub
  have h := lintegral_residual_ge 1 (AnnularSlowBase.velocity H v upper B)
    (AnnularSlowBase.pressure H v upper B) p t (measurableSet_ring _ _ _)
    (fun x hx θ ↦ frame_mem_ring hx θ) (fun x _ ↦ pressure_slice_contDiffAt H v upper B ht x)
    hp hs (fun x hx ↦ (residual_at_viscosity_one _ _ t x).symm ▸ hang x hx) ha
  simp only [residual_at_viscosity_one] at h
  exact (mul_le_mul' le_rfl hvol).trans h

/-- **Divergent moments of the residual of the base velocity above the threshold, for every
pressure with `C¹` space slices.** On a full true cone, let `p` be a pressure whose space slices
`y ↦ p (t, y)` are `C¹` at the points with `t < 1` of a neighbourhood `U` of the singular point
`(1, 0)`. Then for every `a ≥ (5/2 - h) / (3/2 + h)` and every `T₀ < 1` the integral of the
`a`-th power of the Navier-Stokes residual of the base velocity `u_B` with the pressure `p`, at
viscosity one, over the points of `U` with `T₀ < t < 1`, taken first over the slice of `U` at
the time `t` and then over `t`, is infinite. Nothing is assumed about the dependence of `p` on
time, and no measurability of `U` is assumed. This is a lower bound: nothing is proved for
smaller `a`. Why it matters: the statements on `ℝ³` and for the fields with the germ of `u_B`
follow from it. Proof idea: the bound of `exists_slice_ge` at the time `t` is at least a
constant times `(1 - t)⁻¹`, which is not integrable up to time one. -/
theorem lintegral_slice_residual_eq_top (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) (p : PressureField) {U : Set SpaceTime}
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : ℝ^3)))
    (hp : ∀ z ∈ U, z.1 < 1 → ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (z.1, y)) z.2) {a : ℝ}
    (ha : (5 / 2 - F.data.h) / (3 / 2 + F.data.h) ≤ a) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x in {x : ℝ^3 | (t, x) ∈ U},
      ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B) p t x‖ₑ ^ a = ∞ := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  obtain ⟨X₀, -, δ, c₂, c, V, T, hδ, hδX, -, hc, hV, hT, hslice⟩ :=
    exists_slice_ge H v hcone upper B
  have hD : 0 < CoordinateAlgebra.D F.data.h := by
    unfold CoordinateAlgebra.D
    linarith
  obtain ⟨T', hT', hsub⟩ := exists_ring_subset (κ := X₀ + δ) (by linarith) c₂ hD hU
  have hden : 0 < 3 / 2 + F.data.h := by linarith
  have ha1 : 1 ≤ a := le_trans ((one_le_div hden).2 (by linarith)) ha
  have hcrit : 1 ≤ a * (3 / 2 + F.data.h) - (3 / 2 - F.data.h) := by
    have h := (div_le_iff₀ hden).1 ha
    linarith
  refine lintegral_eq_top_of_slice hc hV (max_lt hT hT') (zero_le_one.trans ha1) hcrit
    (fun t hTt ht ↦ ?_) hT₀
  have hmem : ∀ x ∈ ring ((X₀ - δ) * (1 - t)) ((X₀ + δ) * (1 - t))
      (c₂ * (1 - t) ^ CoordinateAlgebra.D F.data.h), (t, x) ∈ U :=
    hsub t ((le_max_right T T').trans_lt hTt) ht _
  exact (hslice p t ((le_max_left T T').trans_lt hTt) ht
    (fun x hx ↦ hp (t, x) (hmem x hx) ht) a ha1).trans (lintegral_mono_set hmem)

/-- **The same over the whole space.** On a full true cone, let `p` be a pressure whose space
slices are `C¹` at the points with `t < 1` of a neighbourhood `U` of the singular point
`(1, 0)`. Then for `a ≥ (5/2 - h) / (3/2 + h)` and `T₀ < 1` the iterated lower integral, over
`ℝ³` and then over `(T₀, 1)`, of the `a`-th power of the Navier-Stokes residual of the base
velocity `u_B` with the pressure `p` is infinite. `ForceClass.lintegral_residual_eq_top` is the
case `p = p_B`.
Why it matters: the divergence does not depend on the pressure of the base flow. No pressure
with `C¹` space slices gives the base velocity a force with a finite `a`-th moment.
Proof idea: the integral over `ℝ³` is at least the integral over the slice of `U`
(`lintegral_slice_residual_eq_top`). -/
@[answers truncation : family]
theorem lintegral_residual_eq_top (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) (p : PressureField) {U : Set SpaceTime} (hU : U ∈ 𝓝 ((1 : ℝ), (0 : ℝ^3)))
    (hp : ∀ z ∈ U, z.1 < 1 → ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (z.1, y)) z.2) {a : ℝ}
    (ha : (5 / 2 - F.data.h) / (3 / 2 + F.data.h) ≤ a) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x : ℝ^3,
      ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B) p t x‖ₑ ^ a = ∞ := by
  refine top_le_iff.1 ((lintegral_slice_residual_eq_top H v hcone upper B p hU hp ha hT₀).ge.trans
    (lintegral_mono fun t ↦ setLIntegral_le_lintegral _ _))

/-- **The scaling-critical exponent `5/3`.** On a full true cone, for every pressure `p` whose space
slices are `C¹` at the points with `t < 1` of a neighbourhood `U` of the singular point `(1, 0)` and
every `T₀ < 1` the iterated lower integral, over `ℝ³` and then over `(T₀, 1)`, of the power `5/3` of
the residual of `u_B` with the pressure `p` is infinite: `(5/2 - h) / (3/2 + h) < 5/3`. -/
theorem lintegral_residual_five_thirds_eq_top (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) (p : PressureField) {U : Set SpaceTime}
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : ℝ^3)))
    (hp : ∀ z ∈ U, z.1 < 1 → ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (z.1, y)) z.2) {T₀ : ℝ}
    (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x : ℝ^3,
      ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B) p t x‖ₑ ^ (5 / 3 : ℝ) = ∞ := by
  refine lintegral_residual_eq_top H v hcone upper B p hU hp ?_ hT₀
  have hden : 0 < 3 / 2 + F.data.h := by linarith [F.data.h_pos]
  rw [div_le_iff₀ hden]
  linarith [F.data.h_pos]

/-- **Every velocity that agrees with the base velocity near the singular point.** On a full
true cone, let `U` be a neighbourhood of the singular point `(1, 0)`, let the velocity `u`
agree with the base velocity `u_B` near every point of `U` with `t < 1`, and let the space
slices of the pressure `p` be `C¹` at these points. Then for every
`a ≥ (5/2 - h) / (3/2 + h)` and every `T₀ < 1` the integral of the `a`-th power of the
Navier-Stokes residual of `(u, p)`, at viscosity one, over the points of `U` with `T₀ < t < 1`,
taken first over the slice of `U` at the time `t` and then over `t`, is infinite. Nothing is
assumed about `u` outside `U`, about `p` in time, or about the measurability of `U`. Why it
matters: it carries the divergence to every field with the germ of `u_B` at the singular point
(`NavierStokes.Experiments.BandCut`). Proof idea: near a point of the interior of `U` the
fields are those of `(u_B, p)`, and the residual depends only on the fields near the point. -/
theorem lintegral_slice_residual_eq_top_of_eventuallyEq
    (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ) (u : VelocityField)
    (p : PressureField) {U : Set SpaceTime} (hU : U ∈ 𝓝 ((1 : ℝ), (0 : ℝ^3)))
    (hu : ∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] AnnularSlowBase.velocity H v upper B)
    (hp : ∀ z ∈ U, z.1 < 1 → ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (z.1, y)) z.2) {a : ℝ}
    (ha : (5 / 2 - F.data.h) / (3 / 2 + F.data.h) ≤ a) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x in {x : ℝ^3 | (t, x) ∈ U}, ‖navierStokesResidual u p t x‖ₑ ^ a =
      ∞ := by
  have hbase := lintegral_slice_residual_eq_top H v hcone upper B p (interior_mem_nhds.2 hU)
    (fun z hz hz1 ↦ hp z (interior_subset hz) hz1) ha hT₀
  refine top_le_iff.1 (hbase.ge.trans (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_))
  have hopen : IsOpen {x : ℝ^3 | (t, x) ∈ interior U} :=
    isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  refine (setLIntegral_mono' hopen.measurableSet fun x hx ↦ le_of_eq ?_).trans
    (lintegral_mono_set fun x hx ↦ interior_subset (s := U) hx)
  have h : navierStokesResidual u p t x =
      navierStokesResidual (AnnularSlowBase.velocity H v upper B) p t x :=
    ResidualRegularity.residual_congr (z := (t, x)) (hu (t, x) (interior_subset hx) ht.2)
      (EventuallyEq.refl _ p)
  rw [h]

/-- **Mixed norms of the residual of the base velocity, for every pressure.** On a full true
cone, let `p` be a pressure whose space slices are `C¹` at the points with `t < 1` of a
neighbourhood `U` of the singular point `(1, 0)`. For real `a > 0` and `b ≥ 1` with
`a ((3/2 + h) - (3/2 - h) / b) ≥ 1` and every `T₀ < 1` the lower integral over `(T₀, 1)` of the
`a`-th power of `(∫ ‖R‖ ^ b) ^ (1 / b)` is infinite, where `R` is the Navier-Stokes residual of
the base velocity `u_B` with the pressure `p` and the inner integral is the lower integral over
the slice of `U` at the time `t`. No measurability of the residual or of its dependence on
time is assumed; the proof uses a measurable lower bound. For `a < 1` the quantity is a
quasi-norm. Why it matters: it covers the mixed norms of a force, in particular on the critical
line `2/a + 3/b = 3` (`lintegral_eLpNorm_residual_critical_eq_top`). Proof idea: the bound of
`exists_slice_ge` with the exponent `b`, to the power `a / b`, is at least `C (1 - t)⁻¹`. -/
theorem lintegral_rpow_slice_residual_eq_top (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) (p : PressureField) {U : Set SpaceTime}
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : ℝ^3)))
    (hp : ∀ z ∈ U, z.1 < 1 → ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (z.1, y)) z.2) {a b : ℝ}
    (ha : 0 < a) (hb : 1 ≤ b)
    (hcrit : 1 ≤ a * (3 / 2 + F.data.h - (3 / 2 - F.data.h) / b)) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ((∫⁻ x in {x : ℝ^3 | (t, x) ∈ U}, ‖navierStokesResidual
      (AnnularSlowBase.velocity H v upper B) p t x‖ₑ ^ b) ^ (1 / b)) ^ a = ∞ := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  obtain ⟨X₀, -, δ, c₂, c, V, T, hδ, hδX, -, hc, hV, hT, hslice⟩ :=
    exists_slice_ge H v hcone upper B
  have hD : 0 < CoordinateAlgebra.D F.data.h := by
    unfold CoordinateAlgebra.D
    linarith
  obtain ⟨T', hT', hsub⟩ := exists_ring_subset (κ := X₀ + δ) (by linarith) c₂ hD hU
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hcrit' : 1 ≤ a * (3 / 2 + F.data.h) - (3 / 2 - F.data.h) * (a / b) := by
    have he : a * (3 / 2 + F.data.h - (3 / 2 - F.data.h) / b) =
        a * (3 / 2 + F.data.h) - (3 / 2 - F.data.h) * (a / b) := by ring
    rw [← he]
    exact hcrit
  refine lintegral_eq_top_of_slice hc (Real.rpow_pos_of_pos hV (a / b)) (max_lt hT hT') ha.le
    hcrit' (fun t hTt ht ↦ ?_) hT₀
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hmem : ∀ x ∈ ring ((X₀ - δ) * (1 - t)) ((X₀ + δ) * (1 - t))
      (c₂ * (1 - t) ^ CoordinateAlgebra.D F.data.h), (t, x) ∈ U :=
    hsub t ((le_max_right T T').trans_lt hTt) ht _
  have h1 := (hslice p t ((le_max_left T T').trans_lt hTt) ht
    (fun x hx ↦ hp (t, x) (hmem x hx) ht) b hb).trans
      (lintegral_mono_set (t := {x : ℝ^3 | (t, x) ∈ U}) hmem)
  have h2 := rpow_mul_le_rpow_rpow (mul_nonneg hV.le (Real.rpow_nonneg hτ.le _)) ha.le hbpos h1
  have hid : (V * (1 - t) ^ (3 / 2 - F.data.h)) ^ (a / b) =
      V ^ (a / b) * (1 - t) ^ ((3 / 2 - F.data.h) * (a / b)) := by
    rw [Real.mul_rpow hV.le (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le]
  rw [hid] at h2
  exact h2

/-- **Mixed norms over the whole space.** On a full true cone, let `p` be a pressure whose space
slices are `C¹` at the points with `t < 1` of a neighbourhood `U` of the singular point
`(1, 0)`. For `0 < a < ∞` and `1 ≤ b < ∞` with `a ((3/2 + h) - (3/2 - h) / b) ≥ 1` and every
`T₀ < 1` the lower integral over `(T₀, 1)` of the `a`-th power of the `L^b (ℝ³)` functional
`eLpNorm` of the Navier-Stokes residual of the base velocity `u_B` with the pressure `p` at the
time `t` is infinite. The functional `eLpNorm` is `∞` by convention at the times at which the
slice is not almost everywhere strongly measurable; `lintegral_rpow_slice_residual_eq_top` is
the statement without this convention. For the pressure `p_B` of the base flow the same
conclusion follows from `ForceClass.exists_residual_concentrates` and
`CriticalNorms.Concentrates.lintegral_time_eq_top`, which also cover `0 < b < 1` and `b = ∞`. -/
theorem lintegral_eLpNorm_residual_eq_top (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) (p : PressureField) {U : Set SpaceTime}
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : ℝ^3)))
    (hp : ∀ z ∈ U, z.1 < 1 → ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (z.1, y)) z.2) {a b : ℝ≥0∞}
    (ha0 : a ≠ 0) (ha : a ≠ ∞) (hb1 : 1 ≤ b) (hb : b ≠ ∞)
    (hcrit : 1 ≤ a.toReal * (3 / 2 + F.data.h - (3 / 2 - F.data.h) / b.toReal)) {T₀ : ℝ}
    (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, eLpNorm (fun x : ℝ^3 ↦ navierStokesResidual
      (AnnularSlowBase.velocity H v upper B) p t x) b volume ^ a.toReal = ∞ := by
  have hapos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha
  have hb1' : 1 ≤ b.toReal := by
    have h := ENNReal.toReal_mono hb hb1
    rwa [ENNReal.toReal_one] at h
  refine top_le_iff.1 ((lintegral_rpow_slice_residual_eq_top H v hcone upper B p hU hp hapos hb1'
    hcrit hT₀).ge.trans (lintegral_mono fun t ↦ ENNReal.rpow_le_rpow ?_ hapos.le))
  exact (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _)
    (one_div_nonneg.2 (zero_le_one.trans hb1'))).trans
      (lintegral_rpow_le_eLpNorm (zero_lt_one.trans_le hb1).ne' hb _)

/-- **The critical line.** On a full true cone, let `p` be a pressure whose space slices are
`C¹` at the points with `t < 1` of a neighbourhood `U` of the singular point `(1, 0)`. For
`0 < a < ∞` and `1 ≤ b < ∞` on the line `2/a + 3/b = 3`, on which the norm of a force in
`L^a` in time with values in `L^b (ℝ³)` is invariant under the scaling of the equations, and
every `T₀ < 1` the lower integral over `(T₀, 1)` of the `a`-th power of the `L^b (ℝ³)`
functional `eLpNorm` of the Navier-Stokes residual of the base velocity `u_B` with the pressure
`p` is infinite: on this line `a ((3/2 + h) - (3/2 - h) / b) = 1 + a h (1 + 1/b)`. The line
forces `b > 1`. -/
theorem lintegral_eLpNorm_residual_critical_eq_top
    (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ) (p : PressureField)
    {U : Set SpaceTime} (hU : U ∈ 𝓝 ((1 : ℝ), (0 : ℝ^3)))
    (hp : ∀ z ∈ U, z.1 < 1 → ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (z.1, y)) z.2) {a b : ℝ≥0∞}
    (ha0 : a ≠ 0) (ha : a ≠ ∞) (hb1 : 1 ≤ b) (hb : b ≠ ∞)
    (hline : 2 / a.toReal + 3 / b.toReal = 3) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, eLpNorm (fun x : ℝ^3 ↦ navierStokesResidual
      (AnnularSlowBase.velocity H v upper B) p t x) b volume ^ a.toReal = ∞ := by
  refine lintegral_eLpNorm_residual_eq_top H v hcone upper B p hU hp ha0 ha hb1 hb ?_ hT₀
  have hh := F.data.h_pos
  have hapos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha
  have hb1' : 1 ≤ b.toReal := by
    have h := ENNReal.toReal_mono hb hb1
    rwa [ENNReal.toReal_one] at h
  have hbpos : 0 < b.toReal := zero_lt_one.trans_le hb1'
  have h2 : 2 = (3 - 3 / b.toReal) * a.toReal :=
    (div_eq_iff hapos.ne').1 (by linarith)
  have hpos : 0 ≤ a.toReal * (F.data.h + F.data.h / b.toReal) :=
    mul_nonneg hapos.le (add_nonneg hh.le (div_nonneg hh.le hbpos.le))
  have he : a.toReal * (3 / 2 + F.data.h - (3 / 2 - F.data.h) / b.toReal) =
      (3 - 3 / b.toReal) * a.toReal / 2 + a.toReal * (F.data.h + F.data.h / b.toReal) := by
    ring
  rw [he, ← h2]
  linarith

end Base

/-! ### The profile of the construction -/

/-- **The base velocity of the construction with every pressure.** `lintegral_residual_eq_top`
for the profile `SelectedPrimary` of the construction of Theorem 1.1, with
`upper = SelectedPrimary.upper` and every `B`: if the space slices of the pressure `p` are `C¹`
at the points with `t < 1` of a neighbourhood `U` of the singular point `(1, 0)`, then for
`a ≥ (5/2 - h) / (3/2 + h)` and `T₀ < 1` the iterated lower integral, over `ℝ³` and then over
`(T₀, 1)`, of the `a`-th power of the Navier-Stokes residual of the base velocity alone with the
pressure `p` is infinite. This is not a statement about the flow of Theorem 1.1 or its force. -/
theorem selected_lintegral_residual_eq_top (B : ℕ) (p : PressureField) {U : Set SpaceTime}
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : ℝ^3)))
    (hp : ∀ z ∈ U, z.1 < 1 → ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (z.1, y)) z.2) {a : ℝ}
    (ha : (5 / 2 - SelectedPrimary.h) / (3 / 2 + SelectedPrimary.h) ≤ a) {T₀ : ℝ}
    (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x : ℝ^3, ‖navierStokesResidual
      (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B) p t x‖ₑ ^ a = ∞ :=
  lintegral_residual_eq_top SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B p hU hp ha hT₀

/-- **An instance: no pressure at all.** For the base velocity of the profile `SelectedPrimary`
(with `upper = SelectedPrimary.upper` and every `B`) and the pressure zero, the iterated lower
integral, over `ℝ³` and then over `(T₀, 1)`, of the power `5/3` of the Navier-Stokes residual
`∂ₜ u_B + (u_B · ∇) u_B - Δ u_B` is infinite, for every `T₀ < 1`. Why it matters:
`lintegral_residual_five_thirds_eq_top` has an instance with a named profile and a named
pressure. Proof idea: the slices of the pressure zero are smooth. -/
theorem selected_lintegral_residual_zero_pressure (B : ℕ) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x : ℝ^3, ‖navierStokesResidual
      (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B) (fun _ ↦ 0) t x‖ₑ ^ (5 / 3 : ℝ) = ∞ :=
  lintegral_residual_five_thirds_eq_top SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B (fun _ ↦ 0) univ_mem
    (fun _ _ _ ↦ contDiffAt_const) hT₀

/-- **An instance on the critical line.** For the base velocity of the profile `SelectedPrimary`
and the pressure zero the lower integral over `(T₀, 1)` of the power `4/3` of the `L² (ℝ³)`
functional `eLpNorm` of the Navier-Stokes residual is infinite, for every `T₀ < 1`: the pair
`a = 4/3`, `b = 2` lies on the line `2/a + 3/b = 3`. The convention for `eLpNorm` applies. Why
it matters: `lintegral_eLpNorm_residual_critical_eq_top` has an instance on the critical line.
Proof idea: the slices of the pressure zero are smooth, and `2 / (4/3) + 3 / 2 = 3`. -/
theorem selected_lintegral_eLpNorm_zero_pressure (B : ℕ) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, eLpNorm (fun x : ℝ^3 ↦ navierStokesResidual
      (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B) (fun _ ↦ 0) t x) 2 volume ^ (4 / 3 : ℝ) = ∞ := by
  have h43 : (ENNReal.ofReal (4 / 3)).toReal = 4 / 3 := ENNReal.toReal_ofReal (by norm_num)
  have h := lintegral_eLpNorm_residual_critical_eq_top SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B
    (fun _ ↦ 0) univ_mem (fun _ _ _ ↦ contDiffAt_const) (a := ENNReal.ofReal (4 / 3)) (b := 2)
    (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top one_le_two
    ENNReal.ofNat_ne_top (by rw [h43, ENNReal.toReal_ofNat]; norm_num) hT₀
  rwa [h43] at h

end NavierStokes.Experiments.Circulation
