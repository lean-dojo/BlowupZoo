/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Convergence.Assembly
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Canonical

/-!
# Certified time decay on the forward trajectory

The canonical logarithmic and mixed moment bounds give time-energy decay at
rate `1/125` on the whole forward trajectory. The hypotheses are the
fixed-profile coercivity certificate, local evolution and spatial slices.

The local PDE and spatial slices give the transport law, the Biot–Savart law and
the velocity derivative of a classical rescaled solution. Joint vorticity
differentiability is supplied separately: after the initial time, interior
evolution and odd fixed support reduce it to the origin and the positive support
endpoint.

## How it works

Chen, Hou and Huang prove (12.1) by differentiating the equation in time. The linear part
contributes at most `-0.3 ⟨ω_t², φ⟩` by (12.3), and they split the time derivative of the nonlinear
term into a transport part `NT₁` and a part `NT₂` with the time derivatives of the velocity and the
scaling rates, and bound both by `⟨Q, ω_t² φ⟩` with `Q < 0.15` (Section 12.3). We split it in the
same way and use the velocity estimate `|u_x| ≤ 36 E`. The canonical assembly uses the logarithmic
weight bound `B = 4` and the moment coefficient bound `M = 160`. At the spatial threshold `1/2000`
they leave the half-energy rate `δ = (456 - 72 B - M) / 2000 = 1/250`, where (12.1) has `0.15`, so
the time energy decays at `2δ = 1/125`. The weight floors are `Coercivity.MixedMoment.OriginFloor`
and `EndpointFloor`, the pointwise amplitude estimate is `Coercivity.MixedMoment`, the two
logarithmic moment integrals are in `Coercivity.MixedMoment.Moments` and the scalar coefficient
bound on whole intervals in `Coercivity.MixedMoment.Majorant`. `Trajectory` differentiates the time
energy and puts the time derivative in `L²`, `Decay` derives the coercive inequality from them and
applies Grönwall, and `CanonicalPhysicalConvergence` carries the limit to physical time.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 12, the estimate (12.1), from (12.2), (12.3) and the bound
  `Q < 0.15` of Section 12.3.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis SobolevSpace.GraphSpace
open scoped Topology Sobolev

namespace DeGregorio.Stability.TimeDerivative

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles EvolvedSpatial Coercivity

/-- The local PDE and spatial slices supply the classical Hilbert law and
velocity derivative. Only joint vorticity differentiability must be provided beyond
these hypotheses, including at the origin and support endpoints. -/
theorem isClassicalRescaledSolutionOn_of_localEvolution
    {g : ℝ → ℝ → ℝ} {times : Set ℝ}
    (hregular : ∀ t ∈ times, ∀ x,
      DifferentiableAt ℝ (Function.uncurry g) (x, t))
    (evolution : ∀ t ∈ times, LocalEvolution g t)
    (slice : ∀ t ∈ times, SpatialSlice g t) :
    IsClassicalRescaledSolutionOn 1 (actualFields g) (actualRate g) (actualRate g) times where
  regularity := {
    vorticity_differentiableAt := fun {x t} ht ↦ hregular t ht x
    velocity_differentiableAt := fun {x t} ht ↦
      (hasDerivAt_hilbertPVVelocity_of_contDiff_one_compactSupport
        ((slice t ht).regular.of_le (by norm_num))
        (slice t ht).hasCompactSupport x).differentiableAt }
  transport := fun {_ t} ht ↦ (evolution t ht).transport (evolution t ht).mem
  biotSavart := fun {t} ht ↦ isHilbertPair_deriv_hilbertPVVelocity
    ((slice t ht).regular.of_le (by norm_num)) (slice t ht).hasCompactSupport

/-- Interior evolution and odd fixed support reduce joint differentiability to
the origin and the positive support endpoint after the initial time. -/
theorem differentiableAt_vorticity_of_boundary
    {g : ℝ → ℝ → ℝ} {a t : ℝ} (ht : a < t)
    (evolution : LocalEvolution g t)
    (slice : ∀ s ∈ Ioi a, SpatialSlice g s)
    (hboundary : ∀ x ∈ ({0, 10} : Set ℝ),
      DifferentiableAt ℝ (Function.uncurry g) (x, t)) (x : ℝ) :
    DifferentiableAt ℝ (Function.uncurry g) (x, t) := by
  have hpositive (y : ℝ) (hy : 0 < y) :
      DifferentiableAt ℝ (Function.uncurry g) (y, t) := by
    by_cases hright : y = 10
    · exact hboundary y (by simp [hright])
    by_cases hlt : y < 10
    · exact (evolution.vorticity_regular y ⟨hy, hlt⟩ t
        evolution.mem).differentiableAt two_ne_zero
    have hgt : 10 < y := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hright)
    have hspace : ∀ᶠ p : ℝ × ℝ in 𝓝 (y, t), 10 < p.1 :=
      continuousAt_fst.eventually (Ioi_mem_nhds hgt)
    have htime : ∀ᶠ p : ℝ × ℝ in 𝓝 (y, t), p.2 ∈ Ioi a :=
      continuousAt_snd.eventually (Ioi_mem_nhds ht)
    apply (differentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hspace, htime] with p hp hpt
    exact (slice p.2 hpt).support p.1 hp.le
  by_cases hzero : x = 0
  · exact hboundary x (by simp [hzero])
  by_cases hpos : 0 < x
  · exact hpositive x hpos
  have hnegative : x < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hzero
  have hmap : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (-p.1, p.2)) (x, t) :=
    differentiableAt_fst.neg.prodMk differentiableAt_snd
  have hreflect := (hpositive (-x) (neg_pos.mpr hnegative)).comp (x, t) hmap
  apply hreflect.neg.congr_of_eventuallyEq
  have htime : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), p.2 ∈ Ioi a :=
    continuousAt_snd.eventually (Ioi_mem_nhds ht)
  filter_upwards [htime] with p hp
  change g p.1 p.2 = -g (-p.1) p.2
  have hodd : g (-p.1) p.2 = -g p.1 p.2 := (slice p.2 hp).odd p.1
  rw [hodd, neg_neg]

namespace Coercivity.MixedMoment.Canonical

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- The certified estimate holds on the entire forward trajectory, with half-energy
rate `1/250`; the moment and logarithmic-derivative bounds are the certified ones. -/
theorem energy_le_exp_on_Ici
    {g : ℝ → ℝ → ℝ} {a : ℝ}
    (profile : ProfileCertificate c₀)
    (evolution : ∀ t ∈ Ici a, LocalEvolution g t)
    (slice : ∀ t ∈ Ici a, SpatialSlice g t) :
    ∀ t ∈ Ici a, energy g t ≤
      energy g a * Real.exp (-(2 * (1 / 250 : ℝ)) * (t - a)) := by
  intro t ht
  have h := energy_le_exp profile
    (fun s hs ↦ evolution s hs.1) (fun s hs ↦ slice s hs.1) t ⟨ht, le_rfl⟩
  simpa only [show 2 * (1 / 250 : ℝ) = 1 / 125 by norm_num] using h

end Coercivity.MixedMoment.Canonical

end DeGregorio.Stability.TimeDerivative
