/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.DeGregorio.DynamicRescaling.Stationary
public import DeGregorio.LinearStability.Interaction
public import PDE.Analysis.Fourier.HilbertTransform.RealPair.PrimitiveBounds
public import DeGregorio.LinearStability.Energy
import DeGregorio.LinearStability.VelocityMoments.Lipschitz
import CAS.ExactTactic

/-!
# Cancellations in the time-differentiated nonlinearity

The linearization about the current solution splits into the fixed-profile
linearization and the two differentiated nonlinear terms `NT₁` and `NT₂` of supplementary
Section 12 of Chen, Hou and Huang. The differentiated transport velocity vanishes at both
endpoints, by `v 0 = 0` and by the normalization `d L + v L = 0`. This exposes velocity
differences that the weighted Hilbert inequalities estimate, as in their (12.10) and (12.11),
and a partition of unity combines the two endpoint bounds as in (12.12).

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 12, the splitting of `∂ₜ N(ω)` after (12.3), and
  Section 12.2, equations (12.10) to (12.12).
-/

@[expose] public section

noncomputable section

namespace DeGregorio.LinearStability

open Filter MeasureTheory Set PDE.Analysis
open scoped NNReal

/-- Expansion about a fixed profile. The stationary profile error has no time
derivative; only the linearized operator and these two nonlinear terms remain. -/
private theorem linearizedTransport_add_base
    {cBar c d x : ℝ} {ωBar uBar ω u q v : ℝ → ℝ}
    (hωBar : DifferentiableAt ℝ ωBar x) (huBar : DifferentiableAt ℝ uBar x)
    (hω : DifferentiableAt ℝ ω x) (hu : DifferentiableAt ℝ u x) :
    linearizedTransport 1 (cBar + c) (cBar + c) d d
        (fun y ↦ ωBar y + ω y) (fun y ↦ uBar y + u y) q v x =
      linearizedTransport 1 cBar cBar d d ωBar uBar q v x +
        stationaryResidual 1 c c q u x +
        interactionCoefficient d d v (deriv v) ω (deriv ω) x := by
  unfold linearizedTransport stationaryResidual interactionCoefficient
  rw [deriv_fun_add huBar hu, deriv_fun_add hωBar hω]
  cas

/-- Integrated fixed-profile expansion. Integrability of the production,
transport, growth, and interaction terms gives that of the fixed linear term. -/
theorem integral_linearizedTransport_add_base
    {L cBar c d : ℝ} {ωBar uBar ω u q v φ : ℝ → ℝ}
    (hωBar : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ ωBar x)
    (huBar : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ uBar x)
    (hω : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ ω x)
    (hu : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ u x)
    (hactual : IntegrableOn (fun x ↦ q x * linearizedTransport 1 (cBar + c) (cBar + c)
      d d (fun y ↦ ωBar y + ω y) (fun y ↦ uBar y + u y) q v x * φ x) (Ioo 0 L))
    (hT : IntegrableOn (dampingTransportIntegrand c u q (deriv q) φ) (Ioo 0 L))
    (hG : IntegrableOn (dampingGrowthIntegrand c (deriv u) q φ) (Ioo 0 L))
    (hN : IntegrableOn (fun x ↦ interactionCoefficient d d v (deriv v) ω (deriv ω) x *
      q x * φ x) (Ioo 0 L)) :
    (∫ x in Ioo 0 L, q x * linearizedTransport 1 (cBar + c) (cBar + c)
      d d (fun y ↦ ωBar y + ω y) (fun y ↦ uBar y + u y) q v x * φ x) =
      (∫ x in Ioo 0 L, linearizedTransport 1 cBar cBar d d ωBar uBar q v x * q x * φ x) +
        dampingTerm L c c u (deriv u) q (deriv q) φ +
        ∫ x in Ioo 0 L, interactionCoefficient d d v (deriv v) ω (deriv ω) x * q x * φ x := by
  have hS : IntegrableOn (fun x ↦ stationaryResidual 1 c c q u x * q x * φ x)
      (Ioo 0 L) := by
    refine (hT.add hG).congr ?_
    filter_upwards with x
    simp only [Pi.add_apply, stationaryResidual, dampingTransportIntegrand,
      dampingGrowthIntegrand, transportProfile]
    cas
  have hlinear : IntegrableOn (fun x ↦
      linearizedTransport 1 cBar cBar d d ωBar uBar q v x * q x * φ x) (Ioo 0 L) := by
    refine ((hactual.sub hS).sub hN).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [Pi.sub_apply]
    rw [linearizedTransport_add_base (hωBar x hx) (huBar x hx) (hω x hx) (hu x hx)]
    cas
  have hpoint : (fun x ↦ q x * linearizedTransport 1 (cBar + c) (cBar + c)
      d d (fun y ↦ ωBar y + ω y) (fun y ↦ uBar y + u y) q v x * φ x) =ᵐ[
      volume.restrict (Ioo 0 L)] fun x ↦
        (linearizedTransport 1 cBar cBar d d ωBar uBar q v x * q x * φ x +
          stationaryResidual 1 c c q u x * q x * φ x) +
          interactionCoefficient d d v (deriv v) ω (deriv ω) x * q x * φ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [linearizedTransport_add_base (hωBar x hx) (huBar x hx) (hω x hx) (hu x hx)]
    cas
  have hadd := integral_add (hlinear.add hS) hN
  have hlinearS := integral_add hlinear hS
  simp only [Pi.add_apply] at hadd hlinearS
  rw [integral_congr_ae hpoint, hadd, hlinearS]
  congr 2
  unfold dampingTerm
  apply integral_congr_ae
  filter_upwards with x
  simp only [stationaryResidual, dampingTransportIntegrand,
    dampingGrowthIntegrand, transportProfile]
  cas

/-- Cancellation at either endpoint where the differentiated transport
velocity vanishes. At `z = 0` this uses `v 0 = 0`; at `z = L` it uses
the differentiated normalization `d * L + v L = 0`. -/
private theorem interactionCoefficient_eq_endpoint_cancellation
    {d x z : ℝ} {v vX ω ωX : ℝ → ℝ} (hnormalization : d * z + v z = 0) :
    interactionCoefficient d d v vX ω ωX x =
      (vX x - vX z) * ω x -
        (v x - v z - vX z * (x - z)) * ωX x +
        (d + vX z) * (ω x - (x - z) * ωX x) := by
  have hv : v z = -d * z := by linarith
  unfold interactionCoefficient
  rw [hv]
  cas

/-- The endpoint cancellation gives the pointwise nonlinear bound (12.10)
or (12.11), with the velocity remainder and normalization constants exposed. -/
private theorem abs_interactionCoefficient_le_endpoint
    {d x z κ γ K E Y : ℝ} {v vX ω ωX : ℝ → ℝ}
    (hnormalization : d * z + v z = 0)
    (hω : |ω x| ≤ K * E)
    (hremainder : |v x - v z - vX z * (x - z)| ≤ κ * |x - z| * Y)
    (htrace : |d + vX z| ≤ γ * Y) :
    |interactionCoefficient d d v vX ω ωX x| ≤
      |vX x - vX z| * K * E + γ * |ω x| * Y +
        (κ + γ) * |x - z| * |ωX x| * Y := by
  rw [interactionCoefficient_eq_endpoint_cancellation hnormalization]
  calc
    _ ≤ |vX x - vX z| * |ω x| +
        |v x - v z - vX z * (x - z)| * |ωX x| +
        |d + vX z| * (|ω x| + |x - z| * |ωX x|) := by
      calc
        _ ≤ |(vX x - vX z) * ω x -
            (v x - v z - vX z * (x - z)) * ωX x| +
            |(d + vX z) * (ω x - (x - z) * ωX x)| := abs_add_le _ _
        _ ≤ _ := by
          simp only [abs_mul]
          gcongr
          · simpa only [sub_zero, zero_sub, abs_neg, abs_mul] using
              abs_sub_le ((vX x - vX z) * ω x) 0
                ((v x - v z - vX z * (x - z)) * ωX x)
          · simpa only [sub_zero, zero_sub, abs_neg, abs_mul] using
              abs_sub_le (ω x) 0 ((x - z) * ωX x)
    _ ≤ |vX x - vX z| * (K * E) + (κ * |x - z| * Y) * |ωX x| +
        (γ * Y) * (|ω x| + |x - z| * |ωX x|) := by
      gcongr
    _ = _ := by ring

/-- A partition of unity combines the two endpoint bounds without losing
the distinct Hilbert difference terms. -/
private theorem abs_interactionCoefficient_le_two_endpoints
    {d x L κ₀ κL γ₀ γL K E Y η₀ ηL : ℝ} {v vX ω ωX : ℝ → ℝ}
    (hzero : v 0 = 0) (hL : d * L + v L = 0)
    (hω : |ω x| ≤ K * E)
    (hrem₀ : |v x - v 0 - vX 0 * (x - 0)| ≤ κ₀ * |x - 0| * Y)
    (hremL : |v x - v L - vX L * (x - L)| ≤ κL * |x - L| * Y)
    (htrace₀ : |d + vX 0| ≤ γ₀ * Y) (htraceL : |d + vX L| ≤ γL * Y)
    (hη₀ : 0 ≤ η₀) (hηL : 0 ≤ ηL) (hpartition : η₀ + ηL = 1) :
    |interactionCoefficient d d v vX ω ωX x| ≤
      |vX x - vX 0| * (η₀ * K) * E + |vX x - vX L| * (ηL * K) * E +
        (γ₀ * η₀ + γL * ηL) * |ω x| * Y +
        ((κ₀ + γ₀) * |x| * η₀ + (κL + γL) * |x - L| * ηL) * |ωX x| * Y := by
  have h₀ := abs_interactionCoefficient_le_endpoint (ωX := ωX)
    (by simpa using hzero : d * 0 + v 0 = 0) hω hrem₀ htrace₀
  have h₁ := abs_interactionCoefficient_le_endpoint (ωX := ωX) hL hω hremL htraceL
  have hsum := add_le_add (mul_le_mul_of_nonneg_right h₀ hη₀)
    (mul_le_mul_of_nonneg_right h₁ hηL)
  rw [← mul_add, hpartition, mul_one] at hsum
  simp only [sub_zero] at hsum
  exact hsum.trans_eq (by ring)

/-- The time-velocity pair gives both remainders in the four-term nonlinear
estimate; the endpoint rate traces and the background amplitude are estimated
separately. The two weight constants are positive and explicit. -/
theorem abs_interactionCoefficient_le_of_hilbertPair
    {q v vX ω ωX φ : ℝ → ℝ} {Kq : ℝ≥0}
    {L x d a b γ₀ γL K E η₀ ηL : ℝ}
    (hpair : IsHilbertPair q vX) (hvX : Continuous vX)
    (hq : LipschitzWith Kq q) (hodd : Function.Odd q)
    (hsupport : ∀ y, L ≤ y → q y = 0)
    (hsecond : MemLp (fun y ↦ q y / y ^ 2) 2 volume)
    (hv : ∀ y, HasDerivAt v (vX y) y) (hv0 : v 0 = 0)
    (hnormalization : d * L + v L = 0)
    (hx : x ∈ Ioo 0 L) (ha : 0 < a) (hb : 0 < b)
    (hφ₀ : ∀ y ∈ Ioo 0 L, a / y ^ 4 ≤ φ y)
    (hφL : ∀ y ∈ Ioo 0 L, b / (y - L) ^ 2 + b / (y + L) ^ 2 ≤ φ y)
    (henergy : IntegrableOn (fun y ↦ q y ^ 2 * φ y) (Ioo 0 L))
    (hω : |ω x| ≤ K * E)
    (htrace₀ : |d + vX 0| ≤ γ₀ * Real.sqrt (∫ y in Ioo 0 L, q y ^ 2 * φ y))
    (htraceL : |d + vX L| ≤ γL * Real.sqrt (∫ y in Ioo 0 L, q y ^ 2 * φ y))
    (hη₀ : 0 ≤ η₀) (hηL : 0 ≤ ηL) (hpartition : η₀ + ηL = 1) :
    |interactionCoefficient d d v vX ω ωX x| ≤
      |vX x - vX 0| * (η₀ * K) * E + |vX x - vX L| * (ηL * K) * E +
        (γ₀ * η₀ + γL * ηL) * |ω x| *
          Real.sqrt (∫ y in Ioo 0 L, q y ^ 2 * φ y) +
        ((Real.sqrt (x ^ 3 / (5 * a)) + γ₀) * x * η₀ +
          (Real.sqrt ((L - x) / (3 * b)) + γL) * (L - x) * ηL) * |ωX x| *
            Real.sqrt (∫ y in Ioo 0 L, q y ^ 2 * φ y) := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  have hrem₀ := origin_velocity_remainder_le_weighted_energy hpair hvX hq hc hodd
    hsupport hsecond hv hv0 hx.1 hx.2.le ha hφ₀ henergy
  have hremL := endpoint_velocity_remainder_le_weighted_energy hpair hvX hq hc hodd
    hsupport hv hx.2 hb hφL henergy
  have hleft :
      |v x - v 0 - vX 0 * (x - 0)| ≤
        Real.sqrt (x ^ 3 / (5 * a)) * |x - 0| *
          Real.sqrt (∫ y in Ioo 0 L, q y ^ 2 * φ y) := by
    simpa only [hv0, sub_zero, abs_of_pos hx.1, mul_comm x] using hrem₀
  have hright :
      |v x - v L - vX L * (x - L)| ≤
        Real.sqrt ((L - x) / (3 * b)) * |x - L| *
          Real.sqrt (∫ y in Ioo 0 L, q y ^ 2 * φ y) := by
    simpa only [abs_sub_comm x L, abs_of_pos (sub_pos.mpr hx.2), mul_comm (L - x)]
      using hremL
  simpa only [abs_of_pos hx.1, abs_sub_comm x L, abs_of_pos (sub_pos.mpr hx.2)] using
    abs_interactionCoefficient_le_two_endpoints hv0 hnormalization hω hleft hright
      htrace₀ htraceL hη₀ hηL hpartition

end DeGregorio.LinearStability
