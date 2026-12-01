/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Fourier.HilbertTransform.InteriorBounds
public import DeGregorio.LinearStability.Estimates.Hardy
public import DeGregorio.LinearStability.ProfileInteraction
public import DeGregorio.LinearStability.VelocityMoments.Lipschitz
import CAS.ExactTactic

/-!
# Hilbert interaction and boundary moment identities

The singular Hardy domain and Hilbert quotient estimates control the interior
interaction. Exact cancellations then express the remaining correction as six
boundary moments. These results accept arbitrary support length and reference
functions with the stated hypotheses; no canonical spline data is imported.

The interaction estimate and the moment identity retain the singular terms in
their combined, integrable expressions. Endpoint derivatives of the vorticity
are not prescribed.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Sections 4.2.1 to 4.2.3, equations (4.10) to (4.25).
-/

/-!
## Interior interaction on the singular Hardy domain
-/

@[expose] public section

open Filter MeasureTheory Set PDE.Analysis
open scoped NNReal Topology

noncomputable section

namespace DeGregorio.LinearStability

/-- The singular velocity primitives and traces needed for the two sharp IBP
identities. -/
structure InteractionHardyDomain (L : ℝ) (u uX : ℝ → ℝ) : Prop where
  /-- Origin primitive divided by its cubic vanishing factor. -/
  origin_memLp : MemLp (fun x ↦ (u x - uX 0 * x) / x ^ 3)
    2 (volume.restrict (Ioo 0 L))
  /-- Endpoint primitive divided by its quadratic vanishing factor. -/
  right_memLp : MemLp (fun x ↦ (u x - u L - uX L * (x - L)) / (x - L) ^ 2)
    2 (volume.restrict (Ioo 0 L))
  /-- The singular origin boundary product in (4.13) vanishes. -/
  origin_trace : Tendsto (fun x ↦ (u x - uX 0 * x) ^ 2 / x ^ 5)
    (𝓝[>] 0) (𝓝 0)
  /-- The singular right boundary product in (4.14) vanishes. -/
  right_trace : Tendsto
    (fun x ↦ (u x - u L - uX L * (x - L)) ^ 2 / (x - L) ^ 3)
    (𝓝[<] L) (𝓝 0)

/-- The interior coefficient has an integrable density, identified with four
ordinary square integrals. All divisions by the profile weight cancel inside the support. -/
private theorem integral_interiorInteractionCoefficient_eq
    {L : ℝ} {omega omegaBarX chiOrigin chiRight phi : ℝ → ℝ}
    (hphi : ∀ x ∈ Ioo 0 L, phi x ≠ 0)
    (h0 : MemLp (fun x ↦ omega x / x ^ 2) 2 (volume.restrict (Ioo 0 L)))
    (hminus : MemLp (fun x ↦ omega x / (x - L)) 2 (volume.restrict (Ioo 0 L)))
    (hplus : MemLp (fun x ↦ omega x / (x + L)) 2 (volume.restrict (Ioo 0 L)))
    (hG0 : MemLp (fun x ↦ x ^ 3 * omegaBarX x * chiOrigin x * phi x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hG1 : MemLp (fun x ↦ (x - L) ^ 2 * omegaBarX x * chiRight x * phi x * omega x)
      2 (volume.restrict (Ioo 0 L))) :
    (∫ x in Ioo 0 L,
      interiorInteractionCoefficient L omegaBarX chiOrigin chiRight phi x *
        omega x ^ 2 * phi x) =
      (1 / 6 : ℝ) * (∫ x in Ioo 0 L, (omega x / x ^ 2) ^ 2) +
      (7 / 1250 : ℝ) * (∫ x in Ioo 0 L,
        (omega x / (x - L)) ^ 2 + (omega x / (x + L)) ^ 2) +
      (3 / 50 : ℝ) *
        (∫ x in Ioo 0 L, (x ^ 3 * omegaBarX x * chiOrigin x * phi x * omega x) ^ 2) +
      (625 / 126 : ℝ) *
        ∫ x in Ioo 0 L, ((x - L) ^ 2 * omegaBarX x * chiRight x * phi x * omega x) ^ 2 := by
  have heq (x : ℝ) (hx : x ∈ Ioo 0 L) :
      interiorInteractionCoefficient L omegaBarX chiOrigin chiRight phi x *
          omega x ^ 2 * phi x =
        (1 / 6 : ℝ) * (omega x / x ^ 2) ^ 2 +
        (7 / 1250 : ℝ) * ((omega x / (x - L)) ^ 2 + (omega x / (x + L)) ^ 2) +
        (3 / 50 : ℝ) * (x ^ 3 * omegaBarX x * chiOrigin x * phi x * omega x) ^ 2 +
        (625 / 126 : ℝ) *
          ((x - L) ^ 2 * omegaBarX x * chiRight x * phi x * omega x) ^ 2 := by
    unfold interiorInteractionCoefficient
    have hp := hphi x hx
    have hxm : x - L ≠ 0 := sub_ne_zero.mpr hx.2.ne
    have hxp : x + L ≠ 0 := (add_pos hx.1 (hx.1.trans hx.2)).ne'
    have hx0 := hx.1.ne'
    generalize omegaBarX x = b, chiOrigin x = d, chiRight x = e,
      phi x = p, omega x = w at *
    cas using hp
  rw [setIntegral_congr_fun measurableSet_Ioo heq]
  have hd0 : IntegrableOn (fun x ↦ (1 / 6 : ℝ) * (omega x / x ^ 2) ^ 2)
      (Ioo 0 L) := h0.integrable_sq.const_mul _
  have hd1 : IntegrableOn (fun x ↦ (7 / 1250 : ℝ) *
      ((omega x / (x - L)) ^ 2 + (omega x / (x + L)) ^ 2))
      (Ioo 0 L) := (hminus.integrable_sq.add hplus.integrable_sq).const_mul _
  have hd2 : IntegrableOn (fun x ↦ (3 / 50 : ℝ) *
      (x ^ 3 * omegaBarX x * chiOrigin x * phi x * omega x) ^ 2)
      (Ioo 0 L) := hG0.integrable_sq.const_mul _
  have hd3 : IntegrableOn (fun x ↦ (625 / 126 : ℝ) *
      ((x - L) ^ 2 * omegaBarX x * chiRight x * phi x * omega x) ^ 2)
      (Ioo 0 L) := hG1.integrable_sq.const_mul _
  have h01 : IntegrableOn (fun x ↦ (1 / 6 : ℝ) * (omega x / x ^ 2) ^ 2 +
      (7 / 1250 : ℝ) * ((omega x / (x - L)) ^ 2 + (omega x / (x + L)) ^ 2))
      (Ioo 0 L) := hd0.add hd1
  have h012 : IntegrableOn (fun x ↦ (1 / 6 : ℝ) * (omega x / x ^ 2) ^ 2 +
      (7 / 1250 : ℝ) * ((omega x / (x - L)) ^ 2 + (omega x / (x + L)) ^ 2) +
      (3 / 50 : ℝ) * (x ^ 3 * omegaBarX x * chiOrigin x * phi x * omega x) ^ 2)
      (Ioo 0 L) := h01.add hd2
  rw [integral_add h012 hd3, integral_add h01 hd2, integral_add hd0 hd1]
  simp only [integral_const_mul]

/-- Young's inequality for the two interior terms, with the exact paper constants
and the retained endpoint contribution `-a₃(c+uₓ(L))²`. -/
theorem interior_interaction_le {L c : ℝ} {omega u : ℝ → ℝ} {K : ℝ≥0}
    {omegaBarX chiOrigin chiRight phi : ℝ → ℝ}
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hsecond : MemLp (fun x ↦ omega x / x ^ 2) 2 (volume : Measure ℝ))
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0)
    (huL : u L = -c * L) (hHardy : InteractionHardyDomain L u (hilbertPV omega))
    (hphi : ∀ x ∈ Ioo 0 L, phi x ≠ 0)
    (hG0 : MemLp (fun x ↦ x ^ 3 * omegaBarX x * chiOrigin x * phi x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hG1 : MemLp (fun x ↦ (x - L) ^ 2 * omegaBarX x * chiRight x * phi x * omega x)
      2 (volume.restrict (Ioo 0 L))) :
    (∫ x in Ioo 0 L,
      originInteriorIntegrand u (hilbertPV omega) omegaBarX omega phi chiOrigin x) +
      (∫ x in Ioo 0 L,
        rightInteriorIntegrand L u (hilbertPV omega) omegaBarX omega phi chiRight x) ≤
      (∫ x in Ioo 0 L,
        interiorInteractionCoefficient L omegaBarX chiOrigin chiRight phi x *
          omega x ^ 2 * phi x) -
        VelocityMoments.a3 L * (c + hilbertPV omega L) ^ 2 := by
  have hcompact := hasCompactSupport_of_odd hodd hsupport
  have hA0 := (isHilbertPair_div_sq homega hcompact hodd hsecond).memLp_right.restrict
    (Ioo 0 L)
  have hA1 := (isHilbertPair_div_sub homega hcompact
    (hsupport L le_rfl)).memLp_right.restrict (Ioo 0 L)
  have hU0 : MemLp (originInteriorCoefficient u (hilbertPV omega)) 2
      (volume.restrict (Ioo 0 L)) := by
    exact ((hA0.const_mul (1 / 5 : ℝ)).sub hHardy.origin_memLp).ae_eq
      (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, originInteriorCoefficient]; ring)
  have hU1 : MemLp (rightInteriorCoefficient L u (hilbertPV omega)) 2
      (volume.restrict (Ioo 0 L)) := by
    exact ((hA1.const_mul (1 / 3 : ℝ)).sub hHardy.right_memLp).ae_eq
      (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, rightInteriorCoefficient]; ring)
  have hcontinuity : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt
  have hHardy0 := integral_originInteriorCoefficient_sq hL (fun x _ ↦ hu x) huL
    hA0 hHardy.origin_memLp hHardy.origin_trace
    (hcontinuity.continuousAt.tendsto.mono_left inf_le_left)
  have hleft : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
    (hu 0).continuousAt.tendsto.mono_left inf_le_left
  rw [hu0] at hleft
  have hHardy1 := integral_rightInteriorCoefficient_sq hL (fun x _ ↦ hu x) huL
    hA1 hHardy.right_memLp hleft
  have hHilbert0 := integral_origin_divided_difference_sq_le
    homega hcompact hodd hsupport hsecond
  have hHilbert1 := integral_right_divided_difference_sq_le
    hL homega hcompact hodd hsupport hu hu0 huL
  have hpoint0 (s t : ℝ) : s * t ≤ (25 / 6 : ℝ) * s ^ 2 + (3 / 50 : ℝ) * t ^ 2 := by
    have h := two_mul_le_add_mul_sq (a := s) (b := t) (by norm_num : 0 < (25 / 3 : ℝ))
    norm_num at h
    linarith
  have hpoint1 (s t : ℝ) :
      s * t ≤ (63 / 1250 : ℝ) * s ^ 2 + (625 / 126 : ℝ) * t ^ 2 := by
    have h := two_mul_le_add_mul_sq (a := s) (b := t) (by norm_num : 0 < (63 / 625 : ℝ))
    norm_num at h
    linarith
  have hbound0 :
      (∫ x in Ioo 0 L,
        originInteriorIntegrand u (hilbertPV omega) omegaBarX omega phi chiOrigin x) ≤
      (25 / 6 : ℝ) * (∫ x in Ioo 0 L, originInteriorCoefficient u (hilbertPV omega) x ^ 2) +
      (3 / 50 : ℝ) *
        ∫ x in Ioo 0 L, (x ^ 3 * omegaBarX x * chiOrigin x * phi x * omega x) ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hU0.integrable_sq.const_mul _) (hG0.integrable_sq.const_mul (3 / 50 : ℝ))]
    have hi : IntegrableOn
        (originInteriorIntegrand u (hilbertPV omega) omegaBarX omega phi chiOrigin)
        (Ioo 0 L) := (hU0.integrable_mul hG0).congr
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.mul_apply, originInteriorIntegrand]; ring)
    apply integral_mono_ae hi
      ((hU0.integrable_sq.const_mul _).add (hG0.integrable_sq.const_mul (3 / 50 : ℝ)))
    exact Eventually.of_forall fun x ↦ by
      convert hpoint0 (originInteriorCoefficient u (hilbertPV omega) x)
        (x ^ 3 * omegaBarX x * chiOrigin x * phi x * omega x) using 1
      simp only [originInteriorIntegrand]
      ring
  have hbound1 :
      (∫ x in Ioo 0 L,
        rightInteriorIntegrand L u (hilbertPV omega) omegaBarX omega phi chiRight x) ≤
      (63 / 1250 : ℝ) *
        (∫ x in Ioo 0 L, rightInteriorCoefficient L u (hilbertPV omega) x ^ 2) +
      (625 / 126 : ℝ) *
        ∫ x in Ioo 0 L, ((x - L) ^ 2 * omegaBarX x * chiRight x * phi x * omega x) ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hU1.integrable_sq.const_mul _) (hG1.integrable_sq.const_mul (625 / 126 : ℝ))]
    have hi : IntegrableOn
        (rightInteriorIntegrand L u (hilbertPV omega) omegaBarX omega phi chiRight)
        (Ioo 0 L) := (hU1.integrable_mul hG1).congr
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.mul_apply, rightInteriorIntegrand]; ring)
    apply integral_mono_ae hi
      ((hU1.integrable_sq.const_mul _).add (hG1.integrable_sq.const_mul (625 / 126 : ℝ)))
    exact Eventually.of_forall fun x ↦ by
      convert hpoint1 (rightInteriorCoefficient L u (hilbertPV omega) x)
        ((x - L) ^ 2 * omegaBarX x * chiRight x * phi x * omega x) using 1
      simp only [rightInteriorIntegrand]
      ring
  have hminus := memLp_div_sub_of_lipschitzWith_zero homega hcompact (hsupport L le_rfl) 2
  have hzero : omega (-L) = 0 := by rw [hodd L, hsupport L le_rfl, neg_zero]
  have hplus : MemLp (fun x ↦ omega x / (x + L)) 2 volume := by
    simpa only [sub_neg_eq_add] using
      memLp_div_sub_of_lipschitzWith_zero homega hcompact hzero 2
  rw [integral_interiorInteractionCoefficient_eq hphi (hsecond.restrict _)
    (hminus.restrict _) (hplus.restrict _) hG0 hG1,
    ← integral_div_sub_sq_eq_Ioo homega hcompact hodd hsupport]
  rw [hHardy0] at hbound0
  rw [hHardy1] at hbound1
  have hdiscard : 0 ≤ (c + hilbertPV omega 0) ^ 2 / (5 * L ^ 3) := by positivity
  have ha3 : VelocityMoments.a3 L =
      (63 / 1250 : ℝ) * (3 / (7 * L) / 9 + 1 / (3 * L)) := by
    unfold VelocityMoments.a3
    cas using hL.ne'
  rw [ha3]
  simp only [div_eq_mul_inv, mul_inv_rev] at hbound0 hbound1 hHilbert0 hHilbert1 hdiscard ⊢
  nlinarith only [hbound0, hbound1, hHilbert0, hHilbert1, hdiscard]

end DeGregorio.LinearStability

end
end

/-!
## Boundary moment cancellations
-/

@[expose] public section

open Filter MeasureTheory Set PDE.Analysis
open scoped NNReal Topology

noncomputable section

namespace DeGregorio.LinearStability

open VelocityMoments

/-- The density of the three products in (4.25), after identifying the first moments
with the velocity coefficients. -/
def boundaryMomentDensity (L c : ℝ)
    (uX omegaBarX chiOrigin chiRight phi omega : ℝ → ℝ) (x : ℝ) : ℝ :=
  uX 0 * (g1 omegaBarX chiOrigin phi x * omega x) +
    c * (g2 L omegaBarX chiOrigin chiRight phi x * omega x) +
    uX L * (g3 L omegaBarX chiRight phi x * omega x)

/-- The three elementary moments and the three Hilbert cancellation densities.
Its integral is exactly the boundary correction retained by the interior estimate. -/
def momentCancellationDensity (L c : ℝ) (uX omega : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((1 / 200) * Real.pi / 4 * uX 0) * (g0 x * omega x) +
    ((1 / 250) * Real.pi * (c + uX L / 2) + a3 L * uX L) * (gL L x * omega x) +
    (a3 L * (c + 2 * uX L)) * (gc L x * omega x) -
    (uX x - uX 0) * omega x / x ^ 3 -
    (1 / 200) * ((uX x - uX 0) * omega x / x) +
    (1 / 250) * (((c + uX x) * omega x) * (-2 * x / (L ^ 2 - x ^ 2)))

section Decomposition

variable {L c x : ℝ} {u uX omegaBar omegaBarX chiOrigin chiRight omega : ℝ → ℝ}

local notation "phi" =>
  energyWeight L (1 / 200) (1 / 250) chiOrigin chiRight omegaBar omegaBarX

/-- Pointwise assembly of (4.10), (4.11), (4.18), and the concrete numerators (4.24). -/
theorem interactionIntegrand_eq_interior_moments_cancellation
    (hx : x ∈ Ioo 0 L) (huL : u L = -c * L)
    (hpartition : chiOrigin x + chiRight x = 1)
    (hprofile : profileCombination L chiOrigin chiRight omegaBar omegaBarX x ≠ 0) :
    interactionCoefficient c c u uX omegaBar omegaBarX x * (omega x * phi x) =
      originInteriorIntegrand u uX omegaBarX omega phi chiOrigin x +
      rightInteriorIntegrand L u uX omegaBarX omega phi chiRight x +
      boundaryMomentDensity L c uX omegaBarX chiOrigin chiRight phi omega x +
      momentCancellationDensity L c uX omega x := by
  rw [interactionIntegrand_eq_localized_add hpartition,
    localizedInteractionIntegrand_eq_origin_sum rfl hx.1.ne',
    localizedInteractionIntegrand_eq_right_sum rfl (by rw [huL]; ring) hx.2.ne]
  have hp := originProfileIntegrand_add_rightProfileIntegrand (cOmega := c)
    (uX := uX) (omega := omega) (e := 1 / 200) (f := 1 / 250) hprofile
  unfold boundaryMomentDensity momentCancellationDensity g1 g2 g3
  unfold originBoundaryIntegrand rightBoundaryIntegrand
  rw [show originProfileIntegrand c uX omegaBar omegaBarX omega
      (energyWeight L (1 / 200) (1 / 250) chiOrigin chiRight omegaBar omegaBarX) chiOrigin x =
      (c + uX x) * omega x * singularKernel L (1 / 200) (1 / 250) x -
      rightProfileIntegrand L c uX omegaBar omegaBarX omega
        (energyWeight L (1 / 200) (1 / 250) chiOrigin chiRight omegaBar omegaBarX) chiRight x
      from eq_sub_of_add_eq hp]
  simp only [singularKernel, zpow_neg, zpow_ofNat]
  ring

end Decomposition

/-- The six weighted vector hypotheses make all six numerator moments integrable. -/
theorem integrable_numerator_moments {L : ℝ}
    {omegaBarX chiOrigin chiRight phi R omega : ℝ → ℝ}
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < R x * phi x)
    (hn : ∀ i, MemLp
      (fun x ↦ numerators L omegaBarX chiOrigin chiRight phi i x / √(R x * phi x))
      2 (volume.restrict (Ioo 0 L)))
    (homegaW : MemLp (fun x ↦ omega x * √(R x * phi x))
      2 (volume.restrict (Ioo 0 L))) (i : Fin 3 × Bool) :
    IntegrableOn (fun x ↦ numerators L omegaBarX chiOrigin chiRight phi i x * omega x)
      (Ioo 0 L) :=
  integrable_mul_of_memLp_div_sqrt hW (hn i) homegaW

/-- The boundary moment density is integrable and integrates to the three products. -/
theorem integral_boundaryMomentDensity {L c : ℝ}
    {uX omegaBarX chiOrigin chiRight phi omega : ℝ → ℝ}
    (hn : ∀ i, IntegrableOn
      (fun x ↦ numerators L omegaBarX chiOrigin chiRight phi i x * omega x) (Ioo 0 L)) :
    IntegrableOn (boundaryMomentDensity L c uX omegaBarX chiOrigin chiRight phi omega)
        (Ioo 0 L) ∧
      (∫ x in Ioo 0 L, boundaryMomentDensity L c uX omegaBarX chiOrigin chiRight phi omega x) =
        uX 0 * (∫ x in Ioo 0 L, g1 omegaBarX chiOrigin phi x * omega x) +
        c * (∫ x in Ioo 0 L, g2 L omegaBarX chiOrigin chiRight phi x * omega x) +
        uX L * (∫ x in Ioo 0 L, g3 L omegaBarX chiRight phi x * omega x) := by
  have h1 : IntegrableOn (fun x ↦ uX 0 * (g1 omegaBarX chiOrigin phi x * omega x))
      (Ioo 0 L) := (hn (0, true)).const_mul _
  have h2 : IntegrableOn (fun x ↦ c * (g2 L omegaBarX chiOrigin chiRight phi x * omega x))
      (Ioo 0 L) := (hn (1, true)).const_mul _
  have h3 : IntegrableOn (fun x ↦ uX L * (g3 L omegaBarX chiRight phi x * omega x))
      (Ioo 0 L) := (hn (2, true)).const_mul _
  have h12 : IntegrableOn (fun x ↦ uX 0 * (g1 omegaBarX chiOrigin phi x * omega x) +
      c * (g2 L omegaBarX chiOrigin chiRight phi x * omega x)) (Ioo 0 L) := h1.add h2
  refine ⟨h12.add h3, ?_⟩
  unfold boundaryMomentDensity
  rw [integral_add h12 h3, integral_add h1 h2]
  simp only [integral_const_mul]

/-- The cancellations and endpoint/logarithmic moments evaluate the correction
exactly, which computes `a₃`. -/
theorem integral_momentCancellationDensity {L c : ℝ} {omega u : ℝ → ℝ} {K : ℝ≥0}
    (omegaBarX chiOrigin chiRight phi : ℝ → ℝ)
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hsecond : MemLp (fun x ↦ omega x / x ^ 2) 2 (volume : Measure ℝ))
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0) (huL : u L = -c * L)
    (hn : ∀ i, IntegrableOn
      (fun x ↦ numerators L omegaBarX chiOrigin chiRight phi i x * omega x) (Ioo 0 L)) :
    IntegrableOn (momentCancellationDensity L c (hilbertPV omega) omega) (Ioo 0 L) ∧
      (∫ x in Ioo 0 L, momentCancellationDensity L c (hilbertPV omega) omega x) =
        a3 L * (c + hilbertPV omega L) ^ 2 := by
  have hcompact := hasCompactSupport_of_odd hodd hsupport
  have hzero : omega 0 = 0 := hodd.map_zero
  have h0 : IntegrableOn (fun x ↦ ((1 / 200) * Real.pi / 4 * hilbertPV omega 0) *
      (g0 x * omega x)) (Ioo 0 L) := (hn (0, false)).const_mul _
  have hLterm : IntegrableOn (fun x ↦ ((1 / 250) * Real.pi * (c + hilbertPV omega L / 2) +
      a3 L * hilbertPV omega L) * (gL L x * omega x)) (Ioo 0 L) := (hn (2, false)).const_mul _
  have hc : IntegrableOn (fun x ↦ (a3 L * (c + 2 * hilbertPV omega L)) *
      (gc L x * omega x)) (Ioo 0 L) := (hn (1, false)).const_mul _
  have hcube :=
    (integrable_hilbertPV_sub_zero_mul_div_cube homega hcompact hsecond).integrableOn
      (s := Ioo 0 L)
  have hid : IntegrableOn (fun x ↦ (1 / 200 : ℝ) *
      ((hilbertPV omega x - hilbertPV omega 0) * omega x / x)) (Ioo 0 L) :=
    (integrable_hilbertPV_sub_zero_mul_div_id homega hcompact hzero).integrableOn.const_mul _
  have hend : IntegrableOn (fun x ↦ (1 / 250 : ℝ) *
      (((c + hilbertPV omega x) * omega x) * (-2 * x / (L ^ 2 - x ^ 2)))) (Ioo 0 L) :=
    (integrableOn_Ioo_endpoint_boundary_form hL homega hcompact hodd hsupport c).const_mul _
  have h01 := h0.add hLterm
  have h012 := h01.add hc
  have h0123 := h012.sub hcube
  have h01234 := h0123.sub hid
  refine ⟨h01234.add hend, ?_⟩
  unfold momentCancellationDensity
  have hs1 := integral_add h01234 hend
  have hs2 := integral_sub h0123 hid
  have hs3 := integral_sub h012 hcube
  have hs4 := integral_add h01 hc
  have hs5 := integral_add h0 hLterm
  simp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2 hs3 hs4 hs5
  rw [hs1, hs2, hs3, hs4, hs5]
  simp only [integral_const_mul]
  obtain ⟨hm0, hmc, hmL⟩ := coefficient_moments_of_lipschitzWith hL homega
    hodd hsupport (fun _ ↦ rfl) hu hu0
  have hcnorm : -u L / L = c := by rw [huL]; field_simp
  rw [hm0, hmc, hmL, hcnorm,
    integral_Ioo_hilbertPV_sub_zero_mul_div_cube homega hcompact hodd hsupport hsecond,
    integral_Ioo_hilbertPV_sub_zero_mul_div_id homega hcompact hodd hsupport,
    integral_Ioo_endpoint_boundary_cancellation hL homega hcompact hodd hsupport c]
  ring

end DeGregorio.LinearStability

end
end
