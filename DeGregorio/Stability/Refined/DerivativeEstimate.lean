/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Transport
public import DeGregorio.Stability.Refined.HilbertTerm
public import DeGregorio.Stability.Refined.InteriorTerm
public import DeGregorio.Stability.Refined.ReserveDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Refined derivative production: Lemma 4.2

We prove the bound of Lemma 4.2 of Chen, Hou and Huang on the linear terms, in the form of
supplementary Lemma 8.1 (`refined_production_le`). The numerical inputs are the monotone
comparison function of (8.7) with the error bound (8.8), the pointwise `S₁` bound (8.28),
positivity of `S₃ ϕ`, and the trace-fourth certificate for the six
numerators in (8.23). The analytic interaction inequality is derived from the
Hilbert law, endpoint moments, sharp Hardy inequalities, and transport IBP.
All integrability and endpoint flux hypotheses are stated.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Lemma 4.2; supplementary material, Section 8, Lemma 8.1 and equations (8.1) to (8.29).
-/

@[expose] public section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology NNReal

noncomputable section

namespace DeGregorio.LinearStability.Refined

/-- Analytic domain for the spatial derivative calculation: membership,
derivative, and trace conditions.
`A = ω̄xx ψ`, `B = ūxx ψ`, and `D₂` is the transport damping coefficient when
this domain is used with `derivativeLinearProduction`. -/
structure DerivativeDomain (L : ℝ) (u omega omegaX A AX B D2 phi psi K KX : ℝ → ℝ) : Prop where
  /-- The spatial derivative of ω is the supplied function omegaX at every point of (0, L). -/
  omega_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt omega (omegaX x) x
  /-- The weighted vorticity ω sqrt φ is square-integrable on (0, L). -/
  energy_zero : MemLp (fun x ↦ omega x * √(phi x)) 2 (volume.restrict (Ioo 0 L))
  /-- The weighted derivative omegaX sqrt ψ is square-integrable on (0, L). -/
  energy_one : MemLp (fun x ↦ omegaX x * √(psi x)) 2 (volume.restrict (Ioo 0 L))
  /-- The origin quotient omegaX/x is square-integrable on (0, L). -/
  derivative_quotient : MemLp (fun x ↦ omegaX x / x) 2 (volume.restrict (Ioo 0 L))
  /-- The product Aω is square-integrable on (0, L). -/
  profile_product : MemLp (fun x ↦ A x * omega x) 2 (volume.restrict (Ioo 0 L))
  /-- Vorticity times the square root of the boundary comparison weight is square-integrable on
  (0, L). -/
  boundary_weight : MemLp (fun x ↦ omega x * √(boundaryWeight L A AX phi x))
    2 (volume.restrict (Ioo 0 L))
  /-- The derivative-energy damping term D₂ ψ omegaX² is integrable on (0, L). -/
  damping : IntegrableOn (fun x ↦ D2 x * psi x * omegaX x ^ 2) (Ioo 0 L)
  /-- The comparison-weight derivative term KX ω² is integrable on (0, L). -/
  comparison_derivative : IntegrableOn (fun x ↦ KX x * omega x ^ 2) (Ioo 0 L)
  /-- The comparison pairing ω omegaX K is integrable on (0, L). -/
  comparison_pairing : IntegrableOn (fun x ↦ omega x * omegaX x * K x) (Ioo 0 L)
  /-- The comparison error pairing ω omegaX (B-K) is integrable on (0, L). -/
  comparison_error : IntegrableOn (fun x ↦ omega x * omegaX x * (B x - K x)) (Ioo 0 L)
  /-- The comparison flux Kω² tends to zero from the right at the origin. -/
  comparison_left : Tendsto (fun x ↦ K x * omega x ^ 2) (𝓝[>] 0) (𝓝 0)
  /-- The comparison flux Kω² tends to zero from the left at L. -/
  comparison_right : Tendsto (fun x ↦ K x * omega x ^ 2) (𝓝[<] L) (𝓝 0)
  /-- The origin-cancelled velocity u(x)-Hω(0)x pairs integrably with AX*stepLeft*ω on (0,L),
  where Hω(0) is hilbertPV omega 0. -/
  left_pairing : IntegrableOn
    (fun x ↦ (u x - hilbertPV omega 0 * x) * AX x * stepLeft x * omega x) (Ioo 0 L)
  /-- The endpoint-cancelled velocity u-u(L)-Hω(L)(x-L) pairs integrably with AX*stepRight*ω on
  (0, L). -/
  right_pairing : IntegrableOn
    (fun x ↦ (u x - u L - hilbertPV omega L * (x - L)) * AX x * stepRight x * omega x)
    (Ioo 0 L)
  /-- The origin comparison density AX²*stepLeft*ω²/leftDenominator is integrable on (0, L). -/
  left_density : IntegrableOn
    (fun x ↦ AX x ^ 2 * stepLeft x * omega x ^ 2 / leftDenominator x) (Ioo 0 L)
  /-- The endpoint-weighted function (x-L)² AX*stepRight*ω is square-integrable on (0, L). -/
  right_density : MemLp (fun x ↦ (x - L) ^ 2 * AX x * stepRight x * omega x)
    2 (volume.restrict (Ioo 0 L))
  /-- The rescaled velocity transport profile times AX*ω is integrable on (0, L). -/
  velocity_derivative : IntegrableOn
    (fun x ↦ transportProfile (-u L / L) u x * AX x * omega x) (Ioo 0 L)
  /-- The rescaled velocity transport profile times A*omegaX is integrable on (0, L). -/
  velocity_raw : IntegrableOn
    (fun x ↦ transportProfile (-u L / L) u x * A x * omegaX x) (Ioo 0 L)
  /-- The rescaled velocity flux transportProfile*A*ω tends to zero from the right at the
  origin. -/
  velocity_left : Tendsto (fun x ↦ transportProfile (-u L / L) u x * A x * omega x)
    (𝓝[>] 0) (𝓝 0)
  /-- The rescaled velocity flux transportProfile*A*ω tends to zero from the left at L. -/
  velocity_right : Tendsto (fun x ↦ transportProfile (-u L / L) u x * A x * omega x)
    (𝓝[<] L) (𝓝 0)

/-- The bound of supplementary Lemma 8.1 on the linear terms,
`I + II₂ ≤ -1/4 ⟨ω_x², ψ⟩ + 15/2 ⟨ω², ϕ⟩`, with `I` and `II₂` as in (8.2) and (8.3); the
damping `D₂ ψ` comes from the transport integration by parts. The certificates and the domain
conditions are hypotheses; the nonlocal velocity bound is proved. -/
theorem refined_production_le
    {L : ℝ} {u omega omegaX A AX B D2 phi psi K KX : ℝ → ℝ} {k : ℝ≥0}
    (hL : 0 < L) (homega : LipschitzWith k omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hregular : ContDiffAt ℝ 2 omega 0) (hderivzero : deriv omega 0 = 0)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0)
    (hA : ContinuousOn A (Ioo 0 L))
    (hAd : ∀ x ∈ Ioo 0 L, HasDerivWithinAt A (AX x) (Ioi x) x)
    (hK : ContinuousOn K (Ioo 0 L))
    (hKd : ∀ x ∈ Ioo 0 L, HasDerivWithinAt K (KX x) (Ioi x) x)
    (hmono : ∀ x ∈ Ioo 0 L, 0 ≤ KX x)
    (hphi : ∀ x ∈ Ioo 0 L, 0 ≤ phi x) (hpsi : ∀ x ∈ Ioo 0 L, 0 ≤ psi x)
    (hcompare : ∀ x ∈ Ioo 0 L, |B x - K x| ≤ (1 / 10 : ℝ) * √(phi x) * √(psi x))
    (hS1 : ∀ x ∈ Ioo 0 L, derivativeDensity D2 psi x ≤ -(1 / 4 : ℝ) * psi x)
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < boundaryWeight L A AX phi x)
    (hn : ∀ i, MemLp (fun x ↦ numerators L A AX i x / √(boundaryWeight L A AX phi x))
      2 (volume.restrict (Ioo 0 L)))
    (htrace : Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 L))
      (boundaryWeight L A AX phi) (numerators L A AX) momentPairSwap ^ 4) < 16)
    (hd : DerivativeDomain L u omega omegaX A AX B D2 phi psi K KX) :
    (∫ x in Ioo 0 L, D2 x * psi x * omegaX x ^ 2) +
      (∫ x in Ioo 0 L, omega x * omegaX x * B x) -
      (∫ x in Ioo 0 L, transportProfile (-u L / L) u x * A x * omegaX x) ≤
      -(1 / 4 : ℝ) * (∫ x in Ioo 0 L, omegaX x ^ 2 * psi x) +
        (15 / 2 : ℝ) * ∫ x in Ioo 0 L, omega x ^ 2 * phi x := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  have hsecond := Calculus.memLp_div_sq_of_contDiffAt homega.continuous hc
    hregular hodd.map_zero hderivzero 2
  have hq := (memLp_div_id_of_lipschitzWith_zero homega hc hodd.map_zero 2).restrict (Ioo 0 L)
  have hqL := (memLp_div_sub_of_lipschitzWith_zero homega hc (hsupport L le_rfl) 2).restrict
    (Ioo 0 L)
  have hzeroNeg : omega (-L) = 0 := by rw [hodd L, hsupport L le_rfl, neg_zero]
  have hqNeg : MemLp (fun x ↦ omega x / (x + L)) 2 (volume.restrict (Ioo 0 L)) := by
    simpa only [sub_neg_eq_add] using
      (memLp_div_sub_of_lipschitzWith_zero homega hc hzeroNeg 2).restrict (Ioo 0 L)
  have hp := IsHilbertPair.of_lipschitzWith_compactSupport homega hc
  have hω2 := hp.memLp_left.restrict (Ioo 0 L)
  have hm : MemLp (fun x ↦ x * omega x) 2 (volume.restrict (Ioo 0 L)) :=
    ((continuous_id.mul homega.continuous).memLp_of_hasCompactSupport hc.mul_left).restrict _
  have hBω : MemLp (fun x ↦ hilbertRemainder A x * omega x) 2
      (volume.restrict (Ioo 0 L)) := by
    apply ((hd.profile_product.sub (hq.const_mul (11 / 100 : ℝ))).add
      (hm.const_mul (13 / 10000 : ℝ))).ae_eq
    exact Eventually.of_forall fun x ↦ by dsimp [hilbertRemainder]; ring
  have hE0 := integrableOn_weighted_sq hphi hd.energy_zero
  have hE1 := integrableOn_weighted_sq hpsi hd.energy_one
  have hgc : IntegrableOn (fun x ↦ VelocityMoments.gc L x * omega x) (Ioo 0 L) :=
    integrable_mul_of_memLp_div_sqrt hW (hn (0, false)) hd.boundary_weight
  have hR2 : IntegrableOn (fun x ↦ r2 AX x * omega x) (Ioo 0 L) :=
    integrable_mul_of_memLp_div_sqrt hW (hn (1, true)) hd.boundary_weight
  have hR3 : IntegrableOn (fun x ↦ r3 L AX x * omega x) (Ioo 0 L) :=
    integrable_mul_of_memLp_div_sqrt hW (hn (2, true)) hd.boundary_weight
  have hT1 := integral_hilbert_profile_le hL homega hodd hsupport hu hu0
    hd.profile_product hgc
  have hT2 := integral_velocity_AX_le hL homega hodd hsupport hsecond hu hu0
    hd.left_pairing hd.right_pairing hd.left_density hd.right_density hR2 hR3
  have hfirst : IntegrableOn
      (fun x ↦ (-u L / L + hilbertPV omega x) * A x * omega x) (Ioo 0 L) := by
    have hAc := hd.profile_product.integrable (by norm_num : (1 : ENNReal) ≤ 2)
    apply ((hAc.const_mul (-u L / L)).add
      ((hp.memLp_right.restrict (Ioo 0 L)).integrable_mul hd.profile_product)).congr
    exact Eventually.of_forall fun x ↦ by dsimp; ring
  have hIBP := integral_velocity_profile_derivative_eq hL (fun x _ ↦ hu x) hA hAd
    hd.omega_deriv hfirst hd.velocity_derivative hd.velocity_raw hd.velocity_left hd.velocity_right
  have hcross := integral_profile_cross_le_refined hL hK hKd hd.omega_deriv hmono hphi hpsi
    hcompare hd.energy_zero hd.energy_one hd.comparison_derivative hd.comparison_pairing
    hd.comparison_error hd.comparison_left hd.comparison_right
  have hHardy := hardy_derivative_reserve_nonneg hL homega hc hodd hregular hderivzero
    hd.omega_deriv hd.derivative_quotient
  obtain ⟨C, _, hClt, hboundary⟩ := exists_boundaryForm_bound_of_trace hL hW hn htrace
  have hboundary' := hboundary omega u k homega hc hodd hsupport hu hu0 hd.boundary_weight
  have hWnonneg : 0 ≤ ∫ x in Ioo 0 L, omega x ^ 2 * boundaryWeight L A AX phi x :=
    integral_nonneg_of_ae (by filter_upwards [hW] with x hx; positivity)
  have hboundaryLe : boundaryForm L (-u L / L) (hilbertPV omega 0) (hilbertPV omega L)
      A AX omega ≤ ∫ x in Ioo 0 L, omega x ^ 2 * boundaryWeight L A AX phi x :=
    (le_abs_self _).trans (hboundary'.trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hClt.le hWnonneg))
  obtain ⟨hF, hFval⟩ := integral_bulkDensity_eq hE0 hω2 hBω (hsecond.restrict _)
    hq hqL hqNeg hd.left_density hd.right_density
  have hWval : (∫ x in Ioo 0 L, omega x ^ 2 * boundaryWeight L A AX phi x) =
      (15 / 2 : ℝ) * (∫ x in Ioo 0 L, omega x ^ 2 * phi x) -
        ∫ x in Ioo 0 L, omega x ^ 2 * bulkDensity L A AX phi x := by
    rw [← integral_const_mul, ← integral_sub (hE0.const_mul _) hF]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change omega x ^ 2 * boundaryWeight L A AX phi x =
      (15 / 2 : ℝ) * (omega x ^ 2 * phi x) - omega x ^ 2 * bulkDensity L A AX phi x
    dsimp only [boundaryWeight]
    ring
  have hS : (∫ x in Ioo 0 L, D2 x * psi x * omegaX x ^ 2) +
      (1 / 60 : ℝ) * (∫ x in Ioo 0 L, omegaX x ^ 2 * psi x) +
      (10 / 9 : ℝ) * (∫ x in Ioo 0 L, (omegaX x / x) ^ 2) ≤
      -(1 / 4 : ℝ) * ∫ x in Ioo 0 L, omegaX x ^ 2 * psi x := by
    have hi : IntegrableOn (fun x ↦ D2 x * psi x * omegaX x ^ 2 +
        (1 / 60 : ℝ) * (omegaX x ^ 2 * psi x)) (Ioo 0 L) := hd.damping.add (hE1.const_mul _)
    rw [← integral_const_mul, ← integral_add hd.damping (hE1.const_mul _),
      ← integral_const_mul, ← integral_add hi (hd.derivative_quotient.integrable_sq.const_mul _),
      ← integral_const_mul]
    apply integral_mono_ae (hi.add (hd.derivative_quotient.integrable_sq.const_mul _))
      (hE1.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := mul_le_mul_of_nonneg_right (hS1 x hx) (sq_nonneg (omegaX x))
    dsimp only [derivativeDensity] at h
    change D2 x * psi x * omegaX x ^ 2 + (1 / 60 : ℝ) * (omegaX x ^ 2 * psi x) +
      (10 / 9 : ℝ) * (omegaX x / x) ^ 2 ≤ -(1 / 4 : ℝ) * (omegaX x ^ 2 * psi x)
    convert h using 1 <;> ring
  rw [hWval, hFval] at hboundaryLe
  dsimp only [boundaryForm] at hboundaryLe
  simp only [add_zero, sub_zero] at hIBP
  change -(∫ x in Ioo 0 L, transportProfile (-u L / L) u x * A x * omegaX x) =
    (∫ x in Ioo 0 L, (-u L / L + hilbertPV omega x) * A x * omega x) +
    (∫ x in Ioo 0 L, (-u L / L * x + u x) * AX x * omega x) at hIBP
  linarith

end DeGregorio.LinearStability.Refined
