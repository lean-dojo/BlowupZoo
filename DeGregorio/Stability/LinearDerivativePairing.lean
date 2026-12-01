/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Evolution.LinearDerivative
public import DeGregorio.Stability.Refined.Production

/-!
# The linear derivative pairing and the Hilbert cancellation

The omitted profile-stretching term is absolutely integrable by the quotient
and moment `L²` memberships. Its cancellation is the spectral Hilbert identity,
which permits endpoint derivative jumps. The remaining three
integrals are exactly `derivativeLinearProduction`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4, equations (4.38) to (4.41), where `II₁ = ⟨u_xx ω̄, ω_x ψ⟩` vanishes by the
  cancellation (3.25).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis

namespace DeGregorio.LinearStability

/-- The singular profile cancels algebraically against the derivative weight.
The two resulting products are integrable by spectral `L²` bounds. -/
theorem integrable_profile_stretching
    {L : ℝ} {f η w : ℝ → ℝ}
    (hp : IsHilbertPair η w)
    (hquot : MemLp (fun x ↦ η x / x) 2 volume)
    (hmoment : MemLp (fun x ↦ x * η x) 2 volume)
    (hf : ∀ x ∈ Ioo 0 L, f x ≠ 0) :
    IntegrableOn (fun x ↦ w x * f x * η x * derivativeEnergyWeight L f x)
      (Ioo 0 L) := by
  have h0 := hp.memLp_right.integrable_mul hquot
  have h1 := hp.memLp_right.integrable_mul hmoment
  apply ((h0.sub (h1.div_const (L ^ 2))).neg).integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.mul_apply]
  unfold derivativeEnergyWeight
  field_simp [hf x hx]

/-- Differentiating the linearized residual and applying the Hilbert
cancellation yields the three production terms. -/
theorem integral_deriv_linearizedTransport_eq
    {L a c : ℝ} {f v q u : ℝ → ℝ}
    (hL : 0 < L)
    (hf : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ f x)
    (hfX : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv f) x)
    (hv : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ v x)
    (hvX : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv v) x)
    (hq : ∀ x ∈ Ioo 0 L, HasDerivAt q (deriv q x) x)
    (hqX : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv q) x)
    (hu : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ u x)
    (huX : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv u) x)
    (hp : IsHilbertPair (deriv q) (deriv (deriv u)))
    (hqi : Integrable (deriv q))
    (hqd : ∀ᵐ x, DifferentiableAt ℝ (deriv q) x)
    (hqe : Function.Even (deriv q))
    (hqs : ∀ x, L ≤ x → deriv q x = 0)
    (hquot : Integrable (fun x ↦ deriv q x / x))
    (hquot2 : MemLp (fun x ↦ deriv q x / x) 2 volume)
    (hmoment : Integrable (fun x ↦ x * deriv q x))
    (hmoment2 : MemLp (fun x ↦ x * deriv q x) 2 volume)
    (hqc : ContinuousOn q (Icc 0 L)) (hq0 : q 0 = 0) (hqL : q L = 0)
    (hfne : ∀ x ∈ Ioo 0 L, f x ≠ 0)
    (ht : IntegrableOn
      (dampingTransportIntegrand a v (deriv q) (deriv (deriv q))
        (derivativeEnergyWeight L f)) (Ioo 0 L))
    (hb : IntegrableOn (fun x ↦
      q x * deriv q x * (deriv (deriv v) x * derivativeEnergyWeight L f x)) (Ioo 0 L))
    (ha : IntegrableOn (fun x ↦ transportProfile c u x * deriv q x *
      (deriv (deriv f) x * derivativeEnergyWeight L f x)) (Ioo 0 L)) :
    (∫ x in Ioo 0 L, deriv q x * deriv (linearizedTransport 1 a a c c f v q u) x *
      derivativeEnergyWeight L f x) =
        derivativeLinearProduction L a c v (deriv (deriv v)) u (deriv (deriv f))
          q (deriv q) (deriv (deriv q)) (derivativeEnergyWeight L f) := by
  have hs := integrable_profile_stretching hp hquot2 hmoment2 hfne
  have hzero := Refined.integral_profile_stretching_eq_zero hL hp hqi hqd hqe hqs
    hquot hquot2 hmoment hmoment2 hqc hq hq0 hqL hfne
  have heq :
      (fun x ↦ deriv q x * deriv (linearizedTransport 1 a a c c f v q u) x *
        derivativeEnergyWeight L f x) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦
        dampingTransportIntegrand a v (deriv q) (deriv (deriv q))
            (derivativeEnergyWeight L f) x +
          q x * deriv q x * (deriv (deriv v) x * derivativeEnergyWeight L f x) +
          deriv (deriv u) x * f x * deriv q x * derivativeEnergyWeight L f x -
          transportProfile c u x * deriv q x *
            (deriv (deriv f) x * derivativeEnergyWeight L f x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [deriv_linearizedTransport_equal_rates (hf x hx) (hfX x hx) (hv x hx)
      (hvX x hx) (hq x hx).differentiableAt (hqX x hx) (hu x hx) (huX x hx)]
    unfold dampingTransportIntegrand
    ring
  have hadd := integral_add ht hb
  have haddS := integral_add (ht.add hb) hs
  have hsub := integral_sub ((ht.add hb).add hs) ha
  simp only [Pi.add_apply] at haddS hsub
  rw [integral_congr_ae heq, hsub, haddS, hadd, hzero, add_zero]
  rfl

end DeGregorio.LinearStability
