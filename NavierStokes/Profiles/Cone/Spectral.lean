/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Modulated.ProfileAssembly
import NavierStokes.Waves.Primary.Assembly.Representatives
import NavierStokes.Profiles.Residual.Leading.Stress
import NavierStokes.Base.Bounds.ChartJets
import CAS.ExactTactic

/-!
# From the profile cone to the primary spectral cone

Section 7.1 builds the tangential frame from the shear `g₀ = F₀(-a, b_s)`, with
`c₀² = (v_s - 2)/2`, and restates the stress cone of Lemma 4.5 as the pointwise condition
(7.1) on the leading stress. In the profile variables the signed axial shear is
`c = -2 X U_X / E`, the shear vector is `F·(-a, -c)`, and the leading stress is a positive
multiple of `(p₁ - a, p₂ - c)`. From these identities `spectral_cones_of_admissibleCone`
derives the primary reference and target cones, and `profile_spectral_cones` applies it to
the five-history profile stresses (`stressVector_eq_stocks`). The last part identifies the
shear vector of the coefficient-defined leading fields with the profile shear
(`leading_shear_eq_profile`). The field identities in the shear coordinates are closed by
SymLean's `cas` tactic.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.1: the frame from the shear `g₀` and the cone (7.1), from the stress cone of Lemma 4.5.
-/

open NavierStokes.PhaseCalculus (Slow)

noncomputable section

namespace NavierStokes.ProfileSpectralCone

open Set Function Filter
open scoped ContDiff Topology InnerProductSpace

/-- A speed `v_s = a(1 + (c/a)²) > 2` with `a > 0` gives `2a < a² + c²`. -/
private theorem two_mul_lt_of_speed {a c : ℝ} (ha : 0 < a) (hv : 2 < a * (1 + (c / a) ^ 2)) :
    2 * a < a ^ 2 + (-c) ^ 2 := by
  have he : a * (a * (1 + (c / a) ^ 2)) = a ^ 2 + c ^ 2 := by field_simp
  nlinarith [mul_lt_mul_of_pos_left hv ha]

/-- Under `v_s = a(1 + (c/a)²) > 2`, the unstable slope satisfies `c₀² = (v_s - 2)/2`, as in Section
7.1. -/
private theorem c0_sq_signedShear {F a c : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hv : 2 < a * (1 + (c / a) ^ 2)) :
    PrimaryRepresentatives.c0 F (F • !₂[-a, -c]) ^ 2 = (a * (1 + (c / a) ^ 2) - 2) / 2 := by
  have hr := PrimaryRepresentatives.referenceCone_of_shear_coordinates hF ha
    (two_mul_lt_of_speed ha hv)
  have hn0 : ‖F • !₂[-a, -c]‖ ≠ 0 := norm_ne_zero_iff.mpr hr.shear_ne_zero
  have hn : ‖F • !₂[-a, -c]‖ ^ 2 = F ^ 2 * (a ^ 2 + c ^ 2) := by
    have hh := EuclideanSpace.norm_sq_fin_two (F • !₂[-a, -c])
    change ‖F • !₂[-a, -c]‖ ^ 2 = (F * -a) ^ 2 + (F * -c) ^ 2 at hh
    rw [hh]
    ring
  have he : PrimaryRepresentatives.c0 F (F • !₂[-a, -c]) ^ 2 =
      -(PrimaryRepresentatives.coupling F (F • !₂[-a, -c]) + ‖F • !₂[-a, -c]‖) /
        PrimaryRepresentatives.coupling F (F • !₂[-a, -c]) := by
    rw [PrimaryRepresentatives.c0, div_pow, hr.lambda0_sq]
    field_simp [hr.coupling_neg.ne]
  rw [he, PrimaryRepresentatives.coupling_eq]
  change -((2 * F * (F * -a)) / ‖F • !₂[-a, -c]‖ + ‖F • !₂[-a, -c]‖) /
      ((2 * F * (F * -a)) / ‖F • !₂[-a, -c]‖) = _
  cas using hn

/-- `q(kj)/(-kd) = -(qj/d)` for `k ≠ 0`. -/
private theorem cancel_signed_scale (q k j d : ℝ) (hk : k ≠ 0) :
    q * (k * j) / (-k * d) = -(q * j / d) := by grind

/-- A direction `T` lies in the primary target cone when `aT₀ + cT₁ > 0` and
`(v_s - 2)(aT₁ - cT₀)² < 2(aT₀ + cT₁)²`; at an annulus edge `T` may be the limiting unit stress
direction. -/
private theorem targetCone_of_signedShear {F a c : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hv : 2 < a * (1 + (c / a) ^ 2)) (T : ℝ^2)
    (hin : 0 < a * T 0 + c * T 1)
    (hquad : (a * (1 + (c / a) ^ 2) - 2) * (a * T 1 - c * T 0) ^ 2 <
      2 * (a * T 0 + c * T 1) ^ 2) :
    PrimaryRepresentatives.TargetCone F (F • !₂[-a, -c]) T := by
  have hr := PrimaryRepresentatives.referenceCone_of_shear_coordinates hF ha
    (two_mul_lt_of_speed ha hv)
  have hk : 0 < F / ‖F • !₂[-a, -c]‖ :=
    div_pos hF (norm_pos_iff.mpr hr.shear_ne_zero)
  have hN : ⟪T, PrimaryRepresentatives.normalDirection (F • !₂[-a, -c])⟫_ℝ =
      -(F / ‖F • !₂[-a, -c]‖) * (a * T 0 + c * T 1) := by
    simp [PrimaryRepresentatives.normalDirection, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hK : ⟪T, PrimaryRepresentatives.transverseDirection (F • !₂[-a, -c])⟫_ℝ =
      (F / ‖F • !₂[-a, -c]‖) * (a * T 1 - c * T 0) := by
    simp [PrimaryRepresentatives.transverseDirection, PrimaryRepresentatives.normalDirection,
      MovingFrameODE.quarterTurn, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hsq : (PrimaryRepresentatives.c0 F (F • !₂[-a, -c]) * (a * T 1 - c * T 0)) ^ 2 <
      (a * T 0 + c * T 1) ^ 2 := by
    rw [mul_pow, c0_sq_signedShear hF ha hv]
    nlinarith only [hquad]
  constructor
  · rw [hN]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hk) hin
  · rw [PrimaryRepresentatives.targetRatio, hN, hK,
      cancel_signed_scale _ _ _ _ hk.ne', abs_neg, abs_div, abs_of_pos hin]
    exact (div_lt_one hin).mpr (abs_lt_of_sq_lt_sq hsq hin.le)

/-- The edge-collar convention uses the target tilt `T₁ / T₀` and the
signed shear tilt `c / a`. Its two strict scalar margins imply the
primary target cone. -/
theorem targetCone_of_tilt {F a c : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hv : 2 < a * (1 + (c / a) ^ 2)) (T : ℝ^2) (hT : 0 < T 0)
    (hin : 0 < 1 + (c / a) * (T 1 / T 0))
    (hgap : 0 < 2 * (1 + (c / a) * (T 1 / T 0)) ^ 2 -
      (a * (1 + (c / a) ^ 2) - 2) * (T 1 / T 0 - c / a) ^ 2) :
    PrimaryRepresentatives.TargetCone F (F • !₂[-a, -c]) T := by
  have hi : a * T 0 + c * T 1 = a * T 0 * (1 + (c / a) * (T 1 / T 0)) := by grind
  have ht : a * T 1 - c * T 0 = a * T 0 * (T 1 / T 0 - c / a) := by grind
  apply targetCone_of_signedShear hF ha hv T
  · rw [hi]
    exact mul_pos (mul_pos ha hT) hin
  · rw [hi, ht]
    have hm := mul_pos (sq_pos_of_pos (mul_pos ha hT)) hgap
    nlinarith only [hm]

/-- The admissible cone implies both the primary reference cone and the primary target cone (7.1)
for the stress `τ(p₁ - a, p₂ - c)`, with `τ > 0`. -/
private theorem spectral_cones_of_admissibleCone {F τ p₁ p₂ a c : ℝ} (hF : 0 < F) (hτ : 0 < τ)
    (h : TrueConeLoop.InAdmissibleCone p₁ p₂ a c) :
    PrimaryRepresentatives.ReferenceCone F (F • !₂[-a, -c]) ∧
      PrimaryRepresentatives.TargetCone F (F • !₂[-a, -c]) (τ • !₂[p₁ - a, p₂ - c]) := by
  have ha := h.1.ne'
  have hq := (ConeAlgebra.true_cone_iff h.2.1).mp h.2.2
  have hk := mul_pos hτ h.1
  have h0 : (τ • !₂[p₁ - a, p₂ - c]) 0 = τ * (p₁ - a) := by simp
  have h1 : (τ • !₂[p₁ - a, p₂ - c]) 1 = τ * (p₂ - c) := by simp
  have hi : a * (τ * (p₁ - a)) + c * (τ * (p₂ - c)) =
      τ * a * (p₁ + p₂ * (c / a) - a * (1 + (c / a) ^ 2)) := by cas
  have ht : a * (τ * (p₂ - c)) - c * (τ * (p₁ - a)) = τ * a * (p₂ - p₁ * (c / a)) := by cas
  refine ⟨PrimaryRepresentatives.referenceCone_of_shear_coordinates hF h.1
      (two_mul_lt_of_speed h.1 h.2.1),
    targetCone_of_signedShear hF h.1 h.2.1 _ ?_ ?_⟩ <;> rw [h0, h1, hi]
  · exact mul_pos hk (sub_pos.mpr hq.1)
  · rw [ht]
    calc
      _ = (τ * a) ^ 2 * ((a * (1 + (c / a) ^ 2) - 2) * (p₂ - p₁ * (c / a)) ^ 2) := by ring
      _ < (τ * a) ^ 2 * (2 * (p₁ + p₂ * (c / a) - a * (1 + (c / a) ^ 2)) ^ 2) :=
        mul_lt_mul_of_pos_left hq.2 (sq_pos_of_pos hk)
      _ = _ := by ring

/-! ## Profile histories and stresses -/

open ProfileHistories

/-- The leading stress coefficients `(T_θ, T_z)` as a vector in the tangential plane. -/
noncomputable def stressVector {D : RadialDomain} (P : Profiles D) (h : ℝ)
    (p : Point) : ℝ^2 := !₂[LeadingStress.theta P h p, LeadingStress.axial P h p]

/-- Where `f ≠ 0`, the leading stress is `f·(stock₁ - a, stock₂ - c)`, with the history stocks and
the angular and signed axial shears. -/
private theorem stressVector_eq_stocks {D : RadialDomain} (P : Profiles D) (h : ℝ) {p : Point}
    (hp : p ∈ D.carrier) (hX : 0 < p.1) (hf : P.f p ≠ 0) :
    stressVector P h p = P.f p •
      !₂[ActivationStocks.profileStockOne P h p - ModulatedCone.angularShear P.E p,
        ActivationStocks.profileStockTwo P h p - ModulatedCone.signedAxialShear P.E P.U p] := by
  have hs := NominalConeAssembly.modulated_shears_eq P hp hX hf
  ext i
  fin_cases i
  · change LeadingStress.theta P h p = P.f p * _
    rw [LeadingStress.theta_eq_lag_minus_slope P h hf, hs.1]
    rfl
  · change LeadingStress.axial P h p = P.f p * _
    rw [LeadingStress.axial_eq_lag_plus_slope P h hX hf, hs.2]
    unfold ActivationStocks.profileStockTwo LeadingStress.slopeB ActivationContinuation.shearB
    change P.f p * (p.1 * P.axialLag h p / (CoordinateAlgebra.L h p.2 * P.E p) +
      2 * p.1 * radialPartial P.U p / P.E p) =
      P.f p * (p.1 * P.axialLag h p / (CoordinateAlgebra.L h p.2 * P.E p) -
        -2 * p.1 * radialPartial P.U p / P.E p)
    ring

/-- If the history stocks and shears of the profile satisfy the admissible cone at a point, the
leading stress lies in the primary target cone and the shear in the primary reference cone. -/
theorem profile_spectral_cones {D : RadialDomain} (P : Profiles D) (h : ℝ) {p : Point}
    (hp : p ∈ D.carrier) (hX : 0 < p.1) (hf : 0 < P.f p) {F : ℝ} (hF : 0 < F)
    (hc : TrueConeLoop.InAdmissibleCone (ActivationStocks.profileStockOne P h p)
      (ActivationStocks.profileStockTwo P h p) (ModulatedCone.angularShear P.E p)
      (ModulatedCone.signedAxialShear P.E P.U p)) :
    PrimaryRepresentatives.ReferenceCone F
        (F • !₂[-ModulatedCone.angularShear P.E p, -ModulatedCone.signedAxialShear P.E P.U p]) ∧
      PrimaryRepresentatives.TargetCone F
        (F • !₂[-ModulatedCone.angularShear P.E p, -ModulatedCone.signedAxialShear P.E P.U p])
        (stressVector P h p) := by
  rw [stressVector_eq_stocks P h hp hX hf.ne']
  exact spectral_cones_of_admissibleCone hF hf hc

/-! ## Radial derivatives of the normalized leading fields -/

/-- Changing the radius `R` in the normalized coordinates `(q, X, η)` keeps `q` and `η` and sets
`X = (R²/2)/q`. -/
private theorem normalizedCoordinates_radial (h : ℝ) (p : Slow) (R : ℝ) :
    BaseChartJets.normalizedCoordinates h (R, p.2) =
      ((BaseChartJets.normalizedCoordinates h p).1,
        ((R ^ 2 / 2) / (BaseChartJets.normalizedCoordinates h p).1,
          (BaseChartJets.normalizedCoordinates h p).2.2)) := by rfl

/-- The radial slow derivative `slowR f` is the derivative of `R ↦ f(R, Z, T)`. -/
private theorem slowR_hasDerivAt {f : Slow → ℝ} {p : Slow}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun R ↦ f (R, p.2)) (PhaseCalculus.slowR f p) p.1 :=
  hf.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

/-- Chain rule for `R ↦ f((R²/2)/ρ, η)`: the derivative is `(R/ρ)·∂_X f`. -/
private theorem radial_composition_hasDerivAt {f : Point → ℝ} {rho eta R : ℝ}
    (hf : DifferentiableAt ℝ f ((R ^ 2 / 2) / rho, eta)) :
    HasDerivAt (fun r ↦ f ((r ^ 2 / 2) / rho, eta))
      (R / rho * SimilarityProfile.partialX f ((R ^ 2 / 2) / rho, eta)) R := by
  have hx : HasDerivAt (fun r : ℝ ↦ (r ^ 2 / 2) / rho) (R / rho) R := by cas
  convert! (LeadingStress.partialX_hasDerivAt hf).comp R hx using 1
  ring

/-- The radial slow derivative of the leading frequency is `q^{-A-1/2}/C·(R/q)·∂_X φ₀` in the
normalized coordinates. -/
private theorem leadingFrequency_slowR {h C : ℝ} {d : SlowBorelBase.Coefficients}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hd : SlowBorelBase.SmoothCoefficients d)
    {p : Slow} (hT : 0 < p.2.2) (hR : 0 < p.1) :
    PhaseCalculus.slowR (BaseChartJets.leadingFrequency h C d) p =
      (BaseChartJets.normalizedCoordinates h p).1 ^ (-CoordinateAlgebra.A h - 1 / 2) / C *
        (p.1 / (BaseChartJets.normalizedCoordinates h p).1 *
          SimilarityProfile.partialX (d.phi 0) (BaseChartJets.normalizedCoordinates h p).2) := by
  have hp := congrArg Prod.snd (normalizedCoordinates_radial h p p.1)
  change (BaseChartJets.normalizedCoordinates h p).2 =
    ((p.1 ^ 2 / 2) / (BaseChartJets.normalizedCoordinates h p).1,
      (BaseChartJets.normalizedCoordinates h p).2.2) at hp
  have hf := (hd.phi 0).differentiable (by simp) (BaseChartJets.normalizedCoordinates h p).2
  rw [hp] at hf
  have hr := (radial_composition_hasDerivAt hf).const_mul
    ((BaseChartJets.normalizedCoordinates h p).1 ^ (-CoordinateAlgebra.A h - 1 / 2) / C)
  have he : (fun R ↦ BaseChartJets.leadingFrequency h C d (R, p.2)) =ᶠ[𝓝 p.1]
      (fun R ↦ (BaseChartJets.normalizedCoordinates h p).1 ^ (-CoordinateAlgebra.A h - 1 / 2) / C *
        d.phi 0 ((R ^ 2 / 2) / (BaseChartJets.normalizedCoordinates h p).1,
          (BaseChartJets.normalizedCoordinates h p).2.2)) := by
    filter_upwards [Ioi_mem_nhds hR] with R hRp
    rw [BaseChartJets.leadingFrequency_eq (p := (R, p.2)) hh hh1 hT hRp,
      normalizedCoordinates_radial]
  rw [← hp] at hr
  have hs := BaseChartJets.normalizedCoordinates_smoothAt hh hh1 hT
  have hn := BaseChartJets.normalizedCoordinates_q_pos hh hh1 hT
  have hg : BaseChartJets.leadingFrequency h C d =ᶠ[𝓝 p]
      (fun q ↦ (BaseChartJets.normalizedCoordinates h q).1 ^ (-CoordinateAlgebra.A h - 1 / 2) / C *
        d.phi 0 (BaseChartJets.normalizedCoordinates h q).2) := by
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hR),
      continuous_snd.snd.continuousAt.eventually (Ioi_mem_nhds hT)] with q hqR hqT
    exact BaseChartJets.leadingFrequency_eq hh hh1 hqT hqR
  have hc : ContDiffAt ℝ ∞ (BaseChartJets.leadingFrequency h C d) p :=
    (((hs.fst.rpow_const_of_ne hn.ne').div_const C).mul
      ((hd.phi 0).contDiffAt.comp p hs.snd)).congr_of_eventuallyEq hg
  exact (slowR_hasDerivAt (hc.differentiableAt (by simp))).unique (hr.congr_of_eventuallyEq he)

/-- The radial slow derivative of the leading axial velocity is `q^{-A}·(R/q)·∂_X U₀` in the
normalized coordinates. -/
private theorem leadingAxial_slowR {h : ℝ} {d : SlowBorelBase.Coefficients}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hd : SlowBorelBase.SmoothCoefficients d)
    {p : Slow} (hT : 0 < p.2.2) :
    PhaseCalculus.slowR (BaseChartJets.leadingAxial h d) p =
      (BaseChartJets.normalizedCoordinates h p).1 ^ (-CoordinateAlgebra.A h) *
        (p.1 / (BaseChartJets.normalizedCoordinates h p).1 *
          SimilarityProfile.partialX (d.axial 0) (BaseChartJets.normalizedCoordinates h p).2) := by
  have hp := congrArg Prod.snd (normalizedCoordinates_radial h p p.1)
  change (BaseChartJets.normalizedCoordinates h p).2 =
    ((p.1 ^ 2 / 2) / (BaseChartJets.normalizedCoordinates h p).1,
      (BaseChartJets.normalizedCoordinates h p).2.2) at hp
  have hf := (hd.axial 0).differentiable (by simp) (BaseChartJets.normalizedCoordinates h p).2
  rw [hp] at hf
  have hr := (radial_composition_hasDerivAt hf).const_mul
    ((BaseChartJets.normalizedCoordinates h p).1 ^ (-CoordinateAlgebra.A h))
  have he : (fun R ↦ BaseChartJets.leadingAxial h d (R, p.2)) =
      (fun R ↦ (BaseChartJets.normalizedCoordinates h p).1 ^ (-CoordinateAlgebra.A h) *
        d.axial 0 ((R ^ 2 / 2) / (BaseChartJets.normalizedCoordinates h p).1,
          (BaseChartJets.normalizedCoordinates h p).2.2)) := by rfl
  rw [← hp, ← he] at hr
  have hs := BaseChartJets.normalizedCoordinates_smoothAt hh hh1 hT
  have hn := BaseChartJets.normalizedCoordinates_q_pos hh hh1 hT
  have hc : ContDiffAt ℝ ∞ (BaseChartJets.leadingAxial h d) p :=
    (hs.fst.rpow_const_of_ne hn.ne').mul ((hd.axial 0).contDiffAt.comp p hs.snd)
  exact (slowR_hasDerivAt (hc.differentiableAt (by simp))).unique hr

/-- The normalized radial coordinate is `X = R²/(2q)`. -/
private theorem normalized_X_eq (h : ℝ) (p : Slow) :
    (BaseChartJets.normalizedCoordinates h p).2.1 =
      p.1 ^ 2 / (2 * (BaseChartJets.normalizedCoordinates h p).1) := by
  rw [BaseChartJets.normalizedCoordinates_eq]
  unfold SimilarityHomogeneity.chartX SimilarityCoordinates.coordinateX
    SimilarityHomogeneity.chartQ
  ring

/-- For `0 < h < 1/2`, `T > 0` and `R > 0`, the normalized radial coordinate is positive. -/
theorem normalized_X_pos {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : Slow} (hT : 0 < p.2.2) (hR : 0 < p.1) :
    0 < (BaseChartJets.normalizedCoordinates h p).2.1 := by
  rw [normalized_X_eq]
  exact div_pos (sq_pos_of_pos hR)
    (mul_pos (by norm_num) (BaseChartJets.normalizedCoordinates_q_pos hh hh1 hT))

/-- If `φ₀ = C·f` and `U₀ = U` near the normalized point, the shear vector of the leading fields
equals the leading frequency times the profile shear `(-a, -c)`. -/
theorem leading_shear_eq_profile {D : RadialDomain} (P : Profiles D)
    {h C : ℝ} {d : SlowBorelBase.Coefficients}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hC : C ≠ 0) (hd : SlowBorelBase.SmoothCoefficients d)
    {p : Slow} (hT : 0 < p.2.2) (hR : 0 < p.1)
    (hp : (BaseChartJets.normalizedCoordinates h p).2 ∈ D.carrier)
    (hf : P.f (BaseChartJets.normalizedCoordinates h p).2 ≠ 0)
    (hphi : (fun X ↦ d.phi 0 (X, (BaseChartJets.normalizedCoordinates h p).2.2))
      =ᶠ[𝓝 (BaseChartJets.normalizedCoordinates h p).2.1]
      (fun X ↦ C * P.f (X, (BaseChartJets.normalizedCoordinates h p).2.2)))
    (hU : (fun X ↦ d.axial 0 (X, (BaseChartJets.normalizedCoordinates h p).2.2))
      =ᶠ[𝓝 (BaseChartJets.normalizedCoordinates h p).2.1]
      (fun X ↦ P.U (X, (BaseChartJets.normalizedCoordinates h p).2.2))) :
    PhaseEstimates.shearVector (BaseChartJets.leadingFrequency h C d)
        (BaseChartJets.leadingAxial h d) p =
      BaseChartJets.leadingFrequency h C d p •
        !₂[-ModulatedCone.angularShear P.E (BaseChartJets.normalizedCoordinates h p).2,
          -ModulatedCone.signedAxialShear P.E P.U (BaseChartJets.normalizedCoordinates h p).2] := by
  let w := (BaseChartJets.normalizedCoordinates h p).2
  let rho := (BaseChartJets.normalizedCoordinates h p).1
  have hrho : 0 < rho := BaseChartJets.normalizedCoordinates_q_pos hh hh1 hT
  have hX : 0 < w.1 := normalized_X_pos hh hh1 hT hR
  have hphi0 : d.phi 0 w = C * P.f w := hphi.eq_of_nhds
  have hfx := LeadingStress.partialX_hasDerivAt
    ((P.f_smooth.contDiffAt (D.isOpen.mem_nhds hp)).differentiableAt (by simp))
  have hux := LeadingStress.partialX_hasDerivAt
    ((P.U_smooth.contDiffAt (D.isOpen.mem_nhds hp)).differentiableAt (by simp))
  have hphiX : SimilarityProfile.partialX (d.phi 0) w = C * SimilarityProfile.partialX P.f w :=
    (LeadingStress.partialX_hasDerivAt ((hd.phi 0).differentiable (by simp) w)).unique
      ((hfx.const_mul C).congr_of_eventuallyEq hphi)
  have hUX : SimilarityProfile.partialX (d.axial 0) w = SimilarityProfile.partialX P.U w :=
    (LeadingStress.partialX_hasDerivAt ((hd.axial 0).differentiable (by simp) w)).unique
      (hux.congr_of_eventuallyEq hU)
  have hF : BaseChartJets.leadingFrequency h C d p =
      rho ^ (-CoordinateAlgebra.A h - 1 / 2) * P.f w := by
    rw [BaseChartJets.leadingFrequency_eq hh hh1 hT hR, hphi0]
    dsimp only [rho]
    field_simp
  have hFX : PhaseCalculus.slowR (BaseChartJets.leadingFrequency h C d) p =
      rho ^ (-CoordinateAlgebra.A h - 1 / 2) * (p.1 / rho * SimilarityProfile.partialX P.f w) := by
    rw [leadingFrequency_slowR hh hh1 hd hT hR, hphiX]
    dsimp only [rho]
    field_simp
  have hGX : PhaseCalculus.slowR (BaseChartJets.leadingAxial h d) p =
      rho ^ (-CoordinateAlgebra.A h) * (p.1 / rho * SimilarityProfile.partialX P.U w) := by
    rw [leadingAxial_slowR hh hh1 hd hT, hUX]
  have hw : w.1 = p.1 ^ 2 / (2 * rho) := normalized_X_eq h p
  have hsqrt : Real.sqrt (2 * w.1) = p.1 / Real.sqrt rho := by
    have he : 2 * w.1 = p.1 ^ 2 / rho := by rw [hw]; ring
    rw [he, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hR.le]
  have hpow : rho ^ (-CoordinateAlgebra.A h - 1 / 2) =
      rho ^ (-CoordinateAlgebra.A h) / Real.sqrt rho := by cas
  have hs := NominalConeAssembly.modulated_shears_eq P hp hX hf
  rw [hs.1, hs.2]
  ext i
  fin_cases i
  · change p.1 * PhaseCalculus.slowR (BaseChartJets.leadingFrequency h C d) p =
      BaseChartJets.leadingFrequency h C d p * (-ActivationContinuation.shearA P w)
    rw [hFX, hF]
    unfold ActivationContinuation.shearA
    change p.1 * (rho ^ (-CoordinateAlgebra.A h - 1 / 2) * (p.1 / rho * radialPartial P.f w)) =
      rho ^ (-CoordinateAlgebra.A h - 1 / 2) * P.f w * (-(-2 * w.1 * radialPartial P.f w / P.f w))
    rw [hw]
    field_simp [show P.f w ≠ 0 from hf, hrho.ne']
  · change PhaseCalculus.slowR (BaseChartJets.leadingAxial h d) p =
      BaseChartJets.leadingFrequency h C d p * (-ActivationContinuation.shearB P w)
    rw [hGX, hF]
    unfold ActivationContinuation.shearB Profiles.E
    change rho ^ (-CoordinateAlgebra.A h) * (p.1 / rho * radialPartial P.U w) =
      rho ^ (-CoordinateAlgebra.A h - 1 / 2) * P.f w *
        (-(-2 * w.1 * radialPartial P.U w / (Real.sqrt (2 * w.1) * P.f w)))
    rw [hpow, hsqrt, hw]
    field_simp [show P.f w ≠ 0 from hf, hrho.ne', hR.ne', (Real.sqrt_pos.mpr hrho).ne']

/-! ## Uniform choices on a compact reference set -/

/-- The signed shear `F·(-a, -c)` is continuous on `K` when `F`, `a`, `c` are. -/
theorem signedShear_continuousOn {K : Set Slow} {F a c : Slow → ℝ}
    (hF : ContinuousOn F K) (ha : ContinuousOn a K) (hc : ContinuousOn c K) :
    ContinuousOn (fun p ↦ F p • !₂[-a p, -c p]) K := by fun_prop

end NavierStokes.ProfileSpectralCone
