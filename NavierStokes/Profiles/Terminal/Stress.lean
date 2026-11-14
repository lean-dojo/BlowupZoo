/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Residual.Leading.Stress
import NavierStokes.Profiles.Radial.HeatProfile
import NavierStokes.Profiles.Outgoing.Tail.Basic
import NavierStokes.Analysis.Parametric.Extension.FlatFactor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import CAS.ExactTactic
import PDE.Analysis.Calculus.Primitive.Improper
import CAS.CEGA

/-!
# The terminal heat tail and its backward stress

The terminal profile is the swirl heat carrier `K` of Lemma A.6 times a logarithmic flattening
factor `f_o(log X)`. Since `K` solves the heat equation, the angular residual of `K f_o` reduces
to a time term and the viscous terms of (A.52). The backward stress primitive of (A.46) is defined
directly as an integral to infinity; integrating the viscous terms by parts gives (A.54), and a
positive, decreasing carrier gives a lower bound by the remaining mass `1 - f_o`. The forward and
backward primitives agree exactly under the zero total moment condition of Lemma A.8. The last
part factors the outgoing taper and its slope through the flat edge `exp(-4/δ²)`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma A.8 and the proof of Proposition A.10: the residual (A.52), the backward stress (A.46) and
  the formula (A.54).
-/

open NavierStokes.SimilarityProfile (PhysicalPoint PhysicalProfile)

noncomputable section

namespace NavierStokes.TerminalStress

open Set Filter MeasureTheory
open SimilarityProfile (partialT partialS partialZ)
open scoped Topology ContDiff
open PDE.Analysis (hasDerivAt_integral_Ioi)

/-- The radial-viscosity terms `-K(f'' + f'/r) - 2K'f'` left in the angular residual of `K f` after
the heat equation for `K` cancels, compare (A.52). -/
noncomputable def viscousResidual (K f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -K r * (deriv (deriv f) r + deriv f r / r) - 2 * deriv K r * deriv f r

/-- The boundary term `r² K f'` of the integration by parts. -/
noncomputable def boundary (K f : ℝ → ℝ) (r : ℝ) : ℝ := r ^ 2 * K r * deriv f r

/-- The integrand `(rK - r²K') f'` left after integrating the viscous terms by parts, compare
(A.54). -/
noncomputable def correction (K f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (r * K r - r ^ 2 * deriv K r) * deriv f r

/-- The backward stress primitive `r⁻² ∫ᵣ^∞ u² R(u) du` of (A.46). -/
noncomputable def backwardStress (R : ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ u in Ioi r, u ^ 2 * R u) / r ^ 2

/-- The backward stress of `T + viscousResidual` is `K f' + r⁻²(∫ᵣ^∞ u² T + ∫ᵣ^∞ (uK - u²K') f')`,
the formula (A.54). -/
private theorem backwardStress_formula {K f T : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hK : ∀ u ∈ Ici r, DifferentiableAt ℝ K u)
    (hf : ∀ u ∈ Ici r, ContDiffAt ℝ 2 f u)
    (hv : IntegrableOn (fun u ↦ u ^ 2 * viscousResidual K f u) (Ioi r))
    (hc : IntegrableOn (correction K f) (Ioi r))
    (ht : IntegrableOn (fun u ↦ u ^ 2 * T u) (Ioi r))
    (hboundary : Tendsto (boundary K f) atTop (𝓝 0)) :
    backwardStress (fun u ↦ T u + viscousResidual K f u) r =
      K r * deriv f r +
        ((∫ u in Ioi r, u ^ 2 * T u) + ∫ u in Ioi r, correction K f u) / r ^ 2 := by
  have hd : ∀ u ∈ Ici r, HasDerivAt (boundary K f)
      (correction K f u - u ^ 2 * viscousResidual K f u) u := fun u hu ↦ by
    have hu0 := (hr.trans_le hu).ne'
    have hdf := ((hf u hu).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    refine ((((hasDerivAt_id u).fun_pow 2).fun_mul (hK u hu).hasDerivAt).fun_mul
      hdf.hasDerivAt).congr_deriv ?_
    unfold correction viscousResidual
    cas
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hc.sub hv) hboundary
  rw [integral_sub hc hv] at he
  unfold backwardStress
  simp_rw [mul_add]
  rw [integral_add ht hv, show (∫ u in Ioi r, u ^ 2 * viscousResidual K f u) =
    boundary K f r + ∫ u in Ioi r, correction K f u by linarith]
  unfold boundary
  cas

/-- Lower bound by the remaining mass: if `c f' ≤ u² T` beyond `r`, `f → 1`, `K` is positive and
decreasing and `f` increasing, then the backward stress is at least `(c/r²)(1 - f(r))`. -/
theorem backwardStress_ge_mass {K f T : ℝ → ℝ} {r c : ℝ} (hr : 0 < r)
    (hK : ∀ u ∈ Ici r, DifferentiableAt ℝ K u)
    (hf : ∀ u ∈ Ici r, ContDiffAt ℝ 2 f u)
    (hv : IntegrableOn (fun u ↦ u ^ 2 * viscousResidual K f u) (Ioi r))
    (hc : IntegrableOn (correction K f) (Ioi r))
    (ht : IntegrableOn (fun u ↦ u ^ 2 * T u) (Ioi r))
    (hboundary : Tendsto (boundary K f) atTop (𝓝 0))
    (hfi : IntegrableOn (deriv f) (Ioi r)) (hflim : Tendsto f atTop (𝓝 1))
    (hKpos : ∀ u ∈ Ici r, 0 ≤ K u) (hKdec : ∀ u ∈ Ioi r, deriv K u ≤ 0)
    (hfinc : ∀ u ∈ Ici r, 0 ≤ deriv f u)
    (hcompare : ∀ u ∈ Ioi r, c * deriv f u ≤ u ^ 2 * T u) :
    (c / r ^ 2) * (1 - f r) ≤
      backwardStress (fun u ↦ T u + viscousResidual K f u) r := by
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u hu ↦ ((hf u hu).differentiableAt (by norm_num)).hasDerivAt) hfi hflim
  have hcomp : c * (1 - f r) ≤ ∫ u in Ioi r, u ^ 2 * T u := by
    simpa only [integral_const_mul, hFTC] using
      setIntegral_mono_on (hfi.const_mul c) ht measurableSet_Ioi hcompare
  have hc0 : 0 ≤ ∫ u in Ioi r, correction K f u :=
    setIntegral_nonneg measurableSet_Ioi fun u (hu : r < u) ↦
      mul_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (hKdec u hu)).trans
        (mul_nonneg (hr.le.trans hu.le) (hKpos u hu.le)))) (hfinc u hu.le)
  have hb0 : 0 ≤ K r * deriv f r := mul_nonneg (hKpos r self_mem_Ici) (hfinc r self_mem_Ici)
  rw [backwardStress_formula hr hK hf hv hc ht hboundary]
  have hi := div_le_div_of_nonneg_right (hcomp.trans (le_add_of_nonneg_right hc0)) (sq_nonneg r)
  calc
    _ = c * (1 - f r) / r ^ 2 := by ring
    _ ≤ ((∫ u in Ioi r, u ^ 2 * T u) + ∫ u in Ioi r, correction K f u) / r ^ 2 := hi
    _ ≤ _ := le_add_of_nonneg_left hb0

/-- The heat carrier `K(r, t) = C × radialProfile_a(1 - t, r)`, with an arbitrary fixed
normalization `C`, compare (A.33). -/
noncomputable def heatAmplitude (C a t r : ℝ) : ℝ :=
  C * RadialHeatProfile.radialProfile a (1 - t) r

/-- The heat carrier is positive. -/
theorem heatAmplitude_pos {C a t r : ℝ} (hC : 0 < C) (ha : 1 < a)
    (ht : t < 1) (hr : 0 < r) : 0 < heatAmplitude C a t r := by
  unfold heatAmplitude RadialHeatProfile.radialProfile RadialHeatProfile.spatialProfile
  exact mul_pos hC (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (RadialHeatProfile.profile_pos ha (by positivity)))

/-- The heat carrier decreases in `r`. -/
theorem heatAmplitude_deriv_neg {C a t r : ℝ} (hC : 0 < C) (ha : 1 < a)
    (ht : t < 1) (hr : 0 < r) : deriv (heatAmplitude C a t) r < 0 :=
  RadialHeatProfile.scaled_radialProfile_derivative_neg hC ha (sub_pos.mpr ht) hr

/-- Second derivative of a product. -/
private theorem deriv_deriv_mul {f g : ℝ → ℝ} {r : ℝ}
    (hf : ContDiffAt ℝ 2 f r) (hg : ContDiffAt ℝ 2 g r) :
    deriv (deriv (fun u ↦ f u * g u)) r =
      deriv (deriv f) r * g r + 2 * deriv f r * deriv g r + f r * deriv (deriv g) r := by
  have h := iteratedDeriv_mul (n := 2) hf hg
  norm_num [iteratedDeriv_succ', Finset.sum_range_succ] at h
  linear_combination h

/-- The heat carrier is smooth in `r` at positive radii before the singular time. -/
theorem heatAmplitude_contDiffAt (C : ℝ) {a t r : ℝ} (ha : 1 < a)
    (ht : t < 1) (hr : 0 < r) : ContDiffAt ℝ ∞ (heatAmplitude C a t) r := by
  have hτ : 0 < 1 - t := sub_pos.mpr ht
  have hn : {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} ∈ 𝓝 (r, 1 - t) := by
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hr),
      continuousAt_snd.eventually (Ioi_mem_nhds hτ)] with p hp hq
    exact ⟨hp, hq.le⟩
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ RadialHeatProfile.radialProfile a p.2 p.1)
      (r, 1 - t) := (RadialHeatProfile.radialProfile_joint_contDiffOn ha).contDiffAt hn
  have he : ContDiffAt ℝ ∞ (fun u ↦ RadialHeatProfile.radialProfile a (1 - t) u) r :=
    hd.comp (f := fun u : ℝ ↦ (u, 1 - t)) r (contDiffAt_id.prodMk contDiffAt_const)
  exact contDiffAt_const.mul he

/-- For the product `K f`, the swirl heat operator leaves `K ∂ₜf` plus the viscous residual, since
`K` solves the heat equation. -/
private theorem heat_times_factor_residual (C : ℝ) {a t r : ℝ} (ha : 1 < a)
    (ht : t < 1) (hr : 0 < r) {f : ℝ → ℝ → ℝ}
    (hft : DifferentiableAt ℝ (fun t ↦ f t r) t) (hfr : ContDiffAt ℝ 2 (f t) r) :
    deriv (fun u ↦ heatAmplitude C a u r * f u r) t -
      (deriv (deriv (fun u ↦ heatAmplitude C a t u * f t u)) r +
        deriv (fun u ↦ heatAmplitude C a t u * f t u) r / r -
        heatAmplitude C a t r * f t r / r ^ 2) =
      heatAmplitude C a t r * deriv (fun u ↦ f u r) t +
        viscousResidual (heatAmplitude C a t) (f t) r := by
  have hKr : ContDiffAt ℝ 2 (heatAmplitude C a t) r :=
    (heatAmplitude_contDiffAt C ha ht hr).of_le (WithTop.coe_le_coe.mpr le_top)
  have hKt : DifferentiableAt ℝ (fun t ↦ heatAmplitude C a t r) t :=
    (((RadialHeatProfile.radialProfile_hasDerivAt_time ha (sub_pos.mpr ht) hr).comp t
      ((hasDerivAt_id t).const_sub 1)).const_mul C).differentiableAt
  have hheat : deriv (fun t ↦ heatAmplitude C a t r) t =
      deriv (deriv (heatAmplitude C a t)) r + deriv (heatAmplitude C a t) r / r -
        heatAmplitude C a t r / r ^ 2 := by
    unfold heatAmplitude
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      RadialHeatProfile.scaled_forward_radial_heat_equation C ha ht hr
  rw [deriv_fun_mul hKt hft, deriv_deriv_mul hKr hfr,
      deriv_fun_mul (hKr.differentiableAt (by norm_num))
      (hfr.differentiableAt (by norm_num)), hheat]
  unfold viscousResidual
  ring

/-- The physical point with radius `r`, that is `s = r²/2`. -/
noncomputable def radiusPoint (t r z : ℝ) : PhysicalPoint := (t, (r ^ 2 / 2, z))

/-- The radial slice `r ↦ G(t, r²/2, z)`. -/
noncomputable def radialSlice (G : PhysicalProfile) (t z : ℝ) (r : ℝ) : ℝ :=
  G (radiusPoint t r z)

/-- `r ↦ (t, r²/2, z)` is smooth. -/
theorem radiusPoint_contDiff (t z : ℝ) : ContDiff ℝ ∞ (fun r ↦ radiusPoint t r z) :=
  contDiff_const.prodMk (((contDiff_id.pow 2).div_const 2).prodMk contDiff_const)

/-- Chain rule: the `r`-derivative of the slice is `r ∂ₛG`. -/
theorem radialSlice_hasDerivAt {G : PhysicalProfile} {t r z : ℝ}
    (hG : DifferentiableAt ℝ G (radiusPoint t r z)) :
    HasDerivAt (radialSlice G t z) (r * partialS G (radiusPoint t r z)) r := by
  have hc := (hasDerivAt_const r t).prodMk
    ((RadialHeatProfile.radiusSquared_hasDerivAt r).prodMk (hasDerivAt_const r z))
  have hd := hG.hasFDerivAt.comp_hasDerivAt r hc
  apply hd.congr_deriv
  rw [show (0, (r, 0)) = r • ((0, (1, 0)) : PhysicalPoint) by ext <;> simp, map_smul]
  rfl

/-- The time derivative of `G` along a fixed spatial point is `∂ₜG`. -/
theorem timeSlice_hasDerivAt {G : PhysicalProfile} {p : PhysicalPoint}
    (hG : DifferentiableAt ℝ G p) :
    HasDerivAt (fun t ↦ G (t, p.2)) (partialT G p) p.1 :=
  hG.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

/-- `∂ₛG` loses one order of smoothness. -/
theorem partialS_contDiffAt {G : PhysicalProfile} {p : PhysicalPoint} {m n : WithTop ℕ∞}
    (hG : ContDiffAt ℝ n G p) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (partialS G) p :=
  (hG.fderiv_right hmn).clm_apply contDiffAt_const

/-- The second `r`-derivative of the slice is `∂ₛG + r² ∂ₛ²G`. -/
theorem radialSlice_second {G : PhysicalProfile} {t r z : ℝ}
    (hG : ContDiffAt ℝ 2 G (radiusPoint t r z)) :
    deriv (deriv (radialSlice G t z)) r =
      partialS G (radiusPoint t r z) + r ^ 2 * partialS (partialS G) (radiusPoint t r z) := by
  have he : deriv (radialSlice G t z) =ᶠ[𝓝 r]
      (fun u ↦ u * partialS G (radiusPoint t u z)) := by
    have hn := (radiusPoint_contDiff t z).continuous.continuousAt.eventually
      (hG.eventually (by norm_num))
    filter_upwards [hn] with u hu
    exact (radialSlice_hasDerivAt (hu.differentiableAt (by norm_num))).deriv
  have hg1 := (partialS_contDiffAt hG (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd := (hasDerivAt_id r).mul (radialSlice_hasDerivAt hg1)
  exact ((hd.congr_of_eventuallyEq he).deriv).trans
      (by simp only [id_eq, one_mul, radialSlice]; ring)

/-- The terminal flattening factor `f(log X)` as a function of the physical point. -/
noncomputable def flattening (h : ℝ) (f : ℝ → ℝ) (p : PhysicalPoint) : ℝ :=
  f (Real.log (SimilarityProfile.X h p))

/-- The flattening factor is `C²` where `f` is, before the singular time and off the axis. -/
theorem flattening_contDiffAt {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f (Real.log (SimilarityProfile.X h p))) :
    ContDiffAt ℝ 2 (flattening h f) p := by
  have hX : ContDiffAt ℝ ∞ (SimilarityProfile.X h) p :=
    (SimilarityProfile.inner_smoothAt hh hh1 ht).fst
  have hXpos : 0 < SimilarityProfile.X h p := div_pos hs (SimilarityProfile.q_pos hh hh1 ht)
  exact hf.comp p ((hX.log hXpos.ne').of_le (WithTop.coe_le_coe.mpr le_top))

/-- The radial derivative of the flattening factor is `2f'(log X)/r`. -/
theorem flattening_radial_hasDerivAt {h t r z : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (ht : t < 1) (hr : 0 < r) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (Real.log (SimilarityProfile.X h (radiusPoint t r z)))) :
    HasDerivAt (radialSlice (flattening h f) t z)
      (2 * deriv f (Real.log (SimilarityProfile.X h (radiusPoint t r z))) / r) r := by
  have hq := SimilarityProfile.q_pos hh hh1 (p := radiusPoint t r z) ht
  have hx : HasDerivAt (fun u ↦ Real.log (SimilarityProfile.X h (radiusPoint t u z)))
      (2 / r) r := by
    change HasDerivAt
      (fun u ↦ Real.log (u ^ 2 / 2 / SimilarityProfile.q h (radiusPoint t r z))) (2 / r) r
    cas
  convert! hf.hasDerivAt.comp r hx using 1
  ring

/-- The angular residual of `K f_o`, before axial viscosity, is `K f_o'(log X)/(qL)` plus the
viscous residual. -/
theorem terminal_radial_residual (C : ℝ) {h t r z : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (ht : t < 1) (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f (Real.log (SimilarityProfile.X h (radiusPoint t r z)))) :
    deriv (fun u ↦ heatAmplitude C (1 + h) u r * flattening h f (radiusPoint u r z)) t -
      (deriv (deriv (fun u ↦ heatAmplitude C (1 + h) t u * radialSlice (flattening h f) t z u)) r +
        deriv (fun u ↦ heatAmplitude C (1 + h) t u * radialSlice (flattening h f) t z u) r / r -
        heatAmplitude C (1 + h) t r * radialSlice (flattening h f) t z r / r ^ 2) =
      heatAmplitude C (1 + h) t r *
        (deriv f (Real.log (SimilarityProfile.X h (radiusPoint t r z))) /
          (SimilarityProfile.q h (radiusPoint t r z) *
            CoordinateAlgebra.L h (SimilarityProfile.eta h (radiusPoint t r z)))) +
        viscousResidual (heatAmplitude C (1 + h) t) (radialSlice (flattening h f) t z) r := by
  have hs : 0 < (radiusPoint t r z).2.1 := by dsimp [radiusPoint]; positivity
  have hflat := flattening_contDiffAt hh hh1 (p := radiusPoint t r z) ht hs hf
  have hXpos : 0 < SimilarityProfile.X h (radiusPoint t r z) :=
    div_pos hs (SimilarityProfile.q_pos hh hh1 ht)
  have hft : HasDerivAt (fun s ↦ flattening h f (s, (radiusPoint t r z).2))
      (deriv f (Real.log (SimilarityProfile.X h (radiusPoint t r z))) /
        (SimilarityProfile.q h (radiusPoint t r z) *
          CoordinateAlgebra.L h (SimilarityProfile.eta h (radiusPoint t r z)))) t := by
    refine ((hf.differentiableAt (by norm_num)).hasDerivAt.comp t
      ((SimilarityProfile.X_hasDerivAt_time hh hh1 (p := radiusPoint t r z) ht).log
        hXpos.ne')).congr_deriv ?_
    unfold CoordinateAlgebra.xTime
    simp only [Prod.eta]
    rw [div_right_comm, div_self hXpos.ne']
    ring
  have hfr : ContDiffAt ℝ 2 (radialSlice (flattening h f) t z) r :=
    hflat.comp r ((radiusPoint_contDiff t z).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have he := heat_times_factor_residual C (f := fun u v ↦ flattening h f (radiusPoint u v z))
    (by linarith : 1 < 1 + h) ht hr hft.differentiableAt hfr
  have hft' := hft.deriv
  change deriv (fun u ↦ flattening h f (radiusPoint u r z)) t = _ at hft'
  rwa [hft'] at he

/-- The heat carrier in the regular coordinate `s`. -/
noncomputable def physicalHeat (C a : ℝ) (p : PhysicalPoint) : ℝ :=
  C * RadialHeatProfile.spatialProfile a (1 - p.1) p.2.1

/-- The regular Cartesian swirl coefficient `F = K f_o/√(2s)`, so that the angular velocity is
`r F`. -/
noncomputable def swirlCoefficient (C h : ℝ) (f : ℝ → ℝ) (p : PhysicalPoint) : ℝ :=
  physicalHeat C (1 + h) p * flattening h f p / Real.sqrt (2 * p.2.1)

/-- The heat carrier is smooth in the physical variables off the axis before the singular time. -/
theorem physicalHeat_contDiffAt (C : ℝ) {a : ℝ} (ha : 1 < a) {p : PhysicalPoint}
    (ht : p.1 < 1) (hs : 0 < p.2.1) : ContDiffAt ℝ ∞ (physicalHeat C a) p := by
  have hτ : 0 < 1 - p.1 := sub_pos.mpr ht
  have hn : {y : ℝ × ℝ | 0 < y.1 ∧ 0 ≤ y.2} ∈ 𝓝 (p.2.1, 1 - p.1) := by
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hs),
      continuousAt_snd.eventually (Ioi_mem_nhds hτ)] with y hy hq
    exact ⟨hy, hq.le⟩
  have hd : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ ↦ RadialHeatProfile.spatialProfile a y.2 y.1)
      (p.2.1, 1 - p.1) := (RadialHeatProfile.spatialProfile_joint_contDiffOn ha).contDiffAt hn
  have he : ContDiffAt ℝ ∞ (fun y : PhysicalPoint ↦
      RadialHeatProfile.spatialProfile a (1 - y.1) y.2.1) p :=
    hd.comp (f := fun y : PhysicalPoint ↦ (y.2.1, 1 - y.1)) p
      (contDiffAt_snd.fst.prodMk (contDiffAt_const.sub contDiffAt_fst))
  exact contDiffAt_const.mul he

/-- The leading angular residual of the terminal profile: time term plus viscous residual. -/
noncomputable def leadingResidual (C h : ℝ) (f : ℝ → ℝ) (t r z : ℝ) : ℝ :=
  heatAmplitude C (1 + h) t r *
    (deriv f (Real.log (SimilarityProfile.X h (radiusPoint t r z))) /
      (SimilarityProfile.q h (radiusPoint t r z) *
        CoordinateAlgebra.L h (SimilarityProfile.eta h (radiusPoint t r z)))) +
    viscousResidual (heatAmplitude C (1 + h) t) (radialSlice (flattening h f) t z) r

/-- The residual of the swirl coefficient is the leading residual: the regular Cartesian swirl
derivatives give the cylindrical operator `∂ᵣ² + r⁻¹∂ᵣ - r⁻²` applied to `r F = K f_o`. -/
theorem swirlCoefficient_leading_residual (C : ℝ) {h t r z : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1) (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f (Real.log (SimilarityProfile.X h (radiusPoint t r z)))) :
    r * (partialT (swirlCoefficient C h f) (radiusPoint t r z) -
      2 * (radiusPoint t r z).2.1 *
          partialS (partialS (swirlCoefficient C h f)) (radiusPoint t r z) -
        4 *
            partialS (swirlCoefficient C h f)
            (radiusPoint t r z)) = leadingResidual C h f t r z := by
  have hs : 0 < (radiusPoint t r z).2.1 := by dsimp [radiusPoint]; positivity
  have hF : ContDiffAt ℝ 2 (swirlCoefficient C h f) (radiusPoint t r z) :=
    ((((physicalHeat_contDiffAt C (by linarith) ht hs).of_le (WithTop.coe_le_coe.mpr le_top)).mul
      (flattening_contDiffAt hh hh1 ht hs hf)).div
      ((contDiffAt_const.mul contDiffAt_snd.fst).sqrt (by positivity))
      (ne_of_gt (Real.sqrt_pos.2 (by positivity))))
  have hFs : ContDiffAt ℝ 2 (radialSlice (swirlCoefficient C h f) t z) r :=
    hF.comp r ((radiusPoint_contDiff t z).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hd1 : deriv (fun u ↦ u * radialSlice (swirlCoefficient C h f) t z u) r =
      radialSlice (swirlCoefficient C h f) t z r +
        r * deriv (radialSlice (swirlCoefficient C h f) t z) r := by
    simpa only [one_mul, id_eq] using
      ((hasDerivAt_id r).fun_mul ((hFs.differentiableAt (by norm_num)).hasDerivAt)).deriv
  have htime : deriv (fun u ↦ r * swirlCoefficient C h f (radiusPoint u r z)) t =
      r * partialT (swirlCoefficient C h f) (radiusPoint t r z) :=
    ((timeSlice_hasDerivAt (hF.differentiableAt (by norm_num))).const_mul r).deriv
  have hamp : ∀ t' {u : ℝ}, 0 < u → u * swirlCoefficient C h f (radiusPoint t' u z) =
      heatAmplitude C (1 + h) t' u * radialSlice (flattening h f) t' z u := fun t' u hu ↦ by
    have hsqrt : Real.sqrt (2 * (u ^ 2 / 2)) = u := by cas
    unfold swirlCoefficient physicalHeat radiusPoint heatAmplitude RadialHeatProfile.radialProfile
      radialSlice
    dsimp only
    rw [hsqrt]
    simp only [radiusPoint]
    field_simp
  have hop : r * (partialT (swirlCoefficient C h f) (radiusPoint t r z) -
      2 * (radiusPoint t r z).2.1 *
          partialS (partialS (swirlCoefficient C h f)) (radiusPoint t r z) -
        4 * partialS (swirlCoefficient C h f) (radiusPoint t r z)) =
      deriv (fun u ↦ r * swirlCoefficient C h f (radiusPoint u r z)) t -
        (deriv (deriv (fun u ↦ u * radialSlice (swirlCoefficient C h f) t z u)) r +
          deriv (fun u ↦ u * radialSlice (swirlCoefficient C h f) t z u) r / r -
          r * radialSlice (swirlCoefficient C h f) t z r / r ^ 2) := by
    rw [htime, deriv_deriv_mul (f := fun u : ℝ ↦ u) contDiffAt_id hFs, hd1, radialSlice_second hF,
      (radialSlice_hasDerivAt (hF.differentiableAt (by norm_num))).deriv]
    simp only [deriv_id'', deriv_const, zero_mul]
    unfold radiusPoint
    dsimp only
    cas
  rw [hop]
  have he : (fun u ↦ u * radialSlice (swirlCoefficient C h f) t z u) =ᶠ[𝓝 r]
      (fun u ↦ heatAmplitude C (1 + h) t u * radialSlice (flattening h f) t z u) := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    exact hamp t hu
  rw [show (fun u ↦ r * swirlCoefficient C h f (radiusPoint u r z)) =
      (fun u ↦ heatAmplitude C (1 + h) u r * flattening h f (radiusPoint u r z)) from
    funext fun u ↦ hamp u hr, he.deriv.deriv_eq, he.deriv_eq, show r * radialSlice
      (swirlCoefficient C h f) t z r = _ from he.self_of_nhds]
  exact terminal_radial_residual C hh hh1 ht hr hf

/-- The pressure `-∫ₛ^∞ F²`, normalized to vanish at infinity. -/
noncomputable def canonicalPressure (F : PhysicalProfile) (p : PhysicalPoint) : ℝ :=
  -∫ s in Ioi p.2.1, F (p.1, (s, p.2.2)) ^ 2

/-- The radial pressure balance `∂ₛP = F²`, from the defining improper integral; joint
differentiability of the pressure is a hypothesis. -/
theorem canonicalPressure_partialS {F : PhysicalProfile} {p : PhysicalPoint} {a : ℝ}
    (ha : a < p.2.1)
    (hi : IntegrableOn (fun s ↦ F (p.1, (s, p.2.2)) ^ 2) (Ioi a))
    (hc : ContinuousOn (fun s ↦ F (p.1, (s, p.2.2)) ^ 2) (Ioi a))
    (hp : DifferentiableAt ℝ (canonicalPressure F) p) :
    partialS (canonicalPressure F) p = F p ^ 2 := by
  have hd := (hasDerivAt_integral_Ioi hi ha (hc.continuousAt (Ioi_mem_nhds ha))).neg
  have hp' := hp.hasFDerivAt.comp_hasDerivAt p.2.1
    ((hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))
  exact (hp'.unique hd).trans (neg_neg _)

/-- The coefficient `∂ₜF - 2s∂ₛ²F - 4∂ₛF - ∂_z²F` of the angular residual of a pure swirl. -/
noncomputable def residualCoefficient (F : PhysicalProfile) (p : PhysicalPoint) : ℝ :=
  partialT F p - 2 * p.2.1 * partialS (partialS F) p - 4 * partialS F p - partialZ (partialZ F) p

/-- The Navier–Stokes residual of a purely angular velocity `r F e_θ` with pressure `P`. -/
theorem pureSwirl_navierStokesResidual {F P : PhysicalProfile} {t : ℝ} {x : ℝ^3}
    (hF : ContDiffAt ℝ 2 F (AxisymmetricFields.profilePoint t x))
    (hP : DifferentiableAt ℝ P (AxisymmetricFields.profilePoint t x)) :
    ProblemStatement.navierStokesResidual
      (AxisymmetricResidual.velocity (fun _ ↦ 0) F (fun _ ↦ 0)) (AxisymmetricResidual.pressure P)
          t x =
      AxisymmetricResidual.pack
        (x 0 *
            (partialS P (AxisymmetricFields.profilePoint t x) -
            F (AxisymmetricFields.profilePoint t x) ^ 2) -
          x 1 * residualCoefficient F (AxisymmetricFields.profilePoint t x))
        (x 1 *
            (partialS P (AxisymmetricFields.profilePoint t x) -
            F (AxisymmetricFields.profilePoint t x) ^ 2) +
          x 0 * residualCoefficient F (AxisymmetricFields.profilePoint t x))
        (partialZ P (AxisymmetricFields.profilePoint t x)) := by
  rw [LocalAxisymmetricResidual.navierStokesResidual_velocity contDiffAt_const hF contDiffAt_const
      hP]
  have hS : AxisymmetricFields.partialS = partialS := rfl
  have hZop : AxisymmetricFields.partialZ = partialZ := rfl
  have hT : AxisymmetricResidual.partialT = partialT := rfl
  have h0S : partialS (fun _ ↦ 0) = fun _ ↦ 0 := by funext p; simp [partialS]
  have h0Z : partialZ (fun _ ↦ 0) = fun _ ↦ 0 := by funext p; simp [partialZ]
  have h0T : partialT (fun _ ↦ 0) = fun _ ↦ 0 := by funext p; simp [partialT]
  have hR : AxisymmetricResidual.residualRadial (fun _ ↦ 0) F (fun _ ↦ 0) P
      (AxisymmetricFields.profilePoint t x) =
      partialS P (AxisymmetricFields.profilePoint t x) -
          F (AxisymmetricFields.profilePoint t x) ^ 2 := by
    simp [AxisymmetricResidual.residualRadial, AxisymmetricResidual.advectionRadial,
      AxisymmetricResidual.laplaceWeighted, hS, hZop, hT, h0S, h0Z, h0T]
    ring
  have hA : AxisymmetricResidual.residualAngular (fun _ ↦ 0) F (fun _ ↦ 0)
      (AxisymmetricFields.profilePoint t x) =
          -residualCoefficient F (AxisymmetricFields.profilePoint t x) := by
    simp only [AxisymmetricResidual.residualAngular, AxisymmetricResidual.advectionAngular,
      AxisymmetricResidual.laplaceWeighted, hS, hZop, hT, residualCoefficient]
    ring
  have hZ : AxisymmetricResidual.residualAxial (fun _ ↦ 0) (fun _ ↦ 0) P
      (AxisymmetricFields.profilePoint t x) = partialZ P (AxisymmetricFields.profilePoint t x) := by
    simp [AxisymmetricResidual.residualAxial, AxisymmetricResidual.advectionAxial,
      AxisymmetricResidual.laplaceScalar, hS, hZop, hT, h0S, h0Z, h0T]
  rw [hR, hA, hZ]
  congr 1 <;> ring

/-- The denominator `qL` on the axis, which does not depend on `r`. -/
noncomputable def timeDenominator (h t z : ℝ) : ℝ :=
  SimilarityProfile.q h (t, (0, z)) * CoordinateAlgebra.L h (SimilarityProfile.eta h (t, (0, z)))

/-- The time part `K f'(log X)/(qL)` of the leading residual. -/
noncomputable def timeResidual (C h : ℝ) (f : ℝ → ℝ) (t z r : ℝ) : ℝ :=
  heatAmplitude C (1 + h) t r * deriv f (Real.log (SimilarityProfile.X h (radiusPoint t r z))) /
    timeDenominator h t z

/-- The time denominator is positive before the singular time. -/
theorem timeDenominator_pos {h t z : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1) :
    0 < timeDenominator h t z :=
  mul_pos (SimilarityProfile.q_pos hh hh1 ht) (SimilarityProfile.L_pos hh hh1 ht)

/-- The leading residual is the time residual plus the viscous residual. -/
theorem leadingResidual_eq_time_add (C h : ℝ) (f : ℝ → ℝ) (t r z : ℝ) :
    leadingResidual C h f t r z = timeResidual C h f t z r +
      viscousResidual (heatAmplitude C (1 + h) t) (radialSlice (flattening h f) t z) r := by cas

/-- On a bounded remaining radius interval, positivity and monotonicity of `K` give the time-weight
comparison used in the mass lower bound. -/
theorem timeResidual_lower_comparison {C h t r u R z : ℝ}
    (hC : 0 < C) (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1)
    (hr : 0 < r) (hru : r ≤ u) (huR : u ≤ R) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (Real.log (SimilarityProfile.X h (radiusPoint t u z))))
    (hfpos : 0 ≤ deriv f (Real.log (SimilarityProfile.X h (radiusPoint t u z)))) :
    (r ^ 3 * heatAmplitude C (1 + h) t R / (2 * timeDenominator h t z)) *
        deriv (radialSlice (flattening h f) t z) u ≤ u ^ 2 * timeResidual C h f t z u := by
  have hu : 0 < u := hr.trans_le hru
  have hR : 0 < R := hu.trans_le huR
  have hd := flattening_radial_hasDerivAt hh hh1 ht hu hf
  have hw : u ^ 2 * timeResidual C h f t z u =
      (u ^ 3 * heatAmplitude C (1 + h) t u / (2 * timeDenominator h t z)) *
        deriv (radialSlice (flattening h f) t z) u := by
    rw [hd.deriv]
    unfold timeResidual
    field_simp [hu.ne', (timeDenominator_pos hh hh1 ht).ne']
  rw [hw]
  have ha : 1 < 1 + h := by linarith
  have hmono : heatAmplitude C (1 + h) t R ≤ heatAmplitude C (1 + h) t u := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun r hr ↦ (heatAmplitude_contDiffAt C ha ht hr).continuousAt.continuousWithinAt) ?_ ?_
      hu hR huR <;> rw [interior_Ioi]
    · exact fun r hr ↦
        ((heatAmplitude_contDiffAt C ha ht hr).differentiableAt (by simp)).differentiableWithinAt
    · exact fun r hr ↦ (heatAmplitude_deriv_neg hC ha ht hr).le
  have hp : r ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hr.le hru 3
  have hnum := mul_le_mul hp hmono (heatAmplitude_pos hC (by linarith) ht hR).le
    (pow_nonneg hu.le 3)
  apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum
    (mul_nonneg (by norm_num) (timeDenominator_pos hh hh1 ht).le))
  rw [hd.deriv]
  exact div_nonneg (mul_nonneg (by norm_num) hfpos) hu.le

/-- The backward angular stress of the terminal heat profile. -/
noncomputable def terminalStress (C h : ℝ) (f : ℝ → ℝ) (t z r : ℝ) : ℝ :=
  backwardStress (fun u ↦ leadingResidual C h f t u z) r

/-- The radial slice of the flattening factor is `C²` at positive radii. -/
theorem flattening_radial_contDiffAt {h t r z : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (ht : t < 1) (hr : 0 < r) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiffAt ℝ 2 (radialSlice (flattening h f) t z) r := by
  have hflat := flattening_contDiffAt hh hh1 (p := radiusPoint t r z) ht
    (by dsimp [radiusPoint]; positivity) hf.contDiffAt
  exact hflat.comp r ((radiusPoint_contDiff t z).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))

/-- The backward stress formula (A.54) for the heat carrier and the logarithmic flattening factor;
integrability and the boundary limit are conditions on these functions. -/
theorem terminalStress_formula (C : ℝ) {h t r z : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1) (hr : 0 < r)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hv : IntegrableOn (fun u ↦ u ^ 2 * viscousResidual (heatAmplitude C (1 + h) t)
      (radialSlice (flattening h f) t z) u) (Ioi r))
    (hc : IntegrableOn (correction (heatAmplitude C (1 + h) t)
      (radialSlice (flattening h f) t z)) (Ioi r))
    (hT : IntegrableOn (fun u ↦ u ^ 2 * timeResidual C h f t z u) (Ioi r))
    (hb : Tendsto (boundary (heatAmplitude C (1 + h) t)
      (radialSlice (flattening h f) t z)) atTop (𝓝 0)) :
    terminalStress C h f t z r =
      heatAmplitude C (1 + h) t r * deriv (radialSlice (flattening h f) t z) r +
        ((∫ u in Ioi r, u ^ 2 * timeResidual C h f t z u) +
          ∫ u in Ioi r, correction (heatAmplitude C (1 + h) t)
            (radialSlice (flattening h f) t z) u) / r ^ 2 := by
  have hK : ∀ u ∈ Ici r, DifferentiableAt ℝ (heatAmplitude C (1 + h) t) u := fun u hu ↦
    (heatAmplitude_contDiffAt C (by linarith) ht (hr.trans_le hu)).differentiableAt (by simp)
  have hF : ∀ u ∈ Ici r, ContDiffAt ℝ 2 (radialSlice (flattening h f) t z) u :=
    fun u hu ↦ flattening_radial_contDiffAt hh hh1 ht (hr.trans_le hu) hf
  have he : (fun u ↦ leadingResidual C h f t u z) =
      (fun u ↦ timeResidual C h f t z u + viscousResidual (heatAmplitude C (1 + h) t)
        (radialSlice (flattening h f) t z) u) :=
    funext fun u ↦ leadingResidual_eq_time_add C h f t u z
  unfold terminalStress
  rw [he]
  exact backwardStress_formula hr hK hF hv hc hT hb

/-- A function eventually constant at infinity has eventually zero derivative. -/
theorem deriv_eventually_zero_of_eventually_const {g : ℝ → ℝ} {c : ℝ}
    (hg : g =ᶠ[atTop] fun _ ↦ c) : deriv g =ᶠ[atTop] fun _ ↦ 0 := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 hg
  filter_upwards [eventually_gt_atTop R] with u hu
  have he : g =ᶠ[𝓝 u] fun _ ↦ c := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact hR v hv.le
  rw [he.deriv_eq, deriv_const]

/-- A plateau of `f` at infinity removes the boundary term, whatever `K` does there. -/
theorem boundary_tendsto_zero_of_plateau (K : ℝ → ℝ) {g : ℝ → ℝ} {c : ℝ}
    (hg : g =ᶠ[atTop] fun _ ↦ c) : Tendsto (boundary K g) atTop (𝓝 0) := by
  have he : boundary K g =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [deriv_eventually_zero_of_eventually_const hg] with u hu
    simp only [boundary, hu, mul_zero]
  exact tendsto_const_nhds.congr' he.symm

/-- `log X → ∞` as `r → ∞`. -/
theorem logX_radial_tendsto {h t z : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1) :
    Tendsto (fun r ↦ Real.log (SimilarityProfile.X h (radiusPoint t r z))) atTop atTop := by
  have hq := SimilarityProfile.q_pos hh hh1 (p := (t, (0, z))) ht
  have hp : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hd := Tendsto.atTop_div_const hq
    (Tendsto.atTop_div_const (show (0 : ℝ) < 2 by norm_num) hp)
  simpa only [SimilarityProfile.X, SimilarityProfile.q, radiusPoint, Function.comp_def] using
      Real.tendsto_log_atTop.comp hd

/-- A plateau of `f` gives a plateau of the flattening slice. -/
theorem radial_flattening_plateau {h t z c : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1)
    {f : ℝ → ℝ} (hf : f =ᶠ[atTop] fun _ ↦ c) :
    radialSlice (flattening h f) t z =ᶠ[atTop] fun _ ↦ c :=
  (logX_radial_tendsto (z := z) hh hh1 ht).eventually hf

/-- The outgoing taper has a plateau, so its boundary term vanishes at infinity. -/
theorem outgoing_boundary_tendsto_zero (d : OutgoingTail.TailData) (C y₀ : ℝ)
    {t z : ℝ} (ht : t < 1) :
    Tendsto (boundary (heatAmplitude C (1 + d.h) t)
      (radialSlice (flattening d.h (fun y ↦ OutgoingTail.tailShape d (y - y₀))) t z)) atTop
        (𝓝 0) := by
  apply boundary_tendsto_zero_of_plateau (c := 1)
  apply radial_flattening_plateau d.h_pos d.h_lt_half ht
  filter_upwards [eventually_ge_atTop (y₀ + 3)] with y hy
  exact OutgoingTail.tailShape_late d (by linarith)

/-! ## The terminal taper and its flat edge -/

/-- `edge₁(δ/2) = edge₄(δ)`, both equal to `exp(-4/δ²)`. -/
private theorem edge_half (δ : ℝ) : FlatCutoff.edge 1 (δ / 2) = FlatCutoff.edge 4 δ := by
  by_cases hδ : 0 < δ
  · rw [FlatCutoff.edge_of_pos 1 (by positivity), FlatCutoff.edge_of_pos 4 hδ]
    congr 1
    cas
  · rw [FlatCutoff.edge_of_nonpos 1
      (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hδ) (by norm_num)),
      FlatCutoff.edge_of_nonpos 4 (le_of_not_gt hδ)]

/-- The denominator `edge₁(1 - δ/2) + edge₄(δ)` of the terminal taper. -/
noncomputable def taperDenominator (δ : ℝ) : ℝ :=
  FlatCutoff.edge 1 (1 - δ / 2) + FlatCutoff.edge 4 δ

/-- The taper denominator is positive. -/
private theorem taperDenominator_pos (δ : ℝ) : 0 < taperDenominator δ := by
  have he : 1 - (1 - δ / 2) = δ / 2 := by ring
  simpa only [he, edge_half, taperDenominator] using
    OutgoingSchedule.sigma_denom_pos (1 - δ / 2)

/-- The reciprocal of the taper denominator. -/
noncomputable def taperFactor (δ : ℝ) : ℝ := (taperDenominator δ)⁻¹

/-- The taper factor is smooth. -/
private theorem taperFactor_contDiff : ContDiff ℝ ∞ taperFactor :=
  (((FlatCutoff.edge_contDiff (by norm_num : (0 : ℝ) < 1)).comp
    (contDiff_const.sub (contDiff_id.div_const 2))).add
      (FlatCutoff.edge_contDiff (by norm_num : (0 : ℝ) < 4))).inv
    fun δ ↦ (taperDenominator_pos δ).ne'

/-- The taper factor is positive. -/
theorem taperFactor_pos (δ : ℝ) : 0 < taperFactor δ := inv_pos.mpr (taperDenominator_pos δ)

/-- The outgoing taper has deficit `1 - f(3 - δ) = ρ exp(-4/δ²) × taperFactor(δ)`. -/
theorem tailShape_deficit (d : OutgoingTail.TailData) (δ : ℝ) :
    1 - OutgoingTail.tailShape d (3 - δ) = d.rho * FlatCutoff.edge 4 δ * taperFactor δ := by
  have he : ((3 - δ) - 1) / 2 = 1 - δ / 2 := by ring
  have he' : 1 - (1 - δ / 2) = δ / 2 := by ring
  unfold OutgoingTail.tailShape OutgoingSchedule.sigma
  rw [he, he', edge_half]
  change _ = d.rho * FlatCutoff.edge 4 δ * (taperDenominator δ)⁻¹
  change 1 - (1 - d.rho + d.rho *
    (FlatCutoff.edge 1 (1 - δ / 2) / taperDenominator δ)) = _
  field_simp [(taperDenominator_pos δ).ne']
  unfold taperDenominator
  ring_nf

/-- The smooth coefficient `ρ(8 × taperFactor + δ³ taperFactor')` of the taper slope. -/
noncomputable def taperSlopeFactor (d : OutgoingTail.TailData) (δ : ℝ) : ℝ :=
  d.rho * (8 * taperFactor δ + δ ^ 3 * deriv taperFactor δ)

/-- The taper slope factor is smooth. -/
theorem taperSlopeFactor_contDiff (d : OutgoingTail.TailData) : ContDiff ℝ ∞ (taperSlopeFactor d) :=
  contDiff_const.mul ((contDiff_const.mul taperFactor_contDiff).add
    ((contDiff_id.pow 3).mul (contDiff_infty_iff_deriv.mp taperFactor_contDiff).2))

/-- The taper slope factor is positive at the edge `δ = 0`. -/
theorem taperSlopeFactor_zero_pos (d : OutgoingTail.TailData) : 0 < taperSlopeFactor d 0 := by
  simp only [taperSlopeFactor, zero_pow (by norm_num : 3 ≠ 0), zero_mul, add_zero]
  exact mul_pos d.rho_pos (mul_pos (by norm_num) (taperFactor_pos 0))

/-- The taper slope factors as `exp(-4/δ²) δ⁻³` times a smooth coefficient that is positive at
`δ = 0`. -/
theorem tailShapeDeriv_factorization (d : OutgoingTail.TailData) (δ : ℝ) :
    OutgoingTail.tailShapeDeriv d (3 - δ) =
      (FlatCutoff.edge 4 δ / δ ^ 3) * taperSlopeFactor d δ := by
  have hL : HasDerivAt (fun u ↦ 1 - OutgoingTail.tailShape d (3 - u))
      (OutgoingTail.tailShapeDeriv d (3 - δ)) δ := by
    simpa only [Function.comp_apply, mul_neg_one, neg_neg] using
      (((OutgoingTail.tailShape_hasDerivAt d (3 - δ)).comp δ
        ((hasDerivAt_id δ).const_sub 3)).const_sub 1)
  have hR := ((FlatPrimitive.edge_hasDerivAt (by norm_num : (0 : ℝ) < 4) δ).mul
    ((taperFactor_contDiff.differentiable (by simp) δ).hasDerivAt)).const_mul d.rho
  have he : (fun u ↦ 1 - OutgoingTail.tailShape d (3 - u)) =
      (fun u ↦ d.rho * (FlatCutoff.edge 4 u * taperFactor u)) := by
    funext u
    rw [tailShape_deficit]
    ring
  rw [he] at hL
  rw [hL.unique hR]
  unfold taperSlopeFactor
  by_cases hδ : δ = 0
  · subst δ
    simp
  · cas

end NavierStokes.TerminalStress
