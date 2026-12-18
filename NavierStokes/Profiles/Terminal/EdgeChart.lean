/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Terminal.Stress
import NavierStokes.Profiles.Radial.Primitives.Transport
import NavierStokes.Profiles.Heat.ProfileExtension
import NavierStokes.Profiles.Radial.EdgeWeightJets
import NavierStokes.Profiles.Terminal.CoordinateHeat
import NavierStokes.Profiles.Terminal.Pressure
import NavierStokes.Profiles.Uniform.Cone
import PDE.Analysis.Calculus.CompactCurry -- shake: keep (ContDiff.prod_right_slice)

/-!
# The physical edge chart of the terminal stresses

On the terminal interval the profile is the swirl `u_θ = K f_o` of the heat carrier `K` and the
outgoing taper `f_o`, and its backward stresses `T_θ`, `T_z` vanish to infinite order at the outer
edge. In a chart by log time, height and the edge distance `δ = -2 log(r/R)`, the edge
factorizations (A.48) and (A.49) of Proposition A.10 hold on the physical section:
`T_θ = e^{-4/δ²} δ^{-3} b_θ` and `T_z = e^{-4/δ²} δ³ b_z` with smooth factors. The proofs use the
exact formula (A.54), the pressure integral (A.53) and the flat integral identity (A.47) of Lemma
A.9, pulled back to the radius and to `s = r²/2`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition A.10: the factorizations (A.48) and (A.49) for `η² < 1`, from (A.53),
  (A.54) and Lemma A.9.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingTail NavierStokes.TerminalStress

namespace NavierStokes.TerminalEdgeFactor

open TerminalPressure (outgoingTaper outgoingTaper_contDiff)

/-- Chart parameters `p = (τ, η)`: a logarithmic backward time `τ` and the axial coordinate `η`. -/
abbrev EdgeParam := ℝ × ℝ

/-- The physical time `t = 1 - e^τ` of a chart parameter, always below one. -/
noncomputable def timeOf (p : EdgeParam) : ℝ := 1 - Real.exp p.1
/-- The axis point `(t, (0, η))` at the chart time and height. -/
noncomputable def axisPoint (p : EdgeParam) : SimilarityProfile.PhysicalPoint :=
  (timeOf p, (0, p.2))
/-- The similarity scale `q` at the axis point of the chart. -/
noncomputable def chartQ (d : TailData) (p : EdgeParam) : ℝ :=
  SimilarityProfile.q d.h (axisPoint p)
/-- The similarity coordinate `η` at the axis point of the chart. -/
noncomputable def chartEta (d : TailData) (p : EdgeParam) : ℝ :=
  SimilarityProfile.eta d.h (axisPoint p)
/-- The outer edge radius `R = √(2 q e^{y₀+3})`, where the log profile variable reaches `y₀ + 3`. -/
noncomputable def outerRadius (d : TailData) (y0 : ℝ) (p : EdgeParam) : ℝ :=
  Real.sqrt (2 * chartQ d p * Real.exp (y0 + 3))
/-- The radius `r = R e^{-δ/2}` at edge distance `δ`, so `δ = -2 log(r/R)`. -/
noncomputable def radius (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) : ℝ :=
  outerRadius d y0 y.1 * Real.exp (-y.2 / 2)
/-- The physical point at radius `r(p, δ)`, time `t(p)` and height `η`. -/
noncomputable def chartPoint (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) :
    SimilarityProfile.PhysicalPoint := radiusPoint (timeOf y.1) (radius d y0 y) y.1.2

/-- The chart time is strictly less than one. -/
theorem timeOf_lt_one (p : EdgeParam) : timeOf p < 1 := by cas

/-- The chart time is smooth in the parameters. -/
private theorem timeOf_contDiff : ContDiff ℝ ∞ timeOf :=
  contDiff_const.sub contDiff_fst.exp

/-- The axis point depends smoothly on the parameters. -/
private theorem axisPoint_contDiff : ContDiff ℝ ∞ axisPoint :=
  timeOf_contDiff.prodMk (contDiff_const.prodMk contDiff_snd)

/-- The chart scale `q` is positive. -/
theorem chartQ_pos (d : TailData) (p : EdgeParam) : 0 < chartQ d p :=
  SimilarityProfile.q_pos d.h_pos d.h_lt_half (timeOf_lt_one p)

/-- The chart scale `q` is smooth in the parameters. -/
private theorem chartQ_contDiff (d : TailData) : ContDiff ℝ ∞ (chartQ d) :=
  contDiff_iff_contDiffAt.mpr fun p ↦ (SimilarityProfile.q_smoothAt d.h_pos d.h_lt_half
    (p := axisPoint p) (timeOf_lt_one p)).comp p axisPoint_contDiff.contDiffAt

/-- The chart coordinate `η` is smooth in the parameters. -/
private theorem chartEta_contDiff (d : TailData) : ContDiff ℝ ∞ (chartEta d) :=
  contDiff_iff_contDiffAt.mpr fun p ↦ (SimilarityProfile.eta_smoothAt d.h_pos d.h_lt_half
    (p := axisPoint p) (timeOf_lt_one p)).comp p axisPoint_contDiff.contDiffAt

/-- The outer edge radius is positive. -/
private theorem outerRadius_pos (d : TailData) (y0 : ℝ) (p : EdgeParam) : 0 < outerRadius d y0 p :=
  Real.sqrt_pos.mpr <| mul_pos (mul_pos (by norm_num) (chartQ_pos d p)) (Real.exp_pos _)

/-- The chart radius is positive. -/
theorem radius_pos (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) : 0 < radius d y0 y :=
  mul_pos (outerRadius_pos d y0 y.1) (Real.exp_pos _)

/-- The chart radius is smooth in the parameters and the edge distance. -/
private theorem radius_contDiff (d : TailData) (y0 : ℝ) : ContDiff ℝ ∞ (radius d y0) := by
  have hR : ContDiff ℝ ∞ (outerRadius d y0) :=
    ((contDiff_const.mul (chartQ_contDiff d)).mul contDiff_const).sqrt fun p ↦
      ne_of_gt (mul_pos (mul_pos (by norm_num) (chartQ_pos d p)) (Real.exp_pos _))
  exact (hR.comp contDiff_fst).mul
    ((contDiff_snd.neg.div_const 2).exp)

/-- The chart point is smooth in the parameters and the edge distance. -/
private theorem chartPoint_contDiff (d : TailData) (y0 : ℝ) : ContDiff ℝ ∞ (chartPoint d y0) :=
  (timeOf_contDiff.comp contDiff_fst).prodMk
    (((radius_contDiff d y0).pow 2).div_const 2 |>.prodMk contDiff_fst.snd)

/-- The chart radius satisfies `r² = 2 q e^{y₀+3-δ}`. -/
private theorem radius_square (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) :
    radius d y0 y ^ 2 = 2 * chartQ d y.1 * Real.exp (y0 + 3 - y.2) := by
  have hq := chartQ_pos d y.1
  rw [radius, mul_pow, outerRadius, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul, mul_assoc,
    ← Real.exp_add]
  congr 2
  norm_num
  ring

/-- The log profile variable at the chart point is `y₀ + 3 - δ`. -/
private theorem chart_logX (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) :
    Real.log (SimilarityProfile.X d.h (chartPoint d y0 y)) = y0 + 3 - y.2 := by
  change Real.log ((radius d y0 y ^ 2 / 2) / chartQ d y.1) = _
  rw [radius_square, show 2 * chartQ d y.1 * Real.exp (y0 + 3 - y.2) / 2 / chartQ d y.1 =
    Real.exp (y0 + 3 - y.2) by field_simp [(chartQ_pos d y.1).ne'], Real.log_exp]

/-- The heat carrier `K` of exponent `1 + h` evaluated at the chart point. -/
noncomputable def carrier (C : ℝ) (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) : ℝ :=
  physicalHeat C (1 + d.h) (chartPoint d y0 y)

/-- The chart carrier is the radial heat amplitude at the chart time and radius. -/
theorem carrier_eq (C : ℝ) (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) :
    carrier C d y0 y = heatAmplitude C (1 + d.h) (timeOf y.1) (radius d y0 y) := rfl

/-- The heat carrier is smooth at every chart point. -/
private theorem physicalHeat_contDiffAt_chartPoint (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : EdgeParam × ℝ) : ContDiffAt ℝ ∞ (physicalHeat C (1 + d.h)) (chartPoint d y0 y) :=
  physicalHeat_contDiffAt C (by linarith [d.h_pos]) (timeOf_lt_one y.1)
    (div_pos (sq_pos_of_pos (radius_pos d y0 y)) (by norm_num))

/-- The chart carrier is smooth in the parameters and the edge distance. -/
private theorem carrier_contDiff (C : ℝ) (d : TailData) (y0 : ℝ) :
    ContDiff ℝ ∞ (carrier C d y0) :=
  contDiff_iff_contDiffAt.mpr fun y ↦
    (physicalHeat_contDiffAt_chartPoint C d y0 y).comp y (chartPoint_contDiff d y0).contDiffAt

/-- The radial derivative `K_r = r ∂_s K` of the carrier at the chart point, with `s = r²/2`. -/
noncomputable def carrierRadial (C : ℝ) (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) : ℝ :=
  radius d y0 y * SimilarityProfile.partialS (physicalHeat C (1 + d.h)) (chartPoint d y0 y)

/-- The chart radial carrier equals the `r`-derivative of the radial heat amplitude. -/
theorem carrierRadial_eq (C : ℝ) (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) :
    carrierRadial C d y0 y =
      deriv (heatAmplitude C (1 + d.h) (timeOf y.1)) (radius d y0 y) :=
  (radialSlice_hasDerivAt
    ((physicalHeat_contDiffAt_chartPoint C d y0 y).differentiableAt (by simp))).deriv.symm

/-- The chart radial carrier is smooth in the parameters and the edge distance. -/
private theorem carrierRadial_contDiff (C : ℝ) (d : TailData) (y0 : ℝ) :
    ContDiff ℝ ∞ (carrierRadial C d y0) :=
  contDiff_iff_contDiffAt.mpr fun y ↦ (radius_contDiff d y0).contDiffAt.mul
    ((partialS_contDiffAt (physicalHeat_contDiffAt_chartPoint C d y0 y) (m := ∞) (by simp)).comp y
      (chartPoint_contDiff d y0).contDiffAt)

/-- The time denominator `qL` of the heat equation (A.52), at the chart time and height. -/
noncomputable def denominator (d : TailData) (p : EdgeParam) : ℝ :=
  timeDenominator d.h (timeOf p) p.2

/-- A radial logarithmic distance, with its outer radius kept explicit. -/
noncomputable def edgeCoordinate (R r : ℝ) : ℝ := -2 * Real.log (r / R)

/-- The edge distance has derivative `∂_r δ = -2/r`. -/
private theorem edgeCoordinate_hasDerivAt {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (edgeCoordinate R) (-2 / r) r := by cas

/-- Radii beyond the outer edge have nonpositive edge distance. -/
private theorem edgeCoordinate_nonpos {R r : ℝ} (hR : 0 < R) (hRr : R ≤ r) :
    edgeCoordinate R r ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (Real.log_nonneg ((le_div_iff₀ hR).mpr (by simpa using hRr)))

/-- The chart radius inverts the edge distance: `r(p, δ(r)) = r`. -/
private theorem radius_edgeCoordinate (d : TailData) (y0 : ℝ) (p : EdgeParam) {r : ℝ} (hr : 0 < r) :
    radius d y0 (p, edgeCoordinate (outerRadius d y0 p) r) = r := by
  have hR := outerRadius_pos d y0 p
  have he : -edgeCoordinate (outerRadius d y0 p) r / 2 =
      Real.log (r / outerRadius d y0 p) := by unfold edgeCoordinate; ring
  rw [radius, he, Real.exp_log (div_pos hr hR)]
  field_simp

/-- The edge distance inverts the chart radius: `δ(r(p, δ)) = δ`. -/
private theorem edgeCoordinate_radius (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) :
    edgeCoordinate (outerRadius d y0 y.1) (radius d y0 y) = y.2 := by
  have hR := (outerRadius_pos d y0 y.1).ne'
  unfold edgeCoordinate radius
  rw [mul_div_cancel_left₀ _ hR, Real.log_exp]
  ring

/-- At radius `r` the log profile variable is `y₀ + 3 - δ(r)`. -/
private theorem physical_logX (d : TailData) (y0 : ℝ) (p : EdgeParam) {r : ℝ} (hr : 0 < r) :
    Real.log (SimilarityProfile.X d.h (radiusPoint (timeOf p) r p.2)) =
      y0 + 3 - edgeCoordinate (outerRadius d y0 p) r := by
  have h := chart_logX d y0 (p, edgeCoordinate (outerRadius d y0 p) r)
  simpa only [chartPoint, radius_edgeCoordinate d y0 p hr] using h

/-- Pull the flat integrand back along a chart `φ` with `φ' = -κ/u` that is nonpositive beyond `S`.
The pullback `(κ/u) e^{-c/φ²} φ^{-j} a(φ)` is integrable on `(s, ∞)` and integrates to the flat
primitive at `φ(s)`, by the improper fundamental theorem of calculus. -/
private theorem flatDensity_integral {c S s κ : ℝ} (hc : 0 < c) (hs : 0 < s) (j : ℕ) {a : ℝ → ℝ}
    (ha : Continuous a) {φ : ℝ → ℝ} (hφ : ∀ u, 0 < u → HasDerivAt φ (-κ / u) u)
    (hφS : ∀ u, S ≤ u → φ u ≤ 0) :
    IntegrableOn (fun u ↦ (κ / u) * FlatPrimitive.integrand c j a (φ u)) (Ioi s) ∧
      (∫ u in Ioi s, (κ / u) * FlatPrimitive.integrand c j a (φ u)) =
        FlatPrimitive.primitive c j a (φ s) := by
  have hi : IntegrableOn (fun u ↦ (κ / u) * FlatPrimitive.integrand c j a (φ u)) (Ioi s) := by
    apply TerminalPressure.integrableOn_Ioi_of_eventually_zero hs
    · intro u hu
      exact ((continuousAt_const.div continuousAt_id hu.ne').mul
        ((FlatPrimitive.integrand_continuous hc j ha).continuousAt.comp
          (hφ u hu).continuousAt)).continuousWithinAt
    · filter_upwards [eventually_ge_atTop S] with u hu
      simp only [FlatPrimitive.integrand, FlatCutoff.edge_of_nonpos c (hφS u hu), zero_div,
        zero_mul, mul_zero]
  have hd : ∀ u ∈ Ici s, HasDerivAt (fun v ↦ -FlatPrimitive.primitive c j a (φ v))
      ((κ / u) * FlatPrimitive.integrand c j a (φ u)) u := by
    intro u hu
    convert! ((FlatPrimitive.primitive_hasDerivAt hc j ha (φ u)).comp u
      (hφ u (hs.trans_le hu))).neg using 1
    ring
  have hz : Tendsto (fun v ↦ -FlatPrimitive.primitive c j a (φ v)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop S] with u hu
    simp only [FlatPrimitive.primitive_of_nonpos c j a (hφS u hu), neg_zero]
  exact ⟨hi, by simpa only [sub_neg_eq_add, zero_add] using
    integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hz⟩

/-- The flat integrand `e^{-c/δ²} δ^{-j} a(δ)` pulled back to the radius `u`, with the Jacobian
`2/u` of `δ = -2 log(u/R)`. -/
noncomputable def radialFlatDensity (c : ℝ) (j : ℕ) (a : ℝ → ℝ) (R u : ℝ) : ℝ :=
  (2 / u) * FlatPrimitive.integrand c j a (edgeCoordinate R u)

/-- The radial flat density integrates from `r` to infinity to the flat primitive at `δ(r)`, by the
improper fundamental theorem of calculus. This is the radial form of (A.47). -/
theorem radialFlatDensity_integral {c R r : ℝ} (hc : 0 < c) (hR : 0 < R) (hr : 0 < r)
    (j : ℕ) {a : ℝ → ℝ} (ha : Continuous a) :
    (∫ u in Ioi r, radialFlatDensity c j a R u) =
      FlatPrimitive.primitive c j a (edgeCoordinate R r) :=
  (flatDensity_integral hc hr j ha (fun _ hu ↦ edgeCoordinate_hasDerivAt hR hu)
    fun _ hu ↦ edgeCoordinate_nonpos hR hu).2

/-- The outgoing taper at fixed chart time and height, as a function of the radius. -/
noncomputable def radialTaper (d : TailData) (y0 : ℝ) (p : EdgeParam) : ℝ → ℝ :=
  radialSlice (flattening d.h (outgoingTaper d y0)) (timeOf p) p.2

/-- The derivative of the outgoing taper is the tail shape derivative. -/
private theorem logTaper_hasDerivAt (d : TailData) (y0 y : ℝ) :
    HasDerivAt (outgoingTaper d y0) (tailShapeDeriv d (y - y0)) y := by
  convert! (tailShape_hasDerivAt d (y - y0)).comp y ((hasDerivAt_id y).sub_const y0) using 1
  simp

/-- At radius `r`, the taper slope `f'` factors as `e^{-4/δ²} δ^{-3}` times the smooth slope factor
at `δ(r)`. -/
private theorem logTaper_deriv_at_radius (d : TailData) (y0 : ℝ) (p : EdgeParam) {r : ℝ}
    (hr : 0 < r) :
    deriv (outgoingTaper d y0) (Real.log (SimilarityProfile.X d.h (radiusPoint (timeOf p) r p.2))) =
      (FlatCutoff.edge 4 (edgeCoordinate (outerRadius d y0 p) r) /
        edgeCoordinate (outerRadius d y0 p) r ^ 3) *
        taperSlopeFactor d (edgeCoordinate (outerRadius d y0 p) r) := by
  rw [(logTaper_hasDerivAt d y0 _).deriv, physical_logX d y0 p hr]
  rw [show y0 + 3 - edgeCoordinate (outerRadius d y0 p) r - y0 =
    3 - edgeCoordinate (outerRadius d y0 p) r by ring]
  exact tailShapeDeriv_factorization d _

/-- The radial derivative of the taper is `(2/r) e^{-4/δ²} δ^{-3}` times the slope factor, with
`δ = δ(r)`. -/
private theorem radialTaper_deriv (d : TailData) (y0 : ℝ) (p : EdgeParam) {r : ℝ}
    (hr : 0 < r) :
    deriv (radialTaper d y0 p) r = (2 / r) *
      ((FlatCutoff.edge 4 (edgeCoordinate (outerRadius d y0 p) r) /
        edgeCoordinate (outerRadius d y0 p) r ^ 3) *
        taperSlopeFactor d (edgeCoordinate (outerRadius d y0 p) r)) := by
  change deriv (radialSlice (flattening d.h (outgoingTaper d y0)) (timeOf p) p.2) r = _
  rw [(flattening_radial_hasDerivAt (z := p.2) d.h_pos d.h_lt_half (timeOf_lt_one p) hr
    ((outgoingTaper_contDiff d y0).differentiable (by simp) _)).deriv,
    logTaper_deriv_at_radius d y0 p hr]
  ring

/-- The coefficient `2K/r` times the slope factor, from the boundary term `K f_r` of (A.54). -/
noncomputable def boundaryCoefficient (C : ℝ) (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) : ℝ :=
  (2 * carrier C d y0 y / radius d y0 y) * taperSlopeFactor d y.2

/-- The smooth coefficient of the time term `r² K f'/(qL)` of (A.54), in the edge variable. -/
noncomputable def timeCoefficient (C : ℝ) (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) : ℝ :=
  (radius d y0 y ^ 3 * carrier C d y0 y / (2 * denominator d y.1)) * taperSlopeFactor d y.2

/-- The smooth coefficient of the viscous correction `(rK - r²K_r) f_r` of (A.54), in the edge
variable. -/
noncomputable def correctionCoefficient (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : EdgeParam × ℝ) : ℝ :=
  (radius d y0 y * carrier C d y0 y - radius d y0 y ^ 2 * carrierRadial C d y0 y) *
    taperSlopeFactor d y.2

/-- A function equal to the radial flat density of a smooth coefficient `b` beyond the chart radius
is integrable there, with integral the parametric flat primitive of `b`. -/
private theorem integral_eq_radialPrimitive (d : TailData) (y0 : ℝ) {b : EdgeParam × ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (y : EdgeParam × ℝ) {g : ℝ → ℝ}
    (hg : ∀ u, 0 < u → g u = radialFlatDensity 4 3 (fun v ↦ b (y.1, v)) (outerRadius d y0 y.1) u) :
    IntegrableOn g (Ioi (radius d y0 y)) ∧
      (∫ u in Ioi (radius d y0 y), g u) = ParametricFlatFactor.primitive 4 3 b y := by
  have hr := radius_pos d y0 y
  have ha := (hb.prod_right_slice y.1).continuous
  have he : EqOn g (radialFlatDensity 4 3 (fun v ↦ b (y.1, v)) (outerRadius d y0 y.1))
      (Ioi (radius d y0 y)) := fun u hu ↦ hg u (hr.trans hu)
  refine ⟨(flatDensity_integral (by norm_num : (0 : ℝ) < 4) hr 3 ha
    (fun _ hu ↦ edgeCoordinate_hasDerivAt (outerRadius_pos d y0 y.1) hu)
    fun _ hu ↦ edgeCoordinate_nonpos (outerRadius_pos d y0 y.1) hu).1.congr_fun he.symm
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    radialFlatDensity_integral (by norm_num) (outerRadius_pos d y0 y.1) hr 3 ha,
    edgeCoordinate_radius]
  rfl

/-- The angular backward stress `T_θ` of the terminal heat tail at the chart point. -/
noncomputable def angularStress (C : ℝ) (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) : ℝ :=
  terminalStress C d.h (outgoingTaper d y0) (timeOf y.1) y.1.2 (radius d y0 y)

/-- The smooth angular factor `b_θ` of (A.48): the boundary coefficient plus `δ³/r²` times the two
flat factors. -/
noncomputable def angularFactor (C : ℝ) (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) : ℝ :=
  boundaryCoefficient C d y0 y + (y.2 ^ 3 / radius d y0 y ^ 2) *
    (ParametricFlatFactor.factor 4 3 (timeCoefficient C d y0) y +
      ParametricFlatFactor.factor 4 3 (correctionCoefficient C d y0) y)

/-- The angular edge factorization (A.48): `T_θ = e^{-4/δ²} δ^{-3} b_θ(δ, p)`, from the exact
formula (A.54) and Lemma A.9. -/
theorem angularStress_factorization (C : ℝ) (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) :
    angularStress C d y0 y = (FlatCutoff.edge 4 y.2 / y.2 ^ 3) * angularFactor C d y0 y := by
  obtain ⟨p, x⟩ := y
  have hf : ContDiff ℝ 2 (outgoingTaper d y0) :=
    (outgoingTaper_contDiff d y0).of_le (WithTop.coe_le_coe.mpr le_top)
  have hr := radius_contDiff d y0
  have hs : ContDiff ℝ ∞ fun y : EdgeParam × ℝ ↦ taperSlopeFactor d y.2 :=
    (taperSlopeFactor_contDiff d).comp contDiff_snd
  have hT : ContDiff ℝ ∞ (timeCoefficient C d y0) := by
    have hD : ContDiff ℝ ∞ (denominator d) := by
      change ContDiff ℝ ∞ (fun p ↦ chartQ d p * CoordinateAlgebra.L d.h (chartEta d p))
      exact (chartQ_contDiff d).mul
        (contDiff_const.sub (contDiff_const.mul ((chartEta_contDiff d).pow 2)))
    exact (((hr.pow 3).mul (carrier_contDiff C d y0)).div
        (contDiff_const.mul (hD.comp contDiff_fst))
      fun y ↦ (mul_pos (by norm_num : (0 : ℝ) < 2)
        (timeDenominator_pos d.h_pos d.h_lt_half (timeOf_lt_one y.1))).ne').mul hs
  have hc : ContDiff ℝ ∞ (correctionCoefficient C d y0) :=
    ((hr.mul (carrier_contDiff C d y0)).sub ((hr.pow 2).mul (carrierRadial_contDiff C d y0))).mul hs
  obtain ⟨hTi, hTe⟩ := integral_eq_radialPrimitive d y0 hT (p, x)
    (g := fun u ↦ u ^ 2 * timeResidual C d.h (outgoingTaper d y0) (timeOf p) p.2 u) fun r hr ↦ by
      unfold timeResidual radialFlatDensity FlatPrimitive.integrand timeCoefficient
      dsimp only
      rw [logTaper_deriv_at_radius d y0 p hr, carrier_eq, radius_edgeCoordinate d y0 p hr]
      change _ = (2 / r) * ((FlatCutoff.edge 4 (edgeCoordinate (outerRadius d y0 p) r) /
        edgeCoordinate (outerRadius d y0 p) r ^ 3) *
          (r ^ 3 * heatAmplitude C (1 + d.h) (timeOf p) r /
            (2 * timeDenominator d.h (timeOf p) p.2) *
              taperSlopeFactor d (edgeCoordinate (outerRadius d y0 p) r)))
      by_cases he : edgeCoordinate (outerRadius d y0 p) r = 0
      · simp [he]
      · field_simp [hr.ne', he, (timeDenominator_pos d.h_pos d.h_lt_half (timeOf_lt_one p)).ne']
  obtain ⟨hCi, hCe⟩ := integral_eq_radialPrimitive d y0 hc (p, x)
    (g := correction (heatAmplitude C (1 + d.h) (timeOf p)) (radialTaper d y0 p)) fun r hr ↦ by
      unfold correction radialFlatDensity FlatPrimitive.integrand correctionCoefficient
      dsimp only
      rw [radialTaper_deriv d y0 p hr, carrier_eq, carrierRadial_eq,
          radius_edgeCoordinate d y0 p hr]
      ring
  -- the weighted viscous residual `r² R_v` is integrable
  have hV : IntegrableOn (fun u ↦ u ^ 2 * viscousResidual
      (heatAmplitude C (1 + d.h) (timeOf p)) (radialTaper d y0 p) u)
          (Ioi (radius d y0 (p, x))) := by
    apply TerminalPressure.integrableOn_Ioi_of_eventually_zero (radius_pos d y0 (p, x))
    · intro u hu
      have hK := heatAmplitude_contDiffAt C (a := 1 + d.h)
        (by linarith [d.h_pos]) (timeOf_lt_one p) hu
      have hKr := hK.derivWithin (m := ∞) (by simp)
      have hg : ContDiffAt ℝ ∞ (radialTaper d y0 p) u := by
        change ContDiffAt ℝ ∞ (fun u ↦ outgoingTaper d y0 (Real.log ((u ^ 2 / 2) / chartQ d p))) u
        exact (outgoingTaper_contDiff d y0).contDiffAt.comp u
          (((contDiffAt_id.pow 2).div_const 2).div_const (chartQ d p) |>.log
            (div_pos (div_pos (sq_pos_of_pos hu) (by norm_num)) (chartQ_pos d p)).ne')
      have hgr := hg.derivWithin (m := ∞) (by simp)
      have hgrr := hgr.derivWithin (m := ∞) (by simp)
      have hV : ContDiffAt ℝ ∞ (fun v ↦ v ^ 2 * viscousResidual
          (heatAmplitude C (1 + d.h) (timeOf p)) (radialTaper d y0 p) v) u :=
        (contDiffAt_id.pow 2).mul
          ((hK.neg.mul (hgrr.add (hgr.div contDiffAt_id hu.ne'))).sub
            ((contDiffAt_const.mul hKr).mul hgr))
      exact hV.continuousAt.continuousWithinAt
    · have hg := deriv_eventually_zero_of_eventually_const (show radialTaper d y0 p =ᶠ[atTop]
          fun _ ↦ 1 from radial_flattening_plateau d.h_pos d.h_lt_half (timeOf_lt_one p)
            (by filter_upwards [eventually_ge_atTop (y0 + 3)] with y hy
                exact tailShape_late d (by linarith)))
      have hgg := deriv_eventually_zero_of_eventually_const hg
      filter_upwards [hg, hgg] with u hu huu
      simp only [viscousResidual, hu, huu, zero_div, add_zero, mul_zero, sub_self]
  set y : EdgeParam × ℝ := (p, x)
  have hform := terminalStress_formula C d.h_pos d.h_lt_half (timeOf_lt_one y.1)
    (radius_pos d y0 y) hf hV hCi hTi
    (outgoing_boundary_tendsto_zero d C y0 (t := timeOf y.1) (z := y.1.2) (timeOf_lt_one y.1))
  change angularStress C d y0 y =
    heatAmplitude C (1 + d.h) (timeOf y.1) (radius d y0 y) *
      deriv (radialTaper d y0 y.1) (radius d y0 y) +
      ((∫ u in Ioi (radius d y0 y),
        u ^ 2 * timeResidual C d.h (outgoingTaper d y0) (timeOf y.1) y.1.2 u) +
        ∫ u in Ioi (radius d y0 y),
          correction (heatAmplitude C (1 + d.h) (timeOf y.1)) (radialTaper d y0 y.1) u) /
          radius d y0 y ^ 2 at hform
  rw [hform, radialTaper_deriv d y0 y.1 (radius_pos d y0 y), edgeCoordinate_radius,
    hTe, hCe,
    ParametricFlatFactor.primitive_eq_scale_mul_factor,
    ParametricFlatFactor.primitive_eq_scale_mul_factor, ← carrier_eq C d y0 y]
  unfold angularFactor boundaryCoefficient FlatPrimitive.scale
  ring

/-- The edge distance written in the regular variable `s = r²/2`, so `δ = -log(s/S)`. -/
noncomputable def logCoordinate (S s : ℝ) : ℝ := edgeCoordinate S s / 2

/-- The outer edge in the variable `s`: `S = q e^{y₀+3}`. -/
noncomputable def outerS (d : TailData) (y0 : ℝ) (p : EdgeParam) : ℝ :=
  chartQ d p * Real.exp (y0 + 3)

/-- The outer edge `S` is positive. -/
theorem outerS_pos (d : TailData) (y0 : ℝ) (p : EdgeParam) : 0 < outerS d y0 p :=
  mul_pos (chartQ_pos d p) (Real.exp_pos _)

/-- At the chart point `r²/2 = S e^{-δ}`. -/
private theorem radialS_eq (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) :
    radius d y0 y ^ 2 / 2 = outerS d y0 y.1 * Real.exp (-y.2) := by
  rw [radius_square]
  unfold outerS
  rw [sub_eq_add_neg, Real.exp_add]
  ring

/-- The chart inverts the `s`-edge distance: `r(p, δ(s))²/2 = s`. -/
theorem radialS_logCoordinate (d : TailData) (y0 : ℝ) (p : EdgeParam) {s : ℝ} (hs : 0 < s) :
    radius d y0 (p, logCoordinate (outerS d y0 p) s) ^ 2 / 2 = s := by
  rw [radialS_eq]
  have he : -logCoordinate (outerS d y0 p) s = Real.log (s / outerS d y0 p) := by cas
  rw [he, Real.exp_log (div_pos hs (outerS_pos d y0 p))]
  field_simp [(outerS_pos d y0 p).ne']

/-- The `s`-edge distance inverts the chart: `δ(r²/2) = δ`. -/
theorem logCoordinate_radialS (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) :
    logCoordinate (outerS d y0 y.1) (radius d y0 y ^ 2 / 2) = y.2 := by
  rw [radialS_eq]
  unfold logCoordinate edgeCoordinate
  rw [mul_div_cancel_left₀ _ (outerS_pos d y0 y.1).ne', Real.log_exp]
  ring

/-- In the variable `s`, the log profile variable is `log(s/q) = y₀ + 3 - δ(s)`. -/
theorem physical_logX_s (d : TailData) (y0 : ℝ) (p : EdgeParam) {s : ℝ} (hs : 0 < s) :
    Real.log (s / chartQ d p) = y0 + 3 - logCoordinate (outerS d y0 p) s := by
  have h := chart_logX d y0 (p, logCoordinate (outerS d y0 p) s)
  change Real.log ((radius d y0 (p, logCoordinate (outerS d y0 p) s) ^ 2 / 2) /
    chartQ d p) = _ at h
  rwa [radialS_logCoordinate d y0 p hs] at h

/-- At the `s`-edge distance of `s`, the carrier is the physical heat at `s`. -/
theorem carrier_at_s (C : ℝ) (d : TailData) (y0 : ℝ) (p : EdgeParam) {s : ℝ} (hs : 0 < s) :
    carrier C d y0 (p, logCoordinate (outerS d y0 p) s) =
      physicalHeat C (1 + d.h) (timeOf p, (s, p.2)) := by
  unfold carrier physicalHeat chartPoint radiusPoint
  dsimp only
  rw [radialS_logCoordinate d y0 p hs]

/-- The flat integrand pulled back to the variable `s`, with the Jacobian `1/s` of `δ = -log(s/S)`.
-/
noncomputable def scalarFlatDensity (c : ℝ) (j : ℕ) (a : ℝ → ℝ) (S s : ℝ) : ℝ :=
  (1 / s) * FlatPrimitive.integrand c j a (logCoordinate S s)

/-- The scalar flat density integrates from `s` to infinity to the flat primitive at `δ(s)`. -/
theorem scalarFlatDensity_integral {c S s : ℝ} (hc : 0 < c) (hS : 0 < S) (hs : 0 < s)
    (j : ℕ) {a : ℝ → ℝ} (ha : Continuous a) :
    (∫ u in Ioi s, scalarFlatDensity c j a S u) =
      FlatPrimitive.primitive c j a (logCoordinate S s) :=
  (flatDensity_integral hc hs j ha (φ := logCoordinate S) (fun _ hu ↦ by cas)
    fun _ hu ↦ div_nonpos_of_nonpos_of_nonneg (edgeCoordinate_nonpos hS hu) (by norm_num)).2

/-- The pressure prefactor `2η/(q^D L)` of (A.53), at the chart axis point. -/
noncomputable def chi (d : TailData) (p : EdgeParam) : ℝ :=
  2 * chartEta d p /
    (chartQ d p ^ CoordinateAlgebra.D d.h * CoordinateAlgebra.L d.h (chartEta d p))

/-- The factor `L(η)` is positive at the chart height. -/
private theorem chartL_pos (d : TailData) (p : EdgeParam) :
    0 < CoordinateAlgebra.L d.h (chartEta d p) :=
  SimilarityProfile.L_pos d.h_pos d.h_lt_half (timeOf_lt_one p)

/-- The pressure prefactor equals `q_z / q`, the axial derivative of the log scale. -/
theorem chi_eq_logScale (d : TailData) (p : EdgeParam) :
    chi d p = CoordinateAlgebra.qAxial (chartQ d p) d.h (chartEta d p) / chartQ d p := by
  unfold chi CoordinateAlgebra.qAxial
  field_simp [(chartQ_pos d p).ne',
    (Real.rpow_pos_of_pos (chartQ_pos d p) (CoordinateAlgebra.D d.h)).ne',
    (chartL_pos d p).ne']

/-- The smooth coefficient `K² f f'`, in the edge variable, of the pressure integral (A.53). -/
noncomputable def pressureCoefficient (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : EdgeParam × ℝ) : ℝ :=
  carrier C d y0 y ^ 2 * tailShape d (3 - y.2) * taperSlopeFactor d y.2

/-- The pressure coefficient is smooth. -/
theorem pressureCoefficient_contDiff (C : ℝ) (d : TailData) (y0 : ℝ) :
    ContDiff ℝ ∞ (pressureCoefficient C d y0) :=
  (((carrier_contDiff C d y0).pow 2).mul
    ((tailShape_contDiff d).comp (contDiff_const.sub contDiff_snd))).mul
      ((taperSlopeFactor_contDiff d).comp contDiff_snd)

/-- The smooth factor of `p_z`: the prefactor `χ` times the flat factor of the pressure coefficient
with `c = 4`, `j = 3`. -/
noncomputable def pressureFactor (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : EdgeParam × ℝ) : ℝ :=
  chi d y.1 * ParametricFlatFactor.factor 4 3 (pressureCoefficient C d y0) y

/-- The coefficient `s · (pressure factor)` integrated once more to form `T_z`. -/
noncomputable def axialCoefficient (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : EdgeParam × ℝ) : ℝ :=
  (radius d y0 y ^ 2 / 2) * pressureFactor C d y0 y

/-- The axial coefficient is smooth. -/
theorem axialCoefficient_contDiff (C : ℝ) (d : TailData) (y0 : ℝ) :
    ContDiff ℝ ∞ (axialCoefficient C d y0) := by
  have hχ : ContDiff ℝ ∞ (chi d) := by
    apply (contDiff_const.mul (chartEta_contDiff d)).div
      (((chartQ_contDiff d).rpow_const_of_ne (fun p ↦ (chartQ_pos d p).ne')).mul
        (contDiff_const.sub (contDiff_const.mul ((chartEta_contDiff d).pow 2))))
    intro p
    exact (mul_pos (Real.rpow_pos_of_pos (chartQ_pos d p) _) (chartL_pos d p)).ne'
  have hP : ContDiff ℝ ∞ (pressureFactor C d y0) := (hχ.comp contDiff_fst).mul
    (ParametricFlatFactor.factor_contDiff (by norm_num : (0 : ℝ) < 4) 3
      (pressureCoefficient_contDiff C d y0))
  exact (((radius_contDiff d y0).pow 2).div_const 2).mul hP

/-- The smooth axial factor `b_z` of (A.49): the flat factor of the axial coefficient with `j = 0`,
divided by `r`. -/
noncomputable def axialFactor (C : ℝ) (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) : ℝ :=
  ParametricFlatFactor.factor 4 0 (axialCoefficient C d y0) y / radius d y0 y

/-- The axial gradient `p_z` of the canonical pressure of the terminal swirl, at the chart point. -/
noncomputable def pressureGradient (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : EdgeParam × ℝ) : ℝ :=
  SimilarityProfile.partialZ
    (canonicalPressure (swirlCoefficient C d.h (outgoingTaper d y0))) (chartPoint d y0 y)

/-- The axial backward stress `T_z = r⁻¹ ∫_{r²/2}^∞ p_z ds`, written in the regular radius
`s = r²/2`. -/
noncomputable def axialStress (C : ℝ) (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) : ℝ :=
  (∫ s in Ioi (radius d y0 y ^ 2 / 2),
    SimilarityProfile.partialZ (canonicalPressure (swirlCoefficient C d.h (outgoingTaper d y0)))
      (timeOf y.1, (s, y.1.2))) / radius d y0 y

end NavierStokes.TerminalEdgeFactor
