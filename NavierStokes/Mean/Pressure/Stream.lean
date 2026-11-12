/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Integration.ParametricIntervalSmooth.Local

public import NavierStokes.Torus.FourierAlias
public import NavierStokes.Profiles.Radial.Pullback
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Pressure and axial velocity reconstruction

Proposition 8.3 of the paper. For a shell-supported source `g`, the pressure mass `P` is the
radial integral of the torus average, and `meanPressure` is the compact primitive of
`g - ρ P` for a smooth bump `ρ` of integral one, formula (8.12). The radial residual and the
averaged derivative are formula (8.13): `meanPressure_radial_residual_global` and
`meanPressure_bar_hasDerivAt`.

For a desired axial increment `γd`, the stream potential `Ψ = r⁻¹ Ic(r γd)` gives the velocity
`(-∂z Ψ, (∂r + 1/r) Ψ)` of (8.14). It is divergence free (`stream_divergence_zero`), its axial
component is `γd` minus a cutoff alias (`streamGamma_eq_desired_sub_alias_global`), and zero
weighted mass makes its torus average equal to that of `γd` (`streamGamma_bar_eq_desired`).
Slow parameters are kept separate from the two torus coordinates throughout.

## Main definitions

* `rho`, `torusAverage`, `pressureMass`: the radial bump, the torus average and the mass.
* `pressureSource`, `meanPressure`: the mass-free source and its compact primitive (8.12).
* `streamPotential`, `streamBeta`, `streamGamma`: the stream and its velocity (8.14).

## Main results

* `pressureSource_mass_zero`: the pressure source has zero integrated torus mean.
* `meanPressure_radial_residual_global`, `meanPressure_bar_hasDerivAt`: formula (8.13).
* `stream_divergence_zero`: the stream velocity is divergence free.
* `streamGamma_eq_desired_sub_alias_global`, `streamGamma_bar_eq_desired`: the axial component.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 8.3: the pressure (8.12) and (8.13) and the axial velocity increment (8.14).
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval

namespace NavierStokes.PressureStream

open TransportPrimitive

/-- Lift points `(r, (s, Y))`: radius, slow parameters, and torus coordinates. -/
abbrev Lift (S : Type) := ℝ × (S × Plane)

/-- A concrete bump strictly inside the radial interval. -/
noncomputable def meanBump (a b : ℝ) (hab : a < b) : ContDiffBump ((a + b) / 2) where
  rIn := (b - a) / 8
  rOut := (b - a) / 4
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

/-- The radial density has integral one, with no normalization premise. -/
@[expose] noncomputable def rho (a b : ℝ) (hab : a < b) : ℝ → ℝ :=
  letI : HasContDiffBump ℝ := by infer_instance
  (meanBump a b hab).normed volume

/-- The radial density is smooth. -/
theorem rho_contDiff (a b : ℝ) (hab : a < b) : ContDiff ℝ ∞ (rho a b hab) := by
  exact (meanBump a b hab).contDiff_normed

/-- The radial density is integrable. -/
private theorem rho_integrable (a b : ℝ) (hab : a < b) : Integrable (rho a b hab) := by
  exact (meanBump a b hab).integrable_normed

/-- The radial density has integral one. -/
theorem rho_integral (a b : ℝ) (hab : a < b) : (∫ r, rho a b hab r) = 1 := by
  exact (meanBump a b hab).integral_normed

/-- The radial density is supported in `[a, b]`. -/
theorem rho_support (a b : ℝ) (hab : a < b) : support (rho a b hab) ⊆ Icc a b := by
  intro r hr
  rw [rho, ContDiffBump.support_normed_eq] at hr
  change dist r ((a + b) / 2) < (b - a) / 4 at hr
  rw [Real.dist_eq, abs_lt] at hr
  constructor <;> linarith [hr.1, hr.2]

section Average

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The average over the first torus coordinate. -/
@[expose] noncomputable def torusInner (f : Lift S → ℝ) (p : (ℝ × S) × ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f (p.1.1, (p.1.2, (x, p.2)))

/-- The bar averages only the auxiliary torus, preserving every slow parameter. -/
@[expose] noncomputable def torusAverage (f : Lift S → ℝ) (p : ℝ × S) : ℝ :=
  ∫ y in (0 : ℝ)..1, torusInner f (p, y)

/-- The inner torus average of a smooth function is smooth. -/
private theorem torusInner_contDiff {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (torusInner f) := by
  let g : (((ℝ × S) × ℝ) × ℝ) → ℝ := fun q ↦
    f (q.1.1.1, (q.1.1.2, (q.2, q.1.2)))
  have hg : ContDiff ℝ ∞ g := hf.comp ((contDiff_fst.fst.fst).prodMk
    ((contDiff_fst.fst.snd).prodMk (contDiff_snd.prodMk contDiff_fst.snd)))
  exact PDE.Analysis.contDiff_intervalIntegral hg 0 1

/-- The torus average of a smooth function is smooth. -/
theorem torusAverage_contDiff {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (torusAverage f) :=
  PDE.Analysis.contDiff_intervalIntegral (torusInner_contDiff hf) 0 1

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The torus average vanishes when the function vanishes on the whole torus slice. -/
theorem torusAverage_zero_of_forall {f : Lift S → ℝ} {p : ℝ × S}
    (hzero : ∀ Y : Plane, f (p.1, (p.2, Y)) = 0) : torusAverage f p = 0 := by cas

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Torus averaging preserves radial support. -/
theorem torusAverage_supported {a b : ℝ} {f : Lift S → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (torusAverage f) := fun _ hp ↦
  not_not.1 fun hn ↦ hp (torusAverage_zero_of_forall fun _ ↦ not_not.1 fun hne ↦ hn (hs hne))

/-- Radial slices of the torus average are smooth. -/
theorem torusAverage_slice_contDiff {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f) (s : S) :
    ContDiff ℝ ∞ (fun r ↦ torusAverage f (r, s)) :=
  (torusAverage_contDiff hf).comp (contDiff_id.prodMk contDiff_const)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Radial slices of the torus average of a radially supported function have compact support. -/
theorem torusAverage_slice_hasCompactSupport {a b : ℝ} {f : Lift S → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) (s : S) :
    HasCompactSupport (fun r ↦ torusAverage f (r, s)) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ hr ↦ torusAverage_supported hs hr)

/-- Subtracting a function of the slow variables commutes with torus averaging. -/
theorem torusAverage_sub_slow {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f)
    (g : ℝ × S → ℝ) (p : ℝ × S) :
    torusAverage (fun q ↦ f q - g (q.1, q.2.1)) p = torusAverage f p - g p := by
  have hx (y : ℝ) : IntervalIntegrable (fun x ↦ f (p.1, (p.2, (x, y)))) volume 0 1 :=
    (hf.continuous.comp (continuous_const.prodMk
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).intervalIntegrable 0 1
  have hy : IntervalIntegrable (fun y ↦ torusInner f (p, y)) volume 0 1 :=
    ((torusInner_contDiff hf).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hi (y : ℝ) : torusInner (fun q ↦ f q - g (q.1, q.2.1)) (p, y) =
      torusInner f (p, y) - g p := by cas
  unfold torusAverage
  simp_rw [hi]
  rw [intervalIntegral.integral_sub hy intervalIntegrable_const]
  simp

/-- The radial integral of the torus average. -/
@[expose] noncomputable def pressureMass (f : Lift S → ℝ) (s : S) : ℝ :=
  ∫ r, torusAverage f (r, s)

/-- Radial slices of the torus average are integrable. -/
theorem torusAverage_slice_integrable {a b : ℝ} {f : Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) (s : S) :
    Integrable (fun r ↦ torusAverage f (r, s)) :=
  (torusAverage_slice_contDiff hf s).continuous.integrable_of_hasCompactSupport
    (torusAverage_slice_hasCompactSupport hs s)

/-- For radially supported data, the pressure mass is an integral over `[a, b]`. -/
theorem pressureMass_eq_interval {a b : ℝ} {f : Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) (s : S) :
    pressureMass f s = ∫ r in a..b, torusAverage f (r, s) := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  have hcont := (torusAverage_slice_contDiff hf s).continuous
  have hopen : support (fun r ↦ torusAverage f (r, s)) ⊆ Ioo a b := by
    simpa only [interior_Icc] using hcont.isOpen_support.subset_interior_iff.mpr
      (show support (fun r ↦ torusAverage f (r, s)) ⊆ Icc a b from
        fun r hr ↦ torusAverage_supported hs hr)
  exact hopen.trans Ioo_subset_Ioc_self

/-- The pressure mass is smooth in the slow parameters. -/
theorem pressureMass_contDiff {a b : ℝ} {f : Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ ∞ (pressureMass f) := by
  have heq : pressureMass f = fun s ↦ ∫ r in a..b, torusAverage f (r, s) :=
    funext (pressureMass_eq_interval hf hs)
  rw [heq]
  exact PDE.Analysis.contDiff_intervalIntegral
    ((torusAverage_contDiff hf).comp (contDiff_snd.prodMk contDiff_fst)) a b

/-- The source with its pressure mass removed along the radial density. -/
noncomputable def pressureSource (a b : ℝ) (hab : a < b) (f : Lift S → ℝ)
    (p : Lift S) : ℝ := f p - rho a b hab p.1 * pressureMass f p.2.1

/-- The pressure source is smooth. -/
theorem pressureSource_contDiff {a b : ℝ} (hab : a < b) {f : Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ ∞ (pressureSource a b hab f) :=
  hf.sub (((rho_contDiff a b hab).comp contDiff_fst).mul
    ((pressureMass_contDiff hf hs).comp contDiff_snd.fst))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The pressure source keeps the radial support. -/
theorem pressureSource_supported {a b : ℝ} (hab : a < b) {f : Lift S → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (pressureSource a b hab f) :=
  (support_sub _ _).trans
    (union_subset hs fun _ hp ↦ rho_support a b hab (left_ne_zero_of_mul hp))

/-- Torus average of the pressure source. -/
private theorem torusAverage_pressureSource {a b : ℝ} (hab : a < b) {f : Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) (p : ℝ × S) :
    torusAverage (pressureSource a b hab f) p =
      torusAverage f p - rho a b hab p.1 * pressureMass f p.2 :=
  torusAverage_sub_slow hf (fun q ↦ rho a b hab q.1 * pressureMass f q.2) p

/-- The corrected pressure source has zero integrated torus mean, derived
from the integral-one bump rather than imposed as a hypothesis. -/
theorem pressureSource_mass_zero {a b : ℝ} (hab : a < b) {f : Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) (s : S) :
    pressureMass (pressureSource a b hab f) s = 0 := by
  unfold pressureMass
  simp_rw [torusAverage_pressureSource hab hf]
  rw [integral_sub (torusAverage_slice_integrable hf hs s)
    ((rho_integrable a b hab).mul_const _), integral_mul_const, rho_integral, one_mul]
  simp [pressureMass]

end Average

section Graph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The graph direction `(1, k(r) v)`. -/
@[expose]
noncomputable def radialVector (k : ℝ → ℝ) (v : E) (p : ℝ × E) : ℝ × E :=
  (1, k p.1 • v)

/-- The exact radial graph derivative. The directions are fixed; only its
radial speed is allowed to vary with the slow radius. -/
@[expose] noncomputable def graphDr (k : ℝ → ℝ) (v : E) (f : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  fderiv ℝ f p (radialVector k v p)

/-- A fixed axial graph direction may include both slow and torus directions. -/
@[expose]
noncomputable def graphDz (w : E) (f : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  fderiv ℝ f p (0, w)

/-- Derivative of the radial graph direction. -/
private theorem radialVector_hasFDerivAt {k : ℝ → ℝ} (v : E) {p : ℝ × E}
    (hk : DifferentiableAt ℝ k p.1) :
    HasFDerivAt (radialVector k v)
      ((0 : (ℝ × E) →L[ℝ] ℝ).prod
        (((fderiv ℝ k p.1).comp (ContinuousLinearMap.fst ℝ ℝ E)).smulRight v)) p := by
  exact (hasFDerivAt_const (1 : ℝ) p).prodMk
    ((hk.hasFDerivAt.comp p hasFDerivAt_fst).smul_const v)

/-- `graphDr` and `graphDz` commute: the second derivative is symmetric and the radial
direction does not change along axial directions. -/
private theorem graphDr_graphDz_comm {f : ℝ × E → ℝ} {k : ℝ → ℝ} (v w : E)
    {p : ℝ × E} (hf : ContDiffAt ℝ 2 f p) (hk : DifferentiableAt ℝ k p.1) :
    graphDr k v (graphDz w f) p = graphDz w (graphDr k v f) p := by
  have hDF := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hV := radialVector_hasFDerivAt v hk
  have hcross : fderiv ℝ (radialVector k v) p (0, w) = 0 := by rw [hV.fderiv]; simp
  change fderiv ℝ (fun q ↦ fderiv ℝ f q (0, w)) p (radialVector k v p) =
    fderiv ℝ (fun q ↦ fderiv ℝ f q (radialVector k v q)) p (0, w)
  rw [fderiv_clm_apply hDF (differentiableAt_const _), fderiv_clm_apply hDF hV.differentiableAt]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hcross,
    fderiv_fun_const, map_zero, zero_add]
  simpa using (hf.isSymmSndFDerivAt (by norm_num)).eq (radialVector k v p) (0, w)

/-- The quotient `f / r`. -/
@[expose] noncomputable def divideRadius (f : ℝ × E → ℝ) (p : ℝ × E) : ℝ := f p / p.1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Division by the radius keeps the radial support. -/
private theorem divideRadius_supported {a b : ℝ} {f : ℝ × E → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (divideRadius f) :=
  fun _ hp ↦ hs (div_ne_zero_iff.1 hp).1

/-- Division by radius is harmless for a smooth field supported away from the axis. -/
theorem divideRadius_contDiff {a b : ℝ} (ha : 0 < a) {f : ℝ × E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ ∞ (divideRadius f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p.1 = 0
  · have hz : divideRadius f =ᶠ[𝓝 p] fun _ ↦ 0 := by
      have hnear : ∀ᶠ q : ℝ × E in 𝓝 p, q.1 < a :=
        continuousAt_fst.eventually (Iio_mem_nhds (by simpa [hp] using ha))
      filter_upwards [hnear] with q hq
      simp [divideRadius, radial_zero_of_lt hs hq]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · exact hf.contDiffAt.div contDiffAt_fst hp

/-- The radial graph derivative is odd. -/
private theorem graphDr_neg {f : ℝ × E → ℝ} {k : ℝ → ℝ} (v : E) {p : ℝ × E}
    (hf : DifferentiableAt ℝ f p) :
    graphDr k v (fun q ↦ -f q) p = -graphDr k v f p := by
  simp only [graphDr, hf.hasFDerivAt.fun_neg.fderiv, _root_.neg_apply]

/-- The axial graph derivative is additive. -/
private theorem graphDz_add {f g : ℝ × E → ℝ} (w : E) {p : ℝ × E}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    graphDz w (fun q ↦ f q + g q) p = graphDz w f p + graphDz w g p := by
  simp only [graphDz, fderiv_fun_add hf hg, _root_.add_apply]

/-- Derivative of `f / r` off `r = 0`. -/
private theorem divideRadius_hasFDerivAt {f : ℝ × E → ℝ} {p : ℝ × E}
    (hf : DifferentiableAt ℝ f p) (hr : p.1 ≠ 0) :
    HasFDerivAt (divideRadius f)
      (f p • ((-(p.1 ^ 2)⁻¹) • (ContinuousLinearMap.fst ℝ ℝ E)) +
        p.1⁻¹ • fderiv ℝ f p) p := by
  have hi : HasFDerivAt (fun q : ℝ × E ↦ q.1⁻¹)
      ((-(p.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ E) p :=
    (hasDerivAt_inv hr).comp_hasFDerivAt p hasFDerivAt_fst
  unfold divideRadius
  simpa only [div_eq_mul_inv] using hf.hasFDerivAt.fun_mul hi

/-- The axial graph derivative commutes with division by the radius. -/
private theorem graphDz_divideRadius {f : ℝ × E → ℝ} (w : E) {p : ℝ × E}
    (hf : DifferentiableAt ℝ f p) (hr : p.1 ≠ 0) :
    graphDz w (divideRadius f) p = graphDz w f p / p.1 := by
  unfold graphDz
  rw [(divideRadius_hasFDerivAt hf hr).fderiv]
  simp [div_eq_mul_inv, mul_comm]

/-- Radial graph derivative of `f / r`. -/
theorem graphDr_divideRadius {f : ℝ × E → ℝ} (k : ℝ → ℝ) (v : E) {p : ℝ × E}
    (hf : DifferentiableAt ℝ f p) (hr : p.1 ≠ 0) :
    graphDr k v (divideRadius f) p + divideRadius f p / p.1 = graphDr k v f p / p.1 := by
  unfold graphDr
  rw [(divideRadius_hasFDerivAt hf hr).fderiv]
  unfold divideRadius
  simp only [_root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, radialVector]
  field_simp ; ring

/-- The radial stream component `-∂_z Ψ`. -/
noncomputable def streamBeta (w : E) (Ψ : ℝ × E → ℝ) : ℝ × E → ℝ :=
  fun p ↦ -graphDz w Ψ p

/-- The axial stream component `∂_r Ψ + Ψ / r`. -/
@[expose] noncomputable def streamGamma (k : ℝ → ℝ) (v : E) (Ψ : ℝ × E → ℝ) : ℝ × E → ℝ :=
  fun p ↦ graphDr k v Ψ p + divideRadius Ψ p

/-- The cylindrical divergence `∂_r β + β / r + ∂_z γ` along the graph directions. -/
noncomputable def graphDivergence (k : ℝ → ℝ) (v w : E)
    (β γ : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  graphDr k v β p + β p / p.1 + graphDz w γ p

/-- The cylindrical divergence of the stream realization is exactly zero. -/
theorem stream_divergence_zero {Ψ : ℝ × E → ℝ} {k : ℝ → ℝ} (v w : E)
    {p : ℝ × E} (hΨ : ContDiffAt ℝ 2 Ψ p) (hk : DifferentiableAt ℝ k p.1)
    (hr : p.1 ≠ 0) :
    graphDivergence k v w (streamBeta w Ψ) (streamGamma k v Ψ) p = 0 := by
  have hDΨ := (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hΨ' := hΨ.differentiableAt (by norm_num)
  have hZ : DifferentiableAt ℝ (graphDz w Ψ) p := hDΨ.clm_apply (differentiableAt_const _)
  have hR : DifferentiableAt ℝ (graphDr k v Ψ) p :=
    hDΨ.clm_apply (radialVector_hasFDerivAt v hk).differentiableAt
  have hQ : DifferentiableAt ℝ (divideRadius Ψ) p :=
    (divideRadius_hasFDerivAt hΨ' hr).differentiableAt
  unfold graphDivergence streamBeta streamGamma
  rw [graphDr_neg v hZ, graphDz_add w hR hQ, graphDz_divideRadius w hΨ' hr,
    graphDr_graphDz_comm v w hΨ hk]
  ring

/-- The radial graph derivative keeps the radial support. -/
private theorem graphDr_supported {a b : ℝ} {f : ℝ × E → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) (k : ℝ → ℝ) (v : E) :
    RadialAlias.RadiallySupported a b (graphDr k v f) := by
  intro p hp
  apply radialSupport_fderiv hs
  intro hd
  exact hp (by simp [graphDr, hd])

/-- The radial graph derivative of a radially supported smooth function is smooth when the
speed is smooth off zero. -/
private theorem graphDr_contDiff_of_support {a b : ℝ} (ha : 0 < a)
    {f : ℝ × E → ℝ} {k : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f)
    (hk : ∀ r : ℝ, r ≠ 0 → ContDiffAt ℝ ∞ k r) (v : E) :
    ContDiff ℝ ∞ (graphDr k v f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p.1 = 0
  · have hz : graphDr k v f =ᶠ[𝓝 p] fun _ ↦ 0 := by
      have hnear : ∀ᶠ q : ℝ × E in 𝓝 p, q.1 < a :=
        continuousAt_fst.eventually (Iio_mem_nhds (by simpa [hp] using ha))
      filter_upwards [hnear] with q hq
      exact radial_zero_of_lt (graphDr_supported hs k v) hq
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · exact (hf.fderiv_right (by simp)).contDiffAt.clm_apply
      (contDiffAt_const.prodMk (((hk p.1 hp).comp p contDiffAt_fst).smul contDiffAt_const))

/-- The radial speed `J_d(r) M` of the physical graph. -/
noncomputable def physicalSpeed (d M r : ℝ) : ℝ := RadialPullback.radialJacobian d r * M

/-- The physical speed is smooth off `r = 0`. -/
theorem physicalSpeed_smooth (d M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ (physicalSpeed d M) r :=
  (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hr)).mul contDiffAt_const

/-- With the physical speed, `graphDr` is the physical graph derivative. -/
theorem graphDr_eq_physical (d M : ℝ) (v : E) (f : ℝ × E → ℝ) (p : ℝ × E) :
    graphDr (physicalSpeed d M) v f p = RadialPullback.physicalGraphDeriv d M v f p := by rfl

end Graph

section Pressure

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The mean pressure `pm = Ic (g - ρ P)` of formula (8.12), with the physical shifted primitive. -/
noncomputable def meanPressure (d a b M : ℝ) (hab : a < b) (v : Plane)
    (f : Lift S → ℝ) : Lift S → ℝ :=
  RadialPullback.physicalCompact d a b M (0, v) (pressureSource a b hab f)

/-- The cutoff alias left by the compact primitive of the pressure source. -/
noncomputable def pressureAlias (d a b M : ℝ) (hab : a < b) (v : Plane)
    (f : Lift S → ℝ) : Lift S → ℝ :=
  RadialPullback.physicalAlias d a b M (0, v) (pressureSource a b hab f)

/-- The mean pressure is smooth. -/
theorem meanPressure_contDiff {d a b M : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (v : Plane) {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ ∞ (meanPressure d a b M hab v f) :=
  RadialPullback.physicalCompact_contDiff ha hab hd
    (pressureSource_contDiff hab hf hs) (pressureSource_supported hab hs) M (0, v)

/-- The mean pressure keeps the radial support. -/
theorem meanPressure_supported {d a b M : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (v : Plane) {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (meanPressure d a b M hab v f) :=
  RadialPullback.physicalCompact_supported ha hab hd
    (pressureSource_contDiff hab hf hs) (pressureSource_supported hab hs) M (0, v)

end Pressure

section Stream

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The source multiplied by the radius. -/
@[expose] noncomputable def weightedSource (γd : ℝ × E → ℝ) (p : ℝ × E) : ℝ := p.1 * γd p

/-- The weighted source is smooth. -/
theorem weightedSource_contDiff {γd : ℝ × E → ℝ} (hγ : ContDiff ℝ ∞ γd) :
    ContDiff ℝ ∞ (weightedSource γd) := contDiff_fst.mul hγ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The weighted source keeps the radial support. -/
theorem weightedSource_supported {a b : ℝ} {γd : ℝ × E → ℝ}
    (hs : RadialAlias.RadiallySupported a b γd) :
    RadialAlias.RadiallySupported a b (weightedSource γd) :=
  fun _ hp ↦ hs (right_ne_zero_of_mul hp)

/-- The physical stream `r⁻¹ Ic(r γd)`. -/
@[expose] noncomputable def streamPotential (d a b M : ℝ) (v : E) (γd : ℝ × E → ℝ) : ℝ × E → ℝ :=
  divideRadius (RadialPullback.physicalCompact d a b M v (weightedSource γd))

/-- The stream potential is smooth. -/
theorem streamPotential_contDiff {d a b M : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (v : E) {γd : ℝ × E → ℝ} (hγ : ContDiff ℝ ∞ γd)
    (hs : RadialAlias.RadiallySupported a b γd) :
    ContDiff ℝ ∞ (streamPotential d a b M v γd) :=
  divideRadius_contDiff ha
    (RadialPullback.physicalCompact_contDiff ha hab hd (weightedSource_contDiff hγ)
      (weightedSource_supported hs) M v)
    (RadialPullback.physicalCompact_supported ha hab hd (weightedSource_contDiff hγ)
      (weightedSource_supported hs) M v)

/-- The stream potential keeps the radial support. -/
theorem streamPotential_supported {d a b M : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (v : E) {γd : ℝ × E → ℝ} (hγ : ContDiff ℝ ∞ γd)
    (hs : RadialAlias.RadiallySupported a b γd) :
    RadialAlias.RadiallySupported a b (streamPotential d a b M v γd) :=
  divideRadius_supported
    (RadialPullback.physicalCompact_supported ha hab hd (weightedSource_contDiff hγ)
      (weightedSource_supported hs) M v)

/-- The axial stream component is smooth. -/
theorem streamGamma_contDiff {d a b M : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (v : E) {γd : ℝ × E → ℝ} (hγ : ContDiff ℝ ∞ γd)
    (hs : RadialAlias.RadiallySupported a b γd) :
    ContDiff ℝ ∞ (streamGamma (physicalSpeed d M) v (streamPotential d a b M v γd)) := by
  have hΨ := streamPotential_contDiff (M := M) ha hab hd v hγ hs
  have hΨs := streamPotential_supported (M := M) ha hab hd v hγ hs
  exact (graphDr_contDiff_of_support ha hΨ hΨs (fun _ hr ↦ physicalSpeed_smooth d M hr) v).add
    (divideRadius_contDiff ha hΨ hΨs)

end Stream

section BarIdentities

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Every torus slice of the lift is periodic. -/
@[expose] noncomputable def TorusPeriodicLift (f : Lift S → ℝ) : Prop :=
  ∀ r : ℝ, ∀ s : S, FourierAlias.TorusPeriodic (fun Y ↦ f (r, (s, Y)))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Functions equal on a torus slice have the same torus average there. -/
theorem torusAverage_congr_slice {f g : Lift S → ℝ} (p : ℝ × S)
    (h : ∀ Y : Plane, f (p.1, (p.2, Y)) = g (p.1, (p.2, Y))) :
    torusAverage f p = torusAverage g p := by cas

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Torus averaging commutes with division by the radius. -/
private theorem torusAverage_divideRadius (f : Lift S → ℝ) (p : ℝ × S) :
    torusAverage (divideRadius f) p = torusAverage f p / p.1 := by cas

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Torus averaging commutes with multiplication by the radius. -/
theorem torusAverage_weightedSource (f : Lift S → ℝ) (p : ℝ × S) :
    torusAverage (weightedSource f) p = p.1 * torusAverage f p :=
  FourierAlias.torusMean_smul p.1 (fun Y ↦ f (p.1, (p.2, Y)))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The pressure source of a periodic lift is periodic. -/
private theorem pressureSource_periodic {a b : ℝ} (hab : a < b) {f : Lift S → ℝ}
    (hp : TorusPeriodicLift f) : TorusPeriodicLift (pressureSource a b hab f) :=
  fun r s Y k ↦ congrArg (· - _) (hp r s Y k)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The weighted source of a periodic lift is periodic. -/
private theorem weightedSource_periodic {f : Lift S → ℝ} (hp : TorusPeriodicLift f) :
    TorusPeriodicLift (weightedSource f) :=
  fun r s Y k ↦ congrArg (r * ·) (hp r s Y k)

omit [NormedSpace ℝ S] in
/-- Fubini and translation invariance give the mean of a shifted
physical radial integral, retaining all slow parameters. -/
private theorem torusMean_shifted_integral (a b : ℝ) {f : Lift S → ℝ} (hf : Continuous f)
    (hp : TorusPeriodicLift f) {φ : ℝ → ℝ} (hφ : Continuous φ) (v : Plane) (s : S) :
    FourierAlias.torusMean (fun Y ↦ ∫ r in a..b, f (r, (s, Y + φ r • v))) =
      ∫ r in a..b, torusAverage f (r, s) := by
  have hg : Continuous (fun q : ℝ × Plane ↦ f (q.1, (s, q.2 + φ q.1 • v))) :=
    hf.comp (continuous_fst.prodMk (continuous_const.prodMk
      (continuous_snd.add ((hφ.comp continuous_fst).smul continuous_const))))
  rw [FourierAlias.torusMean_intervalIntegral hg a b]
  apply intervalIntegral.integral_congr
  intro r _
  exact FourierAlias.torusMean_translate (hp r s) (φ r • v)

/-- The exact alias mean is the radial mean mass times its cutoff derivative.
The source need not have zero torus mean at each radius. -/
private theorem torusAverage_physicalAlias {d a b M : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (v : Plane)
    {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (hp : TorusPeriodicLift f) (p : ℝ × S) :
    torusAverage (RadialPullback.physicalAlias d a b M (0, v) f) p =
      (RadialPullback.radialJacobian d p.1 *
        deriv (interiorCutoff (a ^ d) (b ^ d)) (RadialPullback.powerChart d a p.1)) *
          pressureMass f p.2 := by
  let U := RadialPullback.powerChart d a p.1
  let C := RadialPullback.radialJacobian d p.1 * deriv (interiorCutoff (a ^ d) (b ^ d)) U
  change FourierAlias.torusMean (fun Y ↦ C •
    totalIntegral M ((0 : S), v) (RadialPullback.normalizeSource d a f) (U, (p.2, Y))) = _
  rw [FourierAlias.torusMean_smul]
  have heq : (fun Y ↦ totalIntegral M ((0 : S), v)
      (RadialPullback.normalizeSource d a f) (U, (p.2, Y))) =
      (fun Y ↦ ∫ r in a..b, f (r, (p.2, Y + (M * (r ^ d - U)) • v))) := by
    funext Y
    rw [totalIntegral_eq_radialInterval
      (RadialPullback.normalizeSource_contDiff (a := a) d hf).continuous
      (RadialPullback.normalizeSource_supported ha hab hd hs),
      RadialPullback.normalized_radial_integral ha hd hab.le hf M U ((0 : S), v) (p.2, Y)]
    simp [Prod.add_def, Prod.smul_def]
  rw [heq, torusMean_shifted_integral a b hf.continuous hp
    (continuous_const.fun_mul ((Real.continuous_rpow_const hd.le).fun_sub continuous_const)) v p.2,
    ← pressureMass_eq_interval hf hs p.2]
  rfl

/-- The torus mean of the physical compact primitive is the radial primitive of the torus
average when the integrated mean mass vanishes: Fubini and translation invariance turn the
torus mean of each shifted radial integral into an integral of torus averages, and the
cutoff term carries the mass. This is an identity on the whole radial line. -/
theorem torusAverage_physicalCompact_of_mass_zero {d a b M : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (v : Plane)
    {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (hp : TorusPeriodicLift f) (p : ℝ × S) (hm : pressureMass f p.2 = 0) :
    torusAverage (RadialPullback.physicalCompact d a b M (0, v) f) p =
      ∫ r in a..p.1, torusAverage f (r, p.2) := by
  by_cases hr : a ≤ p.1
  · let φ : ℝ → ℝ := fun r ↦ M * (r ^ d - p.1 ^ d)
    have hφ : Continuous φ :=
      continuous_const.fun_mul ((Real.continuous_rpow_const hd.le).fun_sub continuous_const)
    have hg : Continuous (fun q : Plane × ℝ ↦ f (q.2, (p.2, q.1 + φ q.2 • v))) :=
      hf.continuous.comp (continuous_snd.prodMk (continuous_const.prodMk
        (continuous_fst.add ((hφ.comp continuous_snd).smul continuous_const))))
    let A : Plane → ℝ := fun Y ↦ ∫ r in a..p.1, f (r, (p.2, Y + φ r • v))
    let B : Plane → ℝ := fun Y ↦ ∫ r in a..b, f (r, (p.2, Y + φ r • v))
    let C : ℝ := interiorCutoff (a ^ d) (b ^ d) (p.1 ^ d)
    have hA : Continuous A :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg a p.1
    have hB : Continuous B :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg a b
    have heq : (fun Y ↦ RadialPullback.physicalCompact d a b M ((0 : S), v) f
        (p.1, (p.2, Y))) = fun Y ↦ A Y - C • B Y := by
      funext Y
      simpa [A, B, C, φ, Prod.add_def, Prod.smul_def] using
        RadialPullback.physicalCompact_eq_radialIntegral ha hab hd hf hs M ((0 : S), v)
          (p.1, (p.2, Y)) hr
    change FourierAlias.torusMean (fun Y ↦ RadialPullback.physicalCompact d a b M ((0 : S), v) f
      (p.1, (p.2, Y))) = _
    rw [heq, FourierAlias.torusMean_sub hA (continuous_const.fun_smul hB),
        FourierAlias.torusMean_smul]
    change FourierAlias.torusMean A - C * FourierAlias.torusMean B = _
    rw [torusMean_shifted_integral a p.1 hf.continuous hp hφ v p.2,
      torusMean_shifted_integral a b hf.continuous hp hφ v p.2,
      ← pressureMass_eq_interval hf hs p.2, hm, mul_zero, sub_zero]
  · have hlt : p.1 < a := not_le.1 hr
    rw [torusAverage_zero_of_forall fun Y ↦ radial_zero_of_lt
        (RadialPullback.physicalCompact_supported ha hab hd hf hs M ((0 : S), v)) hlt, eq_comm,
      intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr' ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_ge hlt.le] at hr'
    exact radial_zero_of_le (torusAverage_contDiff hf).continuous (torusAverage_supported hs) hr'.2

/-- The torus average of the mean pressure is the radial primitive of the averaged source. -/
private theorem meanPressure_bar_eq_integral {d a b M : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (v : Plane)
    {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (hp : TorusPeriodicLift f) (p : ℝ × S) :
    torusAverage (meanPressure d a b M hab v f) p =
      ∫ r in a..p.1, torusAverage f (r, p.2) - rho a b hab r * pressureMass f p.2 := by
  rw [meanPressure, torusAverage_physicalCompact_of_mass_zero ha hab hd v
    (pressureSource_contDiff hab hf hs) (pressureSource_supported hab hs)
    (pressureSource_periodic hab hp) p (pressureSource_mass_zero hab hf hs p.2)]
  apply intervalIntegral.integral_congr
  intro r _
  exact torusAverage_pressureSource hab hf (r, p.2)

/-- The derivative of the mean pressure, needed for weighted moment
integration. It is derived from the integral reconstruction. -/
theorem meanPressure_bar_hasDerivAt {d a b M : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (v : Plane)
    {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (hp : TorusPeriodicLift f) (s : S) (r : ℝ) :
    HasDerivAt (fun R ↦ torusAverage (meanPressure d a b M hab v f) (R, s))
      (torusAverage f (r, s) - rho a b hab r * pressureMass f s) r := by
  have heq : (fun R ↦ torusAverage (meanPressure d a b M hab v f) (R, s)) =
      fun R ↦ ∫ t in a..R, torusAverage f (t, s) - rho a b hab t * pressureMass f s :=
    funext (fun R ↦ meanPressure_bar_eq_integral ha hab hd v hf hs hp (R, s))
  rw [heq]
  have hc : Continuous (fun t ↦ torusAverage f (t, s) - rho a b hab t * pressureMass f s) :=
    (torusAverage_slice_contDiff hf s).continuous.sub
      ((rho_contDiff a b hab).continuous.mul continuous_const)
  exact (hc.integral_hasStrictDerivAt a r).hasDerivAt

end BarIdentities

section GlobalStream

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The axial stream component keeps the radial support. -/
private theorem streamGamma_supported {a b : ℝ} {Ψ : ℝ × E → ℝ}
    (hs : RadialAlias.RadiallySupported a b Ψ) (k : ℝ → ℝ) (v : E) :
    RadialAlias.RadiallySupported a b (streamGamma k v Ψ) :=
  (support_add _ _).trans (union_subset (graphDr_supported hs k v) (divideRadius_supported hs))

/-- The constructed axial increment is the desired field minus the compactification alias of
the weighted source divided by the radius. -/
theorem streamGamma_eq_desired_sub_alias_global {d a b M : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (v : E)
    {γd : ℝ × E → ℝ} (hγ : ContDiff ℝ ∞ γd) (hs : RadialAlias.RadiallySupported a b γd)
    (p : ℝ × E) :
    streamGamma (physicalSpeed d M) v (streamPotential d a b M v γd) p =
      γd p - RadialPullback.physicalAlias d a b M v (weightedSource γd) p / p.1 := by
  by_cases hp : a ≤ p.1
  · have hr : p.1 ≠ 0 := (ha.trans_le hp).ne'
    have hH := RadialPullback.physicalCompact_contDiff ha hab hd (weightedSource_contDiff hγ)
      (weightedSource_supported hs) M v
    change graphDr (physicalSpeed d M) v (divideRadius _) p + divideRadius _ p / p.1 = _
    rw [graphDr_divideRadius _ _ (hH.differentiable (by simp) p) hr, graphDr_eq_physical,
      RadialPullback.physicalGraphDeriv_physicalCompact ha hab hd (weightedSource_contDiff hγ)
        (weightedSource_supported hs) M v p hp]
    unfold weightedSource
    field_simp
  · have hpa : p.1 < a := not_le.1 hp
    have hΨs := streamPotential_supported (M := M) ha hab hd v hγ hs
    rw [radial_zero_of_lt (streamGamma_supported hΨs (physicalSpeed d M) v) hpa,
      radial_zero_of_lt hs hpa,
      radial_zero_of_lt (RadialPullback.physicalAlias_supported ha hab hd M v (weightedSource γd))
          hpa]
    simp

/-- The total physical radial integral, written in normalized transport coordinates. -/
@[expose] noncomputable def physicalTotal (d a M : ℝ) (v : E) (g : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  totalIntegral M v (RadialPullback.normalizeSource d a g)
    (RadialPullback.liftChart (RadialPullback.powerChart d a) p)

/-- For `r ≥ a`, the physical total is the full integral over `[a, b]` along the graph. -/
theorem physicalTotal_eq_integral {d a b M : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (v : E) {g : ℝ × E → ℝ} (hg : ContDiff ℝ ∞ g) (hs : RadialAlias.RadiallySupported a b g)
    (p : ℝ × E) (hp : a ≤ p.1) :
    physicalTotal d a M v g p =
      ∫ r in a..b, g (r, p.2 + (M * (r ^ d - p.1 ^ d)) • v) := by
  unfold physicalTotal RadialPullback.liftChart
  rw [RadialPullback.powerChart_eq ha (by linarith) d,
    totalIntegral_eq_radialInterval
      (RadialPullback.normalizeSource_contDiff (a := a) d hg).continuous
      (RadialPullback.normalizeSource_supported ha hab hd hs),
    RadialPullback.normalized_radial_integral ha hd hab.le hg]

end GlobalStream

section FinalBar

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The radial pressure residual is minus the mass term minus the pressure alias. -/
theorem meanPressure_radial_residual_global {d a b M : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) (v : Plane) {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) (p : Lift S) :
    graphDr (physicalSpeed d M) (0, v) (meanPressure d a b M hab v f) p - f p =
      -rho a b hab p.1 * pressureMass f p.2.1 - pressureAlias d a b M hab v f p := by
  rw [graphDr_eq_physical, meanPressure,
    RadialPullback.physicalGraphDeriv_physicalCompact_global ha hab hd
      (pressureSource_contDiff hab hf hs) (pressureSource_supported hab hs) M (0, v) p]
  unfold pressureAlias pressureSource
  ring

omit [NormedSpace ℝ S] in
/-- Torus averaging commutes with subtraction. -/
theorem torusAverage_sub {f g : Lift S → ℝ} (hf : Continuous f) (hg : Continuous g)
    (p : ℝ × S) : torusAverage (fun q ↦ f q - g q) p = torusAverage f p - torusAverage g p := by
  change FourierAlias.torusMean (fun Y ↦ f (p.1, (p.2, Y)) - g (p.1, (p.2, Y))) =
    FourierAlias.torusMean (fun Y ↦ f (p.1, (p.2, Y))) -
      FourierAlias.torusMean (fun Y ↦ g (p.1, (p.2, Y)))
  exact FourierAlias.torusMean_sub
    (hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    (hg.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

/-- Zero weighted bar mass yields precisely the prescribed axial bar, although
the full axial field includes the nonzero compactification alias. -/
theorem streamGamma_bar_eq_desired {d a b M : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (v : Plane)
    {γd : Lift S → ℝ} (hγ : ContDiff ℝ ∞ γd) (hs : RadialAlias.RadiallySupported a b γd)
    (hp : TorusPeriodicLift γd)
    (hm : ∀ s : S, (∫ r, r * torusAverage γd (r, s)) = 0) (p : ℝ × S) :
    torusAverage (streamGamma (physicalSpeed d M) (0, v)
      (streamPotential d a b M (0, v) γd)) p = torusAverage γd p := by
  have hAs := RadialPullback.physicalAlias_supported ha hab hd M ((0 : S), v) (weightedSource γd)
  have hAc := RadialPullback.physicalAlias_contDiff ha hab hd (weightedSource_contDiff hγ)
    (weightedSource_supported hs) M ((0 : S), v)
  have heq : streamGamma (physicalSpeed d M) (0, v) (streamPotential d a b M (0, v) γd) =
      fun q ↦ γd q - divideRadius (RadialPullback.physicalAlias d a b M (0, v)
        (weightedSource γd)) q :=
    funext (streamGamma_eq_desired_sub_alias_global ha hab hd (0, v) hγ hs)
  rw [heq, torusAverage_sub hγ.continuous (divideRadius_contDiff ha hAc hAs).continuous,
    torusAverage_divideRadius, torusAverage_physicalAlias ha hab hd v
      (weightedSource_contDiff hγ) (weightedSource_supported hs) (weightedSource_periodic hp)]
  have hmass : pressureMass (weightedSource γd) p.2 = 0 := by
    unfold pressureMass
    simp_rw [torusAverage_weightedSource]
    exact hm p.2
  rw [hmass, mul_zero, zero_div, sub_zero]

end FinalBar

end NavierStokes.PressureStream
