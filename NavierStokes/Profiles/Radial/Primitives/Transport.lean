/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
public import NavierStokes.Profiles.Radial.Alias
import Core.Integration.ParameterIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Shifted transport primitives

Section 8.2 builds a compactly supported radial primitive by integrating the source along the
translated path `u ↦ z + (u, M u v)` in the radial and auxiliary variables, as in equation (8.4).
`pastIntegral` is the primitive `I g`, `totalIntegral` is the full integral `J g`, and
`compactIntegral χ` is `I_c g = I g - χ J g`. `transport_compactIntegral` shows that the transport
derivative of `I_c g` is `g - χ' J g`, the retained cutoff error, and `canonicalCompact_supported`
shows that `I_c g` keeps the support of `g` for the interior cutoff. Compact radial support reduces
every integral near a point to one over a fixed finite interval, so all Fréchet derivatives pass
under the integral and satisfy the bound `C (b - a)`. All integrals are Bochner integrals.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 8.2, Steps 1 and 2: the primitives (8.4), their support and the radial
  equation.
-/

public section

noncomputable section

open Set Function MeasureTheory Filter
open scoped ContDiff Interval Topology

namespace NavierStokes.TransportPrimitive

section Shifted

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A fixed translation along the transport direction. -/
@[expose] noncomputable def shift (M : ℝ) (v : E) (z : ℝ × E) (u : ℝ) : ℝ × E :=
  z + (u, (M * u) • v)

/-- The past half-line primitive, in fixed integration coordinates. -/
@[expose] noncomputable def pastIntegral (M : ℝ) (v : E) (f : ℝ × E → F) (z : ℝ × E) : F :=
  ∫ u in Iic (0 : ℝ), f (shift M v z u)

/-- The complete translated radial integral. -/
@[expose] noncomputable def totalIntegral (M : ℝ) (v : E) (f : ℝ × E → F) (z : ℝ × E) : F :=
  ∫ u : ℝ, f (shift M v z u)

/-- Compactification with a fixed radial cutoff. -/
@[expose] noncomputable def compactIntegral (χ : ℝ → ℝ) (M : ℝ) (v : E)
    (f : ℝ × E → F) (z : ℝ × E) : F :=
  pastIntegral M v f z - χ z.1 • totalIntegral M v f z

/-- The radial coordinate advances by `u` along the shift. -/
@[simp] theorem shift_fst (M : ℝ) (v : E) (z : ℝ × E) (u : ℝ) :
    (shift M v z u).1 = z.1 + u := by rfl

/-- The shift by zero is the identity. -/
@[simp] private theorem shift_zero (M : ℝ) (v : E) (z : ℝ × E) : shift M v z 0 = z := by
  simp [shift]

/-- The shift is jointly smooth in the base point and the line parameter. -/
private theorem shift_contDiff (M : ℝ) (v : E) :
    ContDiff ℝ ∞ (fun p : (ℝ × E) × ℝ ↦ shift M v p.1 p.2) := by
  dsimp only [shift]
  exact contDiff_fst.add (contDiff_snd.prodMk
    ((contDiff_const.mul contDiff_snd).smul contDiff_const))

omit [NormedSpace ℝ F] in
/-- A continuous source restricted to a transport line is continuous. -/
private theorem shifted_continuous {f : ℝ × E → F} (hf : Continuous f)
    (M : ℝ) (v : E) (z : ℝ × E) : Continuous (fun u ↦ f (shift M v z u)) :=
  hf.comp ((shift_contDiff M v).continuous.comp (continuous_const.prodMk continuous_id))

omit [NormedSpace ℝ F] in
/-- On the line through `z`, a radially supported source vanishes outside `[a - z.1, b - z.1]`. -/
private theorem shifted_support_subset {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    support (fun u ↦ f (shift M v z u)) ⊆ Icc (a - z.1) (b - z.1) := by
  intro u hu
  have h := hs hu
  change a ≤ z.1 + u ∧ z.1 + u ≤ b at h
  constructor <;> linarith [h.1, h.2]

omit [NormedSpace ℝ F] in
/-- A continuous radially supported source is integrable along each transport line. -/
theorem shifted_integrable {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    Integrable (fun u ↦ f (shift M v z u)) :=
  (shifted_continuous hf M v z).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (shifted_support_subset hs z))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A radially supported source vanishes left of its support. -/
theorem radial_zero_of_lt {a b : ℝ} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) {z : ℝ × E} (hz : z.1 < a) : f z = 0 := by
  by_contra hn
  exact (not_le_of_gt hz) (hs hn).1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A radially supported source vanishes right of its support. -/
private theorem radial_zero_of_gt {a b : ℝ} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) {z : ℝ × E} (hz : b < z.1) : f z = 0 := by
  by_contra hn
  exact (not_le_of_gt hz) (hs hn).2

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A continuous radially supported source vanishes on `z.1 ≤ a`. -/
theorem radial_zero_of_le {a b : ℝ} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    {z : ℝ × E} (hz : z.1 ≤ a) : f z = 0 := by
  have hc : Continuous (fun u : ℝ ↦ f (u, z.2)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hsupport : support (fun u : ℝ ↦ f (u, z.2)) ⊆ Ioo a b := by
    simpa only [interior_Icc] using hc.isOpen_support.subset_interior_iff.mpr
      (show support (fun u : ℝ ↦ f (u, z.2)) ⊆ Icc a b from fun u hu ↦ hs hu)
  by_contra hn
  exact (not_lt_of_ge hz) (hsupport hn).1

/-- The past integral is locally a finite interval integral with fixed endpoints. -/
private theorem pastIntegral_eq_interval {a b M c : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (z : ℝ × E) (hc : z.1 + c ≤ a) :
    pastIntegral M v f z = ∫ u in c..0, f (shift M v z u) := by
  have hi := shifted_integrable (M := M) (v := v) hf hs z
  have hz : (∫ u in Iic c, f (shift M v z u)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
      radial_zero_of_le hf hs (by change u ≤ c at hu; simp only [shift_fst]; linarith)
  simpa only [hz, sub_zero, pastIntegral] using
    intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn (s := Iic c))
      (hi.integrableOn (s := Iic 0))

/-- The total integral equals the integral over any parameter interval covering the support. -/
private theorem totalIntegral_eq_interval {a b M c d : ℝ} {v : E} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E)
    (hc : z.1 + c < a) (hd : b ≤ z.1 + d) :
    totalIntegral M v f z = ∫ u in c..d, f (shift M v z u) := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro u hu
  have h := hs hu
  change a ≤ z.1 + u ∧ z.1 + u ≤ b at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Near each point the past integral is an integral over a fixed finite interval. -/
private theorem pastIntegral_eventually_eq_interval {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    pastIntegral M v f =ᶠ[𝓝 z]
      (fun y ↦ ∫ u in (a - z.1 - 1)..0, f (shift M v y u)) := by
  have hn : {y : ℝ × E | y.1 < z.1 + 1} ∈ 𝓝 z :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds (by dsimp; linarith)
  filter_upwards [hn] with y hy
  exact pastIntegral_eq_interval hf hs y (by change y.1 < z.1 + 1 at hy; linarith)

/-- Near each point the total integral is an integral over a fixed finite interval. -/
private theorem totalIntegral_eventually_eq_interval {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    totalIntegral M v f =ᶠ[𝓝 z]
      (fun y ↦ ∫ u in (a - z.1 - 1)..(b - z.1 + 1), f (shift M v y u)) := by
  have hn : {y : ℝ × E | z.1 - 1 < y.1 ∧ y.1 < z.1 + 1} ∈ 𝓝 z :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).mem_nhds (by constructor <;> dsimp <;> linarith)
  filter_upwards [hn] with y hy
  change z.1 - 1 < y.1 ∧ y.1 < z.1 + 1 at hy
  exact totalIntegral_eq_interval hs y (by linarith [hy.2]) (by linarith [hy.1])

/-- The past integral of a smooth radially supported source is smooth. -/
theorem pastIntegral_contDiff [CompleteSpace F] {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ ∞ (pastIntegral M v f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (PDE.Analysis.contDiff_intervalIntegral (hf.comp (shift_contDiff M v))
    (a - z.1 - 1) 0).contDiffAt.congr_of_eventuallyEq
      (pastIntegral_eventually_eq_interval hf.continuous hs z)

/-- The total integral of a smooth radially supported source is smooth. -/
theorem totalIntegral_contDiff [CompleteSpace F] {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ ∞ (totalIntegral M v f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (PDE.Analysis.contDiff_intervalIntegral (hf.comp (shift_contDiff M v))
    (a - z.1 - 1) (b - z.1 + 1)).contDiffAt.congr_of_eventuallyEq
      (totalIntegral_eventually_eq_interval hs z)

/-- The compactified integral of a smooth radially supported source is smooth. -/
theorem compactIntegral_contDiff [CompleteSpace F] {a b M : ℝ} {v : E}
    {f : ℝ × E → F} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ ∞ (compactIntegral χ M v f) :=
  (pastIntegral_contDiff hf hs).sub ((hχ.comp contDiff_fst).smul (totalIntegral_contDiff hf hs))

/-- All Fréchet derivatives retain radial support. -/
theorem radialSupport_fderiv {a b : ℝ} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (fderiv ℝ f) := by
  have hts : tsupport f ⊆ Prod.fst ⁻¹' Icc a b :=
    closure_minimal hs (isClosed_Icc.preimage continuous_fst)
  intro z hz
  by_contra hn
  exact hz (fderiv_of_notMem_tsupport ℝ (fun h ↦ hn (hts h)))

/-- The derivative in the base point of the shifted source is the shifted derivative. -/
private theorem parameterDerivative_shifted {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f)
    (M : ℝ) (v : E) (z : ℝ × E) (u : ℝ) :
    Core.ParameterIntegral.parameterDerivative (fun p : (ℝ × E) × ℝ ↦ f (shift M v p.1 p.2))
        (z, u) =
      fderiv ℝ f (shift M v z u) := by
  apply (Core.ParameterIntegral.parameter_hasFDerivAt (hf.comp (shift_contDiff M v)) z u).unique
  simpa only [id_eq, shift, ContinuousLinearMap.comp_id, Function.comp_def] using
    ((hf.differentiable (by simp)) (shift M v z u)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (u, (M * u) • v))

/-- The entire Fréchet derivative commutes with the fixed-u past integral. -/
private theorem pastIntegral_hasFDerivAt {a b M : ℝ} {v : E}
    {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (z : ℝ × E) :
    HasFDerivAt (pastIntegral M v f) (pastIntegral M v (fderiv ℝ f) z) z := by
  have h := Core.ParameterIntegral.hasFDerivAt (hf.comp (shift_contDiff M v)) (a - z.1 - 1) 0 z
  dsimp only [Function.comp_def] at h
  simp_rw [parameterDerivative_shifted hf] at h
  rw [← pastIntegral_eq_interval (hf.fderiv_right (m := ∞) (by simp)).continuous
    (radialSupport_fderiv hs) z (by linarith)] at h
  exact h.congr_of_eventuallyEq (pastIntegral_eventually_eq_interval hf.continuous hs z)

/-- The total integral is differentiated under the integral sign. -/
private theorem totalIntegral_hasFDerivAt {a b M : ℝ} {v : E}
    {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (z : ℝ × E) :
    HasFDerivAt (totalIntegral M v f) (totalIntegral M v (fderiv ℝ f) z) z := by
  have h := Core.ParameterIntegral.hasFDerivAt (hf.comp (shift_contDiff M v))
    (a - z.1 - 1) (b - z.1 + 1) z
  dsimp only [Function.comp_def] at h
  simp_rw [parameterDerivative_shifted hf] at h
  rw [← totalIntegral_eq_interval (radialSupport_fderiv hs) z
    (by linarith : z.1 + (a - z.1 - 1) < a)
    (by linarith : b ≤ z.1 + (b - z.1 + 1))] at h
  exact h.congr_of_eventuallyEq (totalIntegral_eventually_eq_interval hs z)

/-- An ordinary derivative in any fixed direction, including a slow parameter. -/
@[expose] noncomputable def fixedDeriv (w : ℝ × E) (f : ℝ × E → F) (z : ℝ × E) : F :=
  fderiv ℝ f z w

/-- A fixed directional derivative of a smooth function is smooth. -/
theorem fixedDeriv_contDiff {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (w : ℝ × E) :
    ContDiff ℝ ∞ (fixedDeriv w f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- A fixed directional derivative preserves radial support. -/
private theorem fixedDeriv_supported {a b : ℝ} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) (w : ℝ × E) :
    RadialAlias.RadiallySupported a b (fixedDeriv w f) :=
  RadialAlias.radialSupport_fderiv_apply hs w

/-- Fixed directional derivatives commute with the past integral. -/
private theorem fixedDeriv_pastIntegral {a b M : ℝ} {v : E}
    {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (w z : ℝ × E) :
    fixedDeriv w (pastIntegral M v f) z = pastIntegral M v (fixedDeriv w f) z := by
  rw [fixedDeriv, (pastIntegral_hasFDerivAt hf hs z).fderiv]
  exact ContinuousLinearMap.integral_apply
    ((shifted_integrable (M := M) (v := v) (hf.fderiv_right (m := ∞) (by simp)).continuous
      (radialSupport_fderiv hs) z).integrableOn) w

/-- Fixed directional derivatives commute with the total integral. -/
private theorem fixedDeriv_totalIntegral {a b M : ℝ} {v : E}
    {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (w z : ℝ × E) :
    fixedDeriv w (totalIntegral M v f) z = totalIntegral M v (fixedDeriv w f) z := by
  rw [fixedDeriv, (totalIntegral_hasFDerivAt hf hs z).fderiv]
  exact ContinuousLinearMap.integral_apply
    (shifted_integrable (M := M) (v := v) (hf.fderiv_right (m := ∞) (by simp)).continuous
      (radialSupport_fderiv hs) z) w

/-- The transport line has velocity `(1, M • v)`. -/
private theorem shift_hasDerivAt (M : ℝ) (v : E) (z : ℝ × E) (u : ℝ) :
    HasDerivAt (shift M v z) (1, M • v) u := by
  unfold shift
  have h := ((hasDerivAt_const u z.1).add (hasDerivAt_id u)).prodMk
    ((hasDerivAt_const u z.2).add (((hasDerivAt_id u).const_mul M).smul_const v))
  simpa only [id_eq, Pi.add_apply, shift, zero_add, mul_one, Prod.add_def] using h

/-- The chain rule for a smooth source along a transport line. -/
private theorem shifted_hasDerivAt {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f)
    (M : ℝ) (v : E) (z : ℝ × E) (u : ℝ) :
    HasDerivAt (fun t ↦ f (shift M v z t))
      (fixedDeriv (1, M • v) f (shift M v z u)) u :=
  ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt u (shift_hasDerivAt M v z u)

/-- The cutoff product rule retains the ordinary radial derivative. -/
private theorem fixedDeriv_compactIntegral {a b M : ℝ} {v : E}
    {f : ℝ × E → F} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (w z : ℝ × E) :
    fixedDeriv w (compactIntegral χ M v f) z =
      compactIntegral χ M v (fixedDeriv w f) z -
        (deriv χ z.1 * w.1) • totalIntegral M v f z := by
  have hχd := ((hχ.differentiable (by simp)) z.1).hasFDerivAt.comp z
    hasFDerivAt_fst
  have h := (pastIntegral_hasFDerivAt (M := M) (v := v) hf hs z).sub
    (hχd.smul (totalIntegral_hasFDerivAt (M := M) (v := v) hf hs z))
  change HasFDerivAt (compactIntegral χ M v f) _ z at h
  have hi := fixedDeriv_pastIntegral (M := M) (v := v) hf hs w z
  have hj := fixedDeriv_totalIntegral (M := M) (v := v) hf hs w z
  change (fderiv ℝ (pastIntegral M v f) z) w = _ at hi
  change (fderiv ℝ (totalIntegral M v f) z) w = _ at hj
  rw [(pastIntegral_hasFDerivAt hf hs z).fderiv] at hi
  rw [(totalIntegral_hasFDerivAt hf hs z).fderiv] at hj
  change (fderiv ℝ (compactIntegral χ M v f) z) w = _
  rw [h.fderiv]
  simp only [_root_.sub_apply, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', fderiv_eq_deriv_mul,
    Function.comp_apply, hi, hj, compactIntegral]
  abel

/-- The transport derivative of the compactified integral is `f - χ' J f`. -/
theorem transport_compactIntegral [CompleteSpace F] {a b M : ℝ} {v : E}
    {f : ℝ × E → F} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (z : ℝ × E) :
    fixedDeriv (1, M • v) (compactIntegral χ M v f) z =
      f z - deriv χ z.1 • totalIntegral M v f z := by
  have transport_totalIntegral [CompleteSpace F] {a b M : ℝ} {v : E}
      {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
      (z : ℝ × E) : fixedDeriv (1, M • v) (totalIntegral M v f) z = 0 := by
    rw [fixedDeriv_totalIntegral hf hs, totalIntegral_eq_interval (fixedDeriv_supported hs _) z
      (c := a - z.1 - 1) (d := b - z.1 + 1) (by linarith) (by linarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ shifted_hasDerivAt hf M v z u)
        ((shifted_continuous (fixedDeriv_contDiff hf _).continuous M v z).intervalIntegrable _ _),
      radial_zero_of_gt (z := shift M v z (b - z.1 + 1)) hs
        (by simp only [shift_fst]; linarith),
      radial_zero_of_lt (z := shift M v z (a - z.1 - 1)) hs
        (by simp only [shift_fst]; linarith), sub_self]
  have transport_pastIntegral [CompleteSpace F] {a b M : ℝ} {v : E}
      {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
      (z : ℝ × E) : fixedDeriv (1, M • v) (pastIntegral M v f) z = f z := by
    rw [fixedDeriv_pastIntegral hf hs, pastIntegral_eq_interval
        (fixedDeriv_contDiff hf _).continuous
      (fixedDeriv_supported hs _) z (c := a - z.1 - 1) (by linarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ shifted_hasDerivAt hf M v z u)
        ((shifted_continuous (fixedDeriv_contDiff hf _).continuous M v z).intervalIntegrable _ _),
      shift_zero, radial_zero_of_lt (z := shift M v z (a - z.1 - 1)) hs
      (by simp only [shift_fst]; linarith), sub_zero]
  rw [fixedDeriv_compactIntegral hχ hf hs]
  unfold compactIntegral
  rw [← fixedDeriv_pastIntegral hf hs, ← fixedDeriv_totalIntegral hf hs,
    transport_pastIntegral hf hs, transport_totalIntegral hf hs]
  simp

/-- The past integral vanishes left of the support. -/
theorem pastIntegral_eq_zero_of_le {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (z : ℝ × E) (hz : z.1 ≤ a) : pastIntegral M v f z = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
    radial_zero_of_le hf hs (by change u ≤ 0 at hu; simp only [shift_fst]; linarith)

/-- Right of the support the past integral is the total integral. -/
theorem pastIntegral_eq_total_of_ge {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f)
    (z : ℝ × E) (hz : b ≤ z.1) : pastIntegral M v f z = totalIntegral M v f z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have hu' : 0 < u := not_le.mp hu
  exact radial_zero_of_gt hs (by simp only [shift_fst]; linarith)

/-- If the cutoff vanishes left of `a` and is one right of `b`, the compactified integral is
radially supported in `[a, b]`. -/
theorem compactIntegral_supported {a b M : ℝ} {v : E} {f : ℝ × E → F} {χ : ℝ → ℝ}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (hleft : ∀ u ≤ a, χ u = 0) (hright : ∀ u, b ≤ u → χ u = 1) :
    RadialAlias.RadiallySupported a b (compactIntegral χ M v f) := by
  intro z hz
  change compactIntegral χ M v f z ≠ 0 at hz
  constructor
  · by_contra hn
    have hza : z.1 ≤ a := le_of_not_ge hn
    exact hz (by simp [compactIntegral, pastIntegral_eq_zero_of_le hf hs z hza, hleft _ hza])
  · by_contra hn
    have hzb : b ≤ z.1 := le_of_not_ge hn
    exact hz (by simp [compactIntegral, pastIntegral_eq_total_of_ge hs z hzb, hright _ hzb])

/-- An explicit smooth transition with specified plateau thresholds. -/
@[expose] noncomputable def cutoff (c d : ℝ) (u : ℝ) : ℝ :=
  Real.smoothTransition ((u - c) / (d - c))

/-- The transition cutoff is smooth. -/
theorem cutoff_contDiff (c d : ℝ) : ContDiff ℝ ∞ (cutoff c d) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The transition cutoff vanishes on `u ≤ c`. -/
theorem cutoff_zero {c d u : ℝ} (hcd : c < d) (hu : u ≤ c) : cutoff c d u = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu)
    (sub_nonneg.mpr hcd.le))

/-- The transition cutoff is one on `u ≥ d`. -/
theorem cutoff_one {c d u : ℝ} (hcd : c < d) (hu : d ≤ u) : cutoff c d u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hcd)).mpr (by linarith))

/-- The transition cutoff takes values in `[0, 1]`. -/
theorem cutoff_mem_Icc (c d u : ℝ) : cutoff c d u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The canonical cutoff has both plateaus strictly inside the support interval. -/
@[expose] noncomputable def interiorCutoff (a b : ℝ) : ℝ → ℝ :=
  cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3)

/-- The interior cutoff is smooth. -/
theorem interiorCutoff_contDiff (a b : ℝ) : ContDiff ℝ ∞ (interiorCutoff a b) :=
  cutoff_contDiff _ _

/-- The interior cutoff vanishes on the left third of `[a, b]`. -/
theorem interiorCutoff_zero {a b u : ℝ} (hab : a < b) (hu : u ≤ (2 * a + b) / 3) :
    interiorCutoff a b u = 0 := cutoff_zero (by linarith) hu

/-- The interior cutoff is one on the right third of `[a, b]`. -/
theorem interiorCutoff_one {a b u : ℝ} (hab : a < b) (hu : (a + 2 * b) / 3 ≤ u) :
    interiorCutoff a b u = 1 := cutoff_one (by linarith) hu

/-- With the interior cutoff, the compactified integral stays supported in `[a, b]`. -/
theorem canonicalCompact_supported {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hab : a < b) (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (compactIntegral (interiorCutoff a b) M v f) :=
  compactIntegral_supported hf hs
    (fun u hu ↦ interiorCutoff_zero hab (by linarith))
    (fun u hu ↦ interiorCutoff_one hab (by linarith))

/-- The complementary future integral used at the right support edge. -/
noncomputable def futureIntegral (M : ℝ) (v : E) (f : ℝ × E → F) (z : ℝ × E) : F :=
  ∫ u in Ioi (0 : ℝ), f (shift M v z u)

/-- The past and future integrals add up to the total integral. -/
private theorem past_add_future {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    pastIntegral M v f z + futureIntegral M v f z = totalIntegral M v f z :=
  intervalIntegral.integral_Iic_add_Ioi (shifted_integrable hf hs z).integrableOn
    (shifted_integrable hf hs z).integrableOn

/-- Where the cutoff is one, the compactified integral is minus the future integral. -/
theorem compactIntegral_eq_neg_future {a b M : ℝ} {v : E}
    {f : ℝ × E → F} {χ : ℝ → ℝ} (hf : Continuous f)
    (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) (hχ : χ z.1 = 1) :
    compactIntegral χ M v f z = -futureIntegral M v f z := by
  rw [compactIntegral, hχ, one_smul, ← past_add_future hf hs]
  abel

/-- In the radial coordinate `s = z.1 + u`, an integral along the line through `z` is an
integral over radii. -/
private theorem integral_shift_eq_radial (M c d : ℝ) (v : E) (f : ℝ × E → F) (z : ℝ × E) :
    ∫ u in c..d, f (shift M v z u) =
      ∫ s in (c + z.1)..(d + z.1), f (s, z.2 + (M * (s - z.1)) • v) := by
  refine Eq.trans ?_
    (intervalIntegral.integral_comp_add_right (fun s ↦ f (s, z.2 + (M * (s - z.1)) • v)) z.1)
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  congr 1
  ext <;> simp [shift, add_comm]

/-- The past integral as an integral over radii in `[a, z.1]`. -/
theorem pastIntegral_eq_radialInterval {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    pastIntegral M v f z = ∫ s in a..z.1, f (s, z.2 + (M * (s - z.1)) • v) := by
  rw [pastIntegral_eq_interval hf hs z (c := a - z.1) (by linarith), integral_shift_eq_radial,
    sub_add_cancel, zero_add]

/-- The total integral as an integral over radii in `[a, b]`. -/
theorem totalIntegral_eq_radialInterval {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    totalIntegral M v f z = ∫ s in a..b, f (s, z.2 + (M * (s - z.1)) • v) := by
  have ho : support (fun u ↦ f (shift M v z u)) ⊆ Ioo (a - z.1) (b - z.1) := by
    simpa only [interior_Icc] using
      (shifted_continuous hf M v z).isOpen_support.subset_interior_iff.mpr
        (shifted_support_subset hs z)
  rw [totalIntegral, ← intervalIntegral.integral_eq_integral_of_support_subset
    (ho.trans Ioo_subset_Ioc_self), integral_shift_eq_radial, sub_add_cancel, sub_add_cancel]

/-- The future integral as an integral over radii in `[z.1, b]`. -/
theorem futureIntegral_eq_radialInterval {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    futureIntegral M v f z = ∫ s in z.1..b, f (s, z.2 + (M * (s - z.1)) • v) := by
  have hc : Continuous (fun s : ℝ ↦ f (s, z.2 + (M * (s - z.1)) • v)) :=
    hf.comp (continuous_id.prodMk
      (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).smul
        continuous_const)))
  have h := past_add_future (M := M) (v := v) hf hs z
  rw [pastIntegral_eq_radialInterval hf hs, totalIntegral_eq_radialInterval hf hs] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a z.1)
    (hc.intervalIntegrable z.1 b)] at h
  exact add_left_cancel h

/-- A source bounded by `C` on its support has total integral at most `C (b - a)`. -/
theorem totalIntegral_norm_le {a b M C : ℝ} {v : E} {f : ℝ × E → F}
    (hab : a ≤ b) (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (hbound : ∀ s ∈ Icc a b, ∀ Y : E, ‖f (s, Y)‖ ≤ C) (z : ℝ × E) :
    ‖totalIntegral M v f z‖ ≤ C * (b - a) := by
  rw [totalIntegral_eq_radialInterval hf hs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
    (f := fun s ↦ f (s, z.2 + (M * (s - z.1)) • v)) (a := a) (b := b)
    (fun s hs ↦ hbound s (by simpa only [uIcc_of_le hab] using uIoc_subset_uIcc hs) _)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using h

/-- A source bounded by `C` and supported in `[a, b]` has past integral at most `C (b - a)`. -/
theorem pastIntegral_norm_le {a b M C : ℝ} {v : E} {f : ℝ × E → F}
    (hab : a ≤ b) (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (hbound : ∀ s ∈ Icc a b, ∀ Y : E, ‖f (s, Y)‖ ≤ C) (z : ℝ × E) :
    ‖pastIntegral M v f z‖ ≤ C * (b - a) := by
  have hnorm : RadialAlias.RadiallySupported a b (fun x ↦ ‖f x‖) := by
    intro x hx
    exact hs (norm_ne_zero_iff.mp hx)
  calc
    ‖pastIntegral M v f z‖ ≤ ∫ u in Iic (0 : ℝ), ‖f (shift M v z u)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, ‖f (shift M v z u)‖ :=
      setIntegral_le_integral (shifted_integrable hf hs z).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
    _ ≤ ‖totalIntegral M v (fun x ↦ ‖f x‖) z‖ := Real.le_norm_self _
    _ ≤ C * (b - a) := totalIntegral_norm_le (f := fun x ↦ ‖f x‖) hab hf.norm hnorm
      (fun s hs Y ↦ by simpa only [norm_norm] using hbound s hs Y) z

/-- Every Fréchet derivative preserves radial support. -/
theorem iteratedFDeriv_supported {a b : ℝ} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) (n : ℕ) :
    RadialAlias.RadiallySupported a b (iteratedFDeriv ℝ n f) :=
  (support_iteratedFDeriv_subset n).trans
    (closure_minimal hs (isClosed_Icc.preimage continuous_fst))

/-- Every Fréchet derivative of a smooth function is smooth. -/
theorem iteratedFDeriv_contDiff {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) :=
  hf.iteratedFDeriv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + (n : ℕ∞) ≤ ⊤))

/-- Every order of the multilinear Fréchet derivative commutes with I. -/
theorem iteratedFDeriv_pastIntegral {a b M : ℝ} {v : E}
    {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (n : ℕ) (z : ℝ × E) :
    iteratedFDeriv ℝ n (pastIntegral M v f) z = pastIntegral M v (iteratedFDeriv ℝ n f) z := by
  induction n generalizing z with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ (ℝ × E) F).symm
    change L (∫ u in Iic (0 : ℝ), f (shift M v z u)) =
      ∫ u in Iic (0 : ℝ), L (f (shift M v z u))
    exact (L.toContinuousLinearEquiv.integral_comp_comm _).symm
  | succ n ih =>
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ ℝ × E) F).symm
    have heq : iteratedFDeriv ℝ n (pastIntegral M v f) =
        pastIntegral M v (iteratedFDeriv ℝ n f) := funext ih
    change L (fderiv ℝ (iteratedFDeriv ℝ n (pastIntegral M v f)) z) =
      ∫ u in Iic (0 : ℝ), L (fderiv ℝ (iteratedFDeriv ℝ n f) (shift M v z u))
    rw [heq, (pastIntegral_hasFDerivAt (iteratedFDeriv_contDiff hf n)
      (iteratedFDeriv_supported hs n) z).fderiv]
    exact (L.toContinuousLinearEquiv.integral_comp_comm
      (E := (ℝ × E) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ × E) F)
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) ↦ ℝ × E) F) (𝕜 := ℝ)
      (μ := volume.restrict (Iic (0 : ℝ)))
      (fun u : ℝ ↦ fderiv ℝ (iteratedFDeriv ℝ n f) (shift M v z u))).symm

/-- Every order of the multilinear Fréchet derivative commutes with J. -/
theorem iteratedFDeriv_totalIntegral {a b M : ℝ} {v : E}
    {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (n : ℕ) (z : ℝ × E) :
    iteratedFDeriv ℝ n (totalIntegral M v f) z = totalIntegral M v (iteratedFDeriv ℝ n f) z := by
  induction n generalizing z with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ (ℝ × E) F).symm
    change L (∫ u : ℝ, f (shift M v z u)) = ∫ u : ℝ, L (f (shift M v z u))
    exact (L.toContinuousLinearEquiv.integral_comp_comm _).symm
  | succ n ih =>
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ ℝ × E) F).symm
    have heq : iteratedFDeriv ℝ n (totalIntegral M v f) =
        totalIntegral M v (iteratedFDeriv ℝ n f) := funext ih
    change L (fderiv ℝ (iteratedFDeriv ℝ n (totalIntegral M v f)) z) =
      ∫ u : ℝ, L (fderiv ℝ (iteratedFDeriv ℝ n f) (shift M v z u))
    rw [heq, (totalIntegral_hasFDerivAt (iteratedFDeriv_contDiff hf n)
      (iteratedFDeriv_supported hs n) z).fderiv]
    exact (L.toContinuousLinearEquiv.integral_comp_comm
      (E := (ℝ × E) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ × E) F)
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) ↦ ℝ × E) F) (𝕜 := ℝ) (μ := volume)
      (fun u : ℝ ↦ fderiv ℝ (iteratedFDeriv ℝ n f) (shift M v z u))).symm

/-- The `n`-th derivative of the compactified integral splits into the past part and the cutoff
part. -/
private theorem iteratedFDeriv_compactIntegral_eq [CompleteSpace F] {a b M : ℝ} {v : E}
    {f : ℝ × E → F} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) (n : ℕ) (z : ℝ × E) :
    iteratedFDeriv ℝ n (compactIntegral χ M v f) z =
      iteratedFDeriv ℝ n (pastIntegral M v f) z -
        iteratedFDeriv ℝ n (fun y ↦ χ y.1 • totalIntegral M v f y) z := by
  have hn : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  exact iteratedFDeriv_sub_apply ((pastIntegral_contDiff hf hs).of_le hn).contDiffAt
    (((hχ.comp contDiff_fst).smul (totalIntegral_contDiff hf hs)).of_le hn).contDiffAt

/-- Full binomial Leibniz bound. Every derivative of the cutoff is retained. -/
theorem iteratedFDeriv_compactIntegral_norm_le [CompleteSpace F] {a b M : ℝ} {v : E}
    {f : ℝ × E → F} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) (n : ℕ) (z : ℝ × E) :
    ‖iteratedFDeriv ℝ n (compactIntegral χ M v f) z‖ ≤
      ‖pastIntegral M v (iteratedFDeriv ℝ n f) z‖ +
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun y : ℝ × E ↦ χ y.1) z‖ *
            ‖totalIntegral M v (iteratedFDeriv ℝ (n - i) f) z‖ := by
  have hb := norm_iteratedFDeriv_smul_le (𝕜 := ℝ)
    (hχ.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × E → ℝ)))
    (totalIntegral_contDiff (M := M) (v := v) hf hs) z
    (n := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  simp_rw [iteratedFDeriv_totalIntegral hf hs] at hb
  rw [iteratedFDeriv_compactIntegral_eq hχ hf hs, iteratedFDeriv_pastIntegral hf hs]
  exact (norm_sub_le _ _).trans (add_le_add_right hb _)

/-- The future integral is the total minus the past integral. -/
theorem futureIntegral_eq_total_sub_past {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    futureIntegral M v f z = totalIntegral M v f z - pastIntegral M v f z := by
  have h := past_add_future (M := M) (v := v) hf hs z
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using h)

/-- The future primitive has the same derivative commutation as the past primitive. -/
theorem iteratedFDeriv_futureIntegral [CompleteSpace F] {a b M : ℝ} {v : E}
    {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (n : ℕ) (z : ℝ × E) :
    iteratedFDeriv ℝ n (futureIntegral M v f) z =
      futureIntegral M v (iteratedFDeriv ℝ n f) z := by
  have heq : futureIntegral M v f = totalIntegral M v f - pastIntegral M v f :=
    funext (futureIntegral_eq_total_sub_past hf.continuous hs)
  have hn : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [heq, iteratedFDeriv_sub_apply ((totalIntegral_contDiff hf hs).of_le hn).contDiffAt
    ((pastIntegral_contDiff hf hs).of_le hn).contDiffAt, iteratedFDeriv_totalIntegral hf hs,
    iteratedFDeriv_pastIntegral hf hs]
  exact (futureIntegral_eq_total_sub_past (iteratedFDeriv_contDiff hf n).continuous
    (iteratedFDeriv_supported hs n) z).symm

/-- The total integral is the whole alias integral `RadialAlias.wholeAlias`. -/
theorem totalIntegral_eq_wholeAlias {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    totalIntegral M v f z = RadialAlias.wholeAlias M v (z.2 - (M * z.1) • v) f := by
  rw [totalIntegral_eq_radialInterval hf hs,
    ← RadialAlias.aliasIntegral_eq_wholeAlias hf hs]
  apply intervalIntegral.integral_congr
  intro s _
  apply congrArg f
  change (s, z.2 + (M * (s - z.1)) • v) =
    (s, z.2 - (M * z.1) • v + (M * s) • v)
  apply congrArg (fun y : E ↦ (s, y))
  rw [mul_sub, sub_smul]
  abel

end Shifted

end NavierStokes.TransportPrimitive
