/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Radial.Primitives.Weighted

/-!
# Physical power-coordinate pullback of the weighted radial inverse

The normalized operators of Section 8.2 integrate in the power coordinate `U = R^d` on a fixed
positive annulus `(a, b)`. A source is moved to that coordinate, divided by the Jacobian
`d R^{d-1}`, integrated by the compactly supported primitive of `TransportPrimitive` and pulled
back. Smooth positive regularizations of the radius under the annulus make every source and output
globally smooth, and they agree with the power maps wherever the source or the output can be
nonzero.

## Main definitions

* `physicalCompact`: the compactly supported radial primitive in the physical radius.
* `physicalAlias`: its cutoff error `χ' J g`.

## Main results

* `physicalCompact_contDiff`, `physicalCompact_supported`: the physical primitive is smooth and
  supported in `[a, b]`.
* `physicalCompact_eq_radialIntegral`: the physical primitive is the shifted radial integral of
  the source.
* `physicalGraphDeriv_physicalCompact_global`: the physical graph derivative of the primitive is
  the source minus `physicalAlias`.
* `logWeight_power_forward`, `logWeight_power_reverse`: the power chart preserves the logarithmic
  edge weight up to a fixed factor, with the constants scaled by `d²`.
* `radial_comp_finiteJets_uniform`, `radial_multiplier_finiteJets_uniform`: fixed radial maps and
  multipliers keep finite-order jet bounds with one constant.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 8.2, Steps 1 and 2: the change of variables `U = R^d` and the physical
  radial equation for `I_c g`.
-/

public section

noncomputable section

namespace NavierStokes.RadialPullback

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open WeightedRadialPrimitive

/-- A smooth regularized radius, positive and equal to `x` above `2ℓ` when `ℓ > 0`. -/
noncomputable def positiveRadius (ℓ x : ℝ) : ℝ :=
  ℓ + (x - ℓ) * Real.smoothTransition ((x - ℓ) / ℓ)

/-- The regularized radius is smooth. -/
theorem positiveRadius_contDiff (ℓ : ℝ) : ContDiff ℝ ∞ (positiveRadius ℓ) := by
  unfold positiveRadius
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ℓ)))

/-- The regularized radius equals `ℓ` on `x ≤ ℓ`. -/
private theorem positiveRadius_eq_left {ℓ x : ℝ} (hℓ : 0 < ℓ) (hx : x ≤ ℓ) :
    positiveRadius ℓ x = ℓ := by
  simp only [positiveRadius, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hℓ.le), mul_zero, add_zero]

/-- The regularized radius equals `x` on `x ≥ 2ℓ`. -/
theorem positiveRadius_eq_self {ℓ x : ℝ} (hℓ : 0 < ℓ) (hx : 2 * ℓ ≤ x) :
    positiveRadius ℓ x = x := by
  have ht : 1 ≤ (x - ℓ) / ℓ := (one_le_div hℓ).mpr (by linarith)
  simp only [positiveRadius, Real.smoothTransition.one_of_one_le ht, mul_one]
  ring

/-- The regularized radius is positive. -/
theorem positiveRadius_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) : 0 < positiveRadius ℓ x := by
  by_cases hx : x ≤ ℓ
  · rw [positiveRadius_eq_left hℓ hx]
    exact hℓ
  · have hprod : 0 ≤ (x - ℓ) * Real.smoothTransition ((x - ℓ) / ℓ) :=
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge hx)) (Real.smoothTransition.nonneg _)
    unfold positiveRadius
    linarith

/-- The regularized radius stays below any `t` exceeding both `ℓ` and `x`. -/
theorem positiveRadius_lt {ℓ x t : ℝ} (hℓ : 0 < ℓ) (hℓt : ℓ < t) (hxt : x < t) :
    positiveRadius ℓ x < t := by
  refine lt_of_le_of_lt ?_ (max_lt hℓt hxt)
  by_cases hx : x ≤ ℓ
  · rw [positiveRadius_eq_left hℓ hx, max_eq_left hx]
  · have hxl : ℓ ≤ x := le_of_not_ge hx
    rw [max_eq_right hxl]
    have hm := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one ((x - ℓ) / ℓ))
      (sub_nonneg.mpr hxl)
    unfold positiveRadius
    linarith

/-- A scalar function is constant, everywhere positive, or everywhere negative. -/
private def ConstantOrStrictSign (f : ℝ → ℝ) : Prop :=
  (∃ c : ℝ, f = fun _ ↦ c) ∨ (∀ x, 0 < f x) ∨ (∀ x, f x < 0)

/-- A real power preserves this trichotomy, including a zero cosine factor on negative bases. -/
private theorem ConstantOrStrictSign.rpow {f : ℝ → ℝ} (hf : ConstantOrStrictSign f)
    (b : ℝ) : ConstantOrStrictSign (fun x ↦ f x ^ b) := by
  rcases hf with ⟨c, rfl⟩ | hf | hf
  · exact Or.inl ⟨c ^ b, rfl⟩
  · exact Or.inr (Or.inl (fun x ↦ Real.rpow_pos_of_pos (hf x) b))
  · rcases lt_trichotomy (Real.cos (b * Real.pi)) 0 with hc | hc | hc
    · right; right
      intro x
      change f x ^ b < 0
      rw [Real.rpow_def_of_neg (hf x)]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) hc
    · left
      refine ⟨0, funext fun x ↦ ?_⟩
      rw [Real.rpow_def_of_neg (hf x), hc, mul_zero]
    · right; left
      intro x
      change 0 < f x ^ b
      rw [Real.rpow_def_of_neg (hf x)]
      exact mul_pos (Real.exp_pos _) hc

/-- Real powers of a smooth function with this trichotomy are smooth, even when constant zero. -/
private theorem ConstantOrStrictSign.contDiff_rpow {f : ℝ → ℝ}
    (hs : ConstantOrStrictSign f) (hf : ContDiff ℝ ∞ f) (b : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ f x ^ b) := by
  rcases hs with ⟨c, rfl⟩ | hs | hs
  · exact contDiff_const
  · exact hf.rpow_const_of_ne (fun x ↦ (hs x).ne')
  · exact hf.rpow_const_of_ne (fun x ↦ (hs x).ne)

/-- The regularized radius has the strict sign of its parameter, or is constant zero. -/
private theorem positiveRadius_constantOrStrictSign (ℓ : ℝ) :
    ConstantOrStrictSign (positiveRadius ℓ) := by
  rcases lt_trichotomy ℓ 0 with hℓ | rfl | hℓ
  · right; right
    intro x
    by_cases hx : x ≤ ℓ
    · have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
        (Real.smoothTransition.nonneg ((x - ℓ) / ℓ))
      dsimp only [positiveRadius]
      linarith
    · have ht : (x - ℓ) / ℓ ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_ge hx)) hℓ.le
      simpa only [positiveRadius, Real.smoothTransition.zero_of_nonpos ht,
        mul_zero, add_zero] using hℓ
  · left
    refine ⟨0, funext fun x ↦ ?_⟩
    simp [positiveRadius, Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))]
  · exact Or.inr (Or.inl (positiveRadius_pos hℓ))

/-- The regularized power chart, equal to `R^d` on `R ≥ a/2` when `a > 0`. -/
noncomputable def powerChart (d a R : ℝ) : ℝ := (positiveRadius (a / 4) R) ^ d
/-- The regularized inverse power chart, equal to `U^{1/d}` on `U ≥ a^d/2` when `a > 0`. -/
@[expose] noncomputable def inverseChart (d a U : ℝ) : ℝ := (positiveRadius (a ^ d / 4) U) ^ d⁻¹
/-- The Jacobian `d R^{d-1}` of the power chart. -/
@[expose] noncomputable def radialJacobian (d R : ℝ) : ℝ := d * R ^ (d - 1)

/-- The regularized power chart is smooth for every real radius parameter and exponent. -/
theorem powerChart_contDiff {a : ℝ} (d : ℝ) : ContDiff ℝ ∞ (powerChart d a) :=
  (positiveRadius_constantOrStrictSign (a / 4)).contDiff_rpow
    (positiveRadius_contDiff (a / 4)) d

/-- The regularized inverse chart is smooth for every real radius parameter and exponent. -/
theorem inverseChart_contDiff {a : ℝ} (d : ℝ) : ContDiff ℝ ∞ (inverseChart d a) :=
  (positiveRadius_constantOrStrictSign (a ^ d / 4)).contDiff_rpow
    (positiveRadius_contDiff (a ^ d / 4)) d⁻¹

/-- The Jacobian is positive at positive radii. -/
private theorem radialJacobian_pos {d R : ℝ} (hd : 0 < d) (hR : 0 < R) :
    0 < radialJacobian d R := mul_pos hd (Real.rpow_pos_of_pos hR _)

/-- The power chart is `R^d` on `R ≥ a/2`. -/
theorem powerChart_eq {a R : ℝ} (ha : 0 < a) (hR : a / 2 ≤ R) (d : ℝ) :
    powerChart d a R = R ^ d := by
  rw [powerChart, positiveRadius_eq_self (by positivity) (by linarith)]

/-- The inverse chart is `U^{1/d}` on `U ≥ a^d/2`. -/
private theorem inverseChart_eq {a U : ℝ} (ha : 0 < a) (d : ℝ) (hU : a ^ d / 2 ≤ U) :
    inverseChart d a U = U ^ d⁻¹ := by
  rw [inverseChart, positiveRadius_eq_self
    (div_pos (Real.rpow_pos_of_pos ha d) (by norm_num)) (by linarith)]

/-- The power chart undoes the inverse chart on `U ≥ a^d`. -/
theorem inverseChart_rpow {a U d : ℝ} (ha : 0 < a) (hd : 0 < d) (hU : a ^ d ≤ U) :
    (inverseChart d a U) ^ d = U := by
  have haU := Real.rpow_pos_of_pos ha d
  rw [inverseChart_eq ha d (by linarith), Real.rpow_inv_rpow (haU.le.trans hU) hd.ne']

/-- The power chart maps `R < a` below `a^d`. -/
private theorem powerChart_lt_left {a R d : ℝ} (ha : 0 < a) (hd : 0 < d) (hR : R < a) :
    powerChart d a R < a ^ d :=
  Real.rpow_lt_rpow (positiveRadius_pos (by positivity) R).le
    (positiveRadius_lt (by positivity) (by linarith) hR) hd

/-- The power chart maps `R > b` above `b^d`. -/
private theorem powerChart_gt_right {a b R d : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) (hR : b < R) : b ^ d < powerChart d a R := by
  rw [powerChart_eq ha (by linarith) d]
  exact Real.rpow_lt_rpow (ha.trans hab).le hR hd

/-- The power chart maps `(a, b)` into `(a^d, b^d)`. -/
theorem powerChart_mem {a b R d : ℝ} (ha : 0 < a) (hd : 0 < d) (hR : R ∈ Ioo a b) :
    powerChart d a R ∈ Ioo (a ^ d) (b ^ d) := by
  rw [powerChart_eq ha (by linarith [hR.1]) d]
  exact ⟨Real.rpow_lt_rpow ha.le hR.1 hd, Real.rpow_lt_rpow (ha.trans hR.1).le hR.2 hd⟩

/-- The inverse chart maps `(a^d, b^d)` into `(a, b)`. -/
theorem inverseChart_mem {a b U d : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hU : U ∈ Ioo (a ^ d) (b ^ d)) : inverseChart d a U ∈ Ioo a b := by
  have haU : 0 < a ^ d := Real.rpow_pos_of_pos ha d
  rw [inverseChart_eq ha d (by linarith [hU.1])]
  constructor
  · have h := Real.rpow_lt_rpow haU.le hU.1 (inv_pos.mpr hd)
    simpa only [Real.rpow_rpow_inv ha.le hd.ne'] using h
  · have h := Real.rpow_lt_rpow (haU.trans hU.1).le hU.2 (inv_pos.mpr hd)
    simpa only [Real.rpow_rpow_inv (ha.trans hab).le hd.ne'] using h

/-- The power chart has derivative the Jacobian on `R > a/2`. -/
private theorem powerChart_hasDerivAt {a R : ℝ} (ha : 0 < a) (hR : a / 2 < R) (d : ℝ) :
    HasDerivAt (powerChart d a) (radialJacobian d R) R := by
  have heq : powerChart d a =ᶠ[𝓝 R] (fun s : ℝ ↦ s ^ d) := by
    filter_upwards [Ioi_mem_nhds hR] with s hs
    exact powerChart_eq ha hs.le d
  exact (Real.hasDerivAt_rpow_const (Or.inl (show R ≠ 0 by linarith))).congr_of_eventuallyEq heq

section Sources

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A radial chart acting on the first coordinate only. -/
@[expose] noncomputable def liftChart (φ : ℝ → ℝ) (z : ℝ × E) : ℝ × E := (φ z.1, z.2)

/-- A smooth radial chart lifts to a smooth map. -/
theorem liftChart_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (liftChart (E := E) φ) := (hφ.comp contDiff_fst).prodMk contDiff_snd

/-- The inverse Jacobian in the power coordinate. -/
noncomputable def sourceMultiplier (d a U : ℝ) : ℝ := (radialJacobian d (inverseChart d a U))⁻¹
/-- The source moved to the power coordinate and divided by the Jacobian. -/
@[expose] noncomputable def normalizeSource (d a : ℝ) (g : ℝ × E → V) (z : ℝ × E) : V :=
  sourceMultiplier d a z.1 • g (liftChart (inverseChart d a) z)

/-- The inverse Jacobian is smooth in the power coordinate. For `d = 0` it is the constant
`0⁻¹ = 0`. -/
theorem sourceMultiplier_contDiff {a : ℝ} (d : ℝ) :
    ContDiff ℝ ∞ (sourceMultiplier d a) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have h : sourceMultiplier 0 a = fun _ ↦ 0 := by
      funext U
      simp only [sourceMultiplier, radialJacobian, zero_mul, inv_zero]
    rw [h]
    exact contDiff_const
  have hs : ConstantOrStrictSign (inverseChart d a) :=
    (positiveRadius_constantOrStrictSign (a ^ d / 4)).rpow d⁻¹
  have hp : ContDiff ℝ ∞ (fun U ↦ (inverseChart d a U) ^ (d - 1)) :=
    hs.contDiff_rpow (inverseChart_contDiff (a := a) d) (d - 1)
  rcases hs.rpow (d - 1) with ⟨c, hc⟩ | hs | hs
  · have heq : sourceMultiplier d a = fun _ ↦ (d * c)⁻¹ := by
      funext U
      dsimp only [sourceMultiplier, radialJacobian]
      rw [show (inverseChart d a U) ^ (d - 1) = c from congrFun hc U]
    rw [heq]
    exact contDiff_const
  · exact (contDiff_const.mul hp).inv (fun U ↦ mul_ne_zero hd (hs U).ne')
  · exact (contDiff_const.mul hp).inv (fun U ↦ mul_ne_zero hd (hs U).ne)

/-- The normalized source is smooth. -/
theorem normalizeSource_contDiff {a : ℝ} (d : ℝ)
    {g : ℝ × E → V} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (normalizeSource d a g) :=
  ((sourceMultiplier_contDiff (a := a) d).comp contDiff_fst).smul
    (hg.comp (liftChart_contDiff (inverseChart_contDiff (a := a) d)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- At `U = R^d` the normalized source is `g(R, Y)` divided by the Jacobian. -/
private theorem normalizeSource_at_power {a R d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hR : a ≤ R) (g : ℝ × E → V) (Y : E) :
    normalizeSource d a g (R ^ d, Y) = (radialJacobian d R)⁻¹ • g (R, Y) := by
  have inverseChart_power {a R d : ℝ} (ha : 0 < a) (hd : 0 < d) (hR : a ≤ R) :
      inverseChart d a (R ^ d) = R := by
    have haU : 0 < a ^ d := Real.rpow_pos_of_pos ha d
    have hRU : a ^ d ≤ R ^ d := Real.rpow_le_rpow ha.le hR hd.le
    rw [inverseChart_eq ha d (by linarith), Real.rpow_rpow_inv (ha.le.trans hR) hd.ne']
  simp only [normalizeSource, sourceMultiplier, liftChart, inverseChart_power ha hd hR]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The normalized source is supported in `[a^d, b^d]`. -/
theorem normalizeSource_supported {a b d : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {g : ℝ × E → V} (hs : RadialAlias.RadiallySupported a b g) :
    RadialAlias.RadiallySupported (a ^ d) (b ^ d) (normalizeSource d a g) := by
  have inverseChart_gt_right {a b U d : ℝ} (ha : 0 < a) (hab : a < b)
      (hd : 0 < d) (hU : b ^ d < U) : b < inverseChart d a U := by
    have haU : 0 < a ^ d := Real.rpow_pos_of_pos ha d
    have habU : a ^ d < b ^ d := Real.rpow_lt_rpow ha.le hab hd
    rw [inverseChart_eq ha d (by linarith)]
    have h := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (ha.trans hab) d).le hU (inv_pos.mpr hd)
    simpa only [Real.rpow_rpow_inv (ha.trans hab).le hd.ne'] using h
  have inverseChart_lt_left {a U d : ℝ} (ha : 0 < a) (hd : 0 < d) (hU : U < a ^ d) :
      inverseChart d a U < a := by
    have hp : 0 < a ^ d := Real.rpow_pos_of_pos ha d
    have h := Real.rpow_lt_rpow (positiveRadius_pos (by positivity : 0 < a ^ d / 4) U).le
      (positiveRadius_lt (by positivity : 0 < a ^ d / 4) (by linarith) hU) (inv_pos.mpr hd)
    simpa only [inverseChart, Real.rpow_rpow_inv ha.le hd.ne'] using h
  intro z hz
  have hg : g (liftChart (inverseChart d a) z) ≠ 0 := by
    intro h
    exact hz (by simp [normalizeSource, h])
  have hr := hs hg
  constructor
  · by_contra h
    exact (not_lt_of_ge hr.1) (inverseChart_lt_left ha hd (lt_of_not_ge h))
  · by_contra h
    exact (not_lt_of_ge hr.2) (inverseChart_gt_right ha hab hd (lt_of_not_ge h))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The normalized source in closed form at positive `U`. -/
theorem normalizeSource_eq_formula {a b d U : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) (hU : 0 < U) {g : ℝ × E → V}
    (hs : RadialAlias.RadiallySupported a b g) (Y : E) :
    normalizeSource d a g (U, Y) = (radialJacobian d (U ^ d⁻¹))⁻¹ • g (U ^ d⁻¹, Y) := by
  by_cases hUa : a ^ d ≤ U
  · simp only [normalizeSource, sourceMultiplier, liftChart,
      inverseChart_eq ha d (show a ^ d / 2 ≤ U by linarith)]
  · have hsmall : U < a ^ d := lt_of_not_ge hUa
    have hR : U ^ d⁻¹ < a := by
      have h := Real.rpow_lt_rpow hU.le hsmall (inv_pos.mpr hd)
      simpa only [Real.rpow_rpow_inv ha.le hd.ne'] using h
    rw [TransportPrimitive.radial_zero_of_lt (normalizeSource_supported ha hab hd hs) hsmall,
      TransportPrimitive.radial_zero_of_lt hs hR, smul_zero]

/-- A function of the power coordinate pulled back to the radius. -/
@[expose] noncomputable def pullback (d a : ℝ) (F : ℝ × E → V) : ℝ × E → V :=
  F ∘ liftChart (powerChart d a)

/-- The pullback of a smooth function is smooth. -/
theorem pullback_contDiff {a : ℝ} (d : ℝ)
    {F : ℝ × E → V} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (pullback d a F) :=
  hF.comp (liftChart_contDiff (powerChart_contDiff (a := a) d))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ V] in
/-- The radial derivative along the physical transport line, whose auxiliary speed carries the
Jacobian. -/
@[expose] noncomputable def physicalGraphDeriv (d M : ℝ) (v : E) (F : ℝ × E → V) (z : ℝ × E) : V :=
  fderiv ℝ F z (1, (radialJacobian d z.1 * M) • v)

/-- The physical radial graph derivative is the transformed transport
derivative multiplied by the power-coordinate Jacobian. -/
private theorem physicalGraphDeriv_pullback {a d M : ℝ} (ha : 0 < a) (v : E)
    {F : ℝ × E → V} (z : ℝ × E) (hz : a / 2 < z.1)
    (hF : DifferentiableAt ℝ F (liftChart (powerChart d a) z)) :
    physicalGraphDeriv d M v (pullback d a F) z = radialJacobian d z.1 •
      TransportPrimitive.fixedDeriv (1, M • v) F (liftChart (powerChart d a) z) := by
  have liftChart_hasFDerivAt {φ : ℝ → ℝ} {c : ℝ} (z : ℝ × E) (hφ : HasDerivAt φ c z.1) :
      HasFDerivAt (liftChart φ)
        ((c • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)) z :=
    (hφ.comp_hasFDerivAt z (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt).prodMk
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
  have h := hF.hasFDerivAt.comp z (liftChart_hasFDerivAt z (powerChart_hasDerivAt ha hz d))
  change (fderiv ℝ (F ∘ liftChart (powerChart d a)) z)
    (1, (radialJacobian d z.1 * M) • v) = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  have hv : ((radialJacobian d z.1 • ContinuousLinearMap.fst ℝ ℝ E).prod
      (ContinuousLinearMap.snd ℝ ℝ E)) (1, (radialJacobian d z.1 * M) • v) =
        radialJacobian d z.1 • (1, M • v) := by
    ext <;> simp [smul_smul]
  rw [hv, map_smul]
  rfl

/-- After source normalization, the Jacobian cancels exactly, including the
auxiliary shift in the transformed coordinate. -/
theorem normalized_radial_integral {a R d : ℝ} (ha : 0 < a) (hd : 0 < d) (hR : a ≤ R)
    {g : ℝ × E → V} (hg : ContDiff ℝ ∞ g) (M U₀ : ℝ) (v Y : E) :
    (∫ U in (a ^ d)..(R ^ d), normalizeSource d a g (U, Y + (M * (U - U₀)) • v)) =
      ∫ s in a..R, g (s, Y + (M * (s ^ d - U₀)) • v) := by
  let F : ℝ → V := fun U ↦ normalizeSource d a g (U, Y + (M * (U - U₀)) • v)
  have hF : Continuous F := (normalizeSource_contDiff (a := a) d hg).continuous.comp
    (continuous_id.prodMk (continuous_const.add
      ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const)))
  have hsub : (∫ s in a..R, radialJacobian d s • F (s ^ d)) = ∫ U in (a ^ d)..(R ^ d), F U := by
    have hspos (s : ℝ) (hs : s ∈ uIcc a R) : 0 < s := by
      rw [uIcc_of_le hR] at hs
      exact ha.trans_le hs.1
    have hj : ContDiffOn ℝ ∞ (radialJacobian d) (uIcc a R) :=
      contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne (fun s hs ↦ (hspos s hs).ne'))
    exact intervalIntegral.integral_deriv_smul_comp
      (fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (hspos s hs).ne')) hj.continuousOn hF
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro s hs
  have has : a ≤ s := by
    have hs' : s ∈ Icc a R := by simpa only [uIcc_of_le hR] using hs
    exact hs'.1
  dsimp only [F]
  rw [normalizeSource_at_power ha hd has, smul_smul,
    mul_inv_cancel₀ (radialJacobian_pos hd (ha.trans_le has)).ne', one_smul]

/-- The compactly supported radial primitive in the physical radius: normalize, integrate in the
power coordinate and pull back. -/
@[expose] noncomputable def physicalCompact (d a b M : ℝ) (v : E) (g : ℝ × E → V) : ℝ × E → V :=
  pullback d a (TransportPrimitive.compactIntegral
    (TransportPrimitive.interiorCutoff (a ^ d) (b ^ d)) M v (normalizeSource d a g))

/-- The physical primitive is smooth. -/
theorem physicalCompact_contDiff [CompleteSpace V] {a b d : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) {g : ℝ × E → V}
    (hg : ContDiff ℝ ∞ g) (hs : RadialAlias.RadiallySupported a b g) (M : ℝ) (v : E) :
    ContDiff ℝ ∞ (physicalCompact d a b M v g) :=
  pullback_contDiff (a := a) d (TransportPrimitive.compactIntegral_contDiff
    (TransportPrimitive.interiorCutoff_contDiff _ _)
    (normalizeSource_contDiff (a := a) d hg) (normalizeSource_supported ha hab hd hs))

/-- The physical primitive is supported in `[a, b]`. -/
theorem physicalCompact_supported {a b d : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) {g : ℝ × E → V}
    (hg : ContDiff ℝ ∞ g) (hs : RadialAlias.RadiallySupported a b g) (M : ℝ) (v : E) :
    RadialAlias.RadiallySupported a b (physicalCompact d a b M v g) := by
  have pullback_supported {a b d : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
      {F : ℝ × E → V} (hs : RadialAlias.RadiallySupported (a ^ d) (b ^ d) F) :
      RadialAlias.RadiallySupported a b (pullback d a F) := by
    intro z hz
    have hr := hs hz
    constructor
    · by_contra h
      exact (not_lt_of_ge hr.1) (powerChart_lt_left ha hd (lt_of_not_ge h))
    · by_contra h
      exact (not_lt_of_ge hr.2) (powerChart_gt_right ha hab hd (lt_of_not_ge h))
  exact pullback_supported ha hab hd (TransportPrimitive.canonicalCompact_supported
    (Real.rpow_lt_rpow ha.le hab hd) (normalizeSource_contDiff (a := a) d hg).continuous
    (normalizeSource_supported ha hab hd hs))

/-- For `z.1 ≥ a` the physical primitive is the shifted radial integral of `g` from `a` minus the
cutoff times the shifted integral over `[a, b]`. -/
theorem physicalCompact_eq_radialIntegral {a b d : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) {g : ℝ × E → V}
    (hg : ContDiff ℝ ∞ g) (hs : RadialAlias.RadiallySupported a b g)
    (M : ℝ) (v : E) (z : ℝ × E) (hz : a ≤ z.1) :
    physicalCompact d a b M v g z =
      (∫ s in a..z.1, g (s, z.2 + (M * (s ^ d - z.1 ^ d)) • v)) -
      TransportPrimitive.interiorCutoff (a ^ d) (b ^ d) (z.1 ^ d) •
        (∫ s in a..b, g (s, z.2 + (M * (s ^ d - z.1 ^ d)) • v)) := by
  have hF := (normalizeSource_contDiff (a := a) d hg).continuous
  have hS := normalizeSource_supported ha hab hd hs
  change TransportPrimitive.compactIntegral _ _ _ _ (powerChart d a z.1, z.2) = _
  rw [powerChart_eq ha (by linarith) d, TransportPrimitive.compactIntegral,
    TransportPrimitive.pastIntegral_eq_radialInterval hF hS,
    TransportPrimitive.totalIntegral_eq_radialInterval hF hS]
  simp only [normalized_radial_integral ha hd hz hg, normalized_radial_integral ha hd hab.le hg]

/-- The cutoff error `χ' J g` of the physical primitive. -/
@[expose] noncomputable def physicalAlias (d a b M : ℝ) (v : E) (g : ℝ × E → V) (z : ℝ × E) : V :=
  (radialJacobian d z.1 * deriv (TransportPrimitive.interiorCutoff (a ^ d) (b ^ d))
      (powerChart d a z.1)) •
    TransportPrimitive.totalIntegral M v (normalizeSource d a g) (liftChart (powerChart d a) z)

/-- The interior cutoff of `[a^d, b^d]` read in the physical radius. -/
noncomputable def physicalCutoff (d a b R : ℝ) : ℝ :=
  TransportPrimitive.interiorCutoff (a ^ d) (b ^ d) (powerChart d a R)

/-- The physical cutoff is smooth. -/
theorem physicalCutoff_contDiff {a : ℝ} (d b : ℝ) :
    ContDiff ℝ ∞ (physicalCutoff d a b) :=
  (TransportPrimitive.interiorCutoff_contDiff _ _).comp (powerChart_contDiff (a := a) d)

/-- The chain rule for the physical cutoff on `R > a/2`. -/
theorem deriv_physicalCutoff {a R : ℝ} (ha : 0 < a) (hR : a / 2 < R) (d b : ℝ) :
    deriv (physicalCutoff d a b) R = radialJacobian d R *
      deriv (TransportPrimitive.interiorCutoff (a ^ d) (b ^ d)) (powerChart d a R) := by
  have h := ((TransportPrimitive.interiorCutoff_contDiff (a ^ d) (b ^ d)).differentiable
    (by simp) (powerChart d a R)).hasDerivAt.comp R (powerChart_hasDerivAt ha hR d)
  unfold physicalCutoff
  simpa only [Function.comp_def, mul_comm] using h.deriv

/-- For `z.1 ≥ a` the physical graph derivative of the primitive is the source minus the cutoff
error `physicalAlias`. -/
theorem physicalGraphDeriv_physicalCompact [CompleteSpace V] {a b d : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) {g : ℝ × E → V}
    (hg : ContDiff ℝ ∞ g) (hs : RadialAlias.RadiallySupported a b g)
    (M : ℝ) (v : E) (z : ℝ × E) (hz : a ≤ z.1) :
    physicalGraphDeriv d M v (physicalCompact d a b M v g) z =
      g z - physicalAlias d a b M v g z := by
  have hnf := normalizeSource_contDiff (a := a) d hg
  have hns := normalizeSource_supported ha hab hd hs
  have hχ := TransportPrimitive.interiorCutoff_contDiff (a ^ d) (b ^ d)
  have hF := TransportPrimitive.compactIntegral_contDiff (M := M) (v := v) hχ hnf hns
  unfold physicalCompact
  rw [physicalGraphDeriv_pullback ha v z (by linarith)
    (hF.differentiable (by simp) _), TransportPrimitive.transport_compactIntegral hχ hnf hns]
  simp only [physicalAlias, liftChart, powerChart_eq ha (by linarith : a / 2 ≤ z.1) d,
    normalizeSource_at_power ha hd hz, smul_sub, smul_smul,
    mul_inv_cancel₀ (radialJacobian_pos hd (ha.trans_le hz)).ne', one_smul]

/-- The cutoff error is supported in `[a, b]`. -/
theorem physicalAlias_supported {a b d : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (M : ℝ) (v : E) (g : ℝ × E → V) :
    RadialAlias.RadiallySupported a b (physicalAlias d a b M v g) := by
  have habU : a ^ d < b ^ d := Real.rpow_lt_rpow ha.le hab hd
  intro z hz
  constructor <;> by_contra h
  · have hU := powerChart_lt_left ha hd (lt_of_not_ge h)
    have hgerm : TransportPrimitive.interiorCutoff (a ^ d) (b ^ d) =ᶠ[𝓝 (powerChart d a z.1)]
        (fun _ ↦ 0) := by
      filter_upwards [Iio_mem_nhds (show powerChart d a z.1 < (2 * a ^ d + b ^ d) / 3 by linarith)]
        with x hx
      exact TransportPrimitive.interiorCutoff_zero habU hx.le
    exact hz (by simp only [physicalAlias, hgerm.deriv_eq, deriv_const, mul_zero, zero_smul])
  · have hU := powerChart_gt_right ha hab hd (lt_of_not_ge h)
    have hgerm : TransportPrimitive.interiorCutoff (a ^ d) (b ^ d) =ᶠ[𝓝 (powerChart d a z.1)]
        (fun _ ↦ 1) := by
      filter_upwards [Ioi_mem_nhds (show (a ^ d + 2 * b ^ d) / 3 < powerChart d a z.1 by linarith)]
        with x hx
      exact TransportPrimitive.interiorCutoff_one habU hx.le
    exact hz (by simp only [physicalAlias, hgerm.deriv_eq, deriv_const, mul_zero, zero_smul])

/-- The physical cutoff vanishes below `a`. -/
theorem physicalCutoff_zero_left {a b d R : ℝ} (ha : 0 < a) (hab : a < b)
    (hR : R < a) : physicalCutoff d a b R = 0 := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · -- For `d < 0` the chart lies above `a ^ d > b ^ d`, below the reversed transition.
    have hp0 := positiveRadius_pos (show 0 < a / 4 by positivity) R
    have hpa := positiveRadius_lt (show 0 < a / 4 by positivity) (by linarith) hR
    have h1 : a ^ d < powerChart d a R := Real.rpow_lt_rpow_of_neg hp0 hpa hd
    have h2 : b ^ d < a ^ d := Real.rpow_lt_rpow_of_neg ha hab hd
    unfold physicalCutoff TransportPrimitive.interiorCutoff TransportPrimitive.cutoff
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  · -- For `d = 0` every power is `1` and the transition sees `0 / 0 = 0`.
    norm_num [physicalCutoff, TransportPrimitive.interiorCutoff, TransportPrimitive.cutoff,
      powerChart]
  have habU : a ^ d < b ^ d := Real.rpow_lt_rpow ha.le hab hd
  have hpow := powerChart_lt_left ha hd hR
  exact TransportPrimitive.interiorCutoff_zero habU (by linarith)

/-- The physical cutoff is flat below `a`. -/
theorem deriv_physicalCutoff_zero_left {a b d R : ℝ} (ha : 0 < a) (hab : a < b)
    (hR : R < a) : deriv (physicalCutoff d a b) R = 0 := by
  have hgerm : physicalCutoff d a b =ᶠ[𝓝 R] (fun _ ↦ 0) := by
    filter_upwards [Iio_mem_nhds hR] with x hx
    exact physicalCutoff_zero_left ha hab hx
  exact ((hasDerivAt_const R (0 : ℝ)).congr_of_eventuallyEq hgerm).deriv

/-- The cutoff error is the derivative of the physical cutoff times the total integral at every
radius. -/
theorem physicalAlias_eq_cutoff_derivative_global {a b d M : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (v : E) (g : ℝ × E → V) (z : ℝ × E) :
    physicalAlias d a b M v g z = deriv (physicalCutoff d a b) z.1 •
      TransportPrimitive.totalIntegral M v (normalizeSource d a g)
          (liftChart (powerChart d a) z) := by
  by_cases hz : a / 2 < z.1
  · rw [deriv_physicalCutoff ha hz]
    rfl
  · have hza : z.1 < a := by linarith
    rw [TransportPrimitive.radial_zero_of_lt (physicalAlias_supported ha hab hd M v g) hza,
      deriv_physicalCutoff_zero_left ha hab hza, zero_smul]

/-- The cutoff error is smooth. -/
theorem physicalAlias_contDiff [CompleteSpace V] {a b d : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) {g : ℝ × E → V}
    (hg : ContDiff ℝ ∞ g) (hs : RadialAlias.RadiallySupported a b g) (M : ℝ) (v : E) :
    ContDiff ℝ ∞ (physicalAlias d a b M v g) := by
  have heq : physicalAlias d a b M v g = (fun z : ℝ × E ↦
      deriv (physicalCutoff d a b) z.1 •
        TransportPrimitive.totalIntegral M v (normalizeSource d a g)
            (liftChart (powerChart d a) z)) :=
    funext (physicalAlias_eq_cutoff_derivative_global ha hab hd v g)
  rw [heq]
  exact (((contDiff_infty_iff_deriv.mp
    (physicalCutoff_contDiff (a := a) d b)).2).comp contDiff_fst).smul
    ((TransportPrimitive.totalIntegral_contDiff (normalizeSource_contDiff (a := a) d hg)
      (normalizeSource_supported ha hab hd hs)).comp
          (liftChart_contDiff (powerChart_contDiff (a := a) d)))

/-- The physical graph derivative of the primitive is the source minus the cutoff error at every
point; for `z.1 < a` all three terms vanish. -/
theorem physicalGraphDeriv_physicalCompact_global [CompleteSpace V] {a b d : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) {g : ℝ × E → V}
    (hg : ContDiff ℝ ∞ g) (hs : RadialAlias.RadiallySupported a b g)
    (M : ℝ) (v : E) (z : ℝ × E) :
    physicalGraphDeriv d M v (physicalCompact d a b M v g) z =
        g z - physicalAlias d a b M v g z := by
  by_cases hz : a ≤ z.1
  · exact physicalGraphDeriv_physicalCompact ha hab hd hg hs M v z hz
  · have hza : z.1 < a := lt_of_not_ge hz
    have hD := TransportPrimitive.radial_zero_of_lt
      (TransportPrimitive.radialSupport_fderiv (physicalCompact_supported ha hab hd hg hs M v)) hza
    rw [physicalGraphDeriv, hD, _root_.zero_apply,
      TransportPrimitive.radial_zero_of_lt hs hza,
      TransportPrimitive.radial_zero_of_lt (physicalAlias_supported ha hab hd M v g) hza, sub_self]

end Sources

/-! ### Exact exponential weight and controlled inverse-edge powers -/

/-- The power chart scales logarithmic positions by `d`. -/
private theorem logPosition_power {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (d : ℝ) :
    logPosition (a ^ d) (R ^ d) = d * logPosition a R := by
  unfold logPosition
  rw [Real.log_div (Real.rpow_pos_of_pos hR d).ne' (Real.rpow_pos_of_pos ha d).ne',
    Real.log_rpow hR, Real.log_rpow ha, Real.log_div hR.ne' ha.ne']
  ring

/-- The power chart scales the logarithmic length by `d`. -/
private theorem logLength_power {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℝ) :
    logLength (a ^ d) (b ^ d) = d * logLength a b := logPosition_power ha hb d

/-- Scaling by `d` changes the capped distance by at least the factor `min 1 d`. -/
private theorem delta_scale_lower {d L x : ℝ} (hd : 0 < d) (hx : x ∈ Ioo 0 L) :
    min 1 d * delta L x ≤ delta (d * L) (d * x) := by
  have hδ : 0 ≤ delta L x := (delta_pos hx).le
  change min 1 d * delta L x ≤ min 1 (min (d * x) (d * L - d * x))
  apply le_min
  · exact (mul_le_mul (min_le_left _ _) (delta_le_one L x) hδ zero_le_one).trans_eq (one_mul 1)
  · apply le_min
    · exact mul_le_mul (min_le_right _ _) (delta_le_left L x) hδ hd.le
    · have h := mul_le_mul (min_le_right (1 : ℝ) d) (delta_le_right L x) hδ hd.le
      nlinarith

/-- Scaling the argument by `d` and the constants by `d²` leaves the flat weight unchanged. -/
private theorem zeta_scaled (cL cR : ℝ) {d L x : ℝ} (hd : 0 < d) (hx : x ∈ Ioo 0 L) :
    zeta (d ^ 2 * cL) (d ^ 2 * cR) (d * L) (d * x) = zeta cL cR L x := by
  have edge_scaled (c : ℝ) {x : ℝ} (hx : 0 < x) :
      FlatCutoff.edge (d ^ 2 * c) (d * x) = FlatCutoff.edge c x := by
    rw [FlatCutoff.edge_of_pos _ (mul_pos hd hx), FlatCutoff.edge_of_pos _ hx]
    congr 1
    field_simp
  unfold zeta
  rw [show d * L - d * x = d * (L - x) by ring,
    edge_scaled cL hx.1, edge_scaled cR (sub_pos.mpr hx.2)]

/-- The radial weight after scaling is bounded by `(min 1 d)^{-p}` times the original. -/
private theorem weight_scale_forward (cL cR : ℝ) {d L x : ℝ} (hd : 0 < d)
    (hx : x ∈ Ioo 0 L) (p : ℕ) :
    weight (d ^ 2 * cL) (d ^ 2 * cR) (d * L) p (d * x) ≤
      ((min 1 d) ^ p)⁻¹ * weight cL cR L p x := by
  have hc : 0 < min 1 d := lt_min zero_lt_one hd
  have hδ := delta_pos hx
  have hp := pow_le_pow_left₀ (mul_nonneg hc.le hδ.le) (delta_scale_lower hd hx) p
  rw [weight, zeta_scaled cL cR hd hx]
  calc
    _ ≤ zeta cL cR L x / (min 1 d * delta L x) ^ p :=
      div_le_div_of_nonneg_left (zeta_pos cL cR hx).le (pow_pos (mul_pos hc hδ) p) hp
    _ = ((min 1 d) ^ p)⁻¹ * weight cL cR L p x := by
      simp only [weight, mul_pow, div_eq_mul_inv, mul_inv_rev]
      ring

/-- The radial weight before scaling is bounded by `(min 1 d⁻¹)^{-p}` times the scaled one. -/
private theorem weight_scale_reverse (cL cR : ℝ) {d L x : ℝ} (hd : 0 < d)
    (hx : x ∈ Ioo 0 L) (p : ℕ) :
    weight cL cR L p x ≤ ((min 1 d⁻¹) ^ p)⁻¹ *
      weight (d ^ 2 * cL) (d ^ 2 * cR) (d * L) p (d * x) := by
  have h := weight_scale_forward (d ^ 2 * cL) (d ^ 2 * cR) (inv_pos.mpr hd)
    ⟨mul_pos hd hx.1, mul_lt_mul_of_pos_left hx.2 hd⟩ p
  simpa only [inv_mul_cancel_left₀ hd.ne', inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hd.ne')]
    using h

/-- The logarithmic weight of `R ^ d`, with the constants scaled by `d²`, is at most
`(min 1 d)⁻ᵖ` times the weight of `R`. -/
theorem logWeight_power_forward {a b R d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hR : R ∈ Ioo a b) (cL cR : ℝ) (p : ℕ) :
    logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (R ^ d) ≤
      ((min 1 d) ^ p)⁻¹ * logWeight cL cR a b p R := by
  unfold logWeight
  rw [logLength_power ha (ha.trans (hR.1.trans hR.2)) d,
    logPosition_power ha (ha.trans hR.1) d]
  exact weight_scale_forward cL cR hd (logPosition_mem ha hR) p

/-- The logarithmic weight of the radius is bounded by that of the power coordinate, with the
constants scaled by `d²`. -/
theorem logWeight_power_reverse {a b R d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hR : R ∈ Ioo a b) (cL cR : ℝ) (p : ℕ) :
    logWeight cL cR a b p R ≤ ((min 1 d⁻¹) ^ p)⁻¹ *
      logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (R ^ d) := by
  unfold logWeight
  rw [logLength_power ha (ha.trans (hR.1.trans hR.2)) d,
    logPosition_power ha (ha.trans hR.1) d]
  exact weight_scale_reverse cL cR hd (logPosition_mem ha hR) p

/-! ### Uniform finite jets under fixed radial maps -/

section FiniteJets

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The positive-order derivatives of a lifted radial chart are bounded on `[a, b]`, uniformly
in the auxiliary variable. -/
private theorem liftChart_positive_jets_bound (a b : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m →
      ∀ z : ℝ × E, z.1 ∈ Icc a b → ‖iteratedFDeriv ℝ j (liftChart φ) z‖ ≤ B := by
  classical
  have hind (n : ℕ) (R : ℝ) (Y : E) : iteratedFDeriv ℝ (n + 1) (liftChart φ) (R, Y) =
      iteratedFDeriv ℝ (n + 1) (liftChart φ) (R, (0 : E)) := by
    have hmap : (fun z : ℝ × E ↦ liftChart φ (z + (0, Y))) =
        (fun z ↦ liftChart φ z + (0, Y)) := by
      funext z
      simp only [liftChart, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk_add_mk]
    calc
      _ = iteratedFDeriv ℝ (n + 1) (fun z : ℝ × E ↦ liftChart φ (z + (0, Y))) (R, 0) := by
        rw [iteratedFDeriv_comp_add_right]
        simp only [Prod.mk_add_mk, add_zero, zero_add]
      _ = iteratedFDeriv ℝ (n + 1) (fun z : ℝ × E ↦ liftChart φ z + (0, Y)) (R, 0) := by rw [hmap]
      _ = iteratedFDeriv ℝ (n + 1) (liftChart φ) (R, (0 : E)) := by
        rw [fun_iteratedFDeriv_add_apply
          (((liftChart_contDiff hφ).of_le (Core.natCast_le_infty (n + 1))).contDiffAt)
          contDiffAt_const, iteratedFDeriv_succ_const]
        simp
  have hex : ∀ j : Fin (m + 1), ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ (Icc a b) ×ˢ ({0} : Set E), ‖iteratedFDeriv ℝ (j : ℕ) (liftChart φ) z‖ ≤ C := by
    intro j
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_singleton).exists_bound_of_continuousOn
      (((liftChart_contDiff hφ).continuous_iteratedFDeriv (Core.natCast_le_infty j)).continuousOn :
        ContinuousOn (iteratedFDeriv ℝ (j : ℕ) (liftChart φ)) ((Icc a b) ×ˢ ({0} : Set E)))
    exact ⟨max C 0, le_max_right _ _, fun z hz ↦ (hC z hz).trans (le_max_left _ _)⟩
  choose C hC hb using hex
  let B := max 1 (∑ j, C j)
  refine ⟨B, le_max_left _ _, ?_⟩
  intro j hj hjm z hz
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let j' : Fin (m + 1) := ⟨k + 1, Nat.lt_succ_of_le hjm⟩
  rw [hind k z.1 z.2]
  exact (hb j' (z.1, 0) ⟨hz, mem_singleton 0⟩).trans
    ((Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_univ j')).trans (le_max_right _ _))

/-- A fixed radial coordinate map has a finite-order composition constant,
uniform on the full auxiliary strip, for multilinear derivative norms. -/
theorem radial_comp_finiteJets_uniform (a b : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : ℝ × E → V), ContDiff ℝ ∞ F →
      ∀ (z : ℝ × E), z.1 ∈ Icc a b → ∀ C : ℝ, 0 ≤ C →
      (∀ i : ℕ, i ≤ m → ‖iteratedFDeriv ℝ i F (liftChart φ z)‖ ≤ C) →
      ∀ j : ℕ, j ≤ m → ‖iteratedFDeriv ℝ j (F ∘ liftChart φ) z‖ ≤ K * C := by
  obtain ⟨B, hB, hb⟩ := liftChart_positive_jets_bound (E := E) a b hφ m
  refine ⟨(m.factorial : ℝ) * B ^ m,
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hB) _), ?_⟩
  intro F hF z hz C hC hsource j hj
  have h := norm_iteratedFDeriv_comp_le hF (liftChart_contDiff hφ) (Core.natCast_le_infty j) z
    (fun i hi ↦ hsource i (hi.trans hj)) (fun i hi hij ↦
      (hb i hi (hij.trans hj) z hz).trans (by
        calc
          B = B ^ (1 : ℕ) := by simp
          _ ≤ B ^ i := pow_le_pow_right₀ hB hi))
  calc
    _ ≤ (j.factorial : ℝ) * C * B ^ j := h
    _ ≤ (m.factorial : ℝ) * C * B ^ m :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hC)
        (pow_le_pow_right₀ hB hj) (pow_nonneg (zero_le_one.trans hB) _)
        (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = ((m.factorial : ℝ) * B ^ m) * C := by ring

/-- Multiplication by a fixed smooth radial coefficient has a finite-order
constant, with all product-rule terms retained. -/
theorem radial_multiplier_finiteJets_uniform (a b : ℝ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : ℝ × E → V), ContDiff ℝ ∞ F →
      ∀ (z : ℝ × E), z.1 ∈ Icc a b → ∀ C : ℝ, 0 ≤ C →
      (∀ i : ℕ, i ≤ m → ‖iteratedFDeriv ℝ i F z‖ ≤ C) →
      ∀ j : ℕ, j ≤ m →
        ‖iteratedFDeriv ℝ j (fun y : ℝ × E ↦ h y.1 • F y) z‖ ≤ K * C := by
  obtain ⟨B, hB, hb⟩ := cutoff_finiteJet_bound (E := E) a b h hh m
  refine ⟨(2 : ℝ) ^ m * B, mul_nonneg (by positivity) hB, ?_⟩
  intro F hF z hz C hC hsource j hj
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y : ℝ × E ↦ h y.1) z‖ * ‖iteratedFDeriv ℝ (j - i) F z‖ :=
      norm_iteratedFDeriv_smul_le (hh.comp contDiff_fst) hF z (Core.natCast_le_infty j)
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B * C := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
            (hb i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj) z hz)
          (Nat.cast_nonneg _))
        (hsource (j - i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hB)
    _ = (2 : ℝ) ^ j * B * C := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ ((2 : ℝ) ^ m * B) * C :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hB) hC

end FiniteJets

/-! ### Weighted source normalization -/

end NavierStokes.RadialPullback
