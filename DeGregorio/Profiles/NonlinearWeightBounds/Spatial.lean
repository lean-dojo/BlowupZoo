/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Approximation.Splines.HermiteJetBounds
public import PDE.Analysis.Approximation.Splines.HermiteSign
public import DeGregorio.Certificates.SlopeResidual.Data
public import DeGregorio.Profiles.EnergyWeights.Definitions
public import DeGregorio.Profiles.NonlinearWeightBounds.Derivative
public import DeGregorio.Profiles.NonlinearWeightBounds.Profile
public import DeGregorio.Profiles.NonlinearWeightBounds.SpatialChecks
public import CAS.Numerics.Tactic
public import CAS.Continuum.Interval.Rational.Arithmetic

public meta import DeGregorio.Certificates.SlopeResidual.Data
public meta import DeGregorio.Profiles.NonlinearWeightBounds.Profile


/-!
# The vorticity logarithmic bound on the outer regions

The coefficient bound is proved in three regions. On the origin and right
regions the cutoff is constant, so signed differential controls retain the
endpoint cancellations. Between four and six, interval enclosures of the profile
jets cover every real point of each transition panel. The interval criterion on
the affine cutoff margins, its replay on the transition panels, and the
whole-support theorem are in the module
`DeGregorio.Profiles.NonlinearWeightBounds.Transition`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 10.2, the factors `x φ_x / (2φ)` and `(x - L) φ_x / (2φ)` in the
  bounds (10.12) and (10.13) of the coefficient `T` of (10.11).
-/

/-!
## Nonlinear weight bounds near the two support endpoints

The cutoff is constant on the origin and right regions. Certified Hermite
controls therefore give differential inequalities for the two profile factors.
Combined with the exact logarithmic derivative identities, they keep the
cancellation against the distance to the endpoint.

On the right, profile monotonicity gives sharper signed estimates. The coarser
bound four follows from those estimates; it does not need a second argument.
-/

/-!
## Replay of the outer-region differential controls

Natural-number checks cover all 3200 origin panels and all 3200 right panels, in ranges that
keep each computation small; the public conclusions quantify over the whole regions.
All four Bernstein controls include the exact slope-error radius.
-/

@[expose] public section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open CAS.Numerics

private theorem originPanelCheck_of_pair {i : ℕ} (hi : i < 8000)
    (h : originPanelPairCheck i = true) : OriginPanelCheck i := by
  simp only [originPanelPairCheck, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  refine ⟨lowerNonneg_spec hi h.1 rfl, fun hpos ↦ ?_⟩
  rcases h.2 with h0 | h2
  · omega
  · exact lowerNonneg_spec hi h2 rfl

private theorem rightPanelCheck_of_pair {i : ℕ} (hi : i < 8000)
    (h : rightPanelPairCheck i = true) : RightPanelCheck i := by
  simp only [rightPanelPairCheck, Bool.and_eq_true] at h
  exact ⟨lowerNonneg_spec hi h.1 rfl, lowerNonneg_spec hi h.2 rfl⟩

/-- Every origin panel satisfies its two differential control tests. -/
private theorem all_origin_panels : ∀ i : Fin 3200, OriginPanelCheck i.val := by
  intro i
  have hi := i.isLt
  apply originPanelCheck_of_pair (by omega)
  rcases (by omega : i.val < 800 ∨ (800 ≤ i.val ∧ i.val < 1600) ∨
      (1600 ≤ i.val ∧ i.val < 2400) ∨ 2400 ≤ i.val) with h | h | h | h
  · exact natAll_range_spec origin_panel_pairs_0 (by omega) (by omega)
  · exact natAll_range_spec origin_panel_pairs_1 h.1 (by omega)
  · exact natAll_range_spec origin_panel_pairs_2 h.1 (by omega)
  · exact natAll_range_spec origin_panel_pairs_3 h (by omega)

/-- Every right panel satisfies its two differential control tests. -/
private theorem all_right_panels : ∀ i : Fin 3200, RightPanelCheck (4800 + i.val) := by
  intro i
  have hi := i.isLt
  apply rightPanelCheck_of_pair (by omega)
  rcases (by omega : i.val < 800 ∨ (800 ≤ i.val ∧ i.val < 1600) ∨
      (1600 ≤ i.val ∧ i.val < 2400) ∨ 2400 ≤ i.val) with h | h | h | h
  · exact natAll_range_spec right_panel_pairs_0 (by omega) (by omega)
  · exact natAll_range_spec right_panel_pairs_1 (by omega) (by omega)
  · exact natAll_range_spec right_panel_pairs_2 (by omega) (by omega)
  · exact natAll_range_spec right_panel_pairs_3 (by omega) (by omega)

/-- The origin cubic coefficient stays positive after the full slope uncertainty. -/
private theorem origin_cubic_integer_pos :
    0 < 800 * GlobalReplay.valueInteger 1 - GlobalReplay.slopeInteger 0 -
      GlobalReplay.residualBudget := by cega [fast]

end DeGregorio.Profiles.NonlinearWeightBounds
end

/-!
## Canonical differential inequalities on the outer regions

The integer replay certifies the entire closed panels. On the first panel,
the natural origin row removes the quadratic coefficient exactly; the remaining
cubic coefficient is positive even after the certified slope uncertainty.
-/

@[expose] public section

open CAS.Splines.HermiteSlopeSystem CAS.Numerics

noncomputable section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open CAS.Splines GlobalReplay Set

local notation "f" => interpolatedProfile exactSlopes

private theorem scale_sub_identity (D v s : ℝ) (hD : D ≠ 0) :
    D * (800 * (v / D) - s) = 800 * v - D * s := by cas using hD

private theorem first_origin_control_nonneg (k : Fin 4) :
    0 ≤ hermiteDifferentialControl (-5 : ℝ) 5 (-1)
      ((referenceMesh.panelLeft 0 - (0 : ℝ) / 800) / (1 / 800))
      ((referenceInput exactSlopes).value 0) ((referenceInput exactSlopes).value 1)
      ((1 / 800) * exactSlopes 0) ((1 / 800) * exactSlopes 1) k := by
  have hv0 := (referenceInput_endpoints exactSlopes).1
  have hv1 : (referenceInput exactSlopes).value 1 = (valueInteger 1 : ℝ) / denominator := by
    simpa only [referenceInput, certifiedValues, realVector, rationalVector, Fin.val_one]
      using all_values_eq 1
  have hrow := naturalOriginRow_exactSlopes
  rw [HermiteData.NaturalOriginRow, referenceMesh_panel_width, hv0] at hrow
  change 2 * exactSlopes 0 + exactSlopes 1 =
    3 * ((referenceInput exactSlopes).value 1 - 0) / (1 / 800) at hrow
  have hlinear : 2 * exactSlopes 0 + exactSlopes 1 =
      2400 * (referenceInput exactSlopes).value 1 := by linarith
  have herr := (abs_le.mp (abs_scaled_exactSlope_sub_le 0)).2
  simp only [Fin.val_zero] at herr
  have hcert : (0 : ℝ) < 800 * valueInteger 1 - slopeInteger 0 - residualBudget :=
    by exact_mod_cast origin_cubic_integer_pos
  have hscale : (denominator : ℝ) * (800 * (referenceInput exactSlopes).value 1 -
      exactSlopes 0) = 800 * valueInteger 1 - (denominator : ℝ) * exactSlopes 0 := by
    rw [hv1]
    exact scale_sub_identity _ _ _ (by norm_num [denominator])
  have hpos : 0 ≤ 800 * (referenceInput exactSlopes).value 1 - exactSlopes 0 := by
    have hn : 0 ≤ (denominator : ℝ) *
        (800 * (referenceInput exactSlopes).value 1 - exactSlopes 0) := by
      rw [hscale]
      linarith
    exact nonneg_of_mul_nonneg_right hn (by norm_num [denominator])
  have hleft : referenceMesh.panelLeft 0 = 0 := referenceMesh_endpoints.1
  rw [hleft]
  norm_num only [zero_div, sub_zero]
  rw [hv0]
  -- The controls are unfolded for arbitrary values: with the certified values in place the kernel
  -- evaluates the certificate, which does not end when the bodies of Mathlib's definitions are
  -- visible.
  have key : ∀ V s₀ s₁ : ℝ, 0 ≤ 800 * V - s₀ → 2 * s₀ + s₁ = 2400 * V →
      0 ≤ hermiteDifferentialControl (-5 : ℝ) 5 (-1) 0 0 V (1 / 800 * s₀) (1 / 800 * s₁) k := by
    intro V s₀ s₁ hpos hlinear
    fin_cases k <;> simp [hermiteDifferentialControl, cubicDifferentialControl] <;> linarith
  exact key _ _ _ hpos hlinear

private theorem exists_origin_panel {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 4) :
    ∃ i : Fin 8000, i.val < 3200 ∧
      x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  by_cases he : x = 4
  · subst x
    exact ⟨⟨3199, by decide⟩, by decide, by
      norm_num [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
        StrictKnotMesh.knot]⟩
  · have hx4 : x < 4 := lt_of_le_of_ne hx.2 he
    obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
      (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) from
        ⟨by simpa only [referenceMesh_endpoints.1] using hx.1.le,
          by rw [referenceMesh_endpoints.2]; linarith⟩)
    refine ⟨i, ?_, hi⟩
    have hl : (i.val : ℝ) / 800 ≤ x := hi.1
    have : (i.val : ℝ) < 3200 := by linarith
    exact_mod_cast this

private theorem exists_right_panel {x : ℝ} (hx : x ∈ Ico (6 : ℝ) 10) :
    ∃ i : Fin 8000, 4800 ≤ i.val ∧
      x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  by_cases he : x = 6
  · subst x
    exact ⟨⟨4800, by decide⟩, le_rfl, by
      norm_num [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
        StrictKnotMesh.knot]⟩
  · have hx6 : 6 < x := lt_of_le_of_ne hx.1 (Ne.symm he)
    obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
      (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) from
        ⟨by rw [referenceMesh_endpoints.1]; linarith,
          by simpa only [referenceMesh_endpoints.2] using hx.2.le⟩)
    refine ⟨i, ?_, hi⟩
    have hr : x ≤ ((i.val : ℝ) + 1) / 800 := by
      simpa only [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
        Fin.val_succ, Nat.cast_add, Nat.cast_one] using hi.2
    have : (4800 : ℝ) < (i.val : ℝ) + 1 := by linarith
    have : 4800 < i.val + 1 := by exact_mod_cast this
    omega

/-- The origin factor is decreasing on the entire region where its cutoff is one. -/
private theorem origin_factor_derivative_nonpos {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 4) :
    4 * deriv f x - x * deriv (deriv f) x ≤ 0 := by
  obtain ⟨i, hi, hpanel⟩ := exists_origin_panel hx
  have h := differential_nonneg_of_integer 0 (-4) 1 0 i
    ⟨hx.1, by linarith [hx.2]⟩ hpanel (all_origin_panels ⟨i.val, hi⟩).1
  norm_num at h
  have he : x * (4 * deriv f x - x * deriv (deriv f) x) =
      4 * x * deriv f x - x ^ 2 * deriv (deriv f) x := by cas
  have hn : x * (4 * deriv f x - x * deriv (deriv f) x) ≤ 0 := by
    rw [he]
    linarith
  exact nonpos_of_mul_nonpos_right hn hx.1

/-- Dividing the origin factor by `x` gives an increasing function.
The cancellation at zero is certified through the natural origin row. -/
private theorem origin_factor_scaled_derivative_nonneg {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 4) :
    0 ≤ 5 * x * deriv f x - 5 * f x - x ^ 2 * deriv (deriv f) x := by
  obtain ⟨i, hi, hpanel⟩ := exists_origin_panel hx
  have hcontrols : 0 < i.val → ∀ k, 0 ≤ differentialLower (-5) 5 (-1) 0 i.val k :=
    (all_origin_panels ⟨i.val, hi⟩).2
  by_cases hz : i.val = 0
  · have hi0 : i = 0 := Fin.ext hz
    subst i
    have h := differential_nonneg_of_controls (-5) 5 (-1) 0 0
      ⟨hx.1, by linarith [hx.2]⟩ hpanel
      (by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one,
          Fin.castSucc_zero,
          Fin.succ_zero_eq_one] using first_origin_control_nonneg)
    norm_num at h
    linarith
  · have h := differential_nonneg_of_integer (-5) 5 (-1) 0 i
      ⟨hx.1, by linarith [hx.2]⟩ hpanel (hcontrols (Nat.pos_of_ne_zero hz))
    norm_num at h
    linarith

/-- The right factor is increasing up to its simple zero at the support endpoint. -/
private theorem right_factor_derivative_nonneg {x : ℝ} (hx : x ∈ Ico (6 : ℝ) 10) :
    0 ≤ 2 * deriv f x + (10 - x) * deriv (deriv f) x := by
  obtain ⟨i, hi, hpanel⟩ := exists_right_panel hx
  have hc := (all_right_panels ⟨i.val - 4800, by omega⟩).1
  rw [Nat.add_sub_cancel' hi] at hc
  have h := differential_nonneg_of_integer 0 (-2) 1 8000 i
    ⟨by linarith [hx.1], hx.2⟩ hpanel hc
  norm_num at h
  have he : (10 - x) * (2 * deriv f x + (10 - x) * deriv (deriv f) x) =
      -2 * (x - 10) * deriv f x + (x - 10) ^ 2 * deriv (deriv f) x := by cas
  have hn : 0 ≤ (10 - x) *
      (2 * deriv f x + (10 - x) * deriv (deriv f) x) := by rw [he]; linarith
  exact nonneg_of_mul_nonneg_right hn (sub_pos.mpr hx.2)

end DeGregorio.Profiles.NonlinearWeightBounds
end
end

/-!
# Differential form of the canonical logarithmic weight

These identities retain the cutoff derivative. The outer-region bounds
can therefore use the certified profile inequalities also at the cutoff joins.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open Set _root_.DeGregorio.LinearStability

local notation "f" => interpolatedProfile exactSlopes
local notation "H" => profileCombination 10 originCutoff rightCutoff f (deriv f)
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f (deriv f)
local notation "N" => Comparison.kernelNumerator
local notation "NX" => (fun x : ℝ ↦ -x + 3 * x ^ 3 / 250)

private theorem combination_derivative_identity (w p q χ χX x : ℝ) :
    χX * (w - (1 / 5 : ℝ) * x * p) +
        χ * (p - ((1 / 5 : ℝ) * p + (1 / 5 : ℝ) * x * q)) +
        (-χX * (w - (1 / 3 : ℝ) * (x - 10) * p) +
          (1 - χ) * (p - ((1 / 3 : ℝ) * p + (1 / 3 : ℝ) * (x - 10) * q))) =
      χX * ((w - x * p / 5) - (w - (x - 10) * p / 3)) +
        χ * (4 * p / 5 - x * q / 5) +
        (1 - χ) * (2 * p / 3 - (x - 10) * q / 3) := by cas

/-- The exact derivative of the canonical profile combination, including the cutoff term. -/
theorem deriv_profileCombination_eq {x : ℝ} (hx : x ∈ Ioo 0 10) :
    deriv H x =
      deriv originCutoff x * ((f x - x * deriv f x / 5) -
        (f x - (x - 10) * deriv f x / 3)) +
      originCutoff x * (4 * deriv f x / 5 - x * deriv (deriv f) x / 5) +
      (1 - originCutoff x) * (2 * deriv f x / 3 -
        (x - 10) * deriv (deriv f) x / 3) := by
  have hc := contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
    (Ioo_mem_nhds (by linarith [hx.1]) hx.2)
  have hf := (hc.differentiableAt two_ne_zero).hasDerivAt
  have hfX := ((hc.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have ho := ((contDiff_originCutoff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have hr : HasDerivAt rightCutoff (-deriv originCutoff x) x := by
    exact ho.const_sub 1
  have hd := (ho.mul (hf.sub (((hasDerivAt_id x).const_mul (1 / 5 : ℝ)).mul hfX))).add
    (hr.mul (hf.sub ((((hasDerivAt_id x).sub_const 10).const_mul (1 / 3 : ℝ)).mul hfX)))
  have he := hd.deriv
  change deriv H x = _ at he
  rw [he]
  simp only [mul_one, rightCutoff]
  exact combination_derivative_identity _ _ _ _ _ _

private theorem unscale_logarithm (x v vX w wX : ℝ) (hx : 0 < x) (hx10 : x < 10)
    (h : x * (10 - x) * vX / v =
      x * (10 - x) * NX x / N x - 3 * (10 - x) + 2 * x ^ 2 / (10 + x) -
        x * (10 - x) * wX / w) :
    vX / v = NX x / N x - 3 / x + 2 * x / (100 - x ^ 2) - wX / w := by
  have hx0 : x ≠ 0 := hx.ne'
  have hxR : 10 - x ≠ 0 := (sub_pos.mpr hx10).ne'
  have hxP : 10 + x ≠ 0 := ne_of_gt (by linarith)
  have hK : 100 - x ^ 2 ≠ 0 := by nlinarith
  cas using h

/-- The logarithmic derivative splits into the explicit rational kernel and profile factor. -/
theorem logDeriv_energyWeight_eq {x : ℝ} (hx : x ∈ Ioo 0 10) :
    deriv φ x / φ x = NX x / N x - 3 / x + 2 * x / (100 - x ^ 2) -
      deriv H x / H x := by
  exact unscale_logarithm _ _ _ _ _ hx.1 hx.2
    (scaled_logDeriv_energyWeight_exactSlopes hx)

private theorem kernel_origin_bounds {x : ℝ} (hx : x ∈ Ioc 0 4) :
    -3 ≤ x * NX x / N x - 3 + 2 * x ^ 2 / (100 - x ^ 2) ∧
      x * NX x / N x - 3 + 2 * x ^ 2 / (100 - x ^ 2) ≤ 0 := by
  have hx2 : x ^ 2 ≤ 16 := by nlinarith [hx.1, hx.2]
  have hN : 0 < N x := lt_of_lt_of_le (by norm_num) (Comparison.kernelNumerator_lowerBound x)
  have hV : 0 < 100 - x ^ 2 := by linarith
  have hNX : NX x ≤ 0 := by
    dsimp only
    nlinarith [mul_nonneg hx.1.le (show 0 ≤ 250 - 3 * x ^ 2 by linarith)]
  have hnum : 0 ≤ x * NX x * (100 - x ^ 2) + 2 * x ^ 2 * N x := by
    have he : x * NX x * (100 - x ^ 2) + 2 * x ^ 2 * N x =
        x ^ 2 * (100 + (3 / 500 : ℝ) * x ^ 2 * (200 - x ^ 2)) := by
      unfold Comparison.kernelNumerator
      cas
    rw [he]
    have : 0 ≤ 200 - x ^ 2 := by linarith
    positivity
  have hsum : 0 ≤ x * NX x / N x + 2 * x ^ 2 / (100 - x ^ 2) := by
    rw [div_add_div _ _ hN.ne' hV.ne']
    exact div_nonneg (by simpa only [mul_comm (N x)] using hnum) (mul_nonneg hN.le hV.le)
  have hfirst : x * NX x / N x ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hx.1.le hNX) hN.le
  have hsecond : 2 * x ^ 2 / (100 - x ^ 2) ≤ 1 := by
    apply (div_le_iff₀ hV).mpr
    nlinarith
  constructor <;> linarith

/-- For `x ∈ (0, 4]` the quotient `x H'(x) / H(x)` of the profile combination `H` lies in `[0, 1]`.
The cutoffs are constant on `(0, 4]`, so `5 H = 5 f - x f'` there. The proof combines this identity
and its derivative with the sign of `H` and the two sign facts `origin_factor_derivative_nonpos` and
`origin_factor_scaled_derivative_nonneg`. -/
private theorem origin_factor_log_bounds {x : ℝ} (hx : x ∈ Ioc 0 4) :
    0 ≤ x * deriv H x / H x ∧ x * deriv H x / H x ≤ 1 := by
  have hx10 : x ∈ Ioo 0 10 := ⟨hx.1, by linarith [hx.2]⟩
  have hH := profileCombination_exactSlopes_neg hx10
  have h₀ := origin_factor_derivative_nonpos hx
  have h₁ := origin_factor_scaled_derivative_nonneg hx
  have hv : 5 * H x = 5 * f x - x * deriv f x := by
    simp only [profileCombination, originProfileFactor, originCutoff_eq_one hx.2,
      rightCutoff_eq_zero hx.2, one_mul, zero_mul, add_zero]
    cas
  have hd : 5 * deriv H x = 4 * deriv f x - x * deriv (deriv f) x := by
    rw [deriv_profileCombination_eq hx10, deriv_originCutoff_eq_zero_of_le hx.2,
      originCutoff_eq_one hx.2]
    cas
  have hdx := congrArg (fun r : ℝ ↦ x * r) hd
  have hnonpos : x * deriv H x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hx.1.le (by linarith)
  refine ⟨div_nonneg_of_nonpos hnonpos hH.le, (div_le_iff_of_neg hH).mpr ?_⟩
  nlinarith

private theorem origin_log_identity (x a b : ℝ) (hx : 0 < x) :
    x * (a - 3 / x + 2 * x / (100 - x ^ 2) - b) =
      x * a - 3 + 2 * x ^ 2 / (100 - x ^ 2) - x * b := by
  have hx0 := hx.ne'
  cas

/-- The canonical vorticity weight has logarithmic bound four on the origin region. -/
theorem abs_logDeriv_energyWeight_origin_le_four {x : ℝ} (hx : x ∈ Ioc 0 4) :
    |x * deriv φ x / φ x| ≤ 4 := by
  have hk := kernel_origin_bounds hx
  have hp := origin_factor_log_bounds hx
  have he : x * deriv φ x / φ x =
      x * NX x / N x - 3 + 2 * x ^ 2 / (100 - x ^ 2) -
        x * deriv H x / H x := by
    rw [mul_div_assoc, logDeriv_energyWeight_eq ⟨hx.1, by linarith [hx.2]⟩]
    have hid := origin_log_identity x (NX x / N x) (deriv H x / H x) hx.1
    dsimp only at hid
    simpa only [mul_div_assoc] using hid
  rw [he, abs_le]
  constructor <;> linarith

end DeGregorio.Profiles.NonlinearWeightBounds
end
end

/-!
## Right-side differential controls for the spatial nonlinear margin

The shared integer data certify the profile's nonnegative derivative on `[5,10]`
and the right profile factor's logarithmic bound `6/5` on `[6,10]`. Every control
subtracts the full certified slope-error radius. Natural-number checks cover the
4000 closed panels; no new numerical profile approximation is stored.
-/

@[expose] public section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open CAS.Numerics

/-- Profile monotonicity and the sharper right factor inequality on one panel. -/
def RightSpatialPanelCheck (i : ℕ) : Prop :=
  (∀ k, 0 ≤ differentialLower 0 (-1) 0 8000 i k) ∧
    (4800 ≤ i → ∀ k, 0 ≤ differentialLower (-18) 16 (-5) 8000 i k)

instance (i : ℕ) : Decidable (RightSpatialPanelCheck i) := by
  unfold RightSpatialPanelCheck
  infer_instance

private theorem rightSpatialPanelCheck_of_pair {i : ℕ} (hi : i < 8000)
    (h : rightSpatialPanelPairCheck i = true) : RightSpatialPanelCheck i := by
  simp only [rightSpatialPanelPairCheck, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  refine ⟨lowerNonneg_spec hi h.1 rfl, fun h48 ↦ ?_⟩
  rcases h.2 with h' | h'
  · omega
  · exact lowerNonneg_spec hi h' rfl

/-- Every panel in the right half satisfies the spatial differential controls. -/
private theorem all_right_spatial_panels :
    ∀ i : Fin 4000, RightSpatialPanelCheck (4000 + i.val) := by
  intro i
  have hi := i.isLt
  apply rightSpatialPanelCheck_of_pair (by omega)
  rcases (by omega : i.val < 1000 ∨ (1000 ≤ i.val ∧ i.val < 2000) ∨
      (2000 ≤ i.val ∧ i.val < 3000) ∨ 3000 ≤ i.val) with h | h | h | h
  · exact natAll_range_spec right_spatial_panel_pairs_0 (by omega) (by omega)
  · exact natAll_range_spec right_spatial_panel_pairs_1 (by omega) (by omega)
  · exact natAll_range_spec right_spatial_panel_pairs_2 (by omega) (by omega)
  · exact natAll_range_spec right_spatial_panel_pairs_3 (by omega) (by omega)

end DeGregorio.Profiles.NonlinearWeightBounds
end

/-!
## Sharper right-side logarithmic bounds

The profile is increasing on the right half of its support. This preserves the
cancellation in the derivative weight and gives logarithmic bound `5/3` there.
The right profile factor has logarithmic bound `6/5`, certified from the spline data. The resulting
signed vorticity-weight bounds retain the endpoint
cancellation needed for the spatial nonlinear coefficient.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open Set CAS.Splines _root_.DeGregorio.LinearStability

local notation "f" => interpolatedProfile exactSlopes
local notation "H" => profileCombination 10 originCutoff rightCutoff f (deriv f)
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f (deriv f)
local notation "ψ" => derivativeEnergyWeight 10 f
local notation "N" => Comparison.kernelNumerator
local notation "NX" => (fun x : ℝ ↦ -x + 3 * x ^ 3 / 250)

private theorem exists_panel_ge {m : ℕ} (hm : m < 8000) {x : ℝ}
    (hx : x ∈ Ico ((m : ℝ) / 800) 10) :
    ∃ i : Fin 8000, m ≤ i.val ∧
      x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  by_cases he : x = (m : ℝ) / 800
  · subst x
    refine ⟨⟨m, hm⟩, le_rfl, ?_⟩
    simp only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  · have hx0 : 0 ≤ x := (by positivity : (0 : ℝ) ≤ m / 800).trans hx.1
    obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
      (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
        rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
        exact ⟨hx0, hx.2.le⟩)
    refine ⟨i, ?_, hi⟩
    have hr : x ≤ ((i.val : ℝ) + 1) / 800 := by
      simpa only [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
        Fin.val_succ, Nat.cast_add, Nat.cast_one] using hi.2
    have hstrict : (m : ℝ) / 800 < x := lt_of_le_of_ne hx.1 (Ne.symm he)
    have : (m : ℝ) < i.val + 1 := by linarith
    have : m < i.val + 1 := by exact_mod_cast this
    omega

/-- The canonical profile is increasing on the right half of the support. -/
private theorem deriv_exactSlopes_nonneg_right {x : ℝ} (hx : x ∈ Ico 5 10) :
    0 ≤ deriv f x := by
  obtain ⟨i, hi, hpanel⟩ := exists_panel_ge (m := 4000) (x := x)
    (by decide) (by norm_num; exact hx)
  have hc := (all_right_spatial_panels ⟨i.val - 4000, by omega⟩).1
  rw [Nat.add_sub_cancel' hi] at hc
  have h := differential_nonneg_of_integer 0 (-1) 0 8000 i
    ⟨by linarith [hx.1], hx.2⟩ hpanel hc
  norm_num at h
  have hprod : 0 ≤ (10 - x) * deriv f x := by nlinarith only [h]
  exact nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hx.2)

/-- The right factor satisfies the differential inequality for logarithmic bound `6/5`. -/
private theorem right_factor_differential_six_fifths {x : ℝ} (hx : x ∈ Ico 6 10) :
    18 * f x + 16 * (10 - x) * deriv f x +
      5 * (10 - x) ^ 2 * deriv (deriv f) x ≤ 0 := by
  obtain ⟨i, hi, hpanel⟩ := exists_panel_ge (m := 4800) (x := x)
    (by decide) (by norm_num; exact hx)
  have hc₀ := (all_right_spatial_panels ⟨i.val - 4000, by omega⟩).2
  simp only [Nat.add_sub_cancel' (show 4000 ≤ i.val by omega)] at hc₀
  have hc := hc₀ hi
  have h := differential_nonneg_of_integer (-18) 16 (-5) 8000 i
    ⟨by linarith [hx.1], hx.2⟩ hpanel hc
  norm_num at h
  nlinarith only [h]

/-- The right profile factor's scaled logarithmic derivative lies in `[0,6/5]`. -/
private theorem right_factor_log_bounds_six_fifths {x : ℝ} (hx : x ∈ Ico 6 10) :
    0 ≤ -((10 - x) * deriv H x / H x) ∧
      -((10 - x) * deriv H x / H x) ≤ (6 / 5 : ℝ) := by
  have hx10 : x ∈ Ioo 0 10 := ⟨by linarith [hx.1], hx.2⟩
  have hH := profileCombination_exactSlopes_neg hx10
  have h₀ := right_factor_derivative_nonneg hx
  have h₁ := right_factor_differential_six_fifths hx
  have hv : 3 * H x = 3 * f x - (x - 10) * deriv f x := by
    simp only [profileCombination, rightProfileFactor, originCutoff_eq_zero hx.1,
      rightCutoff_eq_one hx.1, one_mul, zero_mul, zero_add]
    cas
  have hd : 3 * deriv H x = 2 * deriv f x - (x - 10) * deriv (deriv f) x := by
    rw [deriv_profileCombination_eq hx10, deriv_originCutoff_eq_zero_of_ge hx.1,
      originCutoff_eq_zero hx.1]
    cas
  have hdx := congrArg (fun r : ℝ ↦ (10 - x) * r) hd
  have hnonneg : 0 ≤ (10 - x) * deriv H x :=
    mul_nonneg (sub_pos.mpr hx.2).le (by linarith)
  have hlo : -(6 / 5 : ℝ) ≤ (10 - x) * deriv H x / H x := by
    apply (le_div_iff_of_neg hH).mpr
    nlinarith only [h₁, hv, hdx]
  exact ⟨neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos hnonneg hH.le), by linarith⟩

private theorem right_psi_log_identity (x v vX : ℝ)
    (hx : 0 < x) (hx10 : x < 10) (hv : v ≠ 0) :
    (10 - x) * (vX / v ^ 2 * (1 / x - x / 10 ^ 2) +
        v⁻¹ * (1 / x ^ 2 + 1 / 10 ^ 2)) /
        (-v⁻¹ * (1 / x - x / 10 ^ 2)) =
      (10 - x) * vX / (-v) - (100 + x ^ 2) / (x * (10 + x)) := by
  have hx0 := hx.ne'
  have hxR := (sub_pos.mpr hx10).ne'
  have hxP : 10 + x ≠ 0 := ne_of_gt (by linarith)
  have hV : 100 - x ^ 2 ≠ 0 := by nlinarith
  cas

/-- Monotonicity retains the cancellation in the derivative weight on the right half. -/
theorem abs_logDeriv_derivativeEnergyWeight_right_le_five_thirds {x : ℝ}
    (hx : x ∈ Ico 5 10) :
    |(10 - x) * deriv ψ x / ψ x| ≤ (5 / 3 : ℝ) := by
  have hx10 : x ∈ Ioo 0 10 := ⟨by linarith [hx.1], hx.2⟩
  have hxpos := hx10.1
  have hf := interpolatedProfile_exactSlopes_neg hx10
  have hneg : 0 < -f x := neg_pos.mpr hf
  have hfx := deriv_exactSlopes_nonneg_right hx
  have hr := sub_pos.mpr hx.2
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
      rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
      exact ⟨hx10.1.le, hx.2.le⟩)
  have hp := min_mul_abs_profile_deriv_le_of_psiPanelCheck i hx10 hi (all_psi_panels i)
  rw [min_eq_right (by linarith [hx.1]), abs_of_nonneg hfx] at hp
  have hp0 : 0 ≤ (10 - x) * deriv f x / (-f x) := by positivity
  have hp1 : (10 - x) * deriv f x / (-f x) ≤ (4 / 3 : ℝ) :=
    (div_le_iff₀ (neg_pos.mpr hf)).mpr hp
  have hk0 : 0 ≤ (100 + x ^ 2) / (x * (10 + x)) := by positivity
  have hk1 : (100 + x ^ 2) / (x * (10 + x)) ≤ (5 / 3 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < x * (10 + x))).mpr
    nlinarith [hx.1]
  have he : (10 - x) * deriv ψ x / ψ x =
      (10 - x) * deriv f x / (-f x) - (100 + x ^ 2) / (x * (10 + x)) := by
    rw [deriv_derivativeEnergyWeight_exactSlopes hx10]
    exact right_psi_log_identity x (f x) (deriv f x) hxpos hx.2 hf.ne
  rw [he, abs_le]
  constructor <;> linarith only [hp0, hp1, hk0, hk1]

private def rightKernelLog (x : ℝ) : ℝ :=
  (10 - x) * NX x / N x - 3 * (10 - x) / x + 2 * x / (10 + x)

private theorem rightKernelLog_bounds {x : ℝ} (hx : x ∈ Ico 6 10) :
    -(3 / 2 : ℝ) ≤ rightKernelLog x ∧ rightKernelLog x ≤ 1 ∧
      (x ≤ 7 → rightKernelLog x ≤ 0) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hr : 0 ≤ 10 - x := (sub_pos.mpr hx.2).le
  have hr4 : 10 - x ≤ 4 := by linarith [hx.1]
  have hN := Comparison.kernelNumerator_lowerBound x
  have hN0 : 0 < N x := by linarith
  have hx6 : 0 ≤ x - 6 := sub_nonneg.mpr hx.1
  have hNXlo : -4 ≤ NX x := by
    have he : NX x + 4 =
        (3 * (x - 6) ^ 3 + 54 * (x - 6) ^ 2 + 74 * (x - 6) + 148) / 250 := by cas
    have : 0 ≤ NX x + 4 := by rw [he]; positivity
    linarith
  have hNXhi : NX x ≤ 2 := by
    have he : NX x - 2 = (x - 10) * (3 * x ^ 2 + 30 * x + 50) / 250 := by cas
    have : NX x - 2 ≤ 0 := by
      rw [he]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by positivity)) (by norm_num)
    linarith
  have hfirst : -(1 / 4 : ℝ) ≤ (10 - x) * NX x / N x := by
    apply (le_div_iff₀ hN0).mpr
    have := mul_le_mul_of_nonneg_left hNXlo hr
    linarith
  have hmid : 3 * (10 - x) / x ≤ 2 :=
    (div_le_iff₀ hx0).mpr (by linarith [hx.1])
  have hlast : (3 / 4 : ℝ) ≤ 2 * x / (10 + x) ∧ 2 * x / (10 + x) ≤ 1 := by
    constructor
    · exact (le_div_iff₀ (by positivity : 0 < 10 + x)).mpr (by linarith [hx.1])
    · exact (div_le_iff₀ (by positivity : 0 < 10 + x)).mpr (by linarith [hx.2])
  have hcancel : (10 - x) * NX x / N x ≤ 3 * (10 - x) / x := by
    have hnx : NX x / N x ≤ 3 / x := by
      apply (div_le_div_iff₀ hN0 hx0).mpr
      have := mul_le_mul_of_nonneg_right hNXhi hx0.le
      nlinarith [hx.2]
    calc
      _ ≤ (10 - x) * (3 / x) := by
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hnx hr
      _ = _ := by ring
  refine ⟨by dsimp [rightKernelLog]; linarith,
    by dsimp [rightKernelLog]; linarith, ?_⟩
  intro hx7
  have hNX0 : NX x ≤ 0 := by
    have hsq : 3 * x ^ 2 - 250 ≤ 0 := by nlinarith [hx.1]
    have hmul := mul_nonpos_of_nonneg_of_nonpos hx0.le hsq
    dsimp only at *
    nlinarith only [hmul]
  have hterm : (10 - x) * NX x / N x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr hNX0) hN0.le
  have htail : 2 * x / (10 + x) ≤ 3 * (10 - x) / x := by
    apply (div_le_div_iff₀ (by positivity : 0 < 10 + x) hx0).mpr
    nlinarith [hx.1]
  dsimp [rightKernelLog]
  linarith

private theorem right_logDeriv_identity {x : ℝ} (hx : x ∈ Ico 6 10) :
    (10 - x) * deriv φ x / φ x = rightKernelLog x -
      (10 - x) * deriv H x / H x := by
  rw [mul_div_assoc, logDeriv_energyWeight_eq ⟨by linarith [hx.1], hx.2⟩]
  have hx0 : x ≠ 0 := ne_of_gt (by linarith [hx.1])
  have hxR := (sub_pos.mpr hx.2).ne'
  have hxP : 10 + x ≠ 0 := ne_of_gt (by linarith [hx.1])
  simp only [rightKernelLog, mul_div_assoc]
  generalize NX x / N x = a, deriv H x / H x = b
  have hV : 100 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  cas

/-- Signed right-side vorticity-weight bounds preserve the transport cancellation. -/
theorem logDeriv_energyWeight_right_bounds {x : ℝ} (hx : x ∈ Ico 6 10) :
    -(3 / 2 : ℝ) ≤ (10 - x) * deriv φ x / φ x ∧
      (10 - x) * deriv φ x / φ x ≤ (11 / 5 : ℝ) := by
  have hk := rightKernelLog_bounds hx
  have hp := right_factor_log_bounds_six_fifths hx
  rw [right_logDeriv_identity hx]
  constructor <;> linarith only [hk.1, hk.2.1, hp.1, hp.2]

/-- Before `x = 7`, the kernel contribution is nonpositive. -/
theorem logDeriv_energyWeight_right_le_six_fifths {x : ℝ}
    (hx : x ∈ Ico 6 10) (hx7 : x ≤ 7) :
    (10 - x) * deriv φ x / φ x ≤ (6 / 5 : ℝ) := by
  rw [right_logDeriv_identity hx]
  have hk := (rightKernelLog_bounds hx).2.2 hx7
  have hp := (right_factor_log_bounds_six_fifths hx).2
  linarith only [hk, hp]

end DeGregorio.Profiles.NonlinearWeightBounds
end
end

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open Set _root_.DeGregorio.LinearStability

local notation "f" => interpolatedProfile exactSlopes
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f (deriv f)

/-- The canonical vorticity weight has logarithmic bound four on the right region. -/
theorem abs_logDeriv_energyWeight_right_le_four {x : ℝ} (hx : x ∈ Ico 6 10) :
    |(10 - x) * deriv φ x / φ x| ≤ 4 := by
  have h := logDeriv_energyWeight_right_bounds hx
  rw [abs_le]
  constructor <;> linarith only [h.1, h.2]

end DeGregorio.Profiles.NonlinearWeightBounds
end
end

/-!
## Joining the outer estimates to the cutoff transition

The estimates on the origin and right regions cover the two cutoff plateaus.
The middle region keeps the cutoff derivative, and the bound on the whole
support is concluded in `DeGregorio.Profiles.NonlinearWeightBounds.Transition`.
-/

/-!
# Weight bounds through the cutoff transition

Integer Bernstein controls enclose the profile and its first two jets on
the transition panels. The interval checks bound the logarithmic margin at
the cutoff rectangle’s corners; the analytic transfer gives the bound
throughout the transition region.
-/

/-!
## Interval enclosures for the transition region

The coordinate is `X = 800 x`. The three profile jets are scaled as
`P = 2400 D f`, `Q = 3 D f'`, and `R = (3 D / 800) f''`, where `D` is the
common denominator of the nodal data. Their Bernstein controls therefore have
integer endpoints, including the certified slope uncertainty.
-/

@[expose] public section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open GlobalReplay CAS.Continuum

/-- The interval between two integer endpoints, independent of their order. -/
def integerHull (a b : ℤ) : RationalInterval :=
  (RationalInterval.const a).hull (RationalInterval.const b)

/-- Enclosure of the scaled value from its four cubic Bernstein controls. -/
def transitionValueRange (i : ℕ) : RationalInterval :=
  let a := 2400 * valueInteger i
  let b := 2400 * valueInteger (i + 1)
  let da := slopeInteger i
  let db := slopeInteger (i + 1)
  (integerHull a b).hull
    ((integerHull (a + da - residualBudget) (a + da + residualBudget)).hull
      (integerHull (b - db - residualBudget) (b - db + residualBudget)))

/-- Enclosure of the scaled first derivative from its quadratic Bernstein controls. -/
def transitionFirstRange (i : ℕ) : RationalInterval :=
  let da := 3 * slopeInteger i
  let db := 3 * slopeInteger (i + 1)
  let mid := 7200 * (valueInteger (i + 1) - valueInteger i) - da - db
  ((integerHull (da - 3 * residualBudget) (da + 3 * residualBudget)).hull
    (integerHull (db - 3 * residualBudget) (db + 3 * residualBudget))).hull
      (integerHull (mid - 6 * residualBudget) (mid + 6 * residualBudget))

/-- Enclosure of the scaled second derivative from its affine endpoint values. -/
def transitionSecondRange (i : ℕ) : RationalInterval :=
  let Δ := 14400 * (valueInteger (i + 1) - valueInteger i)
  let da := slopeInteger i
  let db := slopeInteger (i + 1)
  (integerHull (Δ - 12 * da - 6 * db - 18 * residualBudget)
      (Δ - 12 * da - 6 * db + 18 * residualBudget)).hull
    (integerHull (-Δ + 6 * da + 12 * db - 18 * residualBudget)
      (-Δ + 6 * da + 12 * db + 18 * residualBudget))

end DeGregorio.Profiles.NonlinearWeightBounds
end

/-!
## Canonical profile jets in the transition intervals

The interval replay encloses Bernstein controls, with the slope residual included.
The normalized positive basis theorem then encloses each whole closed panel.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open CAS.Splines GlobalReplay Set Polynomial CAS.Continuum

private theorem integerHull_mem_of_le (a b : ℤ) {x : ℝ}
    (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) : (integerHull a b).MemReal x := by
  simp only [integerHull, RationalInterval.MemReal, RationalInterval.hull_lo,
    RationalInterval.hull_hi, RationalInterval.const_lo, RationalInterval.const_hi,
      Rat.cast_min, Rat.cast_max, Rat.cast_intCast]
  exact ⟨(min_le_left _ _).trans ha, hb.trans (le_max_right _ _)⟩

private theorem integerHull_mem_left (a b : ℤ) : (integerHull a b).MemReal (a : ℝ) := by
  exact RationalInterval.memReal_hull_left (by simpa using RationalInterval.memReal_const (a : ℚ))

private theorem integerHull_mem_right (a b : ℤ) : (integerHull a b).MemReal (b : ℝ) := by
  exact RationalInterval.memReal_hull_right (by simpa using RationalInterval.memReal_const (b : ℚ))

private theorem bernstein_memReal {I : RationalInterval} (n : ℕ) {z : ℝ}
    (hz : z ∈ Icc 0 1) (c : Fin (n + 1) → ℝ) (hc : ∀ i, I.MemReal (c i)) :
    I.MemReal (∑ i, c i * (bernsteinPolynomial ℝ n i).eval z) := by
  have h := (clampedSinglePanelNormalizedBasis 0 1 n (by norm_num)).expansion_mem_Icc
    (fun i ↦ (hc i).1) (fun i ↦ (hc i).2) hz
  simpa [NormalizedPositiveBasis.expansion, clampedSinglePanelNormalizedBasis,
    clampedSinglePanelBSpline, panelCoordinate, hz, RationalInterval.MemReal] using h

private theorem quadratic_bernstein_sum (a b c z : ℝ) :
    a * (1 - z) ^ 2 + 2 * b * z * (1 - z) + c * z ^ 2 =
      ∑ i : Fin 3, ![a, b, c] i * (bernsteinPolynomial ℝ 2 i).eval z := by
  rw [Fin.sum_univ_three]
  change _ = a * (bernsteinPolynomial ℝ 2 0).eval z +
    b * (bernsteinPolynomial ℝ 2 1).eval z + c * (bernsteinPolynomial ℝ 2 2).eval z
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X,
    eval_sub, eval_one]
  norm_num
  cas

private theorem affine_bernstein_sum (a b z : ℝ) :
    a * (1 - z) + b * z =
      ∑ i : Fin 2, ![a, b] i * (bernsteinPolynomial ℝ 1 i).eval z := by
  rw [Fin.sum_univ_two]
  change _ = a * (bernsteinPolynomial ℝ 1 0).eval z +
    b * (bernsteinPolynomial ℝ 1 1).eval z
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X,
    eval_sub, eval_one]
  norm_num

/-- The slope-error intervals enclose all four scaled value controls. -/
private theorem transitionValueRange_mem (i : ℕ) {da db z : ℝ}
    (ha : |da - slopeInteger i| ≤ residualBudget)
    (hb : |db - slopeInteger (i + 1)| ≤ residualBudget) (hz : z ∈ Icc 0 1) :
    (transitionValueRange i).MemReal
      (hermiteValue 1 (2400 * valueInteger i) (2400 * valueInteger (i + 1))
        (3 * da) (3 * db) z) := by
  have h₀ : (transitionValueRange i).MemReal (2400 * (valueInteger i : ℝ)) := by
    simpa only [transitionValueRange, Int.cast_mul, Int.cast_ofNat] using
      RationalInterval.memReal_hull_left
        (integerHull_mem_left (2400 * valueInteger i) (2400 * valueInteger (i + 1)))
  have h₃ : (transitionValueRange i).MemReal (2400 * (valueInteger (i + 1) : ℝ)) := by
    simpa only [transitionValueRange, Int.cast_mul, Int.cast_ofNat] using
      RationalInterval.memReal_hull_left
        (integerHull_mem_right (2400 * valueInteger i) (2400 * valueInteger (i + 1)))
  have h₁ : (transitionValueRange i).MemReal (2400 * (valueInteger i : ℝ) + da) := by
    apply RationalInterval.memReal_hull_right
    apply RationalInterval.memReal_hull_left
    apply integerHull_mem_of_le
    · push_cast
      linarith [(abs_le.mp ha).1]
    · push_cast
      linarith [(abs_le.mp ha).2]
  have h₂ : (transitionValueRange i).MemReal (2400 * (valueInteger (i + 1) : ℝ) - db) := by
    apply RationalInterval.memReal_hull_right
    apply RationalInterval.memReal_hull_right
    apply integerHull_mem_of_le
    · push_cast
      linarith [(abs_le.mp hb).2]
    · push_cast
      linarith [(abs_le.mp hb).1]
  have h := bernstein_memReal 3 hz
    ![2400 * (valueInteger i : ℝ), 2400 * (valueInteger i : ℝ) + da,
      2400 * (valueInteger (i + 1) : ℝ) - db, 2400 * (valueInteger (i + 1) : ℝ)]
    (by
      intro k
      fin_cases k
      · exact h₀
      · exact h₁
      · exact h₂
      · exact h₃)
  rw [hermiteValue_eq_bernstein]
  simpa [Fin.sum_univ_succ, add_assoc] using h

/-- The three scaled first-derivative controls include both slope uncertainties. -/
private theorem transitionFirstRange_mem (i : ℕ) {da db z : ℝ}
    (ha : |da - slopeInteger i| ≤ residualBudget)
    (hb : |db - slopeInteger (i + 1)| ≤ residualBudget) (hz : z ∈ Icc 0 1) :
    (transitionFirstRange i).MemReal
      (3 * da * (1 - z) ^ 2 +
        2 * (7200 * ((valueInteger (i + 1) : ℝ) - valueInteger i) - 3 * da - 3 * db) *
          z * (1 - z) + 3 * db * z ^ 2) := by
  have h₀ : (transitionFirstRange i).MemReal (3 * da) := by
    apply RationalInterval.memReal_hull_left
    apply RationalInterval.memReal_hull_left
    apply integerHull_mem_of_le
    · push_cast
      linarith [(abs_le.mp ha).1]
    · push_cast
      linarith [(abs_le.mp ha).2]
  have h₂ : (transitionFirstRange i).MemReal (3 * db) := by
    apply RationalInterval.memReal_hull_left
    apply RationalInterval.memReal_hull_right
    apply integerHull_mem_of_le
    · push_cast
      linarith [(abs_le.mp hb).1]
    · push_cast
      linarith [(abs_le.mp hb).2]
  have h₁ : (transitionFirstRange i).MemReal
      (7200 * ((valueInteger (i + 1) : ℝ) - valueInteger i) - 3 * da - 3 * db) := by
    apply RationalInterval.memReal_hull_right
    apply integerHull_mem_of_le
    · push_cast
      linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]
    · push_cast
      linarith [(abs_le.mp ha).1, (abs_le.mp hb).1]
  have h := bernstein_memReal 2 hz
    ![3 * da, 7200 * ((valueInteger (i + 1) : ℝ) - valueInteger i) - 3 * da - 3 * db,
      3 * db] (by intro k; fin_cases k <;> assumption)
  rwa [← quadratic_bernstein_sum] at h

/-- The two scaled curvature controls include both slope uncertainties. -/
private theorem transitionSecondRange_mem (i : ℕ) {da db z : ℝ}
    (ha : |da - slopeInteger i| ≤ residualBudget)
    (hb : |db - slopeInteger (i + 1)| ≤ residualBudget) (hz : z ∈ Icc 0 1) :
    (transitionSecondRange i).MemReal
      ((14400 * ((valueInteger (i + 1) : ℝ) - valueInteger i) - 12 * da - 6 * db) *
        (1 - z) +
        (-14400 * ((valueInteger (i + 1) : ℝ) - valueInteger i) + 6 * da + 12 * db) *
          z) := by
  have h₀ : (transitionSecondRange i).MemReal
      (14400 * ((valueInteger (i + 1) : ℝ) - valueInteger i) - 12 * da - 6 * db) := by
    apply RationalInterval.memReal_hull_left
    apply integerHull_mem_of_le
    · push_cast
      linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]
    · push_cast
      linarith [(abs_le.mp ha).1, (abs_le.mp hb).1]
  have h₁ : (transitionSecondRange i).MemReal
      (-14400 * ((valueInteger (i + 1) : ℝ) - valueInteger i) + 6 * da + 12 * db) := by
    apply RationalInterval.memReal_hull_right
    apply integerHull_mem_of_le
    · push_cast
      linarith [(abs_le.mp ha).1, (abs_le.mp hb).1]
    · push_cast
      linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]
  have h := bernstein_memReal 1 hz
    ![14400 * ((valueInteger (i + 1) : ℝ) - valueInteger i) - 12 * da - 6 * db,
      -14400 * ((valueInteger (i + 1) : ℝ) - valueInteger i) + 6 * da + 12 * db]
    (by intro k; fin_cases k <;> assumption)
  rwa [← affine_bernstein_sum] at h

/-- The interval enclosures contain the canonical value and its first two derivatives
throughout a closed panel, including the knots. -/
theorem transitionRanges_mem_actual (i : Fin 8000) {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (integerHull i.val (i.val + 1)).MemReal (800 * x) ∧
      (transitionValueRange i.val).MemReal
        (2400 * denominator * interpolatedProfile exactSlopes x) ∧
      (transitionFirstRange i.val).MemReal
        (3 * denominator * deriv (interpolatedProfile exactSlopes) x) ∧
      (transitionSecondRange i.val).MemReal
        (3 * denominator / 800 * deriv (deriv (interpolatedProfile exactSlopes)) x) := by
  let z := (x - referenceMesh.panelLeft i) / (1 / 800)
  have hz : z ∈ Icc (0 : ℝ) 1 := by
    dsimp [z]
    constructor
    · exact div_nonneg (sub_nonneg.mpr hpanel.1) (by norm_num)
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 800)]
      linarith [referenceMesh_panel_width i, hpanel.2]
  have hxz : x = referenceMesh.panelLeft i + (1 / 800) * z := by dsimp [z]; cas
  have hx' : x ∈ Ioo 0 (referenceMesh.knot (Fin.last 8000)) := by
    simpa only [referenceMesh_endpoints.2] using hx
  have hvalue := transitionValueRange_mem i.val
    (abs_scaled_exactSlope_sub_le i.castSucc) (abs_scaled_exactSlope_sub_le i.succ) hz
  have hfirst := transitionFirstRange_mem i.val
    (abs_scaled_exactSlope_sub_le i.castSucc) (abs_scaled_exactSlope_sub_le i.succ) hz
  have hsecond := transitionSecondRange_mem i.val
    (abs_scaled_exactSlope_sub_le i.castSucc) (abs_scaled_exactSlope_sub_le i.succ) hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply integerHull_mem_of_le
    · simp only [Int.cast_natCast]
      have hleft := hpanel.1
      change (i.val : ℝ) / 800 ≤ x at hleft
      linarith
    · push_cast
      have hright := hpanel.2
      change x ≤ ((i.val + 1 : ℕ) : ℝ) / 800 at hright
      push_cast at hright
      linarith
  · convert hvalue using 1
    unfold interpolatedProfile
    rw [(referenceInput exactSlopes).compactOddProfile_eq_piece referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1 i hpanel]
    simp only [HermiteData.polynomialData, hermitePolynomial_eval,
      referenceMesh_panel_width, referenceInput, all_values_eq]
    change 2400 * (denominator : ℝ) *
        hermiteValue (1 / 800) ((valueInteger i.val : ℝ) / denominator)
          ((valueInteger (i.val + 1) : ℝ) / denominator)
          (exactSlopes i.castSucc) (exactSlopes i.succ) z = _
    unfold hermiteValue denominator
    cas
  · convert hfirst using 1
    unfold interpolatedProfile
    rw [(referenceInput exactSlopes).deriv_compactOddProfile_eq_panel referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1 i hx' hpanel]
    simp only [HermiteData.polynomialData, referenceMesh_panel_width]
    rw [hxz, hermitePolynomial_first_bernstein _ _ _ _ _ _ _ (by norm_num)]
    simp only [referenceInput, all_values_eq]
    change 3 * (denominator : ℝ) *
        (exactSlopes i.castSucc * (1 - z) ^ 2 +
          2 * (3 * (((valueInteger (i.val + 1) : ℝ) / denominator) -
            (valueInteger i.val : ℝ) / denominator) / (1 / 800) -
              exactSlopes i.castSucc - exactSlopes i.succ) * z * (1 - z) +
          exactSlopes i.succ * z ^ 2) = _
    unfold denominator
    cas
  · convert hsecond using 1
    unfold interpolatedProfile
    rw [(referenceInput exactSlopes).deriv_deriv_compactOddProfile_eq_piece referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
      c2SlopeEquations_exactSlopes i hx' hpanel]
    simp only [HermiteData.polynomialData, referenceMesh_panel_width]
    have hjet := hermitePolynomial_second_affine (referenceMesh.panelLeft i) (1 / 800)
      ((referenceInput exactSlopes).value i.castSucc) ((referenceInput exactSlopes).value i.succ)
      ((referenceInput exactSlopes).slope i.castSucc) ((referenceInput exactSlopes).slope i.succ) z
      (by norm_num)
    simp only [polynomialJet_succ, polynomialJet_zero] at hjet
    rw [hxz, hjet]
    simp only [referenceInput, all_values_eq]
    change (3 * (denominator : ℝ) / 800) *
        ((6 * (((valueInteger (i.val + 1) : ℝ) / denominator) -
            (valueInteger i.val : ℝ) / denominator) / (1 / 800) ^ 2 -
          (4 * exactSlopes i.castSucc + 2 * exactSlopes i.succ) / (1 / 800)) * (1 - z) +
        (-6 * (((valueInteger (i.val + 1) : ℝ) / denominator) -
            (valueInteger i.val : ℝ) / denominator) / (1 / 800) ^ 2 +
          (2 * exactSlopes i.castSucc + 4 * exactSlopes i.succ) / (1 / 800)) * z) = _
    unfold denominator
    cas

end DeGregorio.Profiles.NonlinearWeightBounds
end
end
