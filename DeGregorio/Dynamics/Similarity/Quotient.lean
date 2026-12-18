/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Similarity.Trajectory

/-!
# No blowup at a fixed point (Remarks 1.3 and 1.4)

By Remark 1.3 of Chen, Hou and Huang, the solution of their Theorem 1 satisfies
`sup_{t ∈ [0, T)} ‖ω(·, t) / x‖_∞ < ∞`, "which can be seen from the special scaling
exponent `γ = -1` and the proof of Theorem 1". Remark 1.4 draws the consequence that `ω`
cannot blow up at any finite `x`. We make both ingredients explicit.

* The proof of Theorem 1 traps the paper energy of `v = g(·, s) - f₀` below `E_*²` at every
  `s ≥ 0`. Since `ψ ≳ x⁻²` near the origin and `v(0) = 0`, the weighted Sobolev estimate gives
  `|v(y)| ≤ √(5000/291 · y³) E_*` on `(0, 10)`. With `f₀` Lipschitz, `f₀(0) = 0`, oddness and
  support in `[-10, 10]`, the rescaled slices obey `|g(y, s)| ≤ M |y|` uniformly in `s`.
* `ω(x, t) / x = (A L)⁻¹ g(x / L, τ) / (x / L)`, and equal rates with unit initial scales give
  `A L = 1`: this is where `γ = -1` enters.

Hence `|ω(x, t)| ≤ M |x|` on `ℝ × [0, T)`. The same bounds with the Taylor estimate
`|f₀(y) - s₀ y| ≤ C y²` give `|g(y, s) - s₀ y| ≤ C (|y|^{3/2} + y²)` near the origin. Since
`ω(x, t) = A⁻¹ g(A x, τ)` with `A = C_ω(τ(t)) → 0`, the physical vorticity converges to the
line `s₀ x` uniformly on every bounded interval (cf. Remark 1.4).

## Main results

* `LocalInitialization.exists_abs_physical_vorticity_div_le`: Remark 1.3.
* `LocalInitialization.exists_abs_physical_vorticity_le_of_mem_Icc`: Remark 1.4.
* `LocalInitialization.tendstoUniformlyOn_physical_vorticity`: `ω(x, t) → s₀ x` uniformly on
  bounded intervals as `t → T⁻`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Theorem 1 and Remarks 1.3 and 1.4.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open _root_.DeGregorio _root_.DeGregorio.LinearStability

namespace DeGregorio.Dynamics

open DynamicRescalingData Profiles Stability Certificates EvolvedSpatial

local notation "f₀" => interpolatedProfile exactSlopes
local notation "s₀" => exactSlopes 0

/-- The second-order quotient `(f₀ - s₀ x)² / x⁴` of the reference is bounded on `(0, 10)`. -/
theorem exists_sq_sub_slope_mul_div_le :
    ∃ B, ∀ x ∈ Ioo (0 : ℝ) 10, (f₀ x - s₀ * x) ^ 2 / x ^ 4 ≤ B := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  have hf2 : ContDiffAt ℝ 2 f₀ 0 :=
    contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
      (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hv2 : ContDiffAt ℝ 2 (fun x ↦ f₀ x - s₀ * x) 0 :=
    hf2.sub (contDiffAt_const.mul contDiffAt_id)
  have hv0 : f₀ 0 - s₀ * 0 = 0 := by
    rw [(odd_interpolatedProfile exactSlopes).map_zero, mul_zero, sub_zero]
  have hdv0 : deriv (fun x ↦ f₀ x - s₀ * x) 0 = 0 := by
    have h : HasDerivAt (fun x ↦ f₀ x - s₀ * x) (s₀ - s₀ * 1) 0 :=
      hasDerivAt_interpolatedProfile_exactSlopes_zero.sub ((hasDerivAt_id (0 : ℝ)).const_mul s₀)
    rw [h.deriv, mul_one, sub_self]
  obtain ⟨C, δ, -, hδ, hbound⟩ := PDE.Analysis.Calculus.exists_norm_le_mul_sq_of_contDiffAt
    hv2 hv0 hdv0
  refine ⟨max (C ^ 2) ((10 * (K + |s₀|)) ^ 2 / δ ^ 4), fun x hx ↦ ?_⟩
  rcases lt_or_ge x δ with hxδ | hxδ
  · have h := hbound x (by rw [abs_of_pos hx.1]; exact hxδ)
    rw [Real.norm_eq_abs] at h
    refine le_max_of_le_left ?_
    have hx0 := hx.1
    rw [div_le_iff₀ (by positivity)]
    calc
      (f₀ x - s₀ * x) ^ 2 = |f₀ x - s₀ * x| ^ 2 := (sq_abs _).symm
      _ ≤ (C * x ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = C ^ 2 * x ^ 4 := by ring
  · refine le_max_of_le_right ?_
    have hf : |f₀ x| ≤ K * x := by
      have h := hK.dist_le_mul x 0
      rwa [(odd_interpolatedProfile exactSlopes).map_zero, Real.dist_eq, Real.dist_eq, sub_zero,
        sub_zero, abs_of_pos hx.1] at h
    have hnum : (f₀ x - s₀ * x) ^ 2 ≤ (10 * (K + |s₀|)) ^ 2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      calc
        |f₀ x - s₀ * x| ≤ |f₀ x| + |s₀ * x| := abs_sub _ _
        _ ≤ K * x + |s₀| * x := add_le_add hf (by rw [abs_mul, abs_of_pos hx.1])
        _ ≤ 10 * (K + |s₀|) := by
          have := mul_le_mul_of_nonneg_left hx.2.le (add_nonneg K.coe_nonneg (abs_nonneg s₀))
          linarith
    calc
      (f₀ x - s₀ * x) ^ 2 / x ^ 4 ≤ (10 * (K + |s₀|)) ^ 2 / x ^ 4 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (10 * (K + |s₀|)) ^ 2 / δ ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hδ.le hxδ 4)

variable (p : LocalInitialization (energyThreshold ^ 2)) (g : GlobalNormalizedH2Trajectory p.datum)

/-- The trapped energy controls the perturbation near the origin: on `(0, 10)`,
`|g(y, s) - f₀(y)| ≤ √(5000/291 · y³) E_*` at every forward time. -/
theorem LocalInitialization.abs_vorticity_sub_le {s : ℝ} (hs : 0 ≤ s) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 10) :
    |g.fields.vorticity y s - f₀ y| ≤ √((5000 / 291) * y ^ 3) * energyThreshold := by
  have hweak := TimeDerivative.Coercivity.weak_derivative_sub_canonical
    (g.contDiff_one_vorticity hs) (g.hasCompactSupport_vorticity hs)
  have hcont : Continuous fun x ↦ g.fields.vorticity x s - f₀ x :=
    (g.contDiff_one_vorticity hs).continuous.sub
      (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous
  have hspatial := p.global_weightedEnergyIntegrable g hs
  have hint : IntegrableOn (fun x ↦ deriv (fun x ↦ g.fields.vorticity x s - f₀ x) x ^ 2 *
      (derivativeEnergyWeight 10 f₀ x / 50)) (Ioo 0 10) :=
    (hspatial.derivative.div_const 50).congr (ae_of_all _ fun x ↦ by ring)
  have h := abs_sub_zero_le_exactSlopes_derivative_energy_cubic hweak hcont hy hint
  have hv0 : g.fields.vorticity 0 s - f₀ 0 = 0 := by
    have h1 : g.fields.vorticity 0 s = 0 := (g.odd_vorticity hs).map_zero
    rw [h1, (odd_interpolatedProfile exactSlopes).map_zero, sub_zero]
  rw [hv0, sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have henergy := p.energy_le g hs
  rw [TimeDerivative.Coercivity.weightedEnergySquared_eq_weak_energies] at henergy
  have hφ : 0 ≤ ∫ x in Ioo 0 10,
      (g.fields.vorticity x s - f₀ x) ^ 2 * TimeDerivative.Coercivity.weight x :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      mul_nonneg (sq_nonneg _) (TimeDerivative.Coercivity.weight_pos hx).le
  have hσ : (∫ x in Ioo 0 10, deriv (fun x ↦ g.fields.vorticity x s - f₀ x) x ^ 2 *
      (fun x ↦ derivativeEnergyWeight 10 f₀ x / 50) x) =
      ∫ x in Ioo 0 10, deriv (fun x ↦ g.fields.vorticity x s - f₀ x) x ^ 2 *
        TimeDerivative.Coercivity.derivativeWeight x :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [TimeDerivative.Coercivity.derivativeWeight_eq]
      ring)
  have hE : 0 ≤ energyThreshold := by norm_num [energyThreshold]
  rw [hσ]
  calc
    _ ≤ √(energyThreshold ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = energyThreshold := Real.sqrt_sq hE

/-- The rescaled slices are bounded by a fixed multiple of `|y|`, uniformly in forward time. -/
private theorem LocalInitialization.exists_abs_vorticity_le :
    ∃ M, 0 ≤ M ∧ ∀ s, 0 ≤ s → ∀ y, |g.fields.vorticity y s| ≤ M * |y| := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  set M : ℝ := K + √((5000 / 291) * 10) * energyThreshold with hM
  have hE : 0 ≤ energyThreshold := by norm_num [energyThreshold]
  have hM0 : 0 ≤ M := add_nonneg K.val_nonneg (mul_nonneg (Real.sqrt_nonneg _) hE)
  have hpos : ∀ s, 0 ≤ s → ∀ y, 0 < y → |g.fields.vorticity y s| ≤ M * y := by
    intro s hs y hy
    rcases lt_or_ge y 10 with hy10 | hy10
    · have hf : |f₀ y| ≤ K * y := by
        have h := hK.dist_le_mul y 0
        rwa [(odd_interpolatedProfile exactSlopes).map_zero, Real.dist_eq, Real.dist_eq, sub_zero,
          sub_zero, abs_of_pos hy] at h
      have hroot : √((5000 / 291) * y ^ 3) ≤ √((5000 / 291) * 10) * y := by
        rw [show (5000 / 291 : ℝ) * y ^ 3 = (5000 / 291) * y * y ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hy.le]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) hy.le
      have hv := p.abs_vorticity_sub_le g hs ⟨hy, hy10⟩
      calc
        |g.fields.vorticity y s| ≤ |f₀ y| + |g.fields.vorticity y s - f₀ y| := by
          have := abs_sub_abs_le_abs_sub (g.fields.vorticity y s) (f₀ y)
          linarith
        _ ≤ K * y + √((5000 / 291) * 10) * y * energyThreshold :=
          add_le_add hf ((hv.trans (mul_le_mul_of_nonneg_right hroot hE)))
        _ = M * y := by ring
    · rw [g.vorticity_eq_zero hs fun h ↦ (not_lt.mpr hy10) h.2, abs_zero]
      exact mul_nonneg hM0 hy.le
  refine ⟨M, hM0, fun s hs y ↦ ?_⟩
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have h := hpos s hs (-y) (neg_pos.mpr hy)
    have hodd : g.fields.vorticity (-y) s = -g.fields.vorticity y s := (g.odd_vorticity hs) y
    rwa [hodd, abs_neg, ← abs_of_neg hy] at h
  · have h0 : g.fields.vorticity 0 s = 0 := (g.odd_vorticity hs).map_zero
    simp [h0]
  · rw [abs_of_pos hy]
    exact hpos s hs y hy

/-- Near the origin the rescaled slices are close to the line `s₀ y`, uniformly in forward
time: `|g(y, s) - s₀ y| ≤ C (|y|^{3/2} + y²)` for `|y| < 10`. -/
private theorem LocalInitialization.exists_abs_vorticity_sub_slope_le :
    ∃ C, 0 ≤ C ∧ ∀ s, 0 ≤ s → ∀ y, |y| < 10 →
      |g.fields.vorticity y s - s₀ * y| ≤ C * (|y| * √|y| + y ^ 2) := by
  obtain ⟨B, hB⟩ := exists_sq_sub_slope_mul_div_le
  have hE : 0 ≤ energyThreshold := by norm_num [energyThreshold]
  set C : ℝ := max (√(5000 / 291) * energyThreshold) √B with hC
  have hC0 : 0 ≤ C := le_max_of_le_right (Real.sqrt_nonneg _)
  have hpos : ∀ s, 0 ≤ s → ∀ y, 0 < y → y < 10 →
      |g.fields.vorticity y s - s₀ * y| ≤ C * (y * √y + y ^ 2) := by
    intro s hs y hy hy10
    have h1 := p.abs_vorticity_sub_le g hs ⟨hy, hy10⟩
    rw [show (5000 / 291 : ℝ) * y ^ 3 = 5000 / 291 * (y ^ 2 * y) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity), Real.sqrt_sq hy.le] at h1
    have h2 : |f₀ y - s₀ * y| ≤ √B * y ^ 2 := by
      have hb := hB y ⟨hy, hy10⟩
      have hy4 : 0 < y ^ 4 := by positivity
      rw [div_le_iff₀ hy4] at hb
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ y ^ 2),
        ← Real.sqrt_mul (le_trans (div_nonneg (sq_nonneg _) hy4.le) (hB y ⟨hy, hy10⟩))]
      exact Real.sqrt_le_sqrt (by nlinarith)
    calc
      |g.fields.vorticity y s - s₀ * y| ≤
          |g.fields.vorticity y s - f₀ y| + |f₀ y - s₀ * y| := abs_sub_le _ _ _
      _ ≤ √(5000 / 291) * (y * √y) * energyThreshold + √B * y ^ 2 := add_le_add h1 h2
      _ ≤ C * (y * √y) + C * y ^ 2 := by
        have hy1 : 0 ≤ y * √y := mul_nonneg hy.le (Real.sqrt_nonneg _)
        have h3 : √(5000 / 291) * (y * √y) * energyThreshold ≤ C * (y * √y) := by
          rw [mul_comm (√(5000 / 291)) (y * √y), mul_assoc, mul_comm (y * √y)]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hy1
        have h4 : √B * y ^ 2 ≤ C * y ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
        linarith
      _ = C * (y * √y + y ^ 2) := by ring
  refine ⟨C, hC0, fun s hs y hy ↦ ?_⟩
  rcases lt_trichotomy y 0 with hneg | rfl | hy0
  · have h := hpos s hs (-y) (neg_pos.mpr hneg) (by rw [abs_of_neg hneg] at hy; exact hy)
    have hodd : g.fields.vorticity (-y) s = -g.fields.vorticity y s := (g.odd_vorticity hs) y
    rw [hodd, show -g.fields.vorticity y s - s₀ * -y = -(g.fields.vorticity y s - s₀ * y) by
      ring, abs_neg, neg_sq] at h
    rwa [abs_of_neg hneg]
  · have h0 : g.fields.vorticity 0 s = 0 := (g.odd_vorticity hs).map_zero
    simp [h0]
  · rw [abs_of_pos hy0] at hy ⊢
    exact hpos s hs y hy0 hy

local notation "data" => ofRates g.forwardRate g.forwardRate
local notation "physical" => physicallyReconstructedFields data (actualFields g.fields.vorticity)

/-- The physical vorticity of the constructed solution is bounded by a fixed multiple of `|x|`
on `ℝ × [0, T)`. -/
theorem LocalInitialization.exists_abs_physical_vorticity_le :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Ico 0 (data).lifetime, ∀ x, |(physical).vorticity x t| ≤ M * |x| := by
  obtain ⟨M, hM0, hM⟩ := p.exists_abs_vorticity_le g
  refine ⟨M, hM0, fun t ht x ↦ ?_⟩
  have hτ : 0 ≤ (data).rescaledTime t := rescaledTime_ofRates_nonneg g.continuous_forwardRate
    (by norm_num : (0 : ℝ) < 67 / 100) (fun _ hs ↦ p.forwardRate_le g hs) ht
  have hA := vorticityScale_ofRates_pos g.forwardRate g.forwardRate ((data).rescaledTime t)
  change |((data).vorticityScale ((data).rescaledTime t))⁻¹ *
    g.fields.vorticity (x / (data).spatialScale ((data).rescaledTime t))
      ((data).rescaledTime t)| ≤ M * |x|
  rw [spatialScale_ofRates_eq_inv, div_inv_eq_mul, abs_mul, abs_inv, abs_of_pos hA]
  calc
    _ ≤ ((data).vorticityScale ((data).rescaledTime t))⁻¹ *
          (M * |x * (data).vorticityScale ((data).rescaledTime t)|) :=
      mul_le_mul_of_nonneg_left (hM _ hτ _) (inv_pos.mpr hA).le
    _ = M * |x| := by
      rw [abs_mul, abs_of_pos hA]
      field_simp

/-- Remark 1.3: `sup_{t ∈ [0, T)} ‖ω(·, t) / x‖_∞ < ∞`. At `x = 0` the quotient is `0`. -/
theorem LocalInitialization.exists_abs_physical_vorticity_div_le :
    ∃ M, ∀ t ∈ Ico 0 (data).lifetime, ∀ x, |(physical).vorticity x t / x| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := p.exists_abs_physical_vorticity_le g
  refine ⟨M, fun t ht x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [div_zero, abs_zero]
    exact hM0
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
    exact hM t ht x

/-- Remark 1.4: no blowup at a finite point. On every bounded interval the physical vorticity
stays bounded up to the blowup time. -/
theorem LocalInitialization.exists_abs_physical_vorticity_le_of_mem_Icc (R : ℝ) :
    ∃ M, ∀ t ∈ Ico 0 (data).lifetime, ∀ x ∈ Icc (-R) R, |(physical).vorticity x t| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := p.exists_abs_physical_vorticity_le g
  refine ⟨M * |R|, fun t ht x hx ↦ (hM t ht x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx.1, le_abs_self R],
    hx.2.trans (le_abs_self R)⟩) hM0

/-- The strong form of Remark 1.4: on every bounded interval the physical vorticity converges
uniformly, as `t → T⁻`, to the line `s₀ x` with the reference slope `s₀ = f₀'(0)`. Nothing blows
up at a fixed point; the singularity escapes to infinity with the expanding scale. -/
theorem LocalInitialization.tendstoUniformlyOn_physical_vorticity (R : ℝ) :
    TendstoUniformlyOn (fun t x ↦ (physical).vorticity x t) (fun x ↦ s₀ * x)
      (nhdsWithin (data).lifetime (Iio (data).lifetime)) (Icc (-R) R) := by
  obtain ⟨C, hC0, hC⟩ := p.exists_abs_vorticity_sub_slope_le g
  have hρ := g.continuous_forwardRate
  have hrate : ∀ s ∈ Ici (0 : ℝ), g.forwardRate s ≤ -(67 / 100) :=
    fun _ hs ↦ p.forwardRate_le g hs
  have hγ : (0 : ℝ) < 67 / 100 := by norm_num
  have hlaws := fun s (_ : s ∈ Ici (0 : ℝ)) ↦ satisfiesDynamicScaleODEsAt_ofRates hρ hρ s
  have hpositive := fun s (_ : s ∈ Ici (0 : ℝ)) ↦ vorticityScale_ofRates_pos g.forwardRate
    g.forwardRate s
  have hA : Tendsto (fun t ↦ (data).vorticityScale ((data).rescaledTime t))
      (nhdsWithin (data).lifetime (Iio (data).lifetime)) (nhds 0) :=
    (vorticityScale_tendsto_zero hlaws hpositive hrate hγ).comp
      (rescaledTime_ofRates_tendsto_atTop hρ hρ hγ hrate)
  have hT := lifetime_pos hlaws hpositive hrate hγ
  set R' : ℝ := |R| with hR'
  have hbound : Tendsto (fun a : ℝ ↦ C * (R' * √(a * R') + a * R' ^ 2)) (nhds 0)
      (nhds (C * (R' * √(0 * R') + 0 * R' ^ 2))) :=
    ((continuous_const.mul ((continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_id.mul continuous_const))).add
        (continuous_id.mul continuous_const))).tendsto 0)
  simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at hbound
  have hsmall : Tendsto (fun a : ℝ ↦ a * R') (nhds 0) (nhds (0 * R')) :=
    (continuous_id.mul continuous_const).tendsto 0
  rw [zero_mul] at hsmall
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(hA.eventually (hbound.eventually (gt_mem_nhds hε))),
    hA.eventually (hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 10))),
    Ioo_mem_nhdsLT hT] with t hε' h10 htT x hx
  have hτ : 0 ≤ (data).rescaledTime t :=
    rescaledTime_ofRates_nonneg hρ hγ hrate ⟨htT.1.le, htT.2⟩
  set a := (data).vorticityScale ((data).rescaledTime t) with ha
  have ha0 : 0 < a := vorticityScale_ofRates_pos g.forwardRate g.forwardRate _
  have hxR : |x| ≤ R' :=
    abs_le.mpr ⟨by linarith [hx.1, le_abs_self R], hx.2.trans (le_abs_self R)⟩
  have hax : |a * x| < 10 := by
    rw [abs_mul, abs_of_pos ha0]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxR ha0.le) h10
  have hw : (physical).vorticity x t =
      a⁻¹ * g.fields.vorticity (a * x) ((data).rescaledTime t) := by
    change a⁻¹ * g.fields.vorticity (x / (data).spatialScale ((data).rescaledTime t))
      ((data).rescaledTime t) = _
    rw [spatialScale_ofRates_eq_inv, div_inv_eq_mul, mul_comm x]
  rw [Real.dist_eq, hw]
  have hkey := hC _ hτ (a * x) hax
  have hrw : s₀ * x - a⁻¹ * g.fields.vorticity (a * x) ((data).rescaledTime t) =
      -(a⁻¹ * (g.fields.vorticity (a * x) ((data).rescaledTime t) - s₀ * (a * x))) := by
    field_simp
    ring
  rw [hrw, abs_neg, abs_mul, abs_inv, abs_of_pos ha0]
  calc
    a⁻¹ * |g.fields.vorticity (a * x) ((data).rescaledTime t) - s₀ * (a * x)| ≤
        a⁻¹ * (C * (|a * x| * √|a * x| + (a * x) ^ 2)) :=
      mul_le_mul_of_nonneg_left hkey (inv_pos.mpr ha0).le
    _ = C * (|x| * √(a * |x|) + a * x ^ 2) := by
      rw [abs_mul, abs_of_pos ha0]
      field_simp
    _ ≤ C * (R' * √(a * R') + a * R' ^ 2) := by
      have h1 : |x| * √(a * |x|) ≤ R' * √(a * R') :=
        mul_le_mul hxR (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hxR ha0.le))
          (Real.sqrt_nonneg _) (abs_nonneg R)
      have h2 : a * x ^ 2 ≤ a * R' ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ ha0.le
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg x) hxR 2
      exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC0
    _ < ε := hε'

end DeGregorio.Dynamics
