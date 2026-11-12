/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Cone.Algebra
import NavierStokes.Profiles.Natural.Entrance
public import NavierStokes.Profiles.Activation.Stocks
import Mathlib.Tactic.GCongr
import Mathlib.Topology.UniformSpace.HeineCantor
import CAS.ExactTactic
import CAS.CEGA
import NavierStokes.Profiles.Reference.JetBounds

/-!
# Cone estimates on the first activation collar

The first transition of Proposition B.5 (Appendix B.6) lowers the reference shear by the
activation `e_a` of (B.26). The comparison bounds (B.29) for the cone coordinates `P_c`, `J_c` and
the shear size `v_s` are derived here with every error proportional to `y e_a` and no constant
involving `1 / κ₀`. The quadratic test of Lemma 4.5 then gives the admissible stress cone on the
ramp and a margin `v_s > 2 + c / 2` on a first collar. The stress factors as `T₀ = e_a B₀` with
`B₀` smooth and `B₀(0, η) = F p_{s,r}`, as in (B.30). The last results apply this to the
constructed natural entrance. The error factorizations are proved with SymLean's `cas` tactic.

## Main results

* `uniform_ramp_from_comparison`: the comparison bounds give the admissible stress cone on the
  ramp.
* `cone_error_bounds`: each cone-coordinate error factor is bounded uniformly down to `κ = 0`.
* `exists_stress_direction`: the stress factors as `e_a` times a smooth direction.
* `natural_initial_activation`, `natural_activation_direction`: the same statements for the
  natural entrance.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition B.5: the comparison bounds (B.29), the quadratic test of Lemma 4.5 on the
  first collar and the factorization (B.30).
-/

public section

noncomputable section

namespace NavierStokes.ActivationCone

open Set Filter
open scoped Topology ContDiff
open ConeAlgebra StressActivation ProfileHistories

/-- The smooth factor of the reciprocal angular ratio:
`ϕ_r / ϕ - 1 = y e_a · inverseRelativeError L`. -/
noncomputable def inverseRelativeError (L : Field) (q : ActivationBounds.ScaledPoint) : ℝ :=
  -ActivationBounds.controlledErrorFactor L q *
    meanExp (-ActivationBounds.scaledDistance q * ActivationBounds.controlledErrorFactor L q)

/-- `inverseRelativeError L` is smooth on the scaled domain, including the zero-width face. -/
private theorem inverseRelativeError_smooth {J : Set ℝ} (hJ : IsOpen J) {L : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier) :
    ContDiffOn ℝ ∞ (inverseRelativeError L) (ActivationBounds.scaledDomain J) :=
  (ActivationBounds.controlledErrorFactor_smooth hJ hL).neg.mul
    (meanExp_smooth.comp_contDiffOn
      (ActivationBounds.scaledDistance_smooth.contDiffOn.neg.mul
        (ActivationBounds.controlledErrorFactor_smooth hJ hL)))

/-- Exact factorization `ϕ_r / ϕ - 1 = y e_a · inverseRelativeError L` for every width `T ≠ 0`. -/
private theorem inverse_relative_scaled_factor {T : ℝ} (hT : T ≠ 0) (κ : ℝ)
    {J : Set ℝ} (hJ : IsOpen J) {L : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier) (u : ℝ) {η : ℝ} (hη : η ∈ J) :
    referenceAngular L (T * u, η) / activatedAngular T κ L (T * u, η) - 1 =
      ActivationBounds.scaledDistance ((κ, T), (u, η)) *
          inverseRelativeError L ((κ, T), (u, η)) := by
  have hd := ActivationBounds.controlled_scaled_factor hT κ hJ hL u hη
  have hrev : L (T * u, η) - controlled T κ L (T * u, η) =
      -ActivationBounds.scaledDistance ((κ, T), (u, η)) *
        ActivationBounds.controlledErrorFactor L ((κ, T), (u, η)) := by linarith
  rw [referenceAngular, activatedAngular, ← Real.exp_sub, hrev, exp_sub_one]
  unfold inverseRelativeError
  ring

/-- Scalar form of the first-collar cone test in Proposition B.5: if `P_c`, `v_s`, `J_c` are within
`s e` of `r`, `(1 - e) r`, `0` with `r ≥ 2 + c` and `s` small, then `P_c - v_s ≥ e`,
`P_c > 2 + c/4`, and `(v_s - 2) J_c² < 2 (P_c - v_s)²`. No constant involves `1 / κ₀`. -/
private theorem ramp_cone_of_errors {c B r e s P J v : ℝ}
    (hc : 0 < c) (hr : 2 + c ≤ r) (hrB : r ≤ B)
    (he : 0 < e) (he1 : e ≤ 1) (hs : 0 ≤ s)
    (hsquarter : s ≤ 1 / 4) (hsc : s ≤ c / 2)
    (hsB : (B + 1) * s ≤ 1 / 4)
    (hP : |P - r| ≤ s * e) (hv : |v - (1 - e) * r| ≤ s * e)
    (hJ : |J| ≤ s * e) :
    e ≤ P - v ∧ 2 + c / 4 < P ∧ (v - 2) * J ^ 2 < 2 * (P - v) ^ 2 := by
  have hrpos : 0 < r := by linarith
  have hBpos : 0 < B := lt_of_lt_of_le hrpos hrB
  obtain ⟨hPl, hPu⟩ := abs_le.mp hP
  obtain ⟨_, hvu⟩ := abs_le.mp hv
  obtain ⟨hJl, hJu⟩ := abs_le.mp hJ
  have hsle : s * e ≤ s := mul_le_of_le_one_right hs he1
  have hrgap : 1 ≤ r - 2 * s := by linarith
  have hgap : e ≤ P - v := by nlinarith
  have hPgt : 2 + c / 4 < P := by linarith
  have hvB : v - 2 ≤ B := by linarith
  have hJsq : J ^ 2 ≤ s ^ 2 * e ^ 2 := by
    have h := mul_nonneg (show 0 ≤ s * e - J by linarith)
      (show 0 ≤ s * e + J by linarith)
    nlinarith
  have hBs : B * s ≤ 1 / 4 := by nlinarith
  have hBss : B * s ^ 2 ≤ 1 / 16 := by
    have h := mul_le_mul_of_nonneg_right hBs hs
    nlinarith
  have he2 : 0 < e ^ 2 := sq_pos_of_pos he
  have hquad : (v - 2) * J ^ 2 < 2 * (P - v) ^ 2 := calc
    (v - 2) * J ^ 2 ≤ B * J ^ 2 := mul_le_mul_of_nonneg_right hvB (sq_nonneg J)
    _ ≤ B * (s ^ 2 * e ^ 2) := mul_le_mul_of_nonneg_left hJsq hBpos.le
    _ = (B * s ^ 2) * e ^ 2 := by ring
    _ ≤ (1 / 16 : ℝ) * e ^ 2 := mul_le_mul_of_nonneg_right hBss he2.le
    _ < 2 * e ^ 2 := by nlinarith
    _ ≤ 2 * (P - v) ^ 2 := by nlinarith
  exact ⟨hgap, hPgt, hquad⟩

/-- The largest error scale accepted by `ramp_cone_of_errors`: `min(1/4, c/2, 1/(4(B + 1)))`. -/
noncomputable def errorTolerance (c B : ℝ) : ℝ :=
  min (1 / 4) (min (c / 2) (1 / (4 * (B + 1))))

/-- For every `m > 0` a fixed fraction `θ` of the ramp has `e_a < m`, uniformly in the width and in
`κ ∈ [0, 1]`. -/
private theorem activation_uniform_collar {m : ℝ} (hm : 0 < m) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ T : ℝ, 0 < T → ∀ κ ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) (θ * T), activation T κ y < m := by
  have hcont := OutgoingSchedule.sigma_contDiff.continuous.continuousAt (x := (0 : ℝ))
  obtain ⟨δ, hδ, hδprop⟩ := Metric.continuousAt_iff.mp hcont m hm
  refine ⟨min (δ / 2) 1, lt_min (by positivity) zero_lt_one, min_le_right _ _, ?_⟩
  intro T hT κ hκ y hy
  have hu : 0 ≤ y / T := div_nonneg hy.1 hT.le
  have huy : y / T ≤ min (δ / 2) 1 := (div_le_iff₀ hT).mpr hy.2
  have hud : dist (y / T) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu]
    have := huy.trans (min_le_left _ _)
    linarith
  have hsigma : OutgoingSchedule.sigma (y / T) < m := by
    have h := hδprop hud
    simpa only [OutgoingSchedule.sigma_zero le_rfl, Real.dist_eq, sub_zero,
      abs_of_nonneg (OutgoingSchedule.sigma_nonneg _)] using h
  have hact : activation T κ y ≤ OutgoingSchedule.sigma (y / T) := by
    unfold activation
    exact mul_le_of_le_one_left (OutgoingSchedule.sigma_nonneg _) (by linarith [hκ.1])
  exact hact.trans_lt hsigma

/-- From comparison bounds `|P_c - r|, |v_s - κ r|, |J_c| ≤ C y e_a`, a width `T*` and a collar
fraction `θ` such that for all smaller widths the cone test of Lemma 4.5 holds on the ramp and
`v_s > 2 + c/2` on the first collar. The constants are chosen before `κ₀`. -/
private theorem uniform_ramp_from_comparison {K : Set ℝ} {r : Field}
    {P J v : ℝ → ℝ → Field} {c B C T0 : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT0 : 0 < T0)
    (href : ∀ y ∈ Icc (0 : ℝ) T0, ∀ η ∈ K, 2 + c ≤ r (y, η) ∧ r (y, η) ≤ B)
    (herr : ∀ T ∈ Ioc (0 : ℝ) T0, ∀ κ ∈ Ioo (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) T, ∀ η ∈ K,
        |P T κ (y, η) - r (y, η)| ≤ C * y * activation T κ y ∧
        |v T κ (y, η) - damping T κ y * r (y, η)| ≤ C * y * activation T κ y ∧
        |J T κ (y, η)| ≤ C * y * activation T κ y) :
    ∃ Tstar θ : ℝ, 0 < Tstar ∧ Tstar ≤ T0 ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ T ∈ Ioc (0 : ℝ) Tstar, ∀ κ ∈ Ioo (0 : ℝ) 1,
        ∀ y ∈ Ioc (0 : ℝ) T, ∀ η ∈ K,
          activation T κ y ≤ P T κ (y, η) - v T κ (y, η) ∧
          2 + c / 4 < P T κ (y, η) ∧
          (v T κ (y, η) - 2) * J T κ (y, η) ^ 2 <
            2 * (P T κ (y, η) - v T κ (y, η)) ^ 2 ∧
          v T κ (y, η) < coneBound (P T κ (y, η)) (J T κ (y, η)) ∧
          (y ≤ θ * T → 2 + c / 2 < v T κ (y, η)) := by
  have htolerance : 0 < errorTolerance c B :=
    lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hCp : 0 < C + 1 := by linarith
  have hBp : 0 < 4 * (B + 1) := by positivity
  obtain ⟨θ, hθ, hθone, hsmallactivation⟩ :=
    activation_uniform_collar (div_pos hc hBp)
  let Tstar := min T0 (errorTolerance c B / (C + 1))
  have hTstar : 0 < Tstar := lt_min hT0 (div_pos htolerance hCp)
  refine ⟨Tstar, θ, hTstar, min_le_left _ _, hθ, hθone, fun T hT κ hκ y hy η hη ↦ ?_⟩
  have hTbound : T ≤ T0 := hT.2.trans (min_le_left _ _)
  have hyT0 : y ≤ T0 := hy.2.trans hTbound
  have herrors := herr T ⟨hT.1, hTbound⟩ κ hκ y ⟨hy.1.le, hy.2⟩ η hη
  have hr := href y ⟨hy.1.le, hyT0⟩ η hη
  have he : 0 < activation T κ y := by
    unfold activation OutgoingSchedule.sigma
    exact mul_pos (sub_pos.mpr hκ.2) (div_pos (FlatCutoff.edge_pos 1 (div_pos hy.1 hT.1))
      (OutgoingSchedule.sigma_denom_pos _))
  have heone : activation T κ y ≤ 1 := activation_le_one T κ y ⟨hκ.1.le, hκ.2.le⟩
  have hs : 0 ≤ C * y := mul_nonneg hC hy.1.le
  have hytol : y ≤ errorTolerance c B / (C + 1) :=
    hy.2.trans (hT.2.trans (min_le_right _ _))
  have hstol : C * y ≤ errorTolerance c B := by linarith [(le_div_iff₀ hCp).mp hytol, hy.1]
  obtain ⟨hsq, hsc, hs3⟩ : C * y ≤ 1 / 4 ∧ C * y ≤ c / 2 ∧ C * y ≤ 1 / (4 * (B + 1)) := by
    simpa only [errorTolerance, le_min_iff] using hstol
  have hsB : (B + 1) * (C * y) ≤ 1 / 4 := by nlinarith [(le_div_iff₀ hBp).mp hs3]
  have hve : |v T κ (y, η) - (1 - activation T κ y) * r (y, η)| ≤
      (C * y) * activation T κ y := herrors.2.1
  obtain ⟨hgap, hPgt, hquad⟩ :=
      ramp_cone_of_errors hc hr.1 hr.2 he heone hs hsq hsc hsB herrors.1 hve herrors.2.2
  have hP2 : 2 < P T κ (y, η) := by linarith
  have hroot : v T κ (y, η) < coneBound (P T κ (y, η)) (J T κ (y, η)) := by
    by_cases hv2 : 2 < v T κ (y, η)
    · exact ((true_cone_iff hv2).mpr ⟨by linarith, hquad⟩).2
    · exact relaxed_cone_of_le_two hP2 (le_of_not_gt hv2)
  refine ⟨hgap, hPgt, hquad, hroot, fun hycollar ↦ ?_⟩
  have hsmall := hsmallactivation T hT.1 κ ⟨hκ.1.le, hκ.2.le⟩ y ⟨hy.1.le, hycollar⟩
  have heB : activation T κ y * (B + 1) ≤ c / 4 := by
    nlinarith [(lt_div_iff₀ hBp).mp hsmall]
  have hl := (abs_le.mp hve).1
  have hm := mul_le_mul_of_nonneg_left (show r (y, η) + C * y ≤ B + 1 by linarith) he.le
  nlinarith

/-- The stress divided by the activation, `B₀` in (B.30), as an explicit smooth expression. -/
private noncomputable def reducedStress (F A B κ y dA dB dR : ℝ) : ℝ × ℝ :=
  (F * (A + y * dA), F * (B + y * (dB - κ * B * dR)))

/-- The cone coordinate `P_c = p · (1, t_s) = p₁ + p₂ t_s`. -/
noncomputable def stockProjection (p q t : ℝ) : ℝ := p + q * t
/-- The cone coordinate `J_c = p · (-t_s, 1) = p₂ - p₁ t_s`. -/
noncomputable def stockCross (p q t : ℝ) : ℝ := q - p * t

/-- The error factor of `P_c` after the stock and shear-ratio errors are inserted. -/
noncomputable def projectionError (A B z dA dB dR : ℝ) : ℝ :=
  dA + dB * (B / A) * (1 + z * dR) + (B ^ 2 / A) * dR

/-- The error factor of `J_c` after the stock and shear-ratio errors are inserted. -/
noncomputable def crossError (A B z dA dB dR : ℝ) : ℝ :=
  dB - B * dR - dA * (B / A) * (1 + z * dR)

/-- The error factor of the shear size `v_s` after the shear-ratio error is inserted. -/
noncomputable def sizeError (κ A B z dR : ℝ) : ℝ :=
  κ * (B ^ 2 / A) * dR * (2 + z * dR)

/-- Passing from stock errors to the cone coordinates `P_c`, `J_c`, `v_s` preserves the common
factor `z`; there is no division by `κ`. -/
private theorem cone_error_factorizations (κ A B z dA dB dR : ℝ) (hA : A ≠ 0) :
    stockProjection (A + z * dA) (B + z * dB) ((B / A) * (1 + z * dR)) -
        (A + B ^ 2 / A) = z * projectionError A B z dA dB dR ∧
    stockCross (A + z * dA) (B + z * dB) ((B / A) * (1 + z * dR)) =
        z * crossError A B z dA dB dR ∧
    κ * (A + (B ^ 2 / A) * (1 + z * dR) ^ 2) - κ * (A + B ^ 2 / A) =
        z * sizeError κ A B z dR := by
  refine ⟨?_, ?_, ?_⟩ <;> cas [stockProjection, stockCross, projectionError, crossError, sizeError]

/-- The constant `M + 2M² + M³` bounding the cone-coordinate error factors. -/
noncomputable def comparisonConstant (M : ℝ) : ℝ := M + 2 * M ^ 2 + M ^ 3

/-- Each cone-coordinate error factor is bounded by `comparisonConstant M`, uniformly down to
`κ = 0`. -/
private theorem cone_error_bounds {κ A B z dA dB dR M : ℝ}
    (hM : 0 ≤ M) (hκ : |κ| ≤ 1) (hz : |z| ≤ 1)
    (hB : |B| ≤ M) (hBA : |B / A| ≤ M) (hB2A : |B ^ 2 / A| ≤ M)
    (hdA : |dA| ≤ M) (hdB : |dB| ≤ M) (hdR : |dR| ≤ M) :
    |projectionError A B z dA dB dR| ≤ comparisonConstant M ∧
    |crossError A B z dA dB dR| ≤ comparisonConstant M ∧
    |sizeError κ A B z dR| ≤ comparisonConstant M := by
  have hzr : |z * dR| ≤ M := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hz hdR (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have h1 : |1 + z * dR| ≤ 1 + M := (abs_add_le _ _).trans (by simpa using add_le_add_right hzr 1)
  have h2 : |2 + z * dR| ≤ 2 + M := (abs_add_le _ _).trans (by simpa using add_le_add_right hzr 2)
  refine ⟨?_, ?_, ?_⟩
  · calc
      |projectionError A B z dA dB dR| ≤
          |dA| + |dB| * |B / A| * |1 + z * dR| + |B ^ 2 / A| * |dR| := by
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
          |>.trans_eq (by simp only [abs_mul])
      _ ≤ M + M * M * (1 + M) + M * M := by gcongr
      _ = comparisonConstant M := by unfold comparisonConstant; ring
  · calc
      |crossError A B z dA dB dR| ≤
          |dB| + |B| * |dR| + |dA| * |B / A| * |1 + z * dR| := by
        exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
          |>.trans_eq (by simp only [abs_mul])
      _ ≤ M + M * M + M * M * (1 + M) := by gcongr
      _ = comparisonConstant M := by unfold comparisonConstant; ring
  · calc
      |sizeError κ A B z dR| = |κ| * |B ^ 2 / A| * |dR| * |2 + z * dR| := by
        simp only [sizeError, abs_mul]
      _ ≤ 1 * M * M * (2 + M) := by gcongr
      _ ≤ comparisonConstant M := by unfold comparisonConstant; nlinarith

/-- A quantity bounded by `M z` with `z ≥ 0` is `z` times a factor of size at most `M`. -/
private theorem bounded_error_factor {M z x : ℝ} (hM : 0 ≤ M) (hz : 0 ≤ z)
    (hx : |x| ≤ M * z) : ∃ d : ℝ, |d| ≤ M ∧ x = z * d := by
  by_cases hz0 : z = 0
  · have hx0 : x = 0 := abs_nonpos_iff.mp (by simpa only [hz0, mul_zero] using hx)
    exact ⟨0, by simpa using hM, by simp [hx0]⟩
  · have hzp : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
    refine ⟨x / z, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hzp]
      exact (div_le_iff₀ hzp).mpr hx
    · field_simp

/-- Stock bounds `|p - A|, |q - B|, |R - 1| ≤ M z` give the three cone-coordinate bounds
`≤ comparisonConstant M · z` of (B.29). -/
private theorem cone_comparison_from_stock_bounds {κ A B z p q R M : ℝ}
    (hM : 0 ≤ M) (hA : A ≠ 0) (hκ : |κ| ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hB : |B| ≤ M) (hBA : |B / A| ≤ M) (hB2A : |B ^ 2 / A| ≤ M)
    (hp : |p - A| ≤ M * z) (hq : |q - B| ≤ M * z) (hR : |R - 1| ≤ M * z) :
    |stockProjection p q ((B / A) * R) - (A + B ^ 2 / A)| ≤ comparisonConstant M * z ∧
    |κ * (A + (B ^ 2 / A) * R ^ 2) - κ * (A + B ^ 2 / A)| ≤ comparisonConstant M * z ∧
    |stockCross p q ((B / A) * R)| ≤ comparisonConstant M * z := by
  obtain ⟨dA, hdA, hda⟩ := bounded_error_factor hM hz hp
  obtain ⟨dB, hdB, hdb⟩ := bounded_error_factor hM hz hq
  obtain ⟨dR, hdR, hdr⟩ := bounded_error_factor hM hz hR
  have hpval : p = A + z * dA := by linarith
  have hqval : q = B + z * dB := by linarith
  have hRval : R = 1 + z * dR := by linarith
  rw [hpval, hqval, hRval]
  obtain ⟨hfP, hfJ, hfv⟩ := cone_error_factorizations κ A B z dA dB dR hA
  obtain ⟨hbP, hbJ, hbv⟩ := cone_error_bounds (A := A) (B := B) (z := z)
    (dA := dA) (dB := dB) (dR := dR) hM hκ
    (by simpa only [abs_of_nonneg hz] using hz1) hB hBA hB2A hdA hdB hdR
  rw [hfP, hfJ, hfv]
  simp only [abs_mul, abs_of_nonneg hz]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hbP hz],
    by nlinarith [mul_le_mul_of_nonneg_left hbv hz],
    by nlinarith [mul_le_mul_of_nonneg_left hbJ hz]⟩

/-- The shear size of the activated profile in the cancellation form
`κ (p₁,r + (p₂,r² / p₁,r) (ϕ_r/ϕ)²)`, in which the common `κ` has been taken out (B.29). -/
theorem shearSize_eq (T : ℝ) {κ X0 : ℝ} (hκ : κ ∈ Ioc (0 : ℝ) 1) (hX0 : 0 < X0)
    {J : Set ℝ} (hJ : IsOpen J) {L U : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier) (y : ℝ) {η : ℝ} (hη : η ∈ J)
    (hA : referenceP1 L (y, η) ≠ 0) :
    shearSize T κ X0 L U (y, η) = damping T κ y *
      (referenceP1 L (y, η) + (referenceP2 X0 L U (y, η) ^ 2 / referenceP1 L (y, η)) *
        (referenceAngular L (y, η) / activatedAngular T κ L (y, η)) ^ 2) := by
  have h := shearSize_error T hκ hX0 hJ hL hU y hη hA
  unfold referenceSize at h
  nlinarith

/-- The first stock of the activated profile, computed from its recomputed histories. -/
noncomputable def activatedStockOne (h X0 : ℝ) (initial : HistoryRow → ℝ → ℝ)
    (L U : Field) (T κ : ℝ) : Field :=
  ActivationStocks.logViewOne h X0 (activatedAngular T κ L)
    (logHistory X0 initial (activatedAngular T κ L) (controlled T κ U))

/-- The second stock of the activated profile, computed from its recomputed histories. -/
noncomputable def activatedStockTwo (h X0 : ℝ) (initial : HistoryRow → ℝ → ℝ)
    (L U : Field) (T κ : ℝ) : Field :=
  ActivationStocks.logViewTwo h X0 (activatedAngular T κ L) (controlled T κ U)
    (logHistory X0 initial (activatedAngular T κ L) (controlled T κ U))

/-- The cone coordinate `P_c` of the activated profile. -/
noncomputable def activatedProjection (h X0 : ℝ) (initial : HistoryRow → ℝ → ℝ)
    (L U : Field) (T κ : ℝ) : Field := fun p ↦
  stockProjection (activatedStockOne h X0 initial L U T κ p)
    (activatedStockTwo h X0 initial L U T κ p) (shearSlope T κ X0 L U p)

/-- The cone coordinate `J_c` of the activated profile. -/
noncomputable def activatedCross (h X0 : ℝ) (initial : HistoryRow → ℝ → ℝ)
    (L U : Field) (T κ : ℝ) : Field := fun p ↦
  stockCross (activatedStockOne h X0 initial L U T κ p)
    (activatedStockTwo h X0 initial L U T κ p) (shearSlope T κ X0 L U p)

/-- The leading stress `T₀ = F (p_s - s)` of (4.11) for the activated profile. -/
noncomputable def activatedStress (h X0 : ℝ) (initial : HistoryRow → ℝ → ℝ)
    (L U : Field) (T κ : ℝ) (p : Point) : ℝ × ℝ :=
  (activatedAngular T κ L p * (activatedStockOne h X0 initial L U T κ p - activatedP1 T κ L p),
    activatedAngular T κ L p *
        (activatedStockTwo h X0 initial L U T κ p - activatedP2 T κ X0 L U p))

/-- The reference shear coordinates `p₁,r` and `p₂,r` are smooth. -/
theorem reference_coordinates_smooth {X0 : ℝ} (hX0 : 0 < X0)
    {J : Set ℝ} (hJ : IsOpen J) {L U : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier) :
    ContDiffOn ℝ ∞ (referenceP1 L) (logDomain J hJ).carrier ∧
      ContDiffOn ℝ ∞ (referenceP2 X0 L U) (logDomain J hJ).carrier := by
  have hs : ContDiff ℝ ∞ (fun p : Point ↦ Real.sqrt (2 * radius X0 p.1)) :=
    (contDiff_const.mul (contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst))).sqrt
      (fun p ↦ (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos hX0 (Real.exp_pos p.1))).ne')
  refine ⟨contDiffOn_const.mul (radialPartial_smooth (logDomain J hJ) hL), ?_⟩
  exact (contDiffOn_const.mul (radialPartial_smooth (logDomain J hJ) hU)).div
    (hs.contDiffOn.mul hL.exp) (fun p _ ↦
      (mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) (mul_pos hX0 (Real.exp_pos p.1))))
        (Real.exp_pos _)).ne')

/-- The factorization (B.30): the activated stress is `e_a · B₀` with `B₀` smooth on the scaled
domain, and at the inner edge `B₀(0, η) = F · p_{s,r}(X₀, η)`. -/
theorem exists_stress_direction (h : ℝ) {X0 : ℝ} (hX0 : 0 < X0)
    (initial : HistoryRow → ℝ → ℝ) {J K : Set ℝ} (hJ : IsOpen J) (hKJ : K ⊆ J)
    {L U : Field} (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier)
    (hi : ∀ r, ContDiffOn ℝ ∞ (initial r) J)
    (hcoef : ∀ η ∈ J, NaturalAxisData.L h η ≠ 0) {T0 : ℝ}
    (hmatch : ∀ y ∈ Icc (0 : ℝ) T0, ∀ η ∈ K,
      ActivationStocks.logViewOne h X0 (referenceAngular L)
          (logHistory X0 initial (referenceAngular L) U) (y, η) = referenceP1 L (y, η) ∧
      ActivationStocks.logViewTwo h X0 (referenceAngular L) U
          (logHistory X0 initial (referenceAngular L) U) (y, η) = referenceP2 X0 L U (y, η)) :
    ∃ D : ActivationBounds.ScaledPoint → ℝ × ℝ,
      ContDiffOn ℝ ∞ D (ActivationBounds.scaledDomain J) ∧
      (∀ κ T η : ℝ, D ((κ, T), (0, η)) =
        (referenceAngular L (0, η) * referenceP1 L (0, η),
          referenceAngular L (0, η) * referenceP2 X0 L U (0, η))) ∧
      ∀ T : ℝ, 0 < T → ∀ κ u η : ℝ, T * u ∈ Icc (0 : ℝ) T0 → η ∈ K →
        activatedStress h X0 initial L U T κ (T * u, η) =
          (activation 1 κ u * (D ((κ, T), (u, η))).1,
            activation 1 κ u * (D ((κ, T), (u, η))).2) := by
  obtain ⟨dA, dB, hdA, hdB, hfactors⟩ :=
    ActivationStocks.exists_log_stock_factors h hX0 initial hJ hL hU hi hcoef
  let D : ActivationBounds.ScaledPoint → ℝ × ℝ := fun q ↦
    reducedStress (ActivationBounds.angularValue L q)
      (ActivationBounds.rescale (referenceP1 L) q) (ActivationBounds.rescale (referenceP2 X0 L U) q)
      (damping 1 q.1.1 q.2.1) (q.1.2 * q.2.1) (dA q) (dB q) (inverseRelativeError L q)
  refine ⟨D, ?_, ?_, ?_⟩
  · obtain ⟨ha, hb⟩ := reference_coordinates_smooth hX0 hJ hL hU
    have hF := (ActivationBounds.controlledValue_smooth hJ hL).exp
    have hB := ActivationBounds.rescale_smooth hJ hb
    have hκ : ContDiffOn ℝ ∞ (fun q : ActivationBounds.ScaledPoint ↦ damping 1 q.1.1 q.2.1)
        (ActivationBounds.scaledDomain J) :=
      (contDiff_const.sub ((contDiff_const.sub contDiff_fst.fst).mul
        (OutgoingSchedule.sigma_contDiff.comp (contDiff_snd.fst.div_const 1)))).contDiffOn
    have hy : ContDiffOn ℝ ∞ (fun q : ActivationBounds.ScaledPoint ↦ q.1.2 * q.2.1)
        (ActivationBounds.scaledDomain J) := (contDiff_fst.snd.mul contDiff_snd.fst).contDiffOn
    exact (hF.mul ((ActivationBounds.rescale_smooth hJ ha).add (hy.mul hdA))).prodMk
      (hF.mul (hB.add (hy.mul (hdB.sub ((hκ.mul hB).mul (inverseRelativeError_smooth hJ hL))))))
  · intro κ T η
    simp [D, reducedStress, ActivationBounds.angularValue, ActivationBounds.controlledValue,
      ActivationBounds.rescale, ActivationBounds.scaledDistance, referenceAngular]
  · intro T hT κ u η hu hη
    have hηJ := hKJ hη
    obtain ⟨hfa, hfb⟩ := hfactors T hT.ne' κ u η hηJ
    obtain ⟨hma, hmb⟩ := hmatch (T * u) hu η hη
    rw [hma] at hfa
    rw [hmb] at hfb
    have hpa : activatedStockOne h X0 initial L U T κ (T * u, η) =
        referenceP1 L (T * u, η) + T * u * activation 1 κ u * dA ((κ, T), (u, η)) := by
      dsimp only [ActivationBounds.scaledDistance] at hfa
      change activatedStockOne h X0 initial L U T κ (T * u, η) - _ = _ at hfa
      linarith
    have hpb : activatedStockTwo h X0 initial L U T κ (T * u, η) =
        referenceP2 X0 L U (T * u, η) + T * u * activation 1 κ u * dB ((κ, T), (u, η)) := by
      dsimp only [ActivationBounds.scaledDistance] at hfb
      change activatedStockTwo h X0 initial L U T κ (T * u, η) - _ = _ at hfb
      linarith
    have hir := inverse_relative_scaled_factor hT.ne' κ hJ hL u hηJ
    have hratio : referenceAngular L (T * u, η) / activatedAngular T κ L (T * u, η) =
        1 + T * u * activation 1 κ u * inverseRelativeError L ((κ, T), (u, η)) := by
      dsimp only [ActivationBounds.scaledDistance] at hir
      linarith
    have hF : ActivationBounds.angularValue L ((κ, T), (u, η)) =
        activatedAngular T κ L (T * u, η) := by
      unfold ActivationBounds.angularValue activatedAngular
      rw [ActivationBounds.controlledValue_eq hT.ne' κ hJ hL u hηJ]
    have hdamp : damping T κ (T * u) = damping 1 κ u := by
      unfold damping
      rw [ActivationBounds.activation_scaled hT.ne']
    unfold activatedStress
    rw [hpa, hpb, activatedP1_eq T κ hJ hL (T * u) hηJ,
      activatedP2_eq T κ hX0 hJ hU (T * u) hηJ, hdamp, hratio]
    dsimp only [D, reducedStress, ActivationBounds.rescale]
    rw [hF, show damping 1 κ u = 1 - activation 1 κ u from rfl]
    exact Prod.ext (by ring) (by ring)

/-- The comparison bounds (B.29) for the activated profile: `|P_c - v_r|`, `|v_s - κ v_r|`, and
`|J_c|` are at most `C y e_a`, uniformly in the width and in `κ ∈ (0, 1)`. The stock bounds come
from their smooth factors. -/
private theorem activated_comparisons (h : ℝ) {X0 : ℝ} (hX0 : 0 < X0)
    (initial : HistoryRow → ℝ → ℝ) {J K : Set ℝ} (hJ : IsOpen J)
    (hK : IsCompact K) (hKJ : K ⊆ J) {L U : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier)
    (hi : ∀ r, ContDiffOn ℝ ∞ (initial r) J)
    (hcoef : ∀ η ∈ J, NaturalAxisData.L h η ≠ 0)
    {T0 Mref : ℝ} (hT0 : T0 ≤ 1) (hMref : 0 ≤ Mref)
    (href : ∀ y ∈ Icc (0 : ℝ) T0, ∀ η ∈ K,
      referenceP1 L (y, η) ≠ 0 ∧
      |referenceP2 X0 L U (y, η)| ≤ Mref ∧
      |referenceP2 X0 L U (y, η) / referenceP1 L (y, η)| ≤ Mref ∧
      |referenceP2 X0 L U (y, η) ^ 2 / referenceP1 L (y, η)| ≤ Mref)
    (hmatch : ∀ y ∈ Icc (0 : ℝ) T0, ∀ η ∈ K,
      ActivationStocks.logViewOne h X0 (referenceAngular L)
          (logHistory X0 initial (referenceAngular L) U) (y, η) = referenceP1 L (y, η) ∧
      ActivationStocks.logViewTwo h X0 (referenceAngular L) U
          (logHistory X0 initial (referenceAngular L) U) (y, η) = referenceP2 X0 L U (y, η)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ Ioc (0 : ℝ) T0, ∀ κ ∈ Ioo (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) T, ∀ η ∈ K,
        |activatedProjection h X0 initial L U T κ (y, η) - referenceSize X0 L U (y, η)| ≤
          C * y * activation T κ y ∧
        |shearSize T κ X0 L U (y, η) - damping T κ y * referenceSize X0 L U (y, η)| ≤
          C * y * activation T κ y ∧
        |activatedCross h X0 initial L U T κ (y, η)| ≤ C * y * activation T κ y := by
  obtain ⟨Cs, _, hs⟩ :=
      ActivationStocks.log_stocks_uniform_jets h hX0 initial hJ hL hU hi hcoef hK hKJ T0 0
  obtain ⟨Cr, _, hr⟩ := ActivationBounds.width_uniform_jet_bound hJ hK hKJ
    (inverseRelativeError_smooth hJ hL)
    (E := fun κ T y η ↦ referenceAngular L (y, η) / activatedAngular T κ L (y, η) - 1)
    (fun κ T hT u η hη ↦ inverse_relative_scaled_factor hT.ne' κ hJ hL u hη) T0 0
  let M := max Mref (max Cs Cr)
  have hM : 0 ≤ M := hMref.trans (le_max_left _ _)
  have hrefM : Mref ≤ M := le_max_left _ _
  have hsM : Cs ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hrM : Cr ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨comparisonConstant M, by unfold comparisonConstant; positivity,
    fun T hT κ hκ y hy η hη ↦ ?_⟩
  have hy0 : y ∈ Icc (0 : ℝ) T0 := ⟨hy.1, hy.2.trans hT.2⟩
  have hηJ := hKJ hη
  have hκcc : κ ∈ Icc (0 : ℝ) 1 := ⟨hκ.1.le, hκ.2.le⟩
  have hκoc : κ ∈ Ioc (0 : ℝ) 1 := ⟨hκ.1, hκ.2.le⟩
  have he0 := activation_nonneg T κ y hκ.2.le
  have he1 := activation_le_one T κ y hκcc
  have hz : 0 ≤ y * activation T κ y := mul_nonneg hy.1 he0
  have hz1 : y * activation T κ y ≤ 1 := by cas
  have hdamp : |damping T κ y| ≤ 1 := by
    rw [abs_of_nonneg (damping_pos T κ y hκoc).le]
    unfold damping
    linarith
  obtain ⟨ha, hb, hba, hb2⟩ := href y hy0 η hη
  obtain ⟨hm1, hm2⟩ := hmatch y hy0 η hη
  have hsval := hs T hT κ hκcc y hy η hη
  simp only [iteratedDeriv_zero, hm1, hm2] at hsval
  have hpbound : |activatedStockOne h X0 initial L U T κ (y, η) - referenceP1 L (y, η)| ≤
      M * (y * activation T κ y) :=
    hsval.1.trans (by nlinarith [mul_le_mul_of_nonneg_right hsM hz])
  have hqbound : |activatedStockTwo h X0 initial L U T κ (y, η) - referenceP2 X0 L U (y, η)| ≤
      M * (y * activation T κ y) :=
    hsval.2.trans (by nlinarith [mul_le_mul_of_nonneg_right hsM hz])
  have hrval := hr T hT κ hκcc y hy η hη
  simp only [iteratedDeriv_zero] at hrval
  have hrbound : |referenceAngular L (y, η) / activatedAngular T κ L (y, η) - 1| ≤
      M * (y * activation T κ y) :=
    hrval.trans (by nlinarith [mul_le_mul_of_nonneg_right hrM hz])
  have hcomp := cone_comparison_from_stock_bounds hM ha hdamp hz hz1
    (hb.trans hrefM) (hba.trans hrefM) (hb2.trans hrefM) hpbound hqbound hrbound
  unfold activatedProjection activatedCross
  rw [shearSlope_eq T hκoc hX0 hJ hL hU y hηJ ha,
    shearSize_eq T hκoc hX0 hJ hL hU y hηJ ha]
  simpa only [referenceSize, mul_assoc] using hcomp

/-- A strict margin `r ≥ 2 + 2c` at `y = 0` persists as `r > 2 + c` on a common collar `[0, τ]`, by
uniform continuity on a compact set. -/
private theorem compact_reference_collar {K : Set ℝ} (hK : IsCompact K)
    {T c : ℝ} (hT : 0 < T) (hc : 0 < c) {r : Field}
    (hr : ContinuousOn r (Icc (0 : ℝ) T ×ˢ K))
    (hzero : ∀ η ∈ K, 2 + 2 * c ≤ r (0, η)) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ ∀ y ∈ Icc (0 : ℝ) τ, ∀ η ∈ K,
      2 + c < r (y, η) := by
  have hu := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hr
  obtain ⟨δ, hδ, hδprop⟩ := Metric.uniformContinuousOn_iff.mp hu c hc
  refine ⟨min T (δ / 2), lt_min hT (by positivity), min_le_left _ _, ?_⟩
  intro y hy η hη
  have hyT : y ≤ T := hy.2.trans (min_le_left _ _)
  have hyd : y < δ := by have := hy.2.trans (min_le_right _ _); linarith
  have hd : dist (y, η) (0, η) < δ := by cas
  have hclose := hδprop (y, η) ⟨⟨hy.1, hyT⟩, hη⟩ (0, η) ⟨⟨le_rfl, hT.le⟩, hη⟩ hd
  have habs : |r (y, η) - r (0, η)| < c := by simpa only [Real.dist_eq] using hclose
  have hlo := (abs_lt.mp habs).1
  linarith [hzero η hη]

/-- Compact reference data give a collar `[0, τ]` with a positive lower bound on `A`, the margin
`A + B²/A > 2 + c`, and one bound `M` for every quantity used in the error transport. -/
theorem compact_reference_bounds {K : Set ℝ} (hK : IsCompact K)
    {T c : ℝ} (hT : 0 < T) (hc : 0 < c) {A B : Field}
    (hA : ContinuousOn A (Icc (0 : ℝ) T ×ˢ K))
    (hB : ContinuousOn B (Icc (0 : ℝ) T ×ˢ K))
    (hApos : ∀ p ∈ Icc (0 : ℝ) T ×ˢ K, 0 < A p)
    (hzero : ∀ η ∈ K, 2 + 2 * c ≤ A (0, η) + B (0, η) ^ 2 / A (0, η)) :
    ∃ τ α M : ℝ, 0 < τ ∧ τ ≤ T ∧ 0 < α ∧ 1 ≤ M ∧
      ∀ y ∈ Icc (0 : ℝ) τ, ∀ η ∈ K,
        α ≤ A (y, η) ∧ 2 + c < A (y, η) + B (y, η) ^ 2 / A (y, η) ∧
        A (y, η) + B (y, η) ^ 2 / A (y, η) ≤ M ∧
        |B (y, η)| ≤ M ∧ |B (y, η) / A (y, η)| ≤ M ∧
        |B (y, η) ^ 2 / A (y, η)| ≤ M := by
  let D := Icc (0 : ℝ) T ×ˢ K
  have hD : IsCompact D := isCompact_Icc.prod hK
  have hne : ∀ p ∈ D, A p ≠ 0 := fun p hp ↦ (hApos p hp).ne'
  have hR : ContinuousOn (fun p ↦ A p + B p ^ 2 / A p) D := hA.add ((hB.pow 2).div hA hne)
  obtain ⟨τ, hτ, hτT, hcollar⟩ := compact_reference_collar hK hT hc hR hzero
  obtain ⟨α, hα, hαbound⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) hD hA hApos
  let g : Field := fun p ↦ |B p| + |B p / A p| + |B p ^ 2 / A p| + |A p + B p ^ 2 / A p|
  have hg : ContinuousOn g D :=
    ((hB.abs.add ((hB.div hA hne).abs)).add (((hB.pow 2).div hA hne).abs)).add hR.abs
  obtain ⟨M, hM⟩ := (hD.image_of_continuousOn hg).bddAbove
  refine ⟨τ, α, max 1 M, hτ, hτT, hα, le_max_left _ _, ?_⟩
  intro y hy η hη
  have hp : (y, η) ∈ D := ⟨⟨hy.1, hy.2.trans hτT⟩, hη⟩
  have hb : g (y, η) ≤ max 1 M := (hM (mem_image_of_mem g hp)).trans (le_max_right _ _)
  dsimp only [g] at hb
  refine ⟨hαbound (y, η) hp, hcollar y hy η hη, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [le_abs_self (A (y, η) + B (y, η) ^ 2 / A (y, η)),
    abs_nonneg (B (y, η)), abs_nonneg (B (y, η) / A (y, η)), abs_nonneg (B (y, η) ^ 2 / A (y, η)),
    abs_nonneg (A (y, η) + B (y, η) ^ 2 / A (y, η))]

section NaturalReference

open ReferencePath
variable (N : ReferencePath.Input)

/-- On the natural part of the reference profile, `p₁,r` and `p₂,r` are the natural stress-free
coordinates `p₁` and `p₂`. -/
theorem referenceP_natural {δ : ℝ} (hδ : 0 < δ) (hδlim : 2 * δ < rampLimit)
    {y η : ℝ} (hy : y ≤ δ) (hη : η ∈ parameterInterval) :
    referenceP1 (FromReference.refLog N δ) (y, η) = NaturalEntrance.p1 N.f (N.fromLog (y, η)) ∧
    referenceP2 N.endpoint (FromReference.refLog N δ) (FromReference.refAxial N δ) (y, η) =
      NaturalEntrance.p2 N.f N.U (N.fromLog (y, η)) := by
  have hp : (y, η) ∈
      (earlyStrip rampLimit rampLimit_pos parameterInterval parameterInterval_open).carrier :=
    ⟨show y < rampLimit by linarith, hη⟩
  have hdF : radialPartial (FromReference.refLog N δ) (y, η) = radialPartial N.logF (y, η) := by
    simpa only [FromReference.refLog, slopeCutoff_one hδ hy, one_mul] using
      (radialPartial_hasDerivAt (logDomain parameterInterval parameterInterval_open)
        (FromReference.refLog_smooth N hδ hδlim) (p := (y, η)) ⟨mem_univ _, hη⟩).unique
      (continuation_hasDerivAt rampLimit_pos hδ hδlim parameterInterval_open N.logF_smooth
          (p := (y, η)) hη)
  have hdU : radialPartial (FromReference.refAxial N δ) (y, η) = radialPartial N.logU (y, η) := by
    simpa only [FromReference.refAxial, slopeCutoff_one hδ hy, one_mul] using
      (radialPartial_hasDerivAt (logDomain parameterInterval parameterInterval_open)
        (FromReference.refAxial_smooth N hδ hδlim) (p := (y, η)) ⟨mem_univ _, hη⟩).unique
      (continuation_hasDerivAt rampLimit_pos hδ hδlim parameterInterval_open N.logU_smooth
          (p := (y, η)) hη)
  have hf : referenceAngular (FromReference.refLog N δ) (y, η) = N.f (N.fromLog (y, η)) := by
    unfold referenceAngular FromReference.refLog
    rw [continuation_eq_natural rampLimit_pos hδ hδlim parameterInterval_open N.logF_smooth hη hy]
    exact Real.exp_log (N.fromLog_f_pos hp)
  constructor
  · rw [referenceP1, hdF, N.radialPartial_logF hp, ReferenceJetBounds.radialPartial_eq_partialY
      (N.f_smooth.contDiffAt ((NaturalProfile.domain_isOpen N.scale).mem_nhds (N.fromLog_mem hp)))]
    unfold NaturalEntrance.p1
    ring
  · rw [referenceP2, hdU, N.radialPartial_logU hp, ReferenceJetBounds.radialPartial_eq_partialY
      (N.U_smooth.contDiffAt ((NaturalProfile.domain_isOpen N.scale).mem_nhds (N.fromLog_mem hp)))]
    dsimp only [velocity]
    rw [hf]
    dsimp only [NaturalEntrance.p2, NaturalEntrance.ns, NaturalEntrance.angularVelocity, radius,
      Input.fromLog]
    ring

end NaturalReference

/-- The compact reference bounds of `compact_reference_bounds` for the constructed natural entrance
profile. The reference width is fixed while the activation width may shrink. -/
theorem natural_reference_bounds {h j σ Λ C : ℝ} {P0 : ℝ → ℝ}
    {d : NaturalAxisCoefficients.AnalyticInputs h j σ P0}
    (hΛ : 0 < Λ) (F : NaturalEntrance.EntranceProfile d Λ C)
    {δ : ℝ} (hδ : 0 < δ) (hδlim : 2 * δ < ReferencePath.rampLimit) :
    let N := ReferencePath.Input.ofNatural hΛ F.profile.family
    let A := referenceP1 (FromReference.refLog N δ)
    let B := referenceP2 N.endpoint (FromReference.refLog N δ) (FromReference.refAxial N δ)
    ∃ τ α M : ℝ, 0 < τ ∧ τ ≤ δ ∧ 0 < α ∧ 1 ≤ M ∧
      ∀ y ∈ Icc (0 : ℝ) τ, ∀ η ∈ Icc (-1 : ℝ) 1,
        α ≤ A (y, η) ∧ 2 + 1 / 8 < A (y, η) + B (y, η) ^ 2 / A (y, η) ∧
        A (y, η) + B (y, η) ^ 2 / A (y, η) ≤ M ∧
        |B (y, η)| ≤ M ∧ |B (y, η) / A (y, η)| ≤ M ∧ |B (y, η) ^ 2 / A (y, η)| ≤ M := by
  let N := ReferencePath.Input.ofNatural hΛ F.profile.family
  have hsub : Icc (0 : ℝ) δ ×ˢ Icc (-1 : ℝ) 1 ⊆
      (logDomain ReferencePath.parameterInterval ReferencePath.parameterInterval_open).carrier :=
    fun p hp ↦ ⟨mem_univ _, NaturalAxisCoefficients.original_interval_interior hp.2⟩
  have hAB := reference_coordinates_smooth N.endpoint_pos ReferencePath.parameterInterval_open
    (FromReference.refLog_smooth N hδ hδlim) (FromReference.refAxial_smooth N hδ hδlim)
  apply compact_reference_bounds isCompact_Icc hδ (by norm_num : (0 : ℝ) < 1 / 8)
    (hAB.1.continuousOn.mono hsub) (hAB.2.continuousOn.mono hsub)
  · intro p hp
    rw [(referenceP_natural N hδ hδlim hp.1.2
        (NaturalAxisCoefficients.original_interval_interior hp.2)).1]
    apply F.slope_positive
    · change (Λ * (N.fromLog p).1, p.2) ∈ NaturalEntrance.entranceSet
      have he : Real.exp p.1 < 41 / 40 := by
        have hy : p.1 < ReferencePath.rampLimit := by linarith [hp.1.2]
        simpa only [ReferencePath.rampLimit, Real.exp_log (by norm_num : (0 : ℝ) < 41 / 40)]
          using Real.exp_lt_exp.mpr hy
      have hid : Λ * (N.fromLog p).1 = 4 * Real.exp p.1 := N.fromLog_scaled p
      exact ⟨⟨by rw [hid]; positivity, by rw [hid]; linarith⟩, hp.2⟩
    · exact mul_pos N.endpoint_pos (Real.exp_pos p.1)
  · intro η hη
    have hr :=
        referenceP_natural N hδ hδlim hδ.le (NaturalAxisCoefficients.original_interval_interior hη)
    rw [hr.1, hr.2]
    have hm := F.cone_margin η hη
    rw [show (2 + 2 * (1 / 8) : ℝ) = 9 / 4 by norm_num]
    simpa only [NaturalEntrance.coneSize, ReferencePath.Input.fromLog, Real.exp_zero,
      mul_one, N, ReferencePath.Input.endpoint, ReferencePath.Input.ofNatural] using hm.le

/-- On its natural part, the reference profile's integral-defined stocks equal the reference
coordinates in log time. -/
theorem natural_reference_log_match {h j σ Λ C : ℝ} {P0 : ℝ → ℝ}
    {d : NaturalAxisCoefficients.AnalyticInputs h j σ P0}
    (hΛ : 0 < Λ) (F : NaturalProfile.ProfileFamily d Λ C) (hP0 : ContDiff ℝ ∞ P0)
    (hsmall : NaturalAxisData.SmallParameters h j)
    {δ : ℝ} (hδ : 0 < δ) (hδlim : 2 * δ < ReferencePath.rampLimit)
    {y η : ℝ} (hy : y ≤ δ) (hη : η ∈ Icc (-1 : ℝ) 1) :
    let N := ReferencePath.Input.ofNatural hΛ F
    let L := FromReference.refLog N δ
    let U := FromReference.refAxial N δ
    let I := ActivationStocks.FromReference.initial N hδ hδlim P0 hP0
    ActivationStocks.logViewOne h N.endpoint (referenceAngular L)
        (logHistory N.endpoint I (referenceAngular L) U) (y, η) = referenceP1 L (y, η) ∧
      ActivationStocks.logViewTwo h N.endpoint (referenceAngular L) U
        (logHistory N.endpoint I (referenceAngular L) U) (y, η) =
            referenceP2 N.endpoint L U (y, η) := by
  let N := ReferencePath.Input.ofNatural hΛ F
  have hηJ := NaturalAxisCoefficients.original_interval_interior hη
  have hm := ActivationStocks.reference_stocks_natural F hΛ hP0 hδ hδlim y hy hηJ
    (NaturalAxisData.L_pos hsmall hη).ne'
  have hv := ActivationStocks.FromReference.reference_stocks_logView N hδ hδlim h P0 hP0 y hηJ
  have hr := referenceP_natural N hδ hδlim hy hηJ
  exact ⟨hv.1.symm.trans (hm.1.trans hr.1.symm), hv.2.symm.trans (hm.2.trans hr.2.symm)⟩

/-- The first-collar statement of Proposition B.5 for the natural entrance: a ramp width and a
collar fraction, uniform in `κ₀ ∈ (0, 1)`, on which the cone test holds and `v_s > 2 + c/2` near the
edge. -/
theorem natural_initial_activation {h j σ Λ C : ℝ} {P0 : ℝ → ℝ}
    {d : NaturalAxisCoefficients.AnalyticInputs h j σ P0}
    (hΛ : 0 < Λ) (F : NaturalEntrance.EntranceProfile d Λ C)
    (hP0 : ContDiff ℝ ∞ P0) (hsmall : NaturalAxisData.SmallParameters h j)
    {δ : ℝ} (hδ : 0 < δ) (hδlim : 2 * δ < ReferencePath.rampLimit) :
    let N := ReferencePath.Input.ofNatural hΛ F.profile.family
    let L := FromReference.refLog N δ
    let U := FromReference.refAxial N δ
    let I := ActivationStocks.FromReference.initial N hδ hδlim P0 hP0
    ∃ Tstar θ : ℝ, 0 < Tstar ∧ Tstar ≤ δ ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ T ∈ Ioc (0 : ℝ) Tstar, ∀ κ ∈ Ioo (0 : ℝ) 1,
        ∀ y ∈ Ioc (0 : ℝ) T, ∀ η ∈ Icc (-1 : ℝ) 1,
          activation T κ y ≤ activatedProjection h N.endpoint I L U T κ (y, η) -
            shearSize T κ N.endpoint L U (y, η) ∧
          2 + 1 / 32 < activatedProjection h N.endpoint I L U T κ (y, η) ∧
          (shearSize T κ N.endpoint L U (y, η) - 2) *
              activatedCross h N.endpoint I L U T κ (y, η) ^ 2 <
            2 * (activatedProjection h N.endpoint I L U T κ (y, η) -
              shearSize T κ N.endpoint L U (y, η)) ^ 2 ∧
          shearSize T κ N.endpoint L U (y, η) <
            coneBound (activatedProjection h N.endpoint I L U T κ (y, η))
              (activatedCross h N.endpoint I L U T κ (y, η)) ∧
          (y ≤ θ * T → 2 + 1 / 16 < shearSize T κ N.endpoint L U (y, η)) := by
  let N := ReferencePath.Input.ofNatural hΛ F.profile.family
  let L := FromReference.refLog N δ
  let U := FromReference.refAxial N δ
  let I := ActivationStocks.FromReference.initial N hδ hδlim P0 hP0
  have hL := FromReference.refLog_smooth N hδ hδlim
  have hU := FromReference.refAxial_smooth N hδ hδlim
  have hi := ActivationStocks.FromReference.initial_smooth N hδ hδlim P0 hP0
  have hKJ : Icc (-1 : ℝ) 1 ⊆ ReferencePath.parameterInterval :=
      NaturalAxisCoefficients.original_interval_interior
  have hcoef (η) (hη : η ∈ ReferencePath.parameterInterval) : NaturalAxisData.L h η ≠ 0 :=
    (NaturalAxisCoefficients.L_pos_on_window (NaturalAxisRange.ofSmall hsmall)
        ⟨hη.1.le, hη.2.le⟩).ne'
  obtain ⟨τ, α, M, hτ, hτδ, hα, hM, hb⟩ := natural_reference_bounds hΛ F hδ hδlim
  let T0 := min τ 1
  have hT0 : 0 < T0 := lt_min hτ zero_lt_one
  have hT0τ : T0 ≤ τ := min_le_left _ _
  have hT0δ : T0 ≤ δ := hT0τ.trans hτδ
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨Cerr, hCerr, he⟩ := activated_comparisons h N.endpoint_pos I
    ReferencePath.parameterInterval_open isCompact_Icc hKJ hL hU hi hcoef (min_le_right τ 1) hM0
    (fun y hy η hη ↦ have hx := hb y ⟨hy.1, hy.2.trans hT0τ⟩ η hη
      ⟨(hα.trans_le hx.1).ne', hx.2.2.2⟩)
    fun y hy η hη ↦
      natural_reference_log_match hΛ F.profile.family hP0 hsmall hδ hδlim (hy.2.trans hT0δ) hη
  obtain ⟨Tstar, θ, hTs, hTs0, hθ, hθ1, hcone⟩ :=
    uniform_ramp_from_comparison (r := referenceSize N.endpoint L U) (by norm_num : (0 : ℝ) < 1 / 8)
      hM0 hCerr hT0 (fun y hy η hη ↦ have hx := hb y ⟨hy.1, hy.2.trans hT0τ⟩ η hη
        ⟨hx.2.1.le, hx.2.2.1⟩) he
  refine ⟨Tstar, θ, hTs, hTs0.trans hT0δ, hθ, hθ1, ?_⟩
  simpa only [show ((1 / 8 : ℝ) / 4) = 1 / 32 by norm_num,
    show ((1 / 8 : ℝ) / 2) = 1 / 16 by norm_num] using hcone

/-- The stress direction of (B.30) and (B.31): the stress divided by `e_a` extends smoothly to the
inner edge, where its first component and its angular margin have one positive lower bound,
uniform in the activation parameters. -/
theorem natural_activation_direction {h j σ Λ C : ℝ} {P0 : ℝ → ℝ}
    {d : NaturalAxisCoefficients.AnalyticInputs h j σ P0}
    (hΛ : 0 < Λ) (F : NaturalEntrance.EntranceProfile d Λ C)
    (hP0 : ContDiff ℝ ∞ P0) (hsmall : NaturalAxisData.SmallParameters h j)
    {δ : ℝ} (hδ : 0 < δ) (hδlim : 2 * δ < ReferencePath.rampLimit) :
    let N := ReferencePath.Input.ofNatural hΛ F.profile.family
    let L := FromReference.refLog N δ
    let U := FromReference.refAxial N δ
    let I := ActivationStocks.FromReference.initial N hδ hδlim P0 hP0
    ∃ D : ActivationBounds.ScaledPoint → ℝ × ℝ, ∃ ε : ℝ,
      ContDiffOn ℝ ∞ D (ActivationBounds.scaledDomain ReferencePath.parameterInterval) ∧ 0 < ε ∧
      (∀ κ T η : ℝ, η ∈ Icc (-1 : ℝ) 1 →
        ε ≤ (D ((κ, T), (0, η))).1 ∧
        ε ≤ (D ((κ, T), (0, η))).1 +
          (referenceP2 N.endpoint L U (0, η) / referenceP1 L (0, η)) *
            (D ((κ, T), (0, η))).2 - 2 * referenceAngular L (0, η)) ∧
      ∀ T : ℝ, 0 < T → ∀ κ u η : ℝ, T * u ∈ Icc (0 : ℝ) δ → η ∈ Icc (-1 : ℝ) 1 →
        activatedStress h N.endpoint I L U T κ (T * u, η) =
          (activation 1 κ u * (D ((κ, T), (u, η))).1,
            activation 1 κ u * (D ((κ, T), (u, η))).2) := by
  let N := ReferencePath.Input.ofNatural hΛ F.profile.family
  let L := FromReference.refLog N δ
  let U := FromReference.refAxial N δ
  let I := ActivationStocks.FromReference.initial N hδ hδlim P0 hP0
  let K := Icc (-1 : ℝ) 1
  have hL := FromReference.refLog_smooth N hδ hδlim
  have hU := FromReference.refAxial_smooth N hδ hδlim
  have hi := ActivationStocks.FromReference.initial_smooth N hδ hδlim P0 hP0
  have hKJ : K ⊆ ReferencePath.parameterInterval :=
      NaturalAxisCoefficients.original_interval_interior
  have hcoef (η) (hη : η ∈ ReferencePath.parameterInterval) : NaturalAxisData.L h η ≠ 0 :=
    (NaturalAxisCoefficients.L_pos_on_window (NaturalAxisRange.ofSmall hsmall)
        ⟨hη.1.le, hη.2.le⟩).ne'
  obtain ⟨D, hD, hedge, hfactor⟩ := exists_stress_direction h N.endpoint_pos I
    ReferencePath.parameterInterval_open hKJ hL hU hi hcoef fun y hy η hη ↦
      natural_reference_log_match hΛ F.profile.family hP0 hsmall hδ hδlim hy.2 hη
  obtain ⟨τ, α, M, hτ, _, hα, _, hb⟩ := natural_reference_bounds hΛ F hδ hδlim
  have hmap : Set.MapsTo (fun η : ℝ ↦ (0, η)) K
      (logDomain ReferencePath.parameterInterval ReferencePath.parameterInterval_open).carrier :=
    fun η hη ↦ ⟨mem_univ _, hKJ hη⟩
  have hAB := reference_coordinates_smooth N.endpoint_pos ReferencePath.parameterInterval_open hL hU
  have hA : ContinuousOn (fun η ↦ referenceP1 L (0, η)) K :=
    hAB.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmap
  have hB : ContinuousOn (fun η ↦ referenceP2 N.endpoint L U (0, η)) K :=
    hAB.2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmap
  have hF : ContinuousOn (fun η ↦ referenceAngular L (0, η)) K :=
    hL.exp.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmap
  have hApos (η) (hη : η ∈ K) : 0 < referenceP1 L (0, η) :=
      hα.trans_le (hb 0 ⟨le_rfl, hτ.le⟩ η hη).1
  let first : ℝ → ℝ := fun η ↦ referenceAngular L (0, η) * referenceP1 L (0, η)
  let margin : ℝ → ℝ := fun η ↦ referenceAngular L (0, η) *
    (referenceP1 L (0, η) + referenceP2 N.endpoint L U (0, η) ^ 2 / referenceP1 L (0, η) - 2)
  have hfirst : ContinuousOn first K := hF.mul hA
  have hmargin : ContinuousOn margin K := hF.mul
    ((hA.add ((hB.pow 2).div hA (fun η hη ↦ (hApos η hη).ne'))).sub continuousOn_const)
  obtain ⟨ε1, hε1, hbound1⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) isCompact_Icc hfirst
    (fun η hη ↦ mul_pos (Real.exp_pos _) (hApos η hη))
  obtain ⟨ε2, hε2, hbound2⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) isCompact_Icc hmargin
    fun η hη ↦ mul_pos (Real.exp_pos _) (by linarith [(hb 0 ⟨le_rfl, hτ.le⟩ η hη).2.1])
  refine ⟨D, min ε1 ε2, hD, lt_min hε1 hε2, fun κ T η hη ↦ ?_, hfactor⟩
  rw [hedge]
  refine ⟨(min_le_left _ _).trans (hbound1 η hη), ?_⟩
  have hid : referenceAngular L (0, η) * referenceP1 L (0, η) +
      (referenceP2 N.endpoint L U (0, η) / referenceP1 L (0, η)) *
        (referenceAngular L (0, η) * referenceP2 N.endpoint L U (0, η)) -
          2 * referenceAngular L (0, η) = margin η := by ring
  exact (min_le_right _ _).trans (hid ▸ hbound2 η hη)

end NavierStokes.ActivationCone
