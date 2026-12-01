/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Activation.RampFields
import Core.Calculus.IteratedDeriv
public import NavierStokes.Profiles.Reference.JetBounds

/-!
# Endpoint bounds for the last two ramps of the reference continuation

The ramp fields continue the reference profile of Proposition B.5 from the first activation
collar to `X_i = 110`, where `a = 4/5` and `D_X U = 0`. Their quantitative part is Lemma B.7:
the endpoint quantities `ℓ_i = log(C E(X_i, ·))` and `G_i = U(X_i, ·)` satisfy (B.32), with
constants fixed after `Λ` and before the amplitude `C`, and the continuation error is
`O(T + κ₀ + w₁ + w₂)` in every parameter order.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma B.7: the endpoint bounds (B.32).
-/

public section

noncomputable section

namespace NavierStokes.TransitionRamp

open Set Filter MeasureTheory ProfileHistories StressActivation
open scoped Topology ContDiff

namespace StockReference

variable {J : Set ℝ} (R : StockReference J)

/-- The log interval between `X_b = 100` and `X_i = 110` has length `log(11/10)`. -/
private theorem finalTime_sub_bigTime : R.finalTime - R.bigTime = Real.log (11 / 10 : ℝ) := by
  unfold finalTime bigTime
  rw [Real.log_div (by norm_num) R.radius0_pos.ne', Real.log_div (by norm_num) R.radius0_pos.ne']
  calc
    _ = Real.log 110 - Real.log 100 := by ring
    _ = Real.log (110 / 100 : ℝ) := (Real.log_div (by norm_num) (by norm_num)).symm
    _ = _ := by norm_num

/-- The axial cutoff starts strictly before the endpoint. -/
theorem finalTime_gt_bigTime : R.bigTime < R.finalTime := by
  have hp : 0 < Real.log (11 / 10 : ℝ) := Real.log_pos (by norm_num)
  linarith [R.finalTime_sub_bigTime]

/-- If the cutoff starts at positive log time, then `X₀ < 100`. -/
theorem radius0_lt_100 (hb : 0 < R.bigTime) : R.radius0 < 100 := by
  have he := Real.exp_lt_exp.mpr hb
  rw [Real.exp_zero, bigTime, Real.exp_log (div_pos (by norm_num) R.radius0_pos)] at he
  simpa only [one_mul] using (lt_div_iff₀ R.radius0_pos).mp he

/-- Radii `X ≥ 110` lie at or beyond the endpoint log time. -/
private theorem finalTime_le_logTime {X : ℝ} (hX : 110 ≤ X) : R.finalTime ≤ R.logTime X :=
  Real.log_le_log (div_pos (by norm_num) R.radius0_pos)
    (div_le_div_of_nonneg_right hX R.radius0_pos.le)

/-- For `X ≥ 110` the axial velocity is held at `G_i`. -/
theorem physicalU_held {T κ w₁ X η : ℝ}
    (hw₁ : 0 < w₁) (hstart : R.bigTime + w₁ ≤ R.finalTime)
    (hR : R.radius0 < 110) (hX : 110 ≤ X) :
    R.physicalU T κ w₁ (X, η) = R.endpointU T κ w₁ η := by
  rw [physicalU, ite_eq_right (not_le.mpr (hR.trans_le hX))]
  exact axialField_hold hw₁ R.initialU hstart (R.finalTime_le_logTime hX)

/-- For `X ≥ 110`, `φ = C⁻¹ exp(log(X/110)/10 + ℓ_i) / √(2X)`, the form entering the transition
(B.34). -/
theorem physicalF_held (hJ : IsOpen J) {T κ w₁ w₂ C X η : ℝ}
    (hw₂ : 0 < w₂) (hstart : R.bigTime + w₁ + w₂ ≤ R.finalTime)
    (hR : R.radius0 < 110) (hC : 0 < C) (hX : 110 ≤ X) (hη : η ∈ J) :
    R.physicalF T κ w₁ w₂ (X, η) =
      C⁻¹ * Real.exp (Real.log (X / 110) / 10 + R.endpointLog T κ w₁ w₂ C η) /
          Real.sqrt (2 * X) := by
  have hXp : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hs : 0 < Real.sqrt (2 * X) := Real.sqrt_pos.2 (by positivity)
  have hF : R.physicalF T κ w₁ w₂ (X, η) =
      Real.exp (R.logAmplitude T κ w₁ w₂ (R.finalTime, η) - (2 / 5 : ℝ) * Real.log (X / 110)) := by
    rw [physicalF, ite_eq_right (not_le.mpr (hR.trans_le hX))]
    change Real.exp (logField T κ R.bigTime w₁ w₂ R.initialLog R.angularStock (R.logTime X, η)) = _
    rw [logField_hold (T := T) (κ := κ) hw₂ hJ R.initialLog (R.angularStock_smooth hJ)
      hstart (R.finalTime_le_logTime hX) hη]
    have ht : R.logTime X - R.finalTime = Real.log (X / 110) := by
      unfold logTime finalTime
      rw [Real.log_div hXp.ne' R.radius0_pos.ne', Real.log_div (by norm_num) R.radius0_pos.ne',
        Real.log_div hXp.ne' (by norm_num)]
      ring
    rw [ht]
    rfl
  have hlog : Real.log C + Real.log (Real.sqrt (2 * X)) +
      (R.logAmplitude T κ w₁ w₂ (R.finalTime, η) - (2 / 5 : ℝ) * Real.log (X / 110)) =
      Real.log (X / 110) / 10 + R.endpointLog T κ w₁ w₂ C η := by
    rw [Real.log_sqrt (by positivity : 0 ≤ 2 * X), Real.log_mul (by norm_num) hXp.ne',
      Real.log_div hXp.ne' (by norm_num)]
    unfold endpointLog
    rw [show (220 : ℝ) = 2 * 110 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hv : C * Real.sqrt (2 * X) * R.physicalF T κ w₁ w₂ (X, η) =
      Real.exp (Real.log (X / 110) / 10 + R.endpointLog T κ w₁ w₂ C η) := by
    calc
      _ = Real.exp (Real.log C) * Real.exp (Real.log (Real.sqrt (2 * X))) *
          Real.exp
              (R.logAmplitude T κ w₁ w₂ (R.finalTime, η) - (2 / 5 : ℝ) * Real.log (X / 110)) := by
        rw [Real.exp_log hC, Real.exp_log hs, hF]
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, hlog]
  apply (eq_div_iff hs.ne').mpr
  rw [← hv]
  field_simp

/-- Smallness of the continuation in the logarithmic variable, uniformly over the compact parameter
set `K` and orders `n ≤ N`. -/
structure SmallLogControl (K : Set ℝ) (N : ℕ) (ε T κ w₁ w₂ : ℝ) : Prop where
  /-- Both final ramps end before `X_i`. -/
  finish_before : R.bigTime + w₁ + w₂ < R.finalTime
  /-- The parameter jets of `U - U(X₀)` are below `ε` up to `X_i`. -/
  axial_jets : ∀ y ∈ Icc (0 : ℝ) R.finalTime, ∀ η ∈ K, ∀ n ≤ N,
    |iteratedDeriv n (fun ξ ↦ R.axialVelocity T κ w₁ (y, ξ) - R.initialU ξ) η| < ε
  /-- The positive-order parameter jets of `log φ - log φ(X₀)` are below `ε` up to `X_i`. -/
  positive_log_jets : ∀ y ∈ Icc (0 : ℝ) R.finalTime, ∀ η ∈ K, ∀ n ≤ N, 0 < n →
    |iteratedDeriv n (fun ξ ↦ R.logAmplitude T κ w₁ w₂ (y, ξ) - R.initialLog ξ) η| < ε
  /-- The value of `log φ - log φ(X₀)` is below `ε` until the end of the angular interpolation. -/
  log_value : ∀ y ∈ Icc (0 : ℝ) (R.bigTime + w₁ + w₂), ∀ η ∈ K,
    |R.logAmplitude T κ w₁ w₂ (y, η) - R.initialLog η| < ε

/-- With the reference fixed, there are thresholds `T₀, κ₀, w₀` such that every activation width
`T < T₀`, retained shear `κ < κ₀`, and final widths `w₁, w₂ < w₀` give `SmallLogControl`. The
constants come from compact bounds on the reference stocks. -/
private theorem exists_small_log_control (hJ : IsOpen J) {K : Set ℝ} (hK : IsCompact K)
    (hKJ : K ⊆ J) (N : ℕ) (hb : 0 ≤ R.bigTime) {Tmax ε : ℝ}
    (hTmax : 0 < Tmax) (hε : 0 < ε) :
    ∃ T0 > 0, ∃ κ0 > 0, ∃ w0 > 0, T0 ≤ Tmax ∧ κ0 < 1 ∧
      2 * w0 < R.finalTime - R.bigTime ∧
      ∀ T ∈ Ioo (0 : ℝ) T0, ∀ κ ∈ Ico (0 : ℝ) κ0,
      ∀ w₁ ∈ Ioo (0 : ℝ) w0, ∀ w₂ ∈ Ioo (0 : ℝ) w0,
        R.SmallLogControl K N ε T κ w₁ w₂ := by
  obtain ⟨Ma, hMa, ha⟩ := compact_stock_jet_bound hJ hK hKJ (R.angularStock_smooth hJ) R.finalTime N
  obtain ⟨Mu, hMu, hu⟩ := compact_stock_jet_bound hJ hK hKJ (R.axialStock_smooth hJ) R.finalTime N
  let M := Ma + Mu + 1
  have hM : 0 < M := by dsimp [M]; linarith
  have haM : Ma ≤ M := by dsimp [M]; linarith
  have huM : Mu ≤ M := by dsimp [M]; linarith
  have hf : 0 < R.finalTime := lt_of_le_of_lt hb R.finalTime_gt_bigTime
  let s := ε / (4 * M * (1 + R.finalTime))
  have hs : 0 < s := div_pos hε (by positivity)
  let T0 := min Tmax s
  let κ0 := min (1 / 2 : ℝ) s
  let w0 := min ((R.finalTime - R.bigTime) / 4) (ε / 4)
  have hw0 : 0 < w0 := lt_min (div_pos (sub_pos.mpr R.finalTime_gt_bigTime) (by norm_num))
    (div_pos hε (by norm_num))
  refine ⟨T0, lt_min hTmax hs, κ0, lt_min (by norm_num) hs, w0, hw0,
    min_le_left _ _, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_, ?_⟩
  · have hw := min_le_left ((R.finalTime - R.bigTime) / 4) (ε / 4)
    dsimp only [w0]
    linarith [R.finalTime_gt_bigTime]
  intro T hT κ hκ w₁ hw₁ w₂ hw₂
  have hTs : T < s := hT.2.trans_le (min_le_right _ _)
  have hκs : κ < s := hκ.2.trans_le (min_le_right _ _)
  have hκ1 : κ ∈ Icc (0 : ℝ) 1 :=
    ⟨hκ.1, hκ.2.le.trans ((min_le_left _ _).trans (by norm_num))⟩
  have hws : w₁ + w₂ < R.finalTime - R.bigTime := by grind
  have hwe : w₁ + w₂ < ε / 2 := by grind
  have hcontrol (y : ℝ) (hy : y ∈ Icc (0 : ℝ) R.finalTime) : M * (T + κ * y) < ε / 4 := by
    have hky : κ * y ≤ s * R.finalTime := mul_le_mul hκs.le hy.2 hy.1 hs.le
    have hsum : T + κ * y < s * (1 + R.finalTime) := by nlinarith
    have hm := mul_lt_mul_of_pos_left hsum hM
    have he : M * (s * (1 + R.finalTime)) = ε / 4 := by grind
    rwa [he] at hm
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · intro y hy η hη n hn
    have hv := axialField_jet_error_bound hJ (R.axialStock_smooth hJ) R.initialU
      (b := R.bigTime) (w := w₁) hT.1 hκ1 hy.1 (hKJ hη) hM.le n
      (fun t ht ↦ (hu n hn t ⟨ht.1, ht.2.trans hy.2⟩ η hη).trans huM)
    exact hv.trans_lt ((hcontrol y hy).trans (by linarith))
  · intro y hy η hη n hn hn0
    have hv := logField_positive_jet_error_bound hJ (R.angularStock_smooth hJ) R.initialLog
      (b := R.bigTime) (w₁ := w₁) (w₂ := w₂) hT.1 hκ1 hy.1 (hKJ hη) hM.le (Nat.ne_of_gt hn0)
      (fun t ht ↦ (ha n hn t ⟨ht.1, ht.2.trans hy.2⟩ η hη).trans haM)
    exact hv.trans_lt ((hcontrol y hy).trans (by linarith))
  · intro y hy η hη
    have hyf : y ∈ Icc (0 : ℝ) R.finalTime := ⟨hy.1, hy.2.trans (by linarith)⟩
    have hv := logField_value_error_bound hJ (R.angularStock_smooth hJ) R.initialLog
      hT.1 hκ1 hb hw₁.1.le hw₂.1 hy.1 hy.2 (hKJ hη) hM.le
      (fun t ht ↦ (ha 0 (Nat.zero_le N) t ⟨ht.1, ht.2.trans hyf.2⟩ η hη).trans haM)
    exact hv.trans_lt (by nlinarith [hcontrol y hyf])

/-- The same smallness as `SmallLogControl`, stated for the physical fields on `[X₀, X_i]`. -/
structure SmallPhysicalControl (K : Set ℝ) (N : ℕ) (ε T κ w₁ w₂ : ℝ) : Prop where
  /-- Both final ramps end before `X_i`. -/
  finish_before : R.bigTime + w₁ + w₂ < R.finalTime
  /-- The parameter jets of `U - U(X₀)` are below `ε` on `[X₀, 110]`. -/
  axial_jets : ∀ X ∈ Icc R.radius0 (110 : ℝ), ∀ η ∈ K, ∀ n ≤ N,
    |iteratedDeriv n (fun ξ ↦ R.physicalU T κ w₁ (X, ξ) - R.initialU ξ) η| < ε
  /-- The positive-order parameter jets of `log φ - log φ(X₀)` are below `ε` on `[X₀, 110]`. -/
  positive_log_jets : ∀ X ∈ Icc R.radius0 (110 : ℝ), ∀ η ∈ K, ∀ n ≤ N, 0 < n →
    |iteratedDeriv n (fun ξ ↦ Real.log (R.physicalF T κ w₁ w₂ (X, ξ)) - R.initialLog ξ) η| < ε
  /-- The value of `log φ - log φ(X₀)` is below `ε` until the end of the angular interpolation. -/
  log_value : ∀ X ∈ Icc R.radius0 (radius R.radius0 (R.bigTime + w₁ + w₂)), ∀ η ∈ K,
    |Real.log (R.physicalF T κ w₁ w₂ (X, η)) - R.initialLog η| < ε

end StockReference

section PhysicalEstimates

open NaturalProfile ReferencePath

variable {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : NaturalAxisCoefficients.AnalyticInputs h j σ P0}
    (F : ProfileFamily d Λ C) (hΛ : 0 < Λ) (hsmall : NaturalAxisData.SmallParameters h j)
    {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit) (hP0 : ContDiff ℝ ∞ P0)

/-- For the natural reference, one set of thresholds gives both logarithmic and physical control,
with `T₀ ≤ δ`. -/
theorem exists_joint_small_control {K : Set ℝ} (hK : IsCompact K)
    (hKJ : K ⊆ parameterInterval) (N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hb : δ ≤ (ofNatural F hΛ hsmall hδ hδT hP0).bigTime) :
    let R := ofNatural F hΛ hsmall hδ hδT hP0
    ∃ T0 > 0, ∃ κ0 > 0, ∃ w0 > 0, T0 ≤ δ ∧ κ0 < 1 ∧
      2 * w0 < R.finalTime - R.bigTime ∧
      ∀ T ∈ Ioo (0 : ℝ) T0, ∀ κ ∈ Ico (0 : ℝ) κ0,
      ∀ w₁ ∈ Ioo (0 : ℝ) w0, ∀ w₂ ∈ Ioo (0 : ℝ) w0,
        R.SmallLogControl K N ε T κ w₁ w₂ ∧ R.SmallPhysicalControl K N ε T κ w₁ w₂ := by
  let R := ofNatural F hΛ hsmall hδ hδT hP0
  obtain ⟨T0, hT0, κ0, hκ0, w0, hw0, hTδ, hκ1, hwgap, hcontrol⟩ :=
    R.exists_small_log_control parameterInterval_open hK hKJ N (hδ.le.trans hb) hδ hε
  refine ⟨T0, hT0, κ0, hκ0, w0, hw0, hTδ, hκ1, hwgap, ?_⟩
  intro T hT κ hκ w₁ hw₁ w₂ hw₂
  have hc := hcontrol T hT κ hκ w₁ hw₁ w₂ hw₂
  refine ⟨hc, ?_⟩
  let A := Input.ofNatural hΛ F
  have hclock (X : ℝ) (hX : X ∈ Icc R.radius0 (110 : ℝ)) :
      R.logTime X ∈ Icc (0 : ℝ) R.finalTime := by
    have hp : 0 < X := R.radius0_pos.trans_le hX.1
    refine ⟨?_, ?_⟩
    · change 0 ≤ A.logTime X
      exact (A.le_logTime_iff hp).mpr (by simp only [Real.exp_zero, mul_one]; exact hX.1)
    · exact Real.log_le_log (div_pos hp R.radius0_pos)
        (div_le_div_of_nonneg_right hX.2 R.radius0_pos.le)
  have hUeq (X η : ℝ) (hX : 0 < X) (hη : η ∈ K) :
      (fun ξ ↦ R.physicalU T κ w₁ (X, ξ) - R.initialU ξ) =ᶠ[𝓝 η]
        (fun ξ ↦ R.axialVelocity T κ w₁ (R.logTime X, ξ) - R.initialU ξ) := by
    filter_upwards [parameterInterval_open.mem_nhds (hKJ hη)] with ξ hξ
    exact congrArg (fun z ↦ z - R.initialU ξ)
      (physical_eq_log F hΛ hsmall hδ hδT hP0 hT.1 hb hw₁.1 hw₂.1 (p := (X, ξ)) hξ hX).2
  have hLeq (X η : ℝ) (hX : 0 < X) (hη : η ∈ K) :
      (fun ξ ↦ Real.log (R.physicalF T κ w₁ w₂ (X, ξ)) - R.initialLog ξ) =ᶠ[𝓝 η]
        (fun ξ ↦ R.logAmplitude T κ w₁ w₂ (R.logTime X, ξ) - R.initialLog ξ) := by
    filter_upwards [parameterInterval_open.mem_nhds (hKJ hη)] with ξ hξ
    rw [(physical_eq_log F hΛ hsmall hδ hδT hP0 hT.1 hb hw₁.1 hw₂.1 (p := (X, ξ)) hξ hX).1,
      Real.log_exp]
    rfl
  refine ⟨hc.finish_before, ?_, ?_, ?_⟩
  · intro X hX η hη n hn
    rw [(hUeq X η (R.radius0_pos.trans_le hX.1) hη).iteratedDeriv_eq n]
    exact hc.axial_jets (R.logTime X) (hclock X hX) η hη n hn
  · intro X hX η hη n hn hn0
    rw [(hLeq X η (R.radius0_pos.trans_le hX.1) hη).iteratedDeriv_eq n]
    exact hc.positive_log_jets (R.logTime X) (hclock X hX) η hη n hn hn0
  · intro X hX η hη
    have hp : 0 < X := R.radius0_pos.trans_le hX.1
    have hy0 : 0 ≤ R.logTime X := (A.le_logTime_iff hp).mpr
      (by simp only [Real.exp_zero, mul_one]; exact hX.1)
    have hyend : R.logTime X ≤ R.bigTime + w₁ + w₂ := (A.logTime_le_iff hp).mpr hX.2
    rw [(physical_eq_log F hΛ hsmall hδ hδT hP0 hT.1 hb hw₁.1 hw₂.1 (p := (X, η)) (hKJ hη) hp).1,
      Real.log_exp]
    exact hc.log_value (R.logTime X) ⟨hy0, hyend⟩ η hη

end PhysicalEstimates

section EndpointEstimates

open NaturalProfile NaturalAxisCoefficients ReferencePath

variable {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
    (F : ProfileFamily d Λ C) (hΛ : 0 < Λ) (hsmall : NaturalAxisData.SmallParameters h j)
    {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit) (hP0 : ContDiff ℝ ∞ P0)

/-- The initial log amplitude of the natural reference is `log φ` of the natural family at its
endpoint. -/
theorem initialLog_natural (η : ℝ) :
    (ofNatural F hΛ hsmall hδ hδT hP0).initialLog η =
      Real.log (F.f ((Input.ofNatural hΛ F).endpoint, η)) := by
  change Real.log ((Input.ofNatural hΛ F).refF δ ((Input.ofNatural hΛ F).endpoint, η)) = _
  rw [(Input.ofNatural hΛ F).refF_eq_natural_initial δ le_rfl]
  rfl

/-- The initial axial velocity of the natural reference is `U` of the natural family at its
endpoint. -/
private theorem initialU_natural (η : ℝ) :
    (ofNatural F hΛ hsmall hδ hδT hP0).initialU η =
      F.U ((Input.ofNatural hΛ F).endpoint, η) :=
  (Input.ofNatural hΛ F).refU_eq_natural_initial δ le_rfl

/-- The analytic endpoint `X₀ = 4/Λ` rescales to `Y = 4`. -/
theorem endpoint_rescale (η : ℝ) :
    NaturalProfile.rescalePoint Λ ((Input.ofNatural hΛ F).endpoint, η) = (4, η) :=
  Prod.ext ((Input.ofNatural hΛ F).scale_endpoint) rfl

omit F in
/-- The normalized initial log amplitude `log C + log φ(X₀)` is `Λ ϑ(η) + log Φ(4, η)`, the phase
plus the log of the coefficient profile. -/
private theorem normalized_initialLog_formula (E : NaturalEntrance.CoefficientProfile d Λ C)
    (hC : 0 < C) {η : ℝ}
    (hφ : AxisEvaluation.profile window d.coefficients.epsilon E.coefficients.1 (4, η) ≠ 0) :
    Real.log C + (ofNatural E.family hΛ hsmall hδ hδT hP0).initialLog η =
      Λ * realPhase h j σ η +
          Real.log
          (AxisEvaluation.profile window d.coefficients.epsilon E.coefficients.1 (4, η)) := by
  rw [initialLog_natural E.family hΛ hsmall hδ hδT hP0 η, E.f_eq]
  change Real.log C + Real.log (realAmplitude h j σ Λ C η *
    AxisEvaluation.profile window d.coefficients.epsilon E.coefficients.1
      (NaturalProfile.rescalePoint Λ ((Input.ofNatural hΛ E.family).endpoint, η))) = _
  rw [endpoint_rescale E.family hΛ η,
    Real.log_mul (realAmplitude_pos h j σ Λ hC η).ne' hφ]
  unfold realAmplitude
  rw [Real.log_div (Real.exp_pos _).ne' hC.ne', Real.log_exp]
  ring

omit F in
/-- The `n`-th parameter jet of `U(X₀) - U_*` is at most `C_n^nat / Λ`, the first term of (B.32). -/
theorem initialU_error_jet_bound (E : NaturalEntrance.CoefficientProfile d Λ C) (n : ℕ)
    {η : ℝ} (hη : η ∈ parameterInterval) :
    |iteratedDeriv n (fun ξ ↦ (ofNatural E.family hΛ hsmall hδ hδT hP0).initialU ξ -
      NaturalAxisData.U j ξ) η| ≤ ReferenceJetBounds.jetConstant d.coefficients 0 n / Λ := by
  have he :
      (fun ξ ↦ (ofNatural E.family hΛ hsmall hδ hδT hP0).initialU ξ - NaturalAxisData.U j ξ) =
      fun ξ ↦ (1 / Λ) *
          AxisEvaluation.profile window d.coefficients.epsilon E.coefficients.2 (4, ξ) := by
    funext ξ
    rw [initialU_natural E.family hΛ hsmall hδ hδT hP0 ξ, E.U_eq]
    change NaturalAxisData.U j ξ + (1 / Λ) * AxisEvaluation.profile window d.coefficients.epsilon
      E.coefficients.2 (NaturalProfile.rescalePoint Λ ((Input.ofNatural hΛ E.family).endpoint, ξ)) -
          _ = _
    rw [endpoint_rescale E.family hΛ ξ]
    ring
  have hj : iteratedDeriv n (fun ξ ↦ AxisEvaluation.profile window d.coefficients.epsilon
      E.coefficients.2 (4, ξ)) η =
      AxisEvaluation.mixedSeries window d.coefficients.epsilon E.coefficients.2 0 n (4, η) := by
    simpa only [AxisEvaluation.mixedSeries_zero, Nat.zero_add] using
      AxisEvaluation.iteratedDeriv_eta window d.coefficients.epsilon_pos E.coefficients.2 0 0 n
        (by norm_num : (4 : ℝ) ∈ Ioo (-20 : ℝ) 20) hη
  rw [he, iteratedDeriv_const_mul_field, hj, abs_mul, abs_of_pos (one_div_pos.mpr hΛ)]
  have hb := (ReferenceJetBounds.coefficient_jet_bound d.coefficients E.coefficients E.norm_ball
    0 n (p := (4, η)) (by norm_num)).2
  convert! mul_le_mul_of_nonneg_left hb (one_div_nonneg.mpr hΛ.le) using 1
  ring

end EndpointEstimates

/-! ## Uniform higher jets before choosing the normalization -/

/-- A smooth function on an open set has uniformly bounded first `N` derivatives on a compact
subset. -/
theorem compact_scalar_jets {J K : Set ℝ} (hJ : IsOpen J) (hK : IsCompact K)
    (hKJ : K ⊆ J) {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g J) (N : ℕ) :
    ∃ M ≥ 0, ∀ n ≤ N, ∀ η ∈ K, |iteratedDeriv n g η| ≤ M := by
  have hfield : ContDiffOn ℝ ∞ (fun p : Point ↦ g p.2) (logDomain J hJ).carrier :=
    hg.comp contDiffOn_snd (fun _ hp ↦ hp.2)
  obtain ⟨M, hM, hb⟩ := compact_stock_jet_bound hJ hK hKJ hfield 0 N
  refine ⟨M, hM, ?_⟩
  intro n hn η hη
  have hv := hb n hn 0 ⟨le_rfl, le_rfl⟩ η hη
  rw [parameterJet_eq_iteratedDeriv hJ hfield n (hKJ hη)] at hv
  exact hv

/-- Faà di Bruno bound for a composition: if the first `n` derivatives of `g` at `f x` are at most
`B` and the `i`-th derivative of `f` at `x` is at most `Dⁱ`, then `|(g ∘ f)⁽ⁿ⁾(x)| ≤ n! B Dⁿ`. -/
private theorem local_composition_jet_bound {S U : Set ℝ} (hS : IsOpen S) (hU : IsOpen U)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g U)
    (hmap : MapsTo f S U) {x : ℝ} (hx : x ∈ S) (n : ℕ) {B D : ℝ}
    (hB : ∀ i ≤ n, |iteratedDeriv i g (f x)| ≤ B)
    (hD : ∀ i, 1 ≤ i → i ≤ n → |iteratedDeriv i f x| ≤ D ^ i) :
    |iteratedDeriv n (g ∘ f) x| ≤ n.factorial * B * D ^ n := by
  have hC : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i g U (f x)‖ ≤ B := by
    intro i hi
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hg.contDiffAt (hU.mem_nhds (hmap hx))).of_le (Core.natCast_le_infty i)) (hmap hx),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hB i hi
  have hI : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i f S x‖ ≤ D ^ i := by
    intro i hi hin
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hS.uniqueDiffOn
      ((hf.contDiffAt (hS.mem_nhds hx)).of_le (Core.natCast_le_infty i)) hx,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hD i hi hin
  have hb := norm_iteratedFDerivWithin_comp_le hg hf (Core.natCast_le_infty n) hU.uniqueDiffOn
    hS.uniqueDiffOn hmap hx hC hI
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hS.uniqueDiffOn
    (((hg.contDiffAt (hU.mem_nhds (hmap hx))).comp x (hf.contDiffAt (hS.mem_nhds hx))).of_le
      (Core.natCast_le_infty n)) hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
          at hb
  exact hb

/-- A finite sequence `v₀, …, v_N` has a majorant `B ≥ 1`. -/
theorem finite_majorant (v : ℕ → ℝ) (N : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ n ≤ N, v n ≤ B := by
  have h0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ |v i| := fun _ _ ↦ abs_nonneg _
  refine ⟨1 + ∑ i ∈ Finset.range (N + 1), |v i|, le_add_of_nonneg_right (Finset.sum_nonneg h0),
    fun n hn ↦ ?_⟩
  have := Finset.single_le_sum h0 (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  linarith [le_abs_self (v n)]

section UniformEndpointJets

open NaturalProfile NaturalAxisCoefficients ReferencePath

variable {h j σ Λ : ℝ} {P0 : ℝ → ℝ} (d : AnalyticInputs h j σ P0)

include d in
/-- The phase `ϑ(η)` of the analytic axis profile is smooth on the parameter interval. -/
theorem phase_smooth : ContDiffOn ℝ ∞ (realPhase h j σ) parameterInterval := by
  intro η hη
  have hc : ContDiffAt ℂ ∞ (axisPhase h j σ) (η : ℂ) :=
    (d.phase_analytic (η : ℂ) (d.real_mem_compact ⟨hη.1.le, hη.2.le⟩)).contDiffAt
  have hr : ContDiffAt ℝ ∞ (realPhase h j σ) η := by
    simpa only [axisPhase_ofReal, Complex.ofReal_re] using hc.real_of_complex
  exact hr.contDiffWithinAt

/-- On `Y ∈ [0, 4.1]`, the parameter jets of `log Φ(Y, η)` up to order `N` are bounded uniformly in
the amplitude `C` and in the coefficient profile, once `Λ` exceeds the stability scale. -/
private theorem exists_uniform_logPhi_jets (hσ : 0 < σ)
    (hscale : AxisReference.stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ)
    (N : ℕ) :
    ∃ B ≥ 0, ∀ C, ∀ E : NaturalEntrance.CoefficientProfile d Λ C,
      ∀ Y ∈ Icc (0 : ℝ) (41 / 10), ∀ n ≤ N, ∀ η ∈ parameterInterval,
        |iteratedDeriv n (fun ξ ↦ Real.log (AxisEvaluation.profile window d.coefficients.epsilon
          E.coefficients.1 (Y, ξ))) η| ≤ B := by
  obtain ⟨D, hD, hd⟩ :=
      finite_majorant (fun n ↦ ReferenceJetBounds.jetConstant d.coefficients 0 n) N
  obtain ⟨B, _, hb⟩ :=
      compact_scalar_jets isOpen_Ioi (isCompact_Icc : IsCompact (Icc (1 / 8 : ℝ) D))
    (fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1) (contDiffOn_id.log fun _ hx ↦ ne_of_gt hx) N
  obtain ⟨M, hM, hm⟩ := finite_majorant (fun n ↦ n.factorial * B * D ^ n) N
  refine ⟨M, zero_le_one.trans hM, ?_⟩
  intro C E Y hY n hn η hη
  have hY20 : Y ∈ Ioo (-20 : ℝ) 20 := by constructor <;> linarith [hY.1, hY.2]
  have hY5 : |Y| ≤ 5 := (abs_le.mpr ⟨by linarith [hY.1], by linarith [hY.2]⟩)
  let φ : ℝ → ℝ :=
      fun ξ ↦ AxisEvaluation.profile window d.coefficients.epsilon E.coefficients.1 (Y, ξ)
  have hφ : ContDiffOn ℝ ∞ φ parameterInterval :=
    (AxisEvaluation.profile_smooth window d.coefficients.epsilon_pos E.coefficients.1).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hξ ↦ ⟨hY20, hξ⟩)
  have hφlower (ξ : ℝ) (hξ : ξ ∈ parameterInterval) : 1 / 8 < φ ξ :=
    NaturalEntrance.coefficient_phi_lower d.coefficients hσ
      (NaturalEntrance.profileErrorConstant_nonneg d) hscale E.coefficients E.norm_error
      hY.1 hY.2 hξ
  have hφjet (i : ℕ) (hi : i ≤ N) : |iteratedDeriv i φ η| ≤ D := by
    have hiφ : iteratedDeriv i φ η =
        AxisEvaluation.mixedSeries window d.coefficients.epsilon E.coefficients.1 0 i (Y, η) := by
      simpa only [AxisEvaluation.mixedSeries_zero, Nat.zero_add] using
        AxisEvaluation.iteratedDeriv_eta window d.coefficients.epsilon_pos E.coefficients.1 0 0 i
          hY20 hη
    rw [hiφ]
    exact ((ReferenceJetBounds.coefficient_jet_bound d.coefficients E.coefficients E.norm_ball
      0 i (p := (Y, η)) hY5).1).trans (hd i hi)
  have hφmem : φ η ∈ Icc (1 / 8 : ℝ) D :=
    ⟨(hφlower η hη).le, (le_abs_self _).trans (hφjet 0 (Nat.zero_le N))⟩
  have hcomp := local_composition_jet_bound parameterInterval_open isOpen_Ioi hφ
    (contDiffOn_id.log fun _ hx ↦ ne_of_gt hx)
    (fun ξ hξ ↦ lt_trans (by norm_num) (hφlower ξ hξ)) hη n
    (fun i hi ↦ hb i (hi.trans hn) (φ η) hφmem)
    (fun i hi hin ↦ (hφjet i (hin.trans hn)).trans (le_self_pow₀ hD (by omega)))
  exact hcomp.trans (hm n hn)

/-- The normalized natural log amplitude `Λ ϑ(η) + log Φ(Y, η)`, which equals `log(C φ)` at
`Y = Λ X`. -/
noncomputable def normalizedNaturalLog {C : ℝ} (E : NaturalEntrance.CoefficientProfile d Λ C)
    (Y : ℝ) (η : ℝ) : ℝ :=
  Λ * realPhase h j σ η +
    Real.log (AxisEvaluation.profile window d.coefficients.epsilon E.coefficients.1 (Y, η))

/-- `log Φ(Y, η)` is smooth in the parameter for `Y ∈ [0, 4.1]`. -/
private theorem logProfile_smooth (hσ : 0 < σ)
    (hscale : AxisReference.stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ)
    {C : ℝ} (E : NaturalEntrance.CoefficientProfile d Λ C) {Y : ℝ}
    (hY : Y ∈ Icc (0 : ℝ) (41 / 10)) :
    ContDiffOn ℝ ∞ (fun η ↦ Real.log
      (AxisEvaluation.profile window d.coefficients.epsilon E.coefficients.1 (Y, η)))
          parameterInterval :=
  ((AxisEvaluation.profile_smooth window d.coefficients.epsilon_pos E.coefficients.1).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hη ↦ ⟨⟨by linarith [hY.1], by linarith [hY.2]⟩, hη⟩)).log fun η hη ↦
    (lt_trans (by norm_num : (0 : ℝ) < 1 / 8)
        (NaturalEntrance.coefficient_phi_lower d.coefficients hσ
      (NaturalEntrance.profileErrorConstant_nonneg d) hscale E.coefficients E.norm_error hY.1 hY.2
          hη)).ne'

/-- The normalized natural log amplitude has parameter jets bounded by one `B ≥ 1`, uniformly in
`C`, `Y ∈ [0, 4.1]`, and `η ∈ [-1, 1]`. -/
private theorem exists_normalized_natural_jets (hΛ : 0 < Λ) (hσ : 0 < σ)
    (hscale : AxisReference.stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ)
    (N : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ C, ∀ E : NaturalEntrance.CoefficientProfile d Λ C,
      ∀ Y ∈ Icc (0 : ℝ) (41 / 10), ∀ n ≤ N, ∀ η ∈ Icc (-1 : ℝ) 1,
        |iteratedDeriv n (normalizedNaturalLog d E Y) η| ≤ B := by
  obtain ⟨A, hA, ha⟩ := compact_scalar_jets parameterInterval_open isCompact_Icc
    original_interval_interior (phase_smooth d) N
  obtain ⟨L, hL, hl⟩ := exists_uniform_logPhi_jets d hσ hscale N
  refine ⟨1 + Λ * A + L, by nlinarith [mul_nonneg hΛ.le hA], ?_⟩
  intro C E Y hY n hn η hη
  have hηJ := original_interval_interior hη
  have hphase :=
      ((phase_smooth d).contDiffAt (parameterInterval_open.mem_nhds hηJ)).of_le
        (Core.natCast_le_infty n)
  have hlog' := ((logProfile_smooth d hσ hscale E hY).contDiffAt
    (parameterInterval_open.mem_nhds hηJ)).of_le (Core.natCast_le_infty n)
  have hphase' : ContDiffAt ℝ n (fun ξ ↦ Λ * realPhase h j σ ξ) η := contDiffAt_const.mul hphase
  unfold normalizedNaturalLog
  change |iteratedDeriv n ((fun ξ ↦ Λ * realPhase h j σ ξ) +
    (fun ξ ↦ Real.log
        (AxisEvaluation.profile window d.coefficients.epsilon E.coefficients.1 (Y, ξ)))) η| ≤ _
  rw [iteratedDeriv_add hphase' hlog', iteratedDeriv_const_mul_field]
  calc
    _ ≤ |Λ * iteratedDeriv n (realPhase h j σ) η| +
        |iteratedDeriv n
            (fun ξ ↦ Real.log
              (AxisEvaluation.profile window d.coefficients.epsilon E.coefficients.1 (Y, ξ))) η| :=
            abs_add_le _ _
    _ ≤ Λ * A + L := by
      rw [abs_mul, abs_of_pos hΛ]
      exact add_le_add (mul_le_mul_of_nonneg_left (ha n hn η hη) hΛ.le) (hl C E Y hY n hn η hηJ)
    _ ≤ _ := by linarith

end UniformEndpointJets

/-- If `g ≤ B` and the derivatives of `g` of order `1, …, n` are at most `B ≥ 1`, then
`|(eᵍ)⁽ⁿ⁾| ≤ n! e^B Bⁿ`. -/
private theorem exp_jet_bound_local_of_upper {J : Set ℝ} (hJ : IsOpen J) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g J) {η : ℝ} (hη : η ∈ J) (n : ℕ) {B : ℝ}
    (hB : 1 ≤ B) (hvalue : g η ≤ B)
    (hb : ∀ i, 1 ≤ i → i ≤ n → |iteratedDeriv i g η| ≤ B) :
    |iteratedDeriv n (fun ξ ↦ Real.exp (g ξ)) η| ≤ n.factorial * Real.exp B * B ^ n := by
  apply local_composition_jet_bound hJ isOpen_univ hg Real.contDiff_exp.contDiffOn
    (mapsTo_univ _ _) hη n
  · intro i _
    have he : iteratedDeriv i Real.exp = Real.exp := by simpa using iteratedDeriv_exp_const_mul i 1
    rw [he, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hvalue
  · intro i hi hin
    exact (hb i hi hin).trans (le_self_pow₀ hB (by omega))

/-- If `|(A - B)⁽ⁿ⁾| ≤ ε` and `|B⁽ⁿ⁾| ≤ M`, then `|A⁽ⁿ⁾| ≤ M + ε`. -/
theorem jet_transfer {A B : ℝ → ℝ} {η M ε : ℝ} (n : ℕ)
    (hA : ContDiffAt ℝ ∞ A η) (hB : ContDiffAt ℝ ∞ B η)
    (he : |iteratedDeriv n (fun ξ ↦ A ξ - B ξ) η| ≤ ε)
    (hb : |iteratedDeriv n B η| ≤ M) : |iteratedDeriv n A η| ≤ M + ε := by
  have hd : iteratedDeriv n (fun ξ ↦ A ξ - B ξ) η = iteratedDeriv n A η - iteratedDeriv n B η :=
    iteratedDeriv_sub (hA.of_le (Core.natCast_le_infty n)) (hB.of_le (Core.natCast_le_infty n))
  rw [hd] at he
  linarith [abs_sub_abs_le_abs_sub (iteratedDeriv n A η) (iteratedDeriv n B η)]

namespace StockReference

variable {J : Set ℝ} (R : StockReference J)

/-- The normalized initial log amplitude `log C + log φ(X₀, η)`. -/
noncomputable def normalizedInitial (C : ℝ) (η : ℝ) : ℝ := Real.log C + R.initialLog η
/-- The normalized continued log amplitude `log C + log φ(y, η)`. -/
noncomputable def normalizedLog (T κ w₁ w₂ C y : ℝ) (η : ℝ) : ℝ :=
  Real.log C + R.logAmplitude T κ w₁ w₂ (y, η)

/-- The normalized continued log amplitude is smooth in the parameter. -/
private theorem normalizedLog_smooth (hJ : IsOpen J) (T κ w₁ w₂ C y : ℝ) :
    ContDiffOn ℝ ∞ (R.normalizedLog T κ w₁ w₂ C y) J :=
  contDiffOn_const.add ((R.logAmplitude_smooth hJ T κ w₁ w₂).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hη ↦ ⟨mem_univ _, hη⟩))

/-- After the angular interpolation, the normalized log amplitude decreases with slope `2/5`. -/
private theorem normalizedLog_hold (hJ : IsOpen J) {T κ w₁ w₂ C a y η : ℝ}
    (hw₂ : 0 < w₂) (ha : R.bigTime + w₁ + w₂ ≤ a) (hay : a ≤ y) (hη : η ∈ J) :
    R.normalizedLog T κ w₁ w₂ C y η =
      R.normalizedLog T κ w₁ w₂ C a η - (2 / 5 : ℝ) * (y - a) := by
  have he :=
      logField_hold (T := T) (κ := κ) hw₂ hJ R.initialLog (R.angularStock_smooth hJ) ha hay hη
  unfold normalizedLog logAmplitude
  rw [he]
  ring

/-- Under `SmallLogControl` with tolerance 1, the normalized log amplitude stays below `B + 1` and
its positive jets are at most `B + 1`, where `B` bounds the initial jets. -/
private theorem normalizedLog_bounds_of_control (hJ : IsOpen J) {K : Set ℝ} (hKJ : K ⊆ J)
    {N : ℕ} {T κ w₁ w₂ C B : ℝ} (hb : 0 ≤ R.bigTime) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hc : R.SmallLogControl K N 1 T κ w₁ w₂)
    (hi : ∀ n ≤ N, ∀ η ∈ K, |iteratedDeriv n (R.normalizedInitial C) η| ≤ B) :
    ∀ y, 0 ≤ y → ∀ η ∈ K,
      R.normalizedLog T κ w₁ w₂ C y η ≤ B + 1 ∧
      ∀ n ≤ N, 0 < n → |iteratedDeriv n (R.normalizedLog T κ w₁ w₂ C y) η| ≤ B + 1 := by
  let a := R.bigTime + w₁ + w₂
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha : a ≤ R.finalTime := hc.finish_before.le
  have hvalue (y : ℝ) (hy : y ∈ Icc (0 : ℝ) a) (η : ℝ) (hη : η ∈ K) :
      R.normalizedLog T κ w₁ w₂ C y η ≤ B + 1 := by
    have he := hc.log_value y hy η hη
    have hb' := (le_abs_self (R.normalizedInitial C η)).trans (hi 0 (Nat.zero_le N) η hη)
    unfold normalizedLog normalizedInitial at *
    linarith [le_abs_self (R.logAmplitude T κ w₁ w₂ (y, η) - R.initialLog η)]
  have hjet (y : ℝ) (hy : y ∈ Icc (0 : ℝ) R.finalTime) (η : ℝ) (hη : η ∈ K)
      (n : ℕ) (hn : n ≤ N) (hn0 : 0 < n) :
      |iteratedDeriv n (R.normalizedLog T κ w₁ w₂ C y) η| ≤ B + 1 := by
    apply jet_transfer n
      ((R.normalizedLog_smooth hJ T κ w₁ w₂ C y).contDiffAt (hJ.mem_nhds (hKJ hη)))
      ((contDiffOn_const.add R.initialLog_smooth).contDiffAt (hJ.mem_nhds (hKJ hη))) _
          (hi n hn η hη)
    have he : (fun ξ ↦ R.normalizedLog T κ w₁ w₂ C y ξ - (Real.log C + R.initialLog ξ)) =
        fun ξ ↦ R.logAmplitude T κ w₁ w₂ (y, ξ) - R.initialLog ξ := by cas
    rw [he]
    exact (hc.positive_log_jets y hy η hη n hn hn0).le
  intro y hy η hη
  constructor
  · by_cases hya : y ≤ a
    · exact hvalue y ⟨hy, hya⟩ η hη
    · have hay : a ≤ y := (lt_of_not_ge hya).le
      rw [R.normalizedLog_hold hJ hw₂ (show R.bigTime + w₁ + w₂ ≤ a from le_rfl) hay (hKJ hη)]
      have hv := hvalue a ⟨ha0, le_rfl⟩ η hη
      exact (sub_le_self _ (mul_nonneg (by norm_num) (sub_nonneg.mpr hay))).trans hv
  · intro n hn hn0
    by_cases hyf : y ≤ R.finalTime
    · exact hjet y ⟨hy, hyf⟩ η hη n hn hn0
    · have he : R.normalizedLog T κ w₁ w₂ C y =ᶠ[𝓝 η]
          fun ξ ↦
              -(2 / 5 : ℝ) * (y - R.finalTime) + R.normalizedLog T κ w₁ w₂ C R.finalTime ξ := by
        filter_upwards [hJ.mem_nhds (hKJ hη)] with ξ hξ
        rw [R.normalizedLog_hold hJ hw₂ hc.finish_before.le (le_of_not_ge hyf) hξ]
        ring
      rw [he.iteratedDeriv_eq n, iteratedDeriv_const_add hn0]
      exact hjet R.finalTime ⟨ha0.trans ha, le_rfl⟩ η hη n hn hn0

/-- The first bound of (B.32): the jets of `ℓ_i` are at most
`B + 1 + (2/5) log(11/10) + |log 220 / 2|`. -/
private theorem endpointLog_jets_of_control (hJ : IsOpen J) {K : Set ℝ} (hKJ : K ⊆ J)
    {N : ℕ} {T κ w₁ w₂ C B : ℝ} (hb : 0 ≤ R.bigTime) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hc : R.SmallLogControl K N 1 T κ w₁ w₂)
    (hi : ∀ n ≤ N, ∀ η ∈ K, |iteratedDeriv n (R.normalizedInitial C) η| ≤ B) :
    ∀ n ≤ N, ∀ η ∈ K, |iteratedDeriv n (R.endpointLog T κ w₁ w₂ C) η| ≤
      B + 1 + (2 / 5 : ℝ) * Real.log (11 / 10 : ℝ) + |Real.log 220 / 2| := by
  let a := R.bigTime + w₁ + w₂
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha : a ≤ R.finalTime := hc.finish_before.le
  have hgap : 0 < Real.log (11 / 10 : ℝ) := Real.log_pos (by norm_num)
  have hbound := R.normalizedLog_bounds_of_control hJ hKJ hb hw₁ hw₂ hc hi
  intro n hn η hη
  by_cases hn0 : n = 0
  · subst n
    rw [iteratedDeriv_zero]
    have he := R.normalizedLog_hold (C := C) (T := T) (κ := κ) hJ hw₂
      (show R.bigTime + w₁ + w₂ ≤ a from le_rfl) ha (hKJ hη)
    have hc0 := (hc.log_value a ⟨ha0, le_rfl⟩ η hη).le
    have hi0 := hi 0 (Nat.zero_le N) η hη
    simp only [iteratedDeriv_zero] at hi0
    have htime : 0 ≤ R.finalTime - a ∧ R.finalTime - a ≤ Real.log (11 / 10 : ℝ) := by
      have hg := R.finalTime_sub_bigTime
      dsimp [a] at *
      constructor <;> linarith
    have heq : R.endpointLog T κ w₁ w₂ C η = R.normalizedInitial C η +
        (R.logAmplitude T κ w₁ w₂ (a, η) - R.initialLog η) -
        (2 / 5 : ℝ) * (R.finalTime - a) + Real.log 220 / 2 := by
      unfold endpointLog normalizedInitial
      unfold normalizedLog at he
      linarith
    rw [heq]
    have hmul : |(2 / 5 : ℝ) * (R.finalTime - a)| ≤ (2 / 5 : ℝ) * Real.log (11 / 10 : ℝ) := by grind
    calc
      _ ≤ |R.normalizedInitial C η| + |R.logAmplitude T κ w₁ w₂ (a, η) - R.initialLog η| +
          |(2 / 5 : ℝ) * (R.finalTime - a)| + |Real.log 220 / 2| := by
        exact (abs_add_le _ _).trans (add_le_add_left
          ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
      _ ≤ _ := by linarith
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have heq : R.endpointLog T κ w₁ w₂ C =
        fun ξ ↦ Real.log 220 / 2 + R.normalizedLog T κ w₁ w₂ C R.finalTime ξ := by
      funext ξ
      unfold endpointLog normalizedLog
      ring
    rw [heq, iteratedDeriv_const_add hnpos]
    exact ((hbound R.finalTime (ha0.trans ha) η hη).2 n hn hnpos).trans
      (by nlinarith [abs_nonneg (Real.log 220 / 2)])

/-- Logarithmic control is monotone in the order and in the tolerance. -/
theorem SmallLogControl.mono {K : Set ℝ} {N n : ℕ} {ε ε' T κ w₁ w₂ : ℝ}
    (hc : R.SmallLogControl K N ε T κ w₁ w₂) (hn : n ≤ N) (hε : ε ≤ ε') :
    R.SmallLogControl K n ε' T κ w₁ w₂ where
  finish_before := hc.finish_before
  axial_jets := fun y hy η hη k hk ↦ (hc.axial_jets y hy η hη k (hk.trans hn)).trans_le hε
  positive_log_jets := fun y hy η hη k hk hk0 ↦
    (hc.positive_log_jets y hy η hη k (hk.trans hn) hk0).trans_le hε
  log_value := fun y hy η hη ↦ (hc.log_value y hy η hη).trans_le hε

/-- Under `SmallLogControl` with tolerance 1, the jets of `U` are at most `B + 1`, where `B` bounds
the initial jets. -/
private theorem axialVelocity_jets_of_control (hJ : IsOpen J) {K : Set ℝ} (hKJ : K ⊆ J)
    {N : ℕ} {T κ w₁ w₂ B : ℝ} (hb : 0 ≤ R.bigTime) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hc : R.SmallLogControl K N 1 T κ w₁ w₂)
    (hi : ∀ n ≤ N, ∀ η ∈ K, |iteratedDeriv n R.initialU η| ≤ B) :
    ∀ y, 0 ≤ y → ∀ η ∈ K, ∀ n ≤ N,
      |iteratedDeriv n (fun ξ ↦ R.axialVelocity T κ w₁ (y, ξ)) η| ≤ B + 1 := by
  have hfi : 0 ≤ R.finalTime := hb.trans R.finalTime_gt_bigTime.le
  have hbound (y : ℝ) (hy : y ∈ Icc (0 : ℝ) R.finalTime) (η : ℝ) (hη : η ∈ K)
      (n : ℕ) (hn : n ≤ N) :
      |iteratedDeriv n (fun ξ ↦ R.axialVelocity T κ w₁ (y, ξ)) η| ≤ B + 1 := by
    apply jet_transfer n
      (((R.axialVelocity_smooth hJ T κ w₁).contDiffAt
        ((logDomain J hJ).isOpen.mem_nhds (show (y, η) ∈ (logDomain J hJ).carrier from
          ⟨mem_univ _, hKJ hη⟩))).comp η (contDiffAt_const.prodMk contDiffAt_id))
      (R.initialU_smooth.contDiffAt (hJ.mem_nhds (hKJ hη)))
      (hc.axial_jets y hy η hη n hn).le (hi n hn η hη)
  intro y hy η hη n hn
  by_cases hyf : y ≤ R.finalTime
  · exact hbound y ⟨hy, hyf⟩ η hη n hn
  · have he : (fun ξ ↦ R.axialVelocity T κ w₁ (y, ξ)) =ᶠ[𝓝 η]
        (fun ξ ↦ R.axialVelocity T κ w₁ (R.finalTime, ξ)) := by
      exact Filter.Eventually.of_forall fun ξ ↦ axialField_hold hw₁ R.initialU
        (by linarith [hc.finish_before]) (le_of_not_ge hyf)
    rw [he.iteratedDeriv_eq n]
    exact hbound R.finalTime ⟨hfi, le_rfl⟩ η hη n hn

/-- Beyond `X₀`, the parameter jets of `φ` are at most `n! e^{B+1} (B+1)ⁿ / C`. -/
private theorem physicalF_postaxis_jet_bound (hJ : IsOpen J) {K : Set ℝ} (hKJ : K ⊆ J)
    {N : ℕ} {T κ w₁ w₂ C B X η : ℝ} (hb : 0 ≤ R.bigTime) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hC : 0 < C) (hB : 1 ≤ B) (hX : R.radius0 < X) (hη : η ∈ K)
    (hc : R.SmallLogControl K N 1 T κ w₁ w₂)
    (hi : ∀ n ≤ N, ∀ η ∈ K, |iteratedDeriv n (R.normalizedInitial C) η| ≤ B)
    {n : ℕ} (hn : n ≤ N) :
    |iteratedDeriv n (fun ξ ↦ R.physicalF T κ w₁ w₂ (X, ξ)) η| ≤
      (n.factorial * Real.exp (B + 1) * (B + 1) ^ n) / C := by
  let y := R.logTime X
  have hy : 0 ≤ y := Real.log_nonneg ((one_le_div R.radius0_pos).mpr hX.le)
  have hbounds := R.normalizedLog_bounds_of_control hJ hKJ hb hw₁ hw₂ hc hi y hy η hη
  have he : (fun ξ ↦ R.physicalF T κ w₁ w₂ (X, ξ)) =
      fun ξ ↦ C⁻¹ * Real.exp (R.normalizedLog T κ w₁ w₂ C y ξ) := by
    funext ξ
    unfold physicalF
    rw [ite_eq_right (not_le.mpr hX)]
    unfold normalizedLog
    rw [Real.exp_add, Real.exp_log hC]
    rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
    rfl
  have hs := R.normalizedLog_smooth hJ T κ w₁ w₂ C y
  rw [he, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hC)]
  have hexb := exp_jet_bound_local_of_upper hJ hs (hKJ hη) n (by linarith) hbounds.1
    (fun i hi hin ↦ hbounds.2 i (hin.trans hn) hi)
  convert! mul_le_mul_of_nonneg_left hexb (inv_nonneg.mpr hC.le) using 1
  ring

end StockReference

section SeedBounds

open NaturalProfile NaturalAxisCoefficients ReferencePath

variable {h j σ Λ : ℝ} {P0 : ℝ → ℝ} (d : AnalyticInputs h j σ P0)

/-- Parameter jets of `U - U_*` for the natural family are `Λ⁻¹` times the mixed series of the axial
coefficients at `Y = Λ X`. -/
theorem naturalU_error_jet {C : ℝ} (E : NaturalEntrance.CoefficientProfile d Λ C)
    {X η : ℝ} (hY : Λ * X ∈ Ioo (-20 : ℝ) 20) (hη : η ∈ parameterInterval) (n : ℕ) :
    iteratedDeriv n (fun ξ ↦ E.family.U (X, ξ) - NaturalAxisData.U j ξ) η =
      (1 / Λ) *
          AxisEvaluation.mixedSeries window d.coefficients.epsilon E.coefficients.2 0 n
          (Λ * X, η) := by
  have he : (fun ξ ↦ E.family.U (X, ξ) - NaturalAxisData.U j ξ) =
      fun ξ ↦ (1 / Λ) *
          AxisEvaluation.profile window d.coefficients.epsilon E.coefficients.2 (Λ * X, ξ) := by
    funext ξ
    rw [E.U_eq]
    change NaturalAxisData.U j ξ + (1 / Λ) * AxisEvaluation.profile window d.coefficients.epsilon
      E.coefficients.2 (Λ * X, ξ) - _ = _
    ring
  rw [he, iteratedDeriv_const_mul_field]
  congr 1
  simpa only [AxisEvaluation.mixedSeries_zero, Nat.zero_add] using
    AxisEvaluation.iteratedDeriv_eta window d.coefficients.epsilon_pos E.coefficients.2 0 0 n hY hη

/-- The natural axial velocity has parameter jets bounded by one `B ≥ 1` for `Λ X ∈ [0, 4.1]`,
uniformly in `C`. -/
private theorem exists_naturalU_jets (hΛ : 0 < Λ) (N : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ C, ∀ E : NaturalEntrance.CoefficientProfile d Λ C,
      ∀ X, Λ * X ∈ Icc (0 : ℝ) (41 / 10) → ∀ n ≤ N, ∀ η ∈ Icc (-1 : ℝ) 1,
        |iteratedDeriv n (fun ξ ↦ E.family.U (X, ξ)) η| ≤ B := by
  obtain ⟨B0, hB0, hb0⟩ := compact_scalar_jets parameterInterval_open isCompact_Icc
    original_interval_interior (uStar_smooth j).contDiffOn N
  obtain ⟨D, hD, hd⟩ :=
      finite_majorant (fun n ↦ ReferenceJetBounds.jetConstant d.coefficients 0 n) N
  refine ⟨1 + B0 + D / Λ, by have := div_nonneg (zero_le_one.trans hD) hΛ.le; linarith, ?_⟩
  intro C E X hY n hn η hη
  have hY20 : Λ * X ∈ Ioo (-20 : ℝ) 20 := by constructor <;> linarith [hY.1, hY.2]
  have hηJ := original_interval_interior hη
  have herr : |iteratedDeriv n (fun ξ ↦ E.family.U (X, ξ) - NaturalAxisData.U j ξ) η| ≤ D / Λ := by
    rw [naturalU_error_jet d E hY20 hηJ n, abs_mul, abs_of_pos (one_div_pos.mpr hΛ)]
    have hcoef :=
        (ReferenceJetBounds.coefficient_jet_bound d.coefficients E.coefficients E.norm_ball
      0 n (p := (Λ * X, η)) (by rw [abs_of_nonneg hY.1]; linarith [hY.2])).2
    have hm := mul_le_mul_of_nonneg_left (hcoef.trans (hd n hn)) (one_div_nonneg.mpr hΛ.le)
    convert! hm using 1
    ring
  have htot := jet_transfer n
    ((E.family.natural.U_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hη ↦ ⟨hY20, hη⟩)).contDiffAt (parameterInterval_open.mem_nhds hηJ))
    (uStar_smooth j).contDiffAt herr (hb0 n hn η hη)
  exact htot.trans (by linarith)

/-- On `Λ X ∈ [0, 4.1]`, the parameter jets of the natural amplitude are at most
`n! e^{B+1} (B+1)ⁿ / C`. -/
private theorem naturalF_jet_bound (hσ : 0 < σ)
    (hscale : AxisReference.stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ)
    {C : ℝ} (E : NaturalEntrance.CoefficientProfile d Λ C) (hC : 0 < C)
    {X η B : ℝ} (hY : Λ * X ∈ Icc (0 : ℝ) (41 / 10)) (hη : η ∈ Icc (-1 : ℝ) 1)
    {N n : ℕ} (hn : n ≤ N) (hB : 1 ≤ B)
    (hb : ∀ i ≤ N, ∀ ξ ∈ Icc (-1 : ℝ) 1, |iteratedDeriv i (normalizedNaturalLog d E (Λ * X)) ξ| ≤ B)
        :
    |iteratedDeriv n (fun ξ ↦ E.family.f (X, ξ)) η| ≤
      (n.factorial * Real.exp (B + 1) * (B + 1) ^ n) / C := by
  have hηJ := original_interval_interior hη
  have hs : ContDiffOn ℝ ∞ (normalizedNaturalLog d E (Λ * X)) parameterInterval :=
    (contDiffOn_const.mul (phase_smooth d)).add (logProfile_smooth d hσ hscale E hY)
  have he : (fun ξ ↦ E.family.f (X, ξ)) =ᶠ[𝓝 η]
      (fun ξ ↦ C⁻¹ * Real.exp (normalizedNaturalLog d E (Λ * X) ξ)) := by
    filter_upwards [parameterInterval_open.mem_nhds hηJ] with ξ hξ
    rw [E.f_eq]
    change realAmplitude h j σ Λ C ξ *
      AxisEvaluation.profile window d.coefficients.epsilon E.coefficients.1 (Λ * X, ξ) = _
    unfold normalizedNaturalLog realAmplitude
    rw [Real.exp_add, Real.exp_log (lt_trans (by norm_num : (0 : ℝ) < 1 / 8)
      (NaturalEntrance.coefficient_phi_lower d.coefficients hσ
        (NaturalEntrance.profileErrorConstant_nonneg d) hscale E.coefficients E.norm_error hY.1 hY.2
            hξ))]
    field_simp
  rw [he.iteratedDeriv_eq n, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hC)]
  have hbexp := exp_jet_bound_local_of_upper parameterInterval_open hs hηJ n
    (by linarith : 1 ≤ B + 1)
        ((le_abs_self _).trans ((hb 0 (Nat.zero_le N) η hη).trans (by linarith)))
    (fun i _ hi ↦ (hb i (hi.trans hn) η hη).trans (by linarith))
  convert! mul_le_mul_of_nonneg_left hbexp (inv_nonneg.mpr hC.le) using 1
  ring

/-- The second bound of (B.32) shifted to `4η`: each jet of `G_i - 4η` is at most
`C_n^nat / Λ + ε + |j|`, the coefficient error plus the continuation error plus `|j|`. -/
theorem endpointU_four_eta_jet_bound (hΛ : 0 < Λ) (hsmall : NaturalAxisData.SmallParameters h j)
    (hP0 : ContDiff ℝ ∞ P0) {C : ℝ} (E : NaturalEntrance.CoefficientProfile d Λ C)
    {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    {N : ℕ} {ε T κ w₁ w₂ : ℝ}
    (hb : 0 ≤ (ofNatural E.family hΛ hsmall hδ hδT hP0).bigTime)
    (hc : (ofNatural E.family hΛ hsmall hδ hδT hP0).SmallLogControl (Icc (-1 : ℝ) 1) N ε T κ w₁ w₂)
    {n : ℕ} (hn : n ≤ N) {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) :
    |iteratedDeriv n (fun ξ ↦ (ofNatural E.family hΛ hsmall hδ hδT hP0).endpointU T κ w₁ ξ - 4 * ξ)
        η| ≤
      ReferenceJetBounds.jetConstant d.coefficients 0 n / Λ + ε + |j| := by
  let R := ofNatural E.family hΛ hsmall hδ hδT hP0
  have he : (fun ξ ↦ R.endpointU T κ w₁ ξ - 4 * ξ) =
      fun ξ ↦ j + (R.endpointU T κ w₁ ξ - NaturalAxisData.U j ξ) := by
    funext ξ
    unfold NaturalAxisData.U
    ring
  have hbnd : |iteratedDeriv n (fun ξ ↦ R.endpointU T κ w₁ ξ - NaturalAxisData.U j ξ) η| ≤
      ReferenceJetBounds.jetConstant d.coefficients 0 n / Λ + ε := by
    have hηJ := original_interval_interior hη
    have he : (fun ξ ↦ (R.endpointU T κ w₁ ξ - NaturalAxisData.U j ξ) -
        (R.initialU ξ - NaturalAxisData.U j ξ)) =
        fun ξ ↦ R.axialVelocity T κ w₁ (R.finalTime, ξ) - R.initialU ξ := by
      funext ξ
      unfold StockReference.endpointU
      ring
    apply jet_transfer n
      (((R.endpointU_smooth parameterInterval_open T κ w₁).contDiffAt
        (parameterInterval_open.mem_nhds hηJ)).sub (uStar_smooth j).contDiffAt)
      ((R.initialU_smooth.contDiffAt
        (parameterInterval_open.mem_nhds hηJ)).sub (uStar_smooth j).contDiffAt)
    · rw [he]
      exact (hc.axial_jets R.finalTime ⟨hb.trans R.finalTime_gt_bigTime.le, le_rfl⟩ η hη n hn).le
    · exact initialU_error_jet_bound hΛ hsmall hδ hδT hP0 E n hηJ
  change |iteratedDeriv n (fun ξ ↦ R.endpointU T κ w₁ ξ - 4 * ξ) η| ≤ _
  rw [he]
  by_cases hn0 : n = 0
  · subst n
    simp only [iteratedDeriv_zero] at hbnd ⊢
    exact (abs_add_le _ _).trans (by linarith)
  · rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero hn0)]
    exact hbnd.trans (le_add_of_nonneg_right (abs_nonneg j))

/-- Lemma B.7 for the natural continuation: constants `B, K, B_J`, chosen after `Λ` and before `C`,
bound the parameter jets of `φ` by `K / C`, of `U` by `B`, and of `ℓ_i, G_i` by `B_J, B`, at every
radius, for all short ramps under `SmallLogControl`. -/
theorem ordered_seed_bounds (hΛ : 0 < Λ) (hsmall : NaturalAxisData.SmallParameters h j)
    (hσ : 0 < σ)
    (hscale : AxisReference.stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ)
    (hP0 : ContDiff ℝ ∞ P0) (N : ℕ) :
    ∃ B, 1 ≤ B ∧ ∃ K, 1 ≤ K ∧ ∃ BJ, 1 ≤ BJ ∧
      ∀ C, 0 < C → ∀ E : NaturalEntrance.CoefficientProfile d Λ C,
      ∀ δ, ∀ hδ : 0 < δ, ∀ hδT : 2 * δ < rampLimit,
      let R := ofNatural E.family hΛ hsmall hδ hδT hP0
      ∀ T κ w₁ w₂,
      δ ≤ R.bigTime → 0 < w₁ → 0 < w₂ →
      R.SmallLogControl (Icc (-1 : ℝ) 1) N 1 T κ w₁ w₂ →
      (∀ X, 0 ≤ X → ∀ η ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
        |iteratedDeriv n (fun ξ ↦ R.physicalF T κ w₁ w₂ (X, ξ)) η| ≤ K / C ∧
        |iteratedDeriv n (fun ξ ↦ R.physicalU T κ w₁ (X, ξ)) η| ≤ B) ∧
      (∀ η ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
        |iteratedDeriv n (R.endpointLog T κ w₁ w₂ C) η| ≤ BJ ∧
        |iteratedDeriv n (R.endpointU T κ w₁) η| ≤ B) := by
  obtain ⟨L, hL, hl⟩ := exists_normalized_natural_jets d hΛ hσ hscale N
  obtain ⟨U, hU, hu⟩ := exists_naturalU_jets d hΛ N
  obtain ⟨K, hK, hk⟩ := finite_majorant (fun n ↦ n.factorial * Real.exp (L + 1) * (L + 1) ^ n) N
  let BJ := L + 1 + (2 / 5 : ℝ) * Real.log (11 / 10 : ℝ) + |Real.log 220 / 2|
  have hBJ : 1 ≤ BJ := by
    dsimp [BJ]
    have hg : 0 < Real.log (11 / 10 : ℝ) := Real.log_pos (by norm_num)
    nlinarith [abs_nonneg (Real.log 220 / 2)]
  refine ⟨U + 1, by linarith, K, hK, BJ, hBJ, ?_⟩
  intro C hC E δ hδ hδT R T κ w₁ w₂ hb hw₁ hw₂ hc
  let A := Input.ofNatural hΛ E.family
  have hb0 : 0 ≤ R.bigTime := hδ.le.trans hb
  have hiL (n : ℕ) (hn : n ≤ N) (η : ℝ) (hη : η ∈ Icc (-1 : ℝ) 1) :
      |iteratedDeriv n (R.normalizedInitial C) η| ≤ L := by
    have he : R.normalizedInitial C =ᶠ[𝓝 η] normalizedNaturalLog d E 4 := by
      filter_upwards [parameterInterval_open.mem_nhds (original_interval_interior hη)] with ξ hξ
      exact normalized_initialLog_formula hΛ hsmall hδ hδT hP0 E hC
        (lt_trans (by norm_num : (0 : ℝ) < 1 / 8)
          (NaturalEntrance.coefficient_phi_lower d.coefficients hσ
            (NaturalEntrance.profileErrorConstant_nonneg d) hscale E.coefficients E.norm_error
            (by norm_num) (by norm_num) hξ)).ne'
    rw [he.iteratedDeriv_eq n]
    exact hl C E 4 (by norm_num) n hn η hη
  have hiU : ∀ n ≤ N, ∀ η ∈ Icc (-1 : ℝ) 1, |iteratedDeriv n R.initialU η| ≤ U := by
    have he : R.initialU = fun ξ ↦ E.family.U (A.endpoint, ξ) :=
      funext (initialU_natural E.family hΛ hsmall hδ hδT hP0)
    intro n hn η hη
    rw [he]
    apply hu C E A.endpoint _ n hn η hη
    rw [show Λ * A.endpoint = 4 from A.scale_endpoint]
    norm_num
  constructor
  · intro X hX η hη n hn
    by_cases hx : X ≤ R.radius0
    · have hY : Λ * X ∈ Icc (0 : ℝ) (41 / 10) := by
        refine ⟨mul_nonneg hΛ.le hX, ?_⟩
        have hm := mul_le_mul_of_nonneg_left hx hΛ.le
        have he : Λ * R.radius0 = 4 := A.scale_endpoint
        rw [he] at hm
        linarith
      have hf : (fun ξ ↦ R.physicalF T κ w₁ w₂ (X, ξ)) = fun ξ ↦ E.family.f (X, ξ) := by
        funext ξ
        exact (physical_fields_natural E.family hΛ hsmall hδ hδT hP0 T κ w₁ w₂ hx).1
      have hUe : (fun ξ ↦ R.physicalU T κ w₁ (X, ξ)) = fun ξ ↦ E.family.U (X, ξ) := by
        funext ξ
        exact (physical_fields_natural E.family hΛ hsmall hδ hδT hP0 T κ w₁ w₂ hx).2
      rw [hf, hUe]
      exact ⟨(naturalF_jet_bound d hσ hscale E hC hY hη hn hL (hl C E (Λ * X) hY)).trans
        (div_le_div_of_nonneg_right (hk n hn) hC.le),
        (hu C E X hY n hn η hη).trans (by linarith)⟩
    · exact ⟨(R.physicalF_postaxis_jet_bound parameterInterval_open original_interval_interior
        hb0 hw₁ hw₂ hC hL (lt_of_not_ge hx) hη hc hiL hn).trans
          (div_le_div_of_nonneg_right (hk n hn) hC.le),
        (funext fun ξ ↦ ite_eq_right (not_le.mpr (lt_of_not_ge hx)) :
          (fun ξ ↦ R.physicalU T κ w₁ (X, ξ)) = fun ξ ↦ R.axialVelocity T κ w₁ (R.logTime X, ξ)) ▸
        R.axialVelocity_jets_of_control parameterInterval_open original_interval_interior hb0 hw₁
          hw₂ hc hiU (R.logTime X)
          (Real.log_nonneg ((one_le_div R.radius0_pos).mpr (le_of_not_ge hx))) η hη n hn⟩
  · intro η hη n hn
    refine ⟨R.endpointLog_jets_of_control parameterInterval_open original_interval_interior
      hb0 hw₁ hw₂ hc hiL n hn η hη, ?_⟩
    exact R.axialVelocity_jets_of_control parameterInterval_open original_interval_interior
      hb0 hw₁ hw₂ hc hiU R.finalTime (hb0.trans R.finalTime_gt_bigTime.le) η hη n hn

end SeedBounds

end NavierStokes.TransitionRamp

end
