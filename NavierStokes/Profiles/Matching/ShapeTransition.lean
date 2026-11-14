/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Core.Calculus.IteratedDeriv
public import NavierStokes.Profiles.Outgoing.Schedule.Basic
import NavierStokes.Analysis.Smooth.Families.ParameterIntegral
import NavierStokes.Analysis.Parametric.Extension.FlatFactor
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PDE.Analysis.Integration.ParametricIntervalSmooth.Local
import CAS.ExactTactic
import CAS.CEGA

/-!
# The shape transition (B.34) and its reset debts

After the continuation of Proposition B.5 ends at `Xᵢ`, the transition (B.34) holds `U = Gᵢ` and
moves `log E` from the entry shape `ℓᵢ` to the target `log f` along the clock `y = log(X/Xᵢ)`,
with the cutoff `σ` and target `f` taken from `OutgoingSchedule`. `exists_duration` chooses the
duration `T_sh` before the amplitude `C` so that the logarithmic slope stays in `[11/20, 13/20]`
(B.33). After the transition the profile is the ideal one in the reset clock, with matching
radius `X_R = Xᵢ (CP*)¹⁰` and normalized endpoint `x_sep` of (B.38). The restoration of `U` to
`4η` on `-8 < log x < -7` and the five cumulative integrals (4.15) of the prefix are estimated in
parameter jets from pointwise input bounds only; `resetDebtJetSize_bound` splits the reset debt
into a part that vanishes as `C → ∞`, the prefix bound (B.39), and a part controlled by the
restoration defect. These are the ingredients of Proposition B.8.

Smoothness of the row integrals in the parameter comes from LeanPDE's `contDiff_intervalIntegral`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section B.7: the transition (B.34) with the length (B.33), and the prefix bounds (B.38) and
  (B.39) of the proof of Proposition B.8.
-/

public section

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.ShapeTransition

/-- The logarithm `log f` of the target azimuthal shape `f = OutgoingSchedule.shape`, well defined
because `f > 0`. -/
@[expose] noncomputable def logShape (eta : ℝ) : ℝ := Real.log (OutgoingSchedule.shape eta)

/-- `log f` is smooth. -/
theorem logShape_contDiff : ContDiff ℝ ∞ logShape :=
  OutgoingSchedule.shape_contDiff.log (fun eta ↦ (OutgoingSchedule.shape_pos eta).ne')

/-- The convex combination `(1 - σ(y/T)) ℓᵢ(η) + σ(y/T) log f(η)` of the entry log shape `ℓᵢ` and
the target `log f`, the shape part of (B.34) with `T = T_sh`. -/
@[expose] noncomputable def blend (T : ℝ) (li : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - OutgoingSchedule.sigma (p.1 / T)) * li p.2 +
    OutgoingSchedule.sigma (p.1 / T) * logShape p.2

/-- The logarithm of the transition profile (B.34): `log E = -log C + y/10 + blend`, in the clock
`y = log(X/Xᵢ)`. -/
@[expose] noncomputable def logProfile (C T : ℝ) (li : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -Real.log C + p.1 / 10 + blend T li p

/-- The transition profile without the factor `C⁻¹`: `exp(y/10 + blend)`. -/
noncomputable def amplitude (T : ℝ) (li : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (p.1 / 10 + blend T li p)

/-- The transition profile `E = exp(logProfile)` of (B.34). -/
@[expose] noncomputable def angular (C T : ℝ) (li : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (logProfile C T li p)

/-- The blend is jointly smooth in `(y, η)` whenever the entry log shape `ℓᵢ` is smooth. -/
private theorem blend_contDiff (T : ℝ) {li : ℝ → ℝ} (hli : ContDiff ℝ ∞ li) :
    ContDiff ℝ ∞ (blend T li) :=
  ((contDiff_const.sub (OutgoingSchedule.sigma_contDiff.comp
    (contDiff_fst.div_const T))).mul (hli.comp contDiff_snd)).add
      ((OutgoingSchedule.sigma_contDiff.comp (contDiff_fst.div_const T)).mul
        (logShape_contDiff.comp contDiff_snd))

/-- `E = C⁻¹ · amplitude`. -/
private theorem angular_eq_inv_mul {C : ℝ} (hC : 0 < C) (T : ℝ) (li : ℝ → ℝ)
    (p : ℝ × ℝ) : angular C T li p = C⁻¹ * amplitude T li p := by
  unfold angular logProfile amplitude
  rw [add_assoc, Real.exp_add, Real.exp_neg, Real.exp_log hC]

/-! ## A duration chosen before `C` -/

/-- The logarithmic slope `3/5 + σ'(y/T)/T · (log f - ℓᵢ)` of the transition, equal to
`1/2 + ∂_y log E`. -/
noncomputable def logarithmicSlope (T : ℝ) (li : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  3 / 5 + deriv OutgoingSchedule.sigma (p.1 / T) / T * (logShape p.2 - li p.2)

/-- The `y`-derivative of `log E` is the logarithmic slope minus `1/2`. -/
theorem logProfile_hasDerivAt (C T : ℝ) (li : ℝ → ℝ) (y eta : ℝ) :
    HasDerivAt (fun s ↦ logProfile C T li (s, eta))
      (logarithmicSlope T li (y, eta) - 1 / 2) y := by
  have hs : HasDerivAt OutgoingSchedule.sigma (deriv OutgoingSchedule.sigma (y / T))
      (y / T) :=
          (OutgoingSchedule.sigma_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun s ↦ OutgoingSchedule.sigma (s / T))
      (deriv OutgoingSchedule.sigma (y / T) / T) y := by
    convert! hs.comp y ((hasDerivAt_id y).div_const T) using 1; simp [div_eq_mul_inv]
  have h := ((hasDerivAt_const y (-Real.log C)).add ((hasDerivAt_id y).div_const 10)).add
    ((((hasDerivAt_const y 1).sub hc).mul_const (li eta)).add (hc.mul_const (logShape eta)))
  convert! h using 1; dsimp [logProfile, blend, logarithmicSlope]; ring

/-- The logarithmic slope equals `1/2 + ∂_y log E`. -/
theorem logarithmicSlope_eq (C T : ℝ) (li : ℝ → ℝ) (y eta : ℝ) :
    logarithmicSlope T li (y, eta) =
      1 / 2 + deriv (fun s ↦ logProfile C T li (s, eta)) y := by
  rw [(logProfile_hasDerivAt C T li y eta).deriv]
  ring

/-- A duration `T_sh` depending only on the bound `B` for `|log f - ℓᵢ|`, hence chosen before `C`,
keeps `1/2 + ∂_y log E` in `[11/20, 13/20]` (B.33): with `|σ'| ≤ K` take `T_sh = 1 + 20KB`. -/
theorem exists_duration (B : ℝ) (hB : 0 ≤ B) :
    ∃ T : ℝ, 0 < T ∧ ∀ (li : ℝ → ℝ) (C y eta : ℝ),
      |logShape eta - li eta| ≤ B →
      11 / 20 ≤ 1 / 2 + deriv (fun s ↦ logProfile C T li (s, eta)) y ∧
      1 / 2 + deriv (fun s ↦ logProfile C T li (s, eta)) y ≤ 13 / 20 := by
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (OutgoingSchedule.sigma_contDiff.continuous_deriv (by simp)).continuousOn
  have hSigma (x : ℝ) : |deriv OutgoingSchedule.sigma x| ≤ max K 0 := by
    by_cases hx : x < 0
    · simp [OutgoingSchedule.sigma_deriv_zero_left hx]
    by_cases hx' : 1 < x
    · simp [OutgoingSchedule.sigma_deriv_zero_right hx']
    exact (hK x ⟨le_of_not_gt hx, le_of_not_gt hx'⟩).trans (le_max_left _ _)
  set T := 1 + 20 * max K 0 * B
  have hT : 0 < T := by positivity
  refine ⟨T, hT, fun li C y eta hData ↦ ?_⟩
  have hb : |deriv OutgoingSchedule.sigma (y / T) / T * (logShape eta - li eta)| ≤ 1 / 20 := by
    rw [abs_mul, abs_div, abs_of_pos hT, div_mul_eq_mul_div, div_le_iff₀ hT]
    nlinarith [mul_le_mul (hSigma (y / T)) hData (abs_nonneg _) (le_max_right K 0)]
  have := abs_le.mp hb
  rw [← logarithmicSlope_eq C]
  constructor <;> dsimp [logarithmicSlope] <;> linarith

/-! ## Uniform finite parameter jets from the input jets -/

/-- `|(1 - s)a + s b| ≤ B` when `s ∈ [0, 1]` and `|a|, |b| ≤ B`. -/
private theorem convex_abs_le {s a b B : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : |a| ≤ B) (hb : |b| ≤ B) : |(1 - s) * a + s * b| ≤ B := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0]
  nlinarith

/-- The `η`-jets of the blend are the same convex combination of the jets of `ℓᵢ` and `log f`, so
each is bounded by a common bound on the jets of `ℓᵢ` and `log f`. -/
private theorem blend_jet_bound (T y : ℝ) {li : ℝ → ℝ} (hli : ContDiff ℝ ∞ li)
    (n : ℕ) {eta B : ℝ} (hl : |iteratedDeriv n li eta| ≤ B)
    (hf : |iteratedDeriv n logShape eta| ≤ B) :
    |iteratedDeriv n (fun e ↦ blend T li (y, e)) eta| ≤ B := by
  simp only [blend]
  rw [iteratedDeriv_fun_add ((contDiff_const.mul hli).of_le (mod_cast le_top)).contDiffAt
    ((contDiff_const.mul logShape_contDiff).of_le (mod_cast le_top)).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  exact convex_abs_le (OutgoingSchedule.sigma_nonneg _) (OutgoingSchedule.sigma_le_one _) hl hf

/-- For `y ≤ T` and input jets bounded by `B ≥ 1`, the `n`-th `η`-jet of the amplitude is at most
`n! e^{T/10 + B} Bⁿ`. -/
private theorem amplitude_jet_bound {T y B : ℝ} {li : ℝ → ℝ} (hli : ContDiff ℝ ∞ li)
    (hB : 1 ≤ B) (hy : y ≤ T) (n : ℕ) (eta : ℝ)
    (hl : ∀ i ≤ n, |iteratedDeriv i li eta| ≤ B)
    (hf : ∀ i ≤ n, |iteratedDeriv i logShape eta| ≤ B) :
    |iteratedDeriv n (fun e ↦ amplitude T li (y, e)) eta| ≤
      n.factorial * Real.exp (T / 10 + B) * B ^ n := by
  let q : ℝ → ℝ := fun e ↦ y / 10 + blend T li (y, e)
  have hq : ContDiff ℝ ∞ q := contDiff_const.add
    ((blend_contDiff T hli).comp (contDiff_const.prodMk contDiff_id))
  have hqle : q eta ≤ T / 10 + B := add_le_add
    (div_le_div_of_nonneg_right hy (by norm_num))
    ((le_abs_self _).trans (convex_abs_le (OutgoingSchedule.sigma_nonneg _)
      (OutgoingSchedule.sigma_le_one _) (hl 0 (Nat.zero_le _)) (hf 0 (Nat.zero_le _))))
  have hExp : ∀ i ≤ n, ‖iteratedFDeriv ℝ i Real.exp (q eta)‖ ≤ Real.exp (T / 10 + B) := by
    intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have he : iteratedDeriv i Real.exp = Real.exp := by
      simpa using iteratedDeriv_exp_const_mul i 1
    rw [he, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hqle
  have hqjet : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i q eta‖ ≤ B ^ i := by
    intro i hi hin
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    change |iteratedDeriv i (fun e ↦ y / 10 + blend T li (y, e)) eta| ≤ B ^ i
    rw [iteratedDeriv_const_add (by omega : 0 < i)]
    exact (blend_jet_bound T y hli i (hl i hin) (hf i hin)).trans
      (le_self_pow₀ hB (by omega))
  have h := norm_iteratedFDeriv_comp_le Real.contDiff_exp hq (mod_cast le_top) eta hExp hqjet
  simpa only [Function.comp_def, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    Real.norm_eq_abs, amplitude, q] using h

/-! ## The reset clock and exact ideal matching -/

/-- The matching radius `X_R = Xᵢ (CP*)¹⁰` of Proposition B.8. -/
@[expose] noncomputable def resetRadius (Xi C P : ℝ) : ℝ := Xi * (C * P) ^ 10

/-- The normalized end of the transition `x_sep = e^{T_sh} / (CP*)¹⁰` of (B.38). -/
@[expose] noncomputable def separation (T C P : ℝ) : ℝ := Real.exp T / (C * P) ^ 10

/-- The clock `y - 10 log(CP*)`, which is `log(X/X_R)` when `y = log(X/Xᵢ)`. -/
@[expose] noncomputable def resetClock (C P y : ℝ) : ℝ := y - 10 * Real.log (C * P)

/-- The ideal angular profile `P* f(η) e^{z/10}` in the reset clock `z = log x`. -/
@[expose] noncomputable def idealAngular (P : ℝ) (p : ℝ × ℝ) : ℝ :=
  P * OutgoingSchedule.shape p.2 * Real.exp (p.1 / 10)

/-- After the transition the profile of (B.34) is exactly the ideal profile in the reset clock,
since `C⁻¹ (X/Xᵢ)^{1/10} = P* (X/X_R)^{1/10}`. -/
theorem angular_after_reset_clock {C P T y : ℝ} (hC : 0 < C) (hP : 0 < P)
    (hT : 0 < T) (hy : T ≤ y) (li : ℝ → ℝ) (eta : ℝ) :
    angular C T li (y, eta) = idealAngular P (resetClock C P y, eta) := by
  rw [show angular C T li (y, eta) = C⁻¹ * Real.exp (y / 10) * OutgoingSchedule.shape eta by
    rw [angular_eq_inv_mul hC]
    simp only [amplitude, blend,
      OutgoingSchedule.sigma_one ((le_div_iff₀ hT).mpr (by simpa using hy)),
      sub_self, zero_mul, one_mul, zero_add, Real.exp_add, logShape,
      Real.exp_log (OutgoingSchedule.shape_pos eta)]
    ring]
  have he : Real.exp (resetClock C P y / 10) = Real.exp (y / 10) / (C * P) := by
    rw [resetClock, show (y - 10 * Real.log (C * P)) / 10 =
      y / 10 - Real.log (C * P) by ring, Real.exp_sub, Real.exp_log (mul_pos hC hP)]
  dsimp only [idealAngular]
  rw [he]
  field_simp [hC.ne', hP.ne']

/-- `x_sep > 0`. -/
theorem separation_pos (T : ℝ) {C P : ℝ} (hC : 0 < C) (hP : 0 < P) :
    0 < separation T C P := div_pos (Real.exp_pos _) (pow_pos (mul_pos hC hP) _)

/-- `X_R · x_sep = Xᵢ e^{T_sh} = X_sep`. -/
theorem resetRadius_mul_separation (Xi T C P : ℝ) (hCP : C * P ≠ 0) :
    resetRadius Xi C P * separation T C P = Xi * Real.exp T := by cas

/-- `x_sep → 0` as `C → ∞` with `T_sh` fixed. -/
private theorem separation_tendsto (T : ℝ) {P : ℝ} (_ : P ≠ 0) :
    Tendsto (fun C : ℝ ↦ separation T C P) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero : Tendsto (fun C : ℝ ↦ C⁻¹) atTop (𝓝 0)).pow 10
  have hh := h.const_mul (Real.exp T * (P⁻¹) ^ 10)
  simpa [separation, div_eq_mul_inv, inv_pow, mul_inv_rev, mul_pow, zero_pow,
    mul_zero, mul_assoc, mul_left_comm, mul_comm] using hh

/-- For every fixed reset-clock time, `x_sep` lies before it once `C` is large. -/
theorem separation_eventually_before (T : ℝ) {P : ℝ} (hP : 0 < P) (clock : ℝ) :
    ∀ᶠ C : ℝ in atTop, separation T C P < Real.exp clock :=
  (separation_tendsto T hP.ne').eventually (gt_mem_nhds (Real.exp_pos clock))

/-! ## Restoration on reset-clock times `-8` to `-7` -/

/-- The restoration of `U = Gᵢ(η)` to `4η` on `-8 < log x < -7`: `(1 - σ(z+8)) Gᵢ + σ(z+8) 4η`. -/
@[expose] noncomputable def restore (Gi : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - OutgoingSchedule.sigma (p.1 + 8)) * Gi p.2 +
    OutgoingSchedule.sigma (p.1 + 8) * (4 * p.2)

/-- The restoration is jointly smooth. -/
private theorem restore_contDiff {Gi : ℝ → ℝ} (hGi : ContDiff ℝ ∞ Gi) :
    ContDiff ℝ ∞ (restore Gi) :=
  ((contDiff_const.sub (OutgoingSchedule.sigma_contDiff.comp (contDiff_fst.add contDiff_const))).mul
    (hGi.comp contDiff_snd)).add
      ((OutgoingSchedule.sigma_contDiff.comp (contDiff_fst.add contDiff_const)).mul
        (contDiff_const.mul contDiff_snd))

/-- The restoration error is `(1 - σ(z+8))(Gᵢ - 4η)`, so it never enlarges the `η`-jets of
`Gᵢ - 4η`. -/
private theorem restore_error_jet_le (Gi : ℝ → ℝ) (z eta : ℝ) (n : ℕ) :
    |iteratedDeriv n (fun e ↦ restore Gi (z, e) - 4 * e) eta| ≤
      |iteratedDeriv n (fun e ↦ Gi e - 4 * e) eta| := by
  have he : (fun e ↦ restore Gi (z, e) - 4 * e) =
      fun e ↦ (1 - OutgoingSchedule.sigma (z + 8)) * (Gi e - 4 * e) := by
    funext e; simp only [restore]; ring
  rw [he, iteratedDeriv_const_mul_field, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (OutgoingSchedule.sigma_le_one _))]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (by linarith [OutgoingSchedule.sigma_nonneg (z + 8)])

/-! ## A smooth physical-radius implementation, including the old axis piece -/

/-- The harmless zero extension avoids evaluating the logarithmic clock at the
axis. On every positive radius it is the cutoff `σ(log(X/Xᵢ)/T)` of (B.34). -/
@[expose] noncomputable def radialSwitch (Xi T X : ℝ) : ℝ :=
  if X ≤ Xi / 2 then 0 else OutgoingSchedule.sigma (Real.log (X / Xi) / T)

/-- The radial switch vanishes up to `Xᵢ`. -/
theorem radialSwitch_zero {Xi T X : ℝ} (hXi : 0 < Xi) (hT : 0 < T) (hX : X ≤ Xi) :
    radialSwitch Xi T X = 0 := by
  unfold radialSwitch
  split_ifs
  · rfl
  · exact OutgoingSchedule.sigma_zero (div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (div_pos (by linarith) hXi).le ((div_le_one hXi).mpr hX)) hT.le)

/-- On positive radii the radial switch is `σ(log(X/Xᵢ)/T)`. -/
theorem radialSwitch_eq {Xi T X : ℝ} (hXi : 0 < Xi) (hT : 0 < T) (hX : 0 < X) :
    radialSwitch Xi T X = OutgoingSchedule.sigma (Real.log (X / Xi) / T) := by
  unfold radialSwitch
  split_ifs
  · exact (OutgoingSchedule.sigma_zero (div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (div_pos hX hXi).le ((div_le_one hXi).mpr (by linarith))) hT.le)).symm
  · rfl

/-- The radial switch is smooth on all of ℝ, including the axis. -/
theorem radialSwitch_contDiff {Xi T : ℝ} (hXi : 0 < Xi) (hT : 0 < T) :
    ContDiff ℝ ∞ (radialSwitch Xi T) := by
  apply contDiff_iff_contDiffAt.mpr
  intro X
  by_cases hX : X < Xi
  · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)) X).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hX] with Y hY
    exact radialSwitch_zero hXi hT hY.le
  · have hXpos : 0 < X := hXi.trans_le (le_of_not_gt hX)
    have hc : ContDiffAt ℝ ∞ (fun X : ℝ ↦ OutgoingSchedule.sigma (Real.log (X / Xi) / T)) X :=
      OutgoingSchedule.sigma_contDiff.contDiffAt.comp X
        (((Real.contDiffAt_log.mpr (div_pos hXpos hXi).ne').comp X
          (contDiffAt_id.div_const Xi)).div_const T)
    apply hc.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hXpos] with Y hY
    exact radialSwitch_eq hXi hT hY

/-- The supplied old normalized field is continued by its held power law past
`Xi`. Multiplication by this explicit smooth factor performs the transition. -/
@[expose] noncomputable def shapeField (Xi T : ℝ) (li : ℝ → ℝ) (old : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  old p * Real.exp (radialSwitch Xi T p.1 * (logShape p.2 - li p.2))

/-- The transition field is jointly smooth. -/
theorem shapeField_contDiff {Xi T : ℝ} (hXi : 0 < Xi) (hT : 0 < T)
    {li : ℝ → ℝ} {old : ℝ × ℝ → ℝ} (hli : ContDiff ℝ ∞ li)
    (hold : ContDiff ℝ ∞ old) : ContDiff ℝ ∞ (shapeField Xi T li old) :=
  hold.mul (((radialSwitch_contDiff hXi hT).comp contDiff_fst).mul
    ((logShape_contDiff.comp contDiff_snd).sub (hli.comp contDiff_snd))).exp

/-- Up to `Xᵢ` the transition field is the old field. -/
theorem shapeField_before {Xi T X : ℝ} (hXi : 0 < Xi) (hT : 0 < T) (hX : X ≤ Xi)
    (li : ℝ → ℝ) (old : ℝ × ℝ → ℝ) (eta : ℝ) :
    shapeField Xi T li old (X, eta) = old (X, eta) := by
  simp [shapeField, radialSwitch_zero hXi hT hX]

/-- Where the old field is the held power law, the transition field is `E(log(X/Xᵢ), η)/√(2X)`. -/
theorem shapeField_eq_profile {Xi C T X : ℝ} (hXi : 0 < Xi) (hC : 0 < C)
    (hT : 0 < T) (hX : 0 < X) (li : ℝ → ℝ) (old : ℝ × ℝ → ℝ) (eta : ℝ)
    (hold : old (X, eta) = C⁻¹ * Real.exp (Real.log (X / Xi) / 10 + li eta) /
      Real.sqrt (2 * X)) :
    shapeField Xi T li old (X, eta) =
      angular C T li (Real.log (X / Xi), eta) / Real.sqrt (2 * X) := by
  rw [shapeField, hold, radialSwitch_eq hXi hT hX, angular_eq_inv_mul hC]
  dsimp only [amplitude, blend]
  cas

/-! ## Compact integrals and their parameter jets -/

/-- For smooth `F`, the partial `η`-jet `(x, η) ↦ ∂_ηⁿ F(x, η)` is continuous. -/
theorem partial_jet_continuous {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv n (fun e ↦ F (p.1, e)) p.2) := by
  have hd : Continuous (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ n (fun e ↦ F (p.1, e)) p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (ParametricFlatFactor.contDiffAt_partial_iteratedFDeriv
      (fun X e ↦ F (X, e)) n p.1 p.2 hF.contDiffAt).continuousAt
  simpa only [iteratedDeriv_eq_iteratedFDeriv] using
    hd.eval_const (fun _ : Fin n ↦ (1 : ℝ))

/-- If `F` is smooth near `[a, b] × ℝ`, then `η ↦ ∫ₐᵇ F(x, η) dx` is smooth and its jets are the
integrals of the jets. -/
theorem smooth_parameter_interval {a b : ℝ} (hab : a ≤ b) {F : ℝ × ℝ → ℝ}
    (hF : ∀ x ∈ Icc a b, ∀ e, ContDiffAt ℝ ∞ F (x, e)) :
    ContDiff ℝ ∞ (fun e ↦ ∫ x in a..b, F (x, e)) ∧
    ∀ n e, iteratedDeriv n (fun q ↦ ∫ x in a..b, F (x, q)) e =
      ∫ x in a..b, iteratedDeriv n (fun q ↦ F (x, q)) e := by
  have hj (k : ℕ) : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun e ↦ F (p.1, e)) p.2) (Icc a b ×ˢ univ) := by
    rintro ⟨x, e⟩ hx
    have hc := (ParametricFlatFactor.contDiffAt_partial_iteratedFDeriv
      (fun x e ↦ F (x, e)) k x e (hF x hx.1 e)).continuousAt.eval_const
        (fun _ : Fin k ↦ (1 : ℝ))
    simpa only [iteratedDeriv_eq_iteratedFDeriv] using hc.continuousWithinAt
  have hs : ∀ᵐ x ∂volume.restrict (Ioc a b), ContDiff ℝ ∞ (fun e ↦ F (x, e)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply contDiff_iff_contDiffAt.mpr
    intro e
    exact (hF x ⟨hx.1.le, hx.2⟩ e).comp e (contDiffAt_const.prodMk contDiffAt_id)
  have hm : ∀ k e, AEStronglyMeasurable
      (fun x ↦ iteratedDeriv k (fun q ↦ F (x, q)) e) (volume.restrict (Ioc a b)) := by
    intro k e
    have hc : ContinuousOn (fun x ↦ iteratedDeriv k (fun q ↦ F (x, q)) e) (Icc a b) :=
      (hj k).comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x hx ↦ ⟨hx, mem_univ _⟩)
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hd : SmoothParameterIntegral.LocallyDominatedDeriv (fun e x ↦ F (x, e))
      (volume.restrict (Ioc a b)) := by
    intro k e
    have hc := (hj k).mono (Set.prod_mono (Subset.refl _) (subset_univ (Metric.closedBall e 1)))
    obtain ⟨B, hB⟩ := ((isCompact_Icc : IsCompact (Icc a b)).prod
      (isCompact_closedBall e 1)).exists_bound_of_continuousOn hc
    refine ⟨1, zero_lt_one, fun _ ↦ B, integrable_const B, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    intro q hq
    exact hB (x, q) ⟨⟨hx.1.le, hx.2⟩, Metric.ball_subset_closedBall hq⟩
  constructor
  · simpa only [intervalIntegral.integral_of_le hab] using
      SmoothParameterIntegral.contDiff_integral_of_iteratedDeriv hs hm hd
  · intro n e
    simpa only [intervalIntegral.integral_of_le hab] using
      SmoothParameterIntegral.iteratedDeriv_integral hs hm hd n e

/-- A pointwise bound `B` on `∂_ηⁿ F` over `(a, b]` gives `|∂_ηⁿ ∫ₐᵇ F| ≤ B(b - a)`. -/
theorem integral_jet_bound_on {a b B : ℝ} (hab : a ≤ b) {F : ℝ × ℝ → ℝ}
    (hF : ∀ x ∈ Icc a b, ∀ e, ContDiffAt ℝ ∞ F (x, e)) (n : ℕ) (eta : ℝ)
    (hB : ∀ x ∈ Ioc a b, |iteratedDeriv n (fun e ↦ F (x, e)) eta| ≤ B) :
    |iteratedDeriv n (fun e ↦ ∫ x in a..b, F (x, e)) eta| ≤ B * (b - a) := by
  rw [(smooth_parameter_interval hab hF).2 n eta]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x ↦ iteratedDeriv n (fun e ↦ F (x, e)) eta)
      (fun x hx ↦ hB x ((uIoc_of_le hab) ▸ hx))

/-- Leibniz bound: if `|f⁽ᵏ⁾(η)| ≤ A` and `|g⁽ᵏ⁾(η)| ≤ B` for every `k ≤ n`, then
`|(fg)⁽ⁿ⁾(η)| ≤ 2ⁿ A B`. -/
theorem product_jet_bound {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (eta : ℝ) {A B : ℝ} (hfb : ∀ k ≤ n, |iteratedDeriv k f eta| ≤ A)
    (hgb : ∀ k ≤ n, |iteratedDeriv k g eta| ≤ B) :
    |iteratedDeriv n (fun e ↦ f e * g e) eta| ≤ 2 ^ n * A * B := by
  have hnorm (u : ℝ → ℝ) (k : ℕ) : ‖iteratedFDeriv ℝ k u eta‖ = |iteratedDeriv k u eta| := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  rw [← hnorm]
  exact Core.norm_iteratedFDeriv_mul_le_of_bounds hf.contDiffAt hg.contDiffAt
    (Core.natCast_le_infty n) le_rfl (fun k hk ↦ (hnorm f k).trans_le (hfb k hk))
    (fun k hk ↦ (hnorm g k).trans_le (hgb k hk))

/-! ## The five scaled cumulative integrals -/

/-- The field `E = √(2Rx) f` in the normalized radius `x = X/R`. -/
@[expose] noncomputable def scaledE (R : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (2 * R * p.1) * f p

/-- The cumulative integral `M(r) = ∫₀ʳ U dx` of (4.15). -/
@[expose] noncomputable def rowM (u : ℝ × ℝ → ℝ) (r eta : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, u (x, eta)

/-- The cumulative integral `I(r) = ∫₀ʳ √(2x) E dx` of (4.15). -/
@[expose] noncomputable def rowI (R : ℝ) (f : ℝ × ℝ → ℝ) (r eta : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, Real.sqrt (2 * x) * scaledE R f (x, eta)

/-- The cumulative integral `J(r) = ∫₀ʳ U √(2x) E dx` of (4.15). -/
@[expose] noncomputable def rowJ (R : ℝ) (u f : ℝ × ℝ → ℝ) (r eta : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, u (x, eta) * Real.sqrt (2 * x) * scaledE R f (x, eta)

/-- The cumulative integral `S(r) = ∫₀ʳ (U² - E²/2) dx` of (4.15). -/
@[expose] noncomputable def rowS (R : ℝ) (u f : ℝ × ℝ → ℝ) (r eta : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, u (x, eta) ^ 2 - scaledE R f (x, eta) ^ 2 / 2

/-- The pressure integral `C_p(r) = ∫₀ʳ E²/(2x) dx` of (4.15). -/
@[expose] noncomputable def rowP (R : ℝ) (f : ℝ × ℝ → ℝ) (r eta : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, scaledE R f (x, eta) ^ 2 / (2 * x)

/-- `√(2x) √(2Rx) = 2√R x`. -/
private theorem sqrt_scaled_product {R x : ℝ} (hR : 0 ≤ R) (hx : 0 ≤ x) :
    Real.sqrt (2 * x) * Real.sqrt (2 * R * x) = 2 * Real.sqrt R * x := by
  rw [show 2 * R * x = R * (2 * x) by ring, Real.sqrt_mul hR]
  have hs := Real.sq_sqrt (show 0 ≤ 2 * x by positivity)
  nlinarith [Real.sqrt_nonneg R]

/-- `E² = 2Rx f²`. -/
private theorem scaledE_sq {R x : ℝ} (hR : 0 ≤ R) (hx : 0 ≤ x)
    (f : ℝ × ℝ → ℝ) (eta : ℝ) :
    scaledE R f (x, eta) ^ 2 = 2 * R * x * f (x, eta) ^ 2 := by
  rw [scaledE, mul_pow, Real.sq_sqrt (by positivity)]

/-- `I(r) = ∫₀ʳ 2√R x f dx`. -/
private theorem rowI_normalized {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (f : ℝ × ℝ → ℝ) (eta : ℝ) :
    rowI R f r eta = ∫ x in (0 : ℝ)..r, (2 * Real.sqrt R * x) * f (x, eta) := by
  apply intervalIntegral.integral_congr
  intro x hx
  have hx0 : 0 ≤ x := ((uIcc_of_le hr) ▸ hx).1
  dsimp only [scaledE]
  rw [← mul_assoc, sqrt_scaled_product hR hx0]

/-- `J(r) = ∫₀ʳ 2√R x U f dx`. -/
private theorem rowJ_normalized {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (u f : ℝ × ℝ → ℝ) (eta : ℝ) :
    rowJ R u f r eta =
      ∫ x in (0 : ℝ)..r, (2 * Real.sqrt R * x) * (u (x, eta) * f (x, eta)) := by
  apply intervalIntegral.integral_congr
  intro x hx
  have hx0 : 0 ≤ x := ((uIcc_of_le hr) ▸ hx).1
  dsimp only [scaledE]
  calc
    _ = (Real.sqrt (2 * x) * Real.sqrt (2 * R * x)) * (u (x, eta) * f (x, eta)) := by ring
    _ = _ := by rw [sqrt_scaled_product hR hx0]

/-- `S(r) = ∫₀ʳ (U² - Rx f²) dx`. -/
private theorem rowS_normalized {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (u f : ℝ × ℝ → ℝ) (eta : ℝ) :
    rowS R u f r eta =
      ∫ x in (0 : ℝ)..r, u (x, eta) ^ 2 - (R * x) * f (x, eta) ^ 2 := by
  apply intervalIntegral.integral_congr
  intro x hx
  have hx0 : 0 ≤ x := ((uIcc_of_le hr) ▸ hx).1
  dsimp only
  rw [scaledE_sq hR hx0]
  ring

/-- `∫₀ʳ E²/(2x) dx = ∫₀ʳ R f² dx`. -/
private theorem rowP_normalized {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (f : ℝ × ℝ → ℝ) (eta : ℝ) :
    rowP R f r eta = ∫ x in (0 : ℝ)..r, R * f (x, eta) ^ 2 := by
  unfold rowP
  apply intervalIntegral.integral_congr_ae
  filter_upwards with x hx
  have hx' : x ∈ Ioc (0 : ℝ) r := (uIoc_of_le hr) ▸ hx
  rw [scaledE_sq hR hx'.1.le]
  field_simp [hx'.1.ne']


/-- Jet bounds for the five cumulative integrals (4.15) from pointwise jet bounds `B` on `U` and
`K/C` on `f`; nothing is assumed about the integrals themselves. -/
private theorem rows_jet_bounds {R r B K C : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    {u f : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (eta : ℝ)
    (hub : ∀ x ∈ Ioc (0 : ℝ) r, ∀ k ≤ n, |iteratedDeriv k (fun e ↦ u (x, e)) eta| ≤ B)
    (hfb : ∀ x ∈ Ioc (0 : ℝ) r, ∀ k ≤ n, |iteratedDeriv k (fun e ↦ f (x, e)) eta| ≤ K / C) :
    |iteratedDeriv n (rowM u r) eta| ≤ B * r ∧
    |iteratedDeriv n (rowI R f r) eta| ≤ 2 * Real.sqrt R * (K / C) * r ^ 2 ∧
    |iteratedDeriv n (rowJ R u f r) eta| ≤ 2 * Real.sqrt R * (2 ^ n * B * (K / C)) * r ^ 2 ∧
    |iteratedDeriv n (rowS R u f r) eta| ≤
      (2 ^ n * B ^ 2 + R * r * (2 ^ n * (K / C) ^ 2)) * r ∧
    |iteratedDeriv n (rowP R f r) eta| ≤ R * (2 ^ n * (K / C) ^ 2) * r := by
  have hus (x : ℝ) : ContDiff ℝ ∞ (fun e ↦ u (x, e)) :=
    hu.comp (contDiff_const.prodMk contDiff_id)
  have hfs (x : ℝ) : ContDiff ℝ ∞ (fun e ↦ f (x, e)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have huf (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) r) :
      |iteratedDeriv n (fun e ↦ u (x, e) * f (x, e)) eta| ≤ 2 ^ n * B * (K / C) :=
    product_jet_bound (hus x) (hfs x) n eta (hub x hx) (hfb x hx)
  have huu (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) r) :
      |iteratedDeriv n (fun e ↦ u (x, e) ^ 2) eta| ≤ 2 ^ n * B ^ 2 := by
    simpa only [pow_two, mul_assoc] using
      product_jet_bound (hus x) (hus x) n eta (hub x hx) (hub x hx)
  have hff (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) r) :
      |iteratedDeriv n (fun e ↦ f (x, e) ^ 2) eta| ≤ 2 ^ n * (K / C) ^ 2 := by
    simpa only [pow_two, mul_assoc] using
      product_jet_bound (hfs x) (hfs x) n eta (hfb x hx) (hfb x hx)
  have hint {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {M : ℝ}
      (h : ∀ x ∈ Ioc (0 : ℝ) r, |iteratedDeriv n (fun e ↦ F (x, e)) eta| ≤ M) :
      |iteratedDeriv n (fun e ↦ ∫ x in (0 : ℝ)..r, F (x, e)) eta| ≤ M * r := by
    simpa using integral_jet_bound_on hr (fun _ _ _ ↦ hF.contDiffAt) n eta h
  have hM := hint hu (fun x hx ↦ hub x hx n le_rfl)
  refine ⟨hM, ?_, ?_, ?_, ?_⟩
  · have he : rowI R f r = fun e ↦ ∫ x in (0 : ℝ)..r, (2 * Real.sqrt R * x) * f (x, e) :=
      funext (rowI_normalized hR hr f)
    rw [he]
    have hi := hint
      (F := fun p : ℝ × ℝ ↦ (2 * Real.sqrt R * p.1) * f p)
      (((contDiff_const.mul contDiff_const).mul contDiff_fst).mul hf)
      (M := (2 * Real.sqrt R * r) * (K / C)) ?_
    · convert! hi using 1; ring
    · intro x hx
      have hx0 : 0 ≤ x := hx.1.le
      dsimp only
      rw [iteratedDeriv_const_mul_field,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt R * x)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx.2 (by positivity))
        (hfb x hx n le_rfl) (abs_nonneg _) (by positivity)
  · have he : rowJ R u f r = fun e ↦ ∫ x in (0 : ℝ)..r,
        (2 * Real.sqrt R * x) * (u (x, e) * f (x, e)) :=
      funext (rowJ_normalized hR hr u f)
    rw [he]
    have hi := hint
      (F := fun p : ℝ × ℝ ↦ (2 * Real.sqrt R * p.1) * (u p * f p))
      (((contDiff_const.mul contDiff_const).mul contDiff_fst).mul (hu.mul hf))
      (M := (2 * Real.sqrt R * r) * (2 ^ n * B * (K / C))) ?_
    · convert! hi using 1; ring
    · intro x hx
      have hx0 : 0 ≤ x := hx.1.le
      dsimp only
      rw [iteratedDeriv_const_mul_field,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt R * x)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx.2 (by positivity))
        (huf x hx) (abs_nonneg _) (by positivity)
  · have he : rowS R u f r = fun e ↦ ∫ x in (0 : ℝ)..r,
        u (x, e) ^ 2 - (R * x) * f (x, e) ^ 2 := funext (rowS_normalized hR hr u f)
    rw [he]
    apply hint ((hu.pow 2).sub ((contDiff_const.mul contDiff_fst).mul (hf.pow 2)))
    intro x hx
    dsimp only
    rw [iteratedDeriv_fun_sub (n := n) (((hus x).pow 2).of_le (mod_cast le_top)).contDiffAt
      ((contDiff_const.mul ((hfs x).pow 2)).of_le (mod_cast le_top)).contDiffAt,
      iteratedDeriv_const_mul_field]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (mul_nonneg hR hx.1.le)]
    exact add_le_add (huu x hx) (mul_le_mul (mul_le_mul_of_nonneg_left hx.2 hR)
      (hff x hx) (abs_nonneg _) (mul_nonneg hR hr))
  · have he : rowP R f r = fun e ↦ ∫ x in (0 : ℝ)..r, R * f (x, e) ^ 2 :=
      funext (rowP_normalized hR hr f)
    rw [he]
    apply hint (contDiff_const.mul (hf.pow 2))
    intro x hx
    rw [iteratedDeriv_const_mul_field,
      abs_mul, abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_left (hff x hx) hR

/-! `prefixCoefficient` contains only fixed upstream data. -/

/-- The coefficient of `r` in the prefix bound (B.39); it depends only on data fixed before `C`. -/
noncomputable def prefixCoefficient (n : ℕ) (B K L : ℝ) : ℝ :=
  B + 2 * (L + 1) * K + 2 * (L + 1) * (2 ^ n * B * K) + 2 ^ n * (B ^ 2 + L * K ^ 2)

/-- The sum of the absolute `n`-th `η`-jets of the five cumulative integrals at `r`. -/
noncomputable def prefixJetSize (n : ℕ) (R r : ℝ) (u f : ℝ × ℝ → ℝ) (eta : ℝ) : ℝ :=
  |iteratedDeriv n (rowM u r) eta| + |iteratedDeriv n (rowI R f r) eta| +
    |iteratedDeriv n (rowJ R u f r) eta| + |iteratedDeriv n (rowS R u f r) eta| +
    |iteratedDeriv n (rowP R f r) eta|

/-- With `Rr = L` and `r ≤ 1`, the prefix jets are at most `c r + 2ⁿ L K²/C²`, the bound (B.39). -/
private theorem prefixJetSize_bound {R r L B K C : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hRL : R * r = L) (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 1 ≤ C)
    {u f : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (eta : ℝ)
    (hub : ∀ x ∈ Ioc (0 : ℝ) r, ∀ k ≤ n, |iteratedDeriv k (fun e ↦ u (x, e)) eta| ≤ B)
    (hfb : ∀ x ∈ Ioc (0 : ℝ) r, ∀ k ≤ n, |iteratedDeriv k (fun e ↦ f (x, e)) eta| ≤ K / C) :
    prefixJetSize n R r u f eta ≤
      prefixCoefficient n B K L * r + (2 ^ n * L * K ^ 2) / C ^ 2 := by
  have hL : 0 ≤ L := hRL ▸ mul_nonneg hR hr
  have hKCle : K / C ≤ K := div_le_self hK hC
  have hroot : Real.sqrt R ≤ R + 1 := by
    nlinarith [Real.sqrt_nonneg R, Real.sq_sqrt hR, sq_nonneg (Real.sqrt R - 1)]
  have hrr : Real.sqrt R * r ≤ L + 1 := calc
    _ ≤ (R + 1) * r := mul_le_mul_of_nonneg_right hroot hr
    _ = L + r := by rw [add_mul, hRL, one_mul]
    _ ≤ L + 1 := add_le_add_right hr1 L
  obtain ⟨hM, hI, hJ, hS, hP⟩ := rows_jet_bounds hR hr hu hf n eta hub hfb
  have hI' : |iteratedDeriv n (rowI R f r) eta| ≤ (2 * (L + 1) * K) * r := by
    apply hI.trans
    calc
      _ = (2 * (Real.sqrt R * r) * (K / C)) * r := by ring
      _ ≤ _ := by gcongr
  have hJ' : |iteratedDeriv n (rowJ R u f r) eta| ≤
      (2 * (L + 1) * (2 ^ n * B * K)) * r := by
    apply hJ.trans
    calc
      _ = (2 * (Real.sqrt R * r) * (2 ^ n * B * (K / C))) * r := by ring
      _ ≤ _ := by gcongr
  have hS' : |iteratedDeriv n (rowS R u f r) eta| ≤
      (2 ^ n * (B ^ 2 + L * K ^ 2)) * r := by
    apply hS.trans
    rw [hRL]
    calc
      _ ≤ (2 ^ n * B ^ 2 + L * (2 ^ n * K ^ 2)) * r := by gcongr
      _ = _ := by ring
  have hP' : |iteratedDeriv n (rowP R f r) eta| ≤ (2 ^ n * L * K ^ 2) / C ^ 2 := by
    apply hP.trans_eq
    rw [← hRL, div_pow]
    ring
  dsimp [prefixJetSize, prefixCoefficient]
  nlinarith

/-! ## The ideal prefix has small rows too -/

/-- `∫₀ʳ √(2x) x^{1/10} dx`, the radial weight of the ideal `I` row. -/
noncomputable def idealWeightI (r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, Real.sqrt (2 * x) * x ^ (1 / 10 : ℝ)

/-- `∫₀ʳ x^{1/5}/2 dx`, the radial weight of the ideal `S` row. -/
noncomputable def idealWeightS (r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, x ^ (1 / 5 : ℝ) / 2

/-- `∫₀ʳ x^{1/5}/(2x) dx`, the radial weight of the ideal pressure row. -/
noncomputable def idealWeightP (r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, x ^ (1 / 5 : ℝ) / (2 * x)

/-- The radial weight `√(2x) x^{1/10}` of the `I` and `J` rows is at most `2` on `[0, 1]`. -/
private theorem abs_sqrt_mul_rpow_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.sqrt (2 * x) * x ^ (1 / 10 : ℝ)| ≤ 2 := by
  have hs : Real.sqrt (2 * x) ≤ 2 := by cega
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul hs (Real.rpow_le_one hx0 hx1 (by norm_num)) (by positivity)
    (by norm_num)).trans_eq (mul_one 2)

/-- The ideal `M` row `r G(η)`. -/
@[expose] noncomputable def idealM (G : ℝ → ℝ) (r eta : ℝ) : ℝ := r * G eta

/-- The ideal `I` row, with `E = A(η) x^{1/10}`. -/
@[expose] noncomputable def idealI (A : ℝ → ℝ) (r eta : ℝ) : ℝ := idealWeightI r * A eta

/-- The ideal `J` row. -/
@[expose] noncomputable def idealJ (G A : ℝ → ℝ) (r eta : ℝ) : ℝ := idealWeightI r * (G eta * A eta)

/-- The ideal `S` row. -/
@[expose] noncomputable def idealS (G A : ℝ → ℝ) (r eta : ℝ) : ℝ :=
  r * G eta ^ 2 - idealWeightS r * A eta ^ 2

/-- The ideal pressure row `(5/2) r^{1/5} A²` in integral form, compare (4.34). -/
@[expose] noncomputable def idealP (A : ℝ → ℝ) (r eta : ℝ) : ℝ := idealWeightP r * A eta ^ 2

/-- The five ideal rows are the cumulative integrals of the reference pair `U = G(η)`,
`E = A(η) x^{1/10}`. -/
theorem ideal_rows_are_integrals {r : ℝ} (hr : 0 ≤ r) (G A : ℝ → ℝ) (eta : ℝ) :
    idealM G r eta = (∫ _x in (0 : ℝ)..r, G eta) ∧
    idealI A r eta = (∫ x in (0 : ℝ)..r, Real.sqrt (2 * x) * (A eta * x ^ (1 / 10 : ℝ))) ∧
    idealJ G A r eta = (∫ x in (0 : ℝ)..r, G eta * Real.sqrt (2 * x) *
      (A eta * x ^ (1 / 10 : ℝ))) ∧
    idealS G A r eta = (∫ x in (0 : ℝ)..r, G eta ^ 2 - (A eta * x ^ (1 / 10 : ℝ)) ^ 2 / 2) ∧
    idealP A r eta = (∫ x in (0 : ℝ)..r, (A eta * x ^ (1 / 10 : ℝ)) ^ 2 / (2 * x)) := by
  have hsq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 10 : ℝ)) ^ 2 = x ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  refine ⟨by simp [idealM], ?_, ?_, ?_, ?_⟩
  · rw [idealI, idealWeightI, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  · rw [idealJ, idealWeightI, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  · have hpow : IntervalIntegrable (fun x : ℝ ↦ x ^ (1 / 5 : ℝ) / 2 * A eta ^ 2) volume 0 r :=
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < 1 / 5)).div_const
          2).mul_const _
    have he : (∫ x in (0 : ℝ)..r, G eta ^ 2 - (A eta * x ^ (1 / 10 : ℝ)) ^ 2 / 2) =
        ∫ x in (0 : ℝ)..r, G eta ^ 2 - (x ^ (1 / 5 : ℝ) / 2) * A eta ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx0 : 0 ≤ x := ((uIcc_of_le hr) ▸ hx).1
      dsimp only
      rw [mul_pow, hsq hx0]
      ring
    rw [he, intervalIntegral.integral_sub intervalIntegrable_const hpow,
      intervalIntegral.integral_mul_const]
    simp [idealS, idealWeightS]
  · rw [idealP, idealWeightP, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : 0 ≤ x := ((uIcc_of_le hr) ▸ hx).1
    dsimp only
    rw [mul_pow, hsq hx0]
    ring

/-- The sum of the absolute `n`-th `η`-jets of the five ideal rows. -/
noncomputable def idealPrefixJetSize (n : ℕ) (r : ℝ) (G A : ℝ → ℝ) (eta : ℝ) : ℝ :=
  |iteratedDeriv n (idealM G r) eta| + |iteratedDeriv n (idealI A r) eta| +
    |iteratedDeriv n (idealJ G A r) eta| + |iteratedDeriv n (idealS G A r) eta| +
    |iteratedDeriv n (idealP A r) eta|

/-- The coefficient of `r` in the ideal prefix bound. -/
noncomputable def idealPrefixCoefficient (n : ℕ) (B K : ℝ) : ℝ :=
  B + 2 * K + 2 * (2 ^ n * B * K) + 2 ^ n * B ^ 2 + (2 ^ n * K ^ 2) / 2

/-- The ideal rows have jets at most `c r + (5/2) 2ⁿ K² r^{1/5}` on `[0, 1]`; the pressure row
decays only like `r^{1/5}`. -/
private theorem idealPrefixJetSize_bound {r B K : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {G A : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hA : ContDiff ℝ ∞ A) (n : ℕ) (eta : ℝ)
    (hGb : ∀ k ≤ n, |iteratedDeriv k G eta| ≤ B)
    (hAb : ∀ k ≤ n, |iteratedDeriv k A eta| ≤ K) :
    idealPrefixJetSize n r G A eta ≤ idealPrefixCoefficient n B K * r +
      (5 / 2) * (2 ^ n * K ^ 2) * r ^ (1 / 5 : ℝ) := by
  have hwI : |idealWeightI r| ≤ 2 * r := by
    simpa only [idealWeightI, Real.norm_eq_abs, sub_zero, abs_of_nonneg hr] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r) (C := 2)
        (f := fun x ↦ Real.sqrt (2 * x) * x ^ (1 / 10 : ℝ)) fun x hx ↦
          have hx' : x ∈ Ioc (0 : ℝ) r := (uIoc_of_le hr) ▸ hx
          abs_sqrt_mul_rpow_le_two hx'.1.le (hx'.2.trans hr1)
  have hwS : |idealWeightS r| ≤ r / 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ ↦ x ^ (1 / 5 : ℝ) / 2) (C := 1 / 2) (a := 0) (b := r) (by
        intro x hx
        have hx' : x ∈ Ioc (0 : ℝ) r := (uIoc_of_le hr) ▸ hx
        have hx0 : 0 ≤ x := hx'.1.le
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_one hx'.1.le (hx'.2.trans hr1) (by norm_num)) (by norm_num))
    calc
      |idealWeightS r| ≤ (1 / 2) * |r - 0| := h
      _ = r / 2 := by rw [sub_zero, abs_of_nonneg hr]; ring
  have hwP : idealWeightP r = (5 / 2) * r ^ (1 / 5 : ℝ) := by
    calc
      _ = ∫ x in (0 : ℝ)..r, (1 / 2 : ℝ) * x ^ (-4 / 5 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with x hx
        have hx' : x ∈ Ioc (0 : ℝ) r := (uIoc_of_le hr) ▸ hx
        rw [show (-4 / 5 : ℝ) = (1 / 5 : ℝ) - 1 by norm_num,
          Real.rpow_sub hx'.1, Real.rpow_one]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -4 / 5))]
        norm_num
        ring
  have hGG : |iteratedDeriv n (fun e ↦ G e ^ 2) eta| ≤ 2 ^ n * B ^ 2 := by
    simpa only [pow_two, mul_assoc] using product_jet_bound hG hG n eta hGb hGb
  have hAA : |iteratedDeriv n (fun e ↦ A e ^ 2) eta| ≤ 2 ^ n * K ^ 2 := by
    simpa only [pow_two, mul_assoc] using product_jet_bound hA hA n eta hAb hAb
  have hGA := product_jet_bound hG hA n eta hGb hAb
  have hm : |iteratedDeriv n (idealM G r) eta| ≤ B * r := by
    change |iteratedDeriv n (fun e ↦ r * G e) eta| ≤ _
    rw [iteratedDeriv_const_mul_field,
      abs_mul, abs_of_nonneg hr]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hGb n le_rfl) hr
  have hi : |iteratedDeriv n (idealI A r) eta| ≤ 2 * K * r := by
    change |iteratedDeriv n (fun e ↦ idealWeightI r * A e) eta| ≤ _
    rw [iteratedDeriv_const_mul_field, abs_mul]
    convert! mul_le_mul (hwI) (hAb n le_rfl)
      (abs_nonneg _) (by positivity) using 1; ring
  have hj : |iteratedDeriv n (idealJ G A r) eta| ≤ 2 * (2 ^ n * B * K) * r := by
    change |iteratedDeriv n (fun e ↦ idealWeightI r * (G e * A e)) eta| ≤ _
    rw [iteratedDeriv_const_mul_field, abs_mul]
    convert! mul_le_mul (hwI) hGA (abs_nonneg _) (by positivity) using 1; ring
  have hs : |iteratedDeriv n (idealS G A r) eta| ≤
      (2 ^ n * B ^ 2 + (2 ^ n * K ^ 2) / 2) * r := by
    change |iteratedDeriv n ((fun e ↦ r * G e ^ 2) - (fun e ↦ idealWeightS r * A e ^ 2)) eta| ≤ _
    rw [iteratedDeriv_sub (n := n)
        ((contDiff_const.mul (hG.pow 2)).of_le (mod_cast le_top)).contDiffAt
      ((contDiff_const.mul (hA.pow 2)).of_le (mod_cast le_top)).contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hr]
    have hleft := mul_le_mul_of_nonneg_left hGG hr
    have hright := mul_le_mul (hwS) hAA (abs_nonneg _) (by positivity)
    nlinarith
  have hp : |iteratedDeriv n (idealP A r) eta| ≤
      (5 / 2) * (2 ^ n * K ^ 2) * r ^ (1 / 5 : ℝ) := by
    change |iteratedDeriv n (fun e ↦ idealWeightP r * A e ^ 2) eta| ≤ _
    rw [iteratedDeriv_const_mul_field,
      abs_mul, hwP, abs_of_nonneg (by positivity)]
    convert! mul_le_mul_of_nonneg_left hAA
      (show 0 ≤ (5 / 2 : ℝ) * r ^ (1 / 5 : ℝ) by positivity) using 1; ring
  dsimp [idealPrefixJetSize, idealPrefixCoefficient]
  nlinarith

/-! ## Restoration debts on a positive compact interval -/

/-- The restoration defect `U - 4η` in the radius `x`. -/
@[expose] noncomputable def restoreDefect (Gi : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  restore Gi (Real.log p.1, p.2) - 4 * p.2

/-- The integrand of the `J` debt caused by restoration. -/
@[expose] noncomputable def restoreDensityJ (Gi A : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.sqrt (2 * p.1) * p.1 ^ (1 / 10 : ℝ)) * (restoreDefect Gi p * A p.2)

/-- The integrand of the `S` debt caused by restoration, `U² - (4η)²` factored. -/
@[expose] noncomputable def restoreDensityS (Gi : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  restoreDefect Gi p * (restore Gi (Real.log p.1, p.2) + 4 * p.2)

/-- The three restoration densities are smooth at every positive radius. -/
private theorem restore_local_smooth {Gi A : ℝ → ℝ} (hGi : ContDiff ℝ ∞ Gi) (hA : ContDiff ℝ ∞ A)
    {x : ℝ} (hx : 0 < x) (eta : ℝ) :
    ContDiffAt ℝ ∞ (restoreDefect Gi) (x, eta) ∧
    ContDiffAt ℝ ∞ (restoreDensityJ Gi A) (x, eta) ∧
    ContDiffAt ℝ ∞ (restoreDensityS Gi) (x, eta) := by
  have hr : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ restore Gi (Real.log p.1, p.2)) (x, eta) :=
    (restore_contDiff hGi).contDiffAt.comp (x, eta)
      (((Real.contDiffAt_log.mpr hx.ne').comp (x, eta) contDiffAt_fst).prodMk contDiffAt_snd)
  have hg : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ 4 * p.2) (x, eta) :=
    contDiffAt_const.mul contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ (restoreDefect Gi) (x, eta) := hr.sub hg
  refine ⟨hd, ?_, hd.mul (hr.add hg)⟩
  exact (((contDiffAt_const.mul contDiffAt_fst).sqrt (by positivity : (2 : ℝ) * x ≠ 0)).mul
    (contDiffAt_fst.rpow_const_of_ne hx.ne')).mul
        (hd.mul (hA.contDiffAt.comp (x, eta) contDiffAt_snd))

/-- The `M` debt of the restoration on `[a, b]`. -/
@[expose] noncomputable def restoreDebtM (Gi : ℝ → ℝ) (a b eta : ℝ) : ℝ :=
  ∫ x in a..b, restoreDefect Gi (x, eta)

/-- The `J` debt of the restoration on `[a, b]`. -/
@[expose] noncomputable def restoreDebtJ (Gi A : ℝ → ℝ) (a b eta : ℝ) : ℝ :=
  ∫ x in a..b, restoreDensityJ Gi A (x, eta)

/-- The `S` debt of the restoration on `[a, b]`. -/
@[expose] noncomputable def restoreDebtS (Gi : ℝ → ℝ) (a b eta : ℝ) : ℝ :=
  ∫ x in a..b, restoreDensityS Gi (x, eta)

/-- The sum of the absolute `n`-th jets of the three restoration debts. -/
noncomputable def restoreJetSize (n : ℕ) (Gi A : ℝ → ℝ) (a b eta : ℝ) : ℝ :=
  |iteratedDeriv n (restoreDebtM Gi a b) eta| +
    |iteratedDeriv n (restoreDebtJ Gi A a b) eta| +
    |iteratedDeriv n (restoreDebtS Gi a b) eta|

/-- The restoration debts are `O(δ)` in jets, where `δ` bounds the jets of `Gᵢ - 4η`; `E` does not
change during restoration, so the `I` and pressure rows carry no restoration debt. -/
private theorem restoreJetSize_bound {a b B K delta : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hd : 0 ≤ delta)
    {Gi A : ℝ → ℝ} (hGi : ContDiff ℝ ∞ Gi) (hA : ContDiff ℝ ∞ A)
    (n : ℕ) (eta : ℝ)
    (hgb : ∀ k ≤ n, |iteratedDeriv k (fun e : ℝ ↦ 4 * e) eta| ≤ B)
    (habound : ∀ k ≤ n, |iteratedDeriv k A eta| ≤ K)
    (hdef : ∀ k ≤ n, |iteratedDeriv k (fun e ↦ Gi e - 4 * e) eta| ≤ delta) :
    restoreJetSize n Gi A a b eta ≤
      delta * (1 + 2 * (2 ^ n * K) + 2 ^ n * (delta + 2 * B)) := by
  have hlen1 : b - a ≤ 1 := by linarith
  have hrSmooth (x : ℝ) : ContDiff ℝ ∞ (fun e ↦ restore Gi (Real.log x, e)) :=
    (restore_contDiff hGi).comp (contDiff_const.prodMk contDiff_id)
  have hdSmooth (x : ℝ) : ContDiff ℝ ∞ (fun e ↦ restoreDefect Gi (x, e)) :=
    (hrSmooth x).sub (contDiff_const.mul contDiff_id)
  have hdb (x : ℝ) (k : ℕ) (hk : k ≤ n) :
      |iteratedDeriv k (fun e ↦ restoreDefect Gi (x, e)) eta| ≤ delta :=
    (restore_error_jet_le Gi (Real.log x) eta k).trans (hdef k hk)
  have hpSmooth (x : ℝ) : ContDiff ℝ ∞ (fun e ↦ restore Gi (Real.log x, e) + 4 * e) :=
    (hrSmooth x).add (contDiff_const.mul contDiff_id)
  have hpb (x : ℝ) (k : ℕ) (hk : k ≤ n) :
      |iteratedDeriv k (fun e ↦ restore Gi (Real.log x, e) + 4 * e) eta| ≤ delta + 2 * B := by
    have he : (fun e ↦ restore Gi (Real.log x, e) + 4 * e) =
        (fun e ↦ restoreDefect Gi (x, e)) + (fun e : ℝ ↦ 2 * (4 * e)) := by
      funext e
      dsimp [restoreDefect]
      ring
    have hg4 : ContDiff ℝ ∞ (fun e : ℝ ↦ 4 * e) := contDiff_const.mul contDiff_id
    have hg8 : ContDiff ℝ ∞ (fun e : ℝ ↦ 2 * (4 * e)) := contDiff_const.mul hg4
    rw [he, iteratedDeriv_add (n := k) ((hdSmooth x).of_le (mod_cast le_top)).contDiffAt
      (hg8.of_le (mod_cast le_top)).contDiffAt, iteratedDeriv_const_mul_field]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact add_le_add (hdb x k hk) (mul_le_mul_of_nonneg_left (hgb k hk) (by norm_num))
  have hm : |iteratedDeriv n (restoreDebtM Gi a b) eta| ≤ delta * (b - a) :=
    integral_jet_bound_on hab (fun x hx e ↦ (restore_local_smooth hGi hA (ha.trans_le hx.1) e).1)
      n eta (fun x _ ↦ hdb x n le_rfl)
  have hj : |iteratedDeriv n (restoreDebtJ Gi A a b) eta| ≤
      (2 * (2 ^ n * delta * K)) * (b - a) := by
    apply integral_jet_bound_on hab
        (fun x hx e ↦ (restore_local_smooth hGi hA (ha.trans_le hx.1) e).2.1)
      n eta
    intro x hx
    have hx0 : 0 ≤ x := (ha.trans hx.1).le
    have hx1 : x ≤ 1 := hx.2.trans hb
    change |iteratedDeriv n (fun e ↦ (Real.sqrt (2 * x) * x ^ (1 / 10 : ℝ)) *
      (restoreDefect Gi (x, e) * A e)) eta| ≤ _
    rw [iteratedDeriv_const_mul_field, abs_mul]
    exact mul_le_mul (abs_sqrt_mul_rpow_le_two hx0 hx1)
        (product_jet_bound (hdSmooth x) hA n eta (hdb x) habound)
      (abs_nonneg _) (by norm_num)
  have hs : |iteratedDeriv n (restoreDebtS Gi a b) eta| ≤
      (2 ^ n * delta * (delta + 2 * B)) * (b - a) := by
    apply integral_jet_bound_on hab
        (fun x hx e ↦ (restore_local_smooth hGi hA (ha.trans_le hx.1) e).2.2)
      n eta
    intro x _
    exact product_jet_bound (hdSmooth x) (hpSmooth x) n eta (hdb x) (hpb x)
  have hm' := hm.trans (mul_le_of_le_one_right hd hlen1)
  have hj' := hj.trans (mul_le_of_le_one_right (by positivity) hlen1)
  have hs' := hs.trans (mul_le_of_le_one_right (by positivity) hlen1)
  dsimp [restoreJetSize]
  nlinarith

/-! ## Subtracting the ideal rows and including restoration -/

/-- The five cumulative integrals are smooth in `η`. -/
theorem rows_contDiff {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) {u f : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rowM u r) ∧ ContDiff ℝ ∞ (rowI R f r) ∧
    ContDiff ℝ ∞ (rowJ R u f r) ∧ ContDiff ℝ ∞ (rowS R u f r) ∧
    ContDiff ℝ ∞ (rowP R f r) := by
  have hint {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) :
      ContDiff ℝ ∞ (fun e ↦ ∫ x in (0 : ℝ)..r, H (x, e)) :=
    PDE.Analysis.contDiff_intervalIntegral (hH.comp (contDiff_snd.prodMk contDiff_fst)) 0 r
  rw [funext (rowI_normalized hR hr f), funext (rowJ_normalized hR hr u f),
    funext (rowS_normalized hR hr u f), funext (rowP_normalized hR hr f)]
  exact ⟨hint hu, hint ((contDiff_const.mul contDiff_fst).mul hf),
    hint ((contDiff_const.mul contDiff_fst).mul (hu.mul hf)),
    hint ((hu.pow 2).sub ((contDiff_const.mul contDiff_fst).mul (hf.pow 2))),
    hint (contDiff_const.mul (hf.pow 2))⟩

/-- The five ideal rows are smooth in `η`. -/
theorem ideal_rows_contDiff (r : ℝ) {G A : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (idealM G r) ∧ ContDiff ℝ ∞ (idealI A r) ∧
    ContDiff ℝ ∞ (idealJ G A r) ∧ ContDiff ℝ ∞ (idealS G A r) ∧
    ContDiff ℝ ∞ (idealP A r) :=
  ⟨contDiff_const.mul hG, contDiff_const.mul hA, contDiff_const.mul (hG.mul hA),
    (contDiff_const.mul (hG.pow 2)).sub (contDiff_const.mul (hA.pow 2)),
    contDiff_const.mul (hA.pow 2)⟩

/-- For smooth `Gi` and `A` and `0 < a ≤ b`, the three restoration debts on `[a, b]` are smooth
in `η`. -/
theorem restore_debts_contDiff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {Gi A : ℝ → ℝ}
    (hGi : ContDiff ℝ ∞ Gi) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (restoreDebtM Gi a b) ∧ ContDiff ℝ ∞ (restoreDebtJ Gi A a b) ∧
      ContDiff ℝ ∞ (restoreDebtS Gi a b) :=
  ⟨(smooth_parameter_interval hab
      (fun _ hx e ↦ (restore_local_smooth hGi hA (ha.trans_le hx.1) e).1)).1,
    (smooth_parameter_interval hab
      (fun _ hx e ↦ (restore_local_smooth hGi hA (ha.trans_le hx.1) e).2.1)).1,
    (smooth_parameter_interval hab
      (fun _ hx e ↦ (restore_local_smooth hGi hA (ha.trans_le hx.1) e).2.2)).1⟩

/-- The `M` debt at the reset: prefix row minus ideal row plus restoration debt. -/
@[expose] noncomputable def resetDebtM (u : ℝ × ℝ → ℝ) (Gi : ℝ → ℝ) (r b eta : ℝ) : ℝ :=
  rowM u r eta - idealM (fun e ↦ 4 * e) r eta + restoreDebtM Gi r b eta

/-- The `I` debt at the reset. -/
@[expose] noncomputable def resetDebtI (R : ℝ) (f : ℝ × ℝ → ℝ) (A : ℝ → ℝ) (r eta : ℝ) : ℝ :=
  rowI R f r eta - idealI A r eta

/-- The `J` debt at the reset. -/
@[expose] noncomputable def resetDebtJ (R : ℝ) (u f : ℝ × ℝ → ℝ) (Gi A : ℝ → ℝ) (r b eta : ℝ) : ℝ :=
  rowJ R u f r eta - idealJ (fun e ↦ 4 * e) A r eta + restoreDebtJ Gi A r b eta

/-- The `S` debt at the reset. -/
@[expose] noncomputable def resetDebtS (R : ℝ) (u f : ℝ × ℝ → ℝ) (Gi A : ℝ → ℝ) (r b eta : ℝ) : ℝ :=
  rowS R u f r eta - idealS (fun e ↦ 4 * e) A r eta + restoreDebtS Gi r b eta

/-- The pressure debt at the reset. -/
@[expose] noncomputable def resetDebtP (R : ℝ) (f : ℝ × ℝ → ℝ) (A : ℝ → ℝ) (r eta : ℝ) : ℝ :=
  rowP R f r eta - idealP A r eta

/-- The sum of the absolute `n`-th jets of the five reset debts. -/
@[expose] noncomputable def resetDebtJetSize (n : ℕ) (R r b : ℝ) (u f : ℝ × ℝ → ℝ)
    (Gi A : ℝ → ℝ) (eta : ℝ) : ℝ :=
  |iteratedDeriv n (resetDebtM u Gi r b) eta| +
    |iteratedDeriv n (resetDebtI R f A r) eta| +
    |iteratedDeriv n (resetDebtJ R u f Gi A r b) eta| +
    |iteratedDeriv n (resetDebtS R u f Gi A r b) eta| +
    |iteratedDeriv n (resetDebtP R f A r) eta|

/-- The reset debts are bounded by the prefix, ideal and restoration jet sizes. -/
private theorem resetDebtJetSize_le_parts {R r b : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hrb : r ≤ b)
    {u f : ℝ × ℝ → ℝ} {Gi A : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hGi : ContDiff ℝ ∞ Gi) (hA : ContDiff ℝ ∞ A) (n : ℕ) (eta : ℝ) :
    resetDebtJetSize n R r b u f Gi A eta ≤ prefixJetSize n R r u f eta +
      idealPrefixJetSize n r (fun e ↦ 4 * e) A eta + restoreJetSize n Gi A r b eta := by
  obtain ⟨huM, huI, huJ, huS, huP⟩ := rows_contDiff hR hr.le hu hf
  have hg4 : ContDiff ℝ ∞ (fun e : ℝ ↦ 4 * e) := contDiff_const.mul contDiff_id
  obtain ⟨hiM, hiI, hiJ, hiS, hiP⟩ := ideal_rows_contDiff r hg4 hA
  obtain ⟨hrM, hrJ, hrS⟩ := restore_debts_contDiff hr hrb hGi hA
  have hsub {F G : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
      |iteratedDeriv n (fun e ↦ F e - G e) eta| ≤
        |iteratedDeriv n F eta| + |iteratedDeriv n G eta| := by
    change |iteratedDeriv n (F - G) eta| ≤ _
    rw [iteratedDeriv_sub (n := n) (hF.of_le (mod_cast le_top)).contDiffAt
      (hG.of_le (mod_cast le_top)).contDiffAt]
    exact abs_sub _ _
  have hsa {F G H : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) :
      |iteratedDeriv n (fun e ↦ F e - G e + H e) eta| ≤
        |iteratedDeriv n F eta| + |iteratedDeriv n G eta| + |iteratedDeriv n H eta| := by
    change |iteratedDeriv n ((fun e ↦ F e - G e) + H) eta| ≤ _
    rw [iteratedDeriv_add (n := n) ((hF.sub hG).of_le (mod_cast le_top)).contDiffAt
      (hH.of_le (mod_cast le_top)).contDiffAt]
    exact (abs_add_le _ _).trans (add_le_add_left (hsub hF hG) _)
  have hm := hsa huM hiM hrM
  have hi := hsub huI hiI
  have hj := hsa huJ hiJ hrJ
  have hs := hsa huS hiS hrS
  have hp := hsub huP hiP
  change |iteratedDeriv n (resetDebtM u Gi r b) eta| ≤ _ at hm
  change |iteratedDeriv n (resetDebtI R f A r) eta| ≤ _ at hi
  change |iteratedDeriv n (resetDebtJ R u f Gi A r b) eta| ≤ _ at hj
  change |iteratedDeriv n (resetDebtS R u f Gi A r b) eta| ≤ _ at hs
  change |iteratedDeriv n (resetDebtP R f A r) eta| ≤ _ at hp
  dsimp [resetDebtJetSize, prefixJetSize, idealPrefixJetSize, restoreJetSize]
  linarith only [hm, hi, hj, hs, hp]

/-- The part of the reset-debt bound that vanishes as `C → ∞` with `r = x_sep`. -/
noncomputable def vanishingDebtBound (n : ℕ) (B K L BG KA r C : ℝ) : ℝ :=
  (prefixCoefficient n B K L + idealPrefixCoefficient n BG KA) * r +
    (2 ^ n * L * K ^ 2) / C ^ 2 + (5 / 2) * (2 ^ n * KA ^ 2) * r ^ (1 / 5 : ℝ)

/-- The part of the reset-debt bound controlled by the restoration defect `δ`, made small by the
choice of `ε_m`. -/
@[expose] noncomputable def restorationBound (n : ℕ) (BG KA delta : ℝ) : ℝ :=
  delta * (1 + 2 * (2 ^ n * KA) + 2 ^ n * (delta + 2 * BG))

/-- The reset debts are at most `vanishingDebtBound + restorationBound`. -/
theorem resetDebtJetSize_bound {R r b L B K C BG KA delta : ℝ}
    (hR : 0 ≤ R) (hr : 0 < r) (hrb : r ≤ b) (hb : b ≤ 1) (hRL : R * r = L)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 1 ≤ C) (hBG : 0 ≤ BG) (hKA : 0 ≤ KA) (hd : 0 ≤ delta)
    {u f : ℝ × ℝ → ℝ} {Gi A : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) (hGi : ContDiff ℝ ∞ Gi) (hA : ContDiff ℝ ∞ A)
    (n : ℕ) (eta : ℝ)
    (hub : ∀ x ∈ Ioc (0 : ℝ) r, ∀ k ≤ n, |iteratedDeriv k (fun e ↦ u (x, e)) eta| ≤ B)
    (hfb : ∀ x ∈ Ioc (0 : ℝ) r, ∀ k ≤ n, |iteratedDeriv k (fun e ↦ f (x, e)) eta| ≤ K / C)
    (hgb : ∀ k ≤ n, |iteratedDeriv k (fun e : ℝ ↦ 4 * e) eta| ≤ BG)
    (habound : ∀ k ≤ n, |iteratedDeriv k A eta| ≤ KA)
    (hdef : ∀ k ≤ n, |iteratedDeriv k (fun e ↦ Gi e - 4 * e) eta| ≤ delta) :
    resetDebtJetSize n R r b u f Gi A eta ≤
      vanishingDebtBound n B K L BG KA r C + restorationBound n BG KA delta := by
  have hp := prefixJetSize_bound hR hr.le (hrb.trans hb) hRL hB hK hC hu hf n eta hub hfb
  have hg4 : ContDiff ℝ ∞ (fun e : ℝ ↦ 4 * e) := contDiff_const.mul contDiff_id
  have hi := idealPrefixJetSize_bound hr.le (hrb.trans hb) hg4 hA n eta hgb habound
  have hs := restoreJetSize_bound hr hrb hb hBG hKA hd hGi hA n eta hgb habound hdef
  have ht := resetDebtJetSize_le_parts hR hr hrb hu hf hGi hA n eta
  apply ht.trans
  convert! add_le_add (add_le_add hp hi) hs using 1;
    dsimp [vanishingDebtBound, restorationBound]; ring

/-- `vanishingDebtBound → 0` as `C → ∞` with `r = x_sep`. -/
theorem vanishingDebtBound_tendsto (n : ℕ) (B K L BG KA T : ℝ) {P : ℝ} (hP : P ≠ 0) :
    Tendsto (fun C : ℝ ↦ vanishingDebtBound n B K L BG KA (separation T C P) C)
      atTop (𝓝 0) := by
  have hs := separation_tendsto T hP
  have h5 := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 5)).tendsto 0).comp hs
  have hC := (tendsto_inv_atTop_zero.pow 2).const_mul (2 ^ n * L * K ^ 2)
  convert! ((hs.const_mul (prefixCoefficient n B K L + idealPrefixCoefficient n BG KA)).add
    hC).add (h5.const_mul ((5 / 2) * (2 ^ n * KA ^ 2))) using 1
  · funext C
    simp [vanishingDebtBound, div_eq_mul_inv, inv_pow]
  · norm_num

/-! ## Direct adapter from axis and entry jets to the constructed prefix -/

/-- The constant `K + n! e^{T/10+B} Bⁿ/√(2Xᵢ)` in the `O(1/C)` jet bound for the transition field.
-/
noncomputable def shapeJetConstant (n : ℕ) (Xi T B K : ℝ) : ℝ :=
  K + (n.factorial * Real.exp (T / 10 + B) * B ^ n) / Real.sqrt (2 * Xi)

/-- The shape jet constant is nonnegative. -/
theorem shapeJetConstant_nonneg (n : ℕ) {Xi T B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) :
    0 ≤ shapeJetConstant n Xi T B K := by cas

/-- All `η`-jets up to order `n` of the transition field at `X ≤ Xᵢ e^T` are at most
`shapeJetConstant/C`. -/
theorem shapeField_jets_uniform {Xi C T X B K : ℝ} (hXi : 0 < Xi) (hC : 0 < C)
    (hT : 0 < T) (hXL : X ≤ Xi * Real.exp T)
    {li : ℝ → ℝ} {old : ℝ × ℝ → ℝ} (hli : ContDiff ℝ ∞ li) (hB : 1 ≤ B)
    (hK : 0 ≤ K) (n : ℕ) (eta : ℝ)
    (hAxis : X ≤ Xi → ∀ k ≤ n, |iteratedDeriv k (fun e ↦ old (X, e)) eta| ≤ K / C)
    (hHold : Xi ≤ X → ∀ e, old (X, e) =
      C⁻¹ * Real.exp (Real.log (X / Xi) / 10 + li e) / Real.sqrt (2 * X))
    (hl : ∀ i ≤ n, |iteratedDeriv i li eta| ≤ B)
    (hf : ∀ i ≤ n, |iteratedDeriv i logShape eta| ≤ B) :
    ∀ k ≤ n, |iteratedDeriv k (fun e ↦ shapeField Xi T li old (X, e)) eta| ≤
      shapeJetConstant n Xi T B K / C := by
  intro k hk
  have hKC : K / C ≤ shapeJetConstant n Xi T B K / C := by
    unfold shapeJetConstant
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  by_cases hXXi : X ≤ Xi
  · rw [funext (shapeField_before hXi hT hXXi li old)]
    exact (hAxis hXXi k hk).trans hKC
  have hXpos : 0 < X := hXi.trans (lt_of_not_ge hXXi)
  have hy : Real.log (X / Xi) ≤ T :=
    (Real.log_le_iff_le_exp (div_pos hXpos hXi)).mpr ((div_le_iff₀ hXi).mpr (by nlinarith))
  have he : (fun e ↦ shapeField Xi T li old (X, e)) =
      fun e ↦ ((Real.sqrt (2 * X))⁻¹ * C⁻¹) * amplitude T li (Real.log (X / Xi), e) := by
    funext e
    rw [shapeField_eq_profile hXi hC hT hXpos li old e (hHold (le_of_not_ge hXXi) e),
      angular_eq_inv_mul hC]
    ring
  have hb := amplitude_jet_bound hli hB hy k eta (fun i hi ↦ hl i (hi.trans hk))
    (fun i hi ↦ hf i (hi.trans hk))
  have hkn : (k.factorial : ℝ) * Real.exp (T / 10 + B) * B ^ k ≤
      n.factorial * Real.exp (T / 10 + B) * B ^ n := by
    gcongr
  have hs : (Real.sqrt (2 * X))⁻¹ ≤ (Real.sqrt (2 * Xi))⁻¹ :=
    inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by linarith))
  rw [he, iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((Real.sqrt (2 * Xi))⁻¹ * C⁻¹) * (n.factorial * Real.exp (T / 10 + B) * B ^ n) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hs (inv_nonneg.2 hC.le)) (hb.trans hkn)
        (abs_nonneg _) (by positivity)
    _ = (n.factorial * Real.exp (T / 10 + B) * B ^ n) / Real.sqrt (2 * Xi) / C := by ring
    _ ≤ _ := by
      unfold shapeJetConstant
      gcongr
      exact le_add_of_nonneg_left hK

/-- The rescaled family `F(R x, η)`. -/
@[expose] noncomputable def scaledFamily (R : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := F (R * p.1, p.2)

/-- Rescaling in `x` preserves joint smoothness. -/
theorem scaledFamily_contDiff (R : ℝ) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (scaledFamily R F) :=
  hF.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

end NavierStokes.ShapeTransition
