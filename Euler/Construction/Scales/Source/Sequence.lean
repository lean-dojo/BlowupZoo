/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.Recurrence

import Euler.Construction.Scales.BaseScales
public import Euler.Construction.Scales.Source.Choice.Basic

/-!
# The scale sequences of the source packets

Section 5.2 fixes the stage scales by (5.3): `x_j = j² x_{j-1}`, `log h_j = x_{j-1}/j⁵`,
`log k_j = x_{j-1}/j²`, `log δ_j⁻¹ = x_{j-1}/j³` and `log ℓ_j⁻¹ = x_{j-1}/j^{7/2}`, with the first
packet prescribed by `h_{J-1} = x₀¹⁰⁰⁰` and `k_{J-1} = x₀^{D_k}`. These sequences are indexed from
the stage `J` and come with the previous and older shears and the time width `W_j` of (5.7). The two
exceptional starting stages keep their polynomial values. They are then compared with the
normal-stage formulas of (5.11) under an explicit polynomial-versus-exponential condition on `x₀`.

## Main definitions

* `shear`, `frequency`, `spike`, `supportScale`: the stage scales `h_j`, `k_j`, `δ_j` and `ℓ_j`.
* `previousShear`, `previousFrequency`, `olderShear`: the parent and older scales, with the
  polynomial values at the starting stages.
* `timeWidth`: the time width `W_j` of (5.7).

## Main results

* `previousShear_le_normal`, `previousFrequency_le_normal`, `olderShear_le_normal`: the parent
  and older scales are at most their normal forms.
* `sourceTimeWidth_le`: the normal-form time width is at most `timeWidth`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 15.1.
-/

public section

noncomputable section

namespace Euler.PacketSourceScaleSequence

open Real Filter Euler.Scale Euler.PacketSourceScales Euler.PacketSourceTime
  Euler.PacketSourceScaleChoice Euler.PacketBaseScales

open scoped Topology

/-- The target shear `h_j = exp(x_{j-1}/j⁵)` at stage `j = J + n`. -/
@[expose] def shear (J : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  exp (scaleSequence J X n/((J+n : ℕ) : ℝ)^5)

/-- The frequency `k_j = exp(x_{j-1}/j²)` at stage `j = J + n`. -/
@[expose] def frequency (J : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  exp (scaleSequence J X n/((J+n : ℕ) : ℝ)^2)

/-- The spike parameter `δ_j = exp(-x_{j-1}/j³)` at stage `j = J + n`. -/
@[expose] def spike (J : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  exp (-scaleSequence J X n/((J+n : ℕ) : ℝ)^3)

/-- The support scale `ℓ_j = exp(-x_{j-1}/j^{7/2})` at stage `j = J + n`. -/
@[expose] def supportScale (J : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  exp (-scaleSequence J X n/((J+n : ℕ) : ℝ)^(7/2 : ℝ))

/-- The parent shear `h_{j-1}`: `x₀¹⁰⁰⁰` at the first stage and the previous target shear
afterwards. -/
@[expose] def previousShear (J : ℕ) (X : ℝ) : ℕ → ℝ
  | 0 => X^1000
  | n+1 => shear J X n

/-- The parent frequency `k_{j-1}`: `x₀^D` at the first stage and the previous frequency
afterwards. -/
@[expose] def previousFrequency (J D : ℕ) (X : ℝ) : ℕ → ℝ
  | 0 => X^D
  | n+1 => frequency J X n

/-- The older shear `h_{j-2}`: `1` for the base flow, then the previous shear one stage back. -/
@[expose] def olderShear (J : ℕ) (X : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => previousShear J X n

/-- The available time width `W_j = 3x_j x_{j-1}/√h_{j-1}` of (5.7). -/
@[expose] def timeWidth (J : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  3*scaleSequence J X (n+1)*scaleSequence J X n/sqrt (previousShear J X n)

/-- The parent shear is positive. -/
theorem previousShear_pos (J : ℕ) {X : ℝ} (hX : 0 < X) (n : ℕ) :
    0 < previousShear J X n := by
  cases n with
  | zero => exact pow_pos hX 1000
  | succ n => exact exp_pos _

/-- The parent shear is at least one. -/
theorem one_le_previousShear (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 1 ≤ X) (n : ℕ) :
    1 ≤ previousShear J X n := by
  cases n with
  | zero => exact one_le_pow₀ hX
  | succ n =>
    apply one_le_exp
    have hx := quadratic_growth_one_le J hJ (scaleSequence J X) hX (scaleSequence_succ J X) n
    exact div_nonneg (zero_le_one.trans hx) (by positivity)

/-- The parent frequency is positive. -/
theorem previousFrequency_pos (J D : ℕ) {X : ℝ} (hX : 0 < X) (n : ℕ) :
    0 < previousFrequency J D X n := by
  cases n with
  | zero => exact pow_pos hX D
  | succ n => exact exp_pos _

/-- After the first stage, the parent shear has the normal form `exp(x_{j-1}/(j-1)⁷)` of (5.11). -/
theorem previousShear_succ_eq (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (n : ℕ) :
    previousShear J X (n+1) =
      exp (scaleSequence J X (n+1)/((J-1+(n+1) : ℕ) : ℝ)^7) := by
  have hj : (0 : ℝ) < (J+n : ℕ) := by exact_mod_cast (show 0 < J+n by omega)
  have he : J-1+(n+1) = J+n := by omega
  simp only [previousShear, shear, scaleSequence_succ, he]
  congr 1
  field_simp [hj.ne']

/-- After the first stage, the parent frequency has the normal form `exp(x_{j-1}/(j-1)⁴)` of
(5.11). -/
theorem previousFrequency_succ_eq (J D : ℕ) (hJ : 1 ≤ J) (X : ℝ) (n : ℕ) :
    previousFrequency J D X (n+1) =
      exp (scaleSequence J X (n+1)/((J-1+(n+1) : ℕ) : ℝ)^4) := by
  have hj : (0 : ℝ) < (J+n : ℕ) := by exact_mod_cast (show 0 < J+n by omega)
  have he : J-1+(n+1) = J+n := by omega
  simp only [previousFrequency, frequency, scaleSequence_succ, he]
  congr 1
  field_simp [hj.ne']

/-- After the second stage, the older shear has the closed form `exp(x/((j-1)²(j-2)⁷))`. -/
private theorem olderShear_succ_succ_eq (J : ℕ) (hJ : 2 ≤ J) (X : ℝ) (n : ℕ) :
    olderShear J X (n+1+1) = exp (scaleSequence J X (n+1+1)/
      (((J-1+(n+1+1) : ℕ) : ℝ)^2*((J-2+(n+1+1) : ℕ) : ℝ)^7)) := by
  have hj : (0 : ℝ) < (J+n : ℕ) := by exact_mod_cast (show 0 < J+n by omega)
  have hj1 : (0 : ℝ) < (J+(n+1) : ℕ) := by exact_mod_cast (show 0 < J+(n+1) by omega)
  have he1 : J-1+(n+1+1) = J+(n+1) := by omega
  have he2 : J-2+(n+1+1) = J+n := by omega
  simp only [olderShear, previousShear, shear, scaleSequence_succ, he1, he2]
  congr 1
  field_simp [hj.ne', hj1.ne']

/-- A fixed positive linear exponential eventually dominates each polynomial base shear or
frequency. -/
theorem eventually_pow_le_exp (D : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ X : ℝ in atTop, X^D ≤ exp (X/r) := by
  have hh := exponential_decay 1 (D : ℝ) (1/r) 0 0 (by positivity)
  have hlim : Tendsto (fun X : ℝ ↦ X^D*exp (-(X/r))) atTop (𝓝 0) := by
    convert! hh using 1
    ext X
    simp only [rpow_natCast, pow_zero, mul_one]
    congr 1
    ring_nf
  filter_upwards [hlim.eventually_le_const zero_lt_one] with X hX
  have hm := mul_le_mul_of_nonneg_right hX (exp_pos (X/r)).le
  simpa only [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, one_mul] using hm

/-- Given `x₀¹⁰⁰⁰ ≤ exp(x₀/(J-1)⁷)`, the parent shear is at most its normal form at every stage. -/
theorem previousShear_le_normal (J : ℕ) (hJ : 1 ≤ J) (X : ℝ)
    (hbase : X ^ 1000 ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 7)) (n : ℕ) :
    previousShear J X n ≤ exp (scaleSequence J X n/((J-1+n : ℕ) : ℝ)^7) := by
  cases n with
  | zero => simpa only [previousShear, scaleSequence_zero, Nat.add_zero] using hbase
  | succ n => exact (previousShear_succ_eq J hJ X n).le

/-- Given `x₀^D ≤ exp(x₀/(J-1)⁴)`, the parent frequency is at most its normal form at every
stage. -/
theorem previousFrequency_le_normal (J D : ℕ) (hJ : 1 ≤ J) (X : ℝ)
    (hbase : X ^ D ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 4)) (n : ℕ) :
    previousFrequency J D X n ≤ exp (scaleSequence J X n/((J-1+n : ℕ) : ℝ)^4) := by
  cases n with
  | zero => simpa only [previousFrequency, scaleSequence_zero, Nat.add_zero] using hbase
  | succ n => exact (previousFrequency_succ_eq J D hJ X n).le

/-- Given `x₀¹⁰⁰⁰ ≤ exp(x₀/(J-1)⁷)`, one plus the older shear is at most the normal-form older
gradient at every stage. -/
theorem olderShear_le_normal (J : ℕ) (hJ : 3 ≤ J) (X : ℝ) (hX : 0 ≤ X)
    (hbase : X ^ 1000 ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 7)) (n : ℕ) :
    1+olderShear J X n ≤ sourceOlderGradient J (scaleSequence J X) n := by
  cases n with
  | zero =>
    change 1+1 ≤ 1+exp (X/(((J-1 : ℕ) : ℝ)^2*((J-2 : ℕ) : ℝ)^7))
    have hh : 1 ≤ exp (X/(((J-1 : ℕ) : ℝ)^2*((J-2 : ℕ) : ℝ)^7)) :=
      one_le_exp (by positivity)
    linarith only [hh]
  | succ n =>
    cases n with
    | zero =>
      have hJp : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
      have he1 : J-1+1 = J := by omega
      have he2 : J-2+1 = J-1 := by omega
      change 1+X^1000 ≤ 1+exp (scaleSequence J X 1/
        (((J-1+1 : ℕ) : ℝ)^2*((J-2+1 : ℕ) : ℝ)^7))
      rw [show scaleSequence J X 1 =
          (J : ℝ)^2*X by simp only [scaleSequence_succ, scaleSequence_zero, Nat.add_zero], he1, he2]
      have he : (J : ℝ)^2*X/((J : ℝ)^2*((J-1 : ℕ) : ℝ)^7) = X/((J-1 : ℕ) : ℝ)^7 := by
        field_simp [hJp.ne']
      rw [he]
      linarith only [hbase]
    | succ n =>
      rw [olderShear_succ_succ_eq J (by omega) X n]
      exact le_rfl

/-- The time width is positive. -/
theorem timeWidth_pos (J : ℕ) (hJ : 1 ≤ J) {X : ℝ} (hX : 0 < X) (n : ℕ) :
    0 < timeWidth J X n := by
  have hxp := quadratic_growth_pos J hJ (scaleSequence J X) hX (scaleSequence_succ J X)
  exact div_pos (mul_pos (mul_pos (by norm_num) (hxp (n+1))) (hxp n))
    (sqrt_pos.mpr (previousShear_pos J hX n))

/-- After the first stage, the time width equals the normal-form next time width. -/
theorem timeWidth_succ_eq (J : ℕ) (X : ℝ) (n : ℕ) :
    timeWidth J X (n+1) = sourceNextTimeWidth J (scaleSequence J X) n := by
  simp only [timeWidth, previousShear, shear, scaleSequence_succ, ← exp_half]
  have hj : ((J+(n+1) : ℕ) : ℝ) = ((J+n : ℕ) : ℝ)+1 := by push_cast; ring
  rw [hj]
  unfold sourceNextTimeWidth
  rw [div_eq_mul_inv, ← exp_neg]
  have he : -(scaleSequence J X n/((J+n : ℕ) : ℝ)^5/2) =
      -scaleSequence J X n/(2*((J+n : ℕ) : ℝ)^5) := by ring
  rw [he]
  ring

/-- The normal-form time width written with the normal-form parent shear. -/
private theorem sourceTimeWidth_eq (J : ℕ) (X : ℝ) (n : ℕ) :
    sourceTimeWidth J (scaleSequence J X) n =
      3*scaleSequence J X (n+1)*scaleSequence J X n/
        sqrt (exp (scaleSequence J X n/((J-1+n : ℕ) : ℝ)^7)) := by
  rw [scaleSequence_succ, ← exp_half, div_eq_mul_inv, ← exp_neg]
  unfold sourceTimeWidth
  have he : -(scaleSequence J X n/((J-1+n : ℕ) : ℝ)^7/2) =
      -scaleSequence J X n/(2*((J-1+n : ℕ) : ℝ)^7) := by ring
  rw [he]
  ring

/-- Given `x₀¹⁰⁰⁰ ≤ exp(x₀/(J-1)⁷)`, the normal-form time width is at most the time width with the
polynomial first shear. -/
theorem sourceTimeWidth_le (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 0 < X)
    (hbase : X ^ 1000 ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 7)) (n : ℕ) :
    sourceTimeWidth J (scaleSequence J X) n ≤ timeWidth J X n := by
  rw [sourceTimeWidth_eq]
  have hxp := quadratic_growth_pos J hJ (scaleSequence J X) hX (scaleSequence_succ J X)
  exact div_le_div_of_nonneg_left
    (mul_nonneg (mul_nonneg (by norm_num) (hxp (n+1)).le) (hxp n).le)
    (sqrt_pos.mpr (previousShear_pos J hX n))
    (sqrt_le_sqrt (previousShear_le_normal J hJ X hbase n))

end Euler.PacketSourceScaleSequence
