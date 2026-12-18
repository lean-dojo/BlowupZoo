/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.Recurrence

import Euler.Construction.Scales.BaseScales
public import Euler.Construction.Scales.Source.Sequence

/-!
# Geometry error of the source scale sequences

The geometric error `geometryError` of the stage sequences of (5.3), whose first stage has shear
`h = x0^1000` and frequency `k = x0^D` with `D0 = 1000`, has the three terms entering (4.5): the
amplitude `ε Θ (4(1 + h))^2`, the prior frequency error `k^(-1/4)`, and the neighbor term
`ℓ k^c h^c`. At normal stages it is compared with the normal-form cost `sourceCoefficientError`; at
the first stage it is bounded by `baseErrorCost`, which tends to zero as `x0` grows, as checked in
§5.5. The comparison is proved (`geometryErrorCost_bound`) instead of being imposed at the two
exceptional starting stages. `NormalFormBounds` collects the resulting hypotheses on `x0`.

## Main definitions

* `geometryError`: the geometric error at stage `n`.
* `baseErrorCost`: the explicit bound on the first-stage error.
* `NormalFormBounds`: the hypotheses on `x0` for the normal-form bounds.

## Main results

* `geometryError_succ_le`, `geometryError_zero_le`: the error at normal stages and at the first
  stage.
* `geometryErrorCost_bound`: the stagewise bound by the normal-form cost.
* `baseErrorCost_tendsto_zero`: the first-stage error tends to zero as `x0` grows.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

namespace Euler.PacketSourceScaleNormalForm

open Real Filter Euler.Scale Euler.PacketSourceScales Euler.PacketSourceTime
  Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence Euler.PacketBaseScales

open scoped Topology

/-- The amplitude ratio `ε = sqrt (a / h)` at stage `n`, with `h` the previous shear. -/
@[expose] def epsilon (J : ℕ) (X a : ℝ) (n : ℕ) : ℝ := sqrt (a/previousShear J X n)

/-- The prior frequency error `k^(-1/4)` at stage `n`, with `k` the previous frequency. -/
@[expose] def priorError (J D : ℕ) (X : ℝ) (n : ℕ) : ℝ := previousFrequency J D X n ^ (-(1/4 : ℝ))

/-- The neighbor error `ℓ k^c h^c` at stage `n`, with `ℓ` the support scale. -/
@[expose] def neighborError (J D : ℕ) (X c : ℝ) (n : ℕ) : ℝ :=
  supportScale J X n * previousFrequency J D X n^c * previousShear J X n^c

/-- The geometric error at stage `n`: sixteen times the sum of the amplitude, prior and neighbor
terms. -/
@[expose] def geometryError (J D : ℕ) (C c X : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  16*(epsilon J X (a n) n*sourceTheta J C (scaleSequence J X) n*(4*(1+olderShear J X n))^2+
    priorError J D X n+neighborError J D X c n)

/-- Explicit bound on the geometric error cost at the first stage, polynomial in `X = x0`. -/
def baseErrorCost (J D : ℕ) (C X : ℝ) : ℝ :=
  16*(128*X^(-500 : ℝ)*sourceTheta J C (scaleSequence J X) 0+X^(-(D:ℝ)/4))*
    sourceTheta J C (scaleSequence J X) 0^60

/-- The geometric error at stage `n` multiplied by `Θ^60`, as in (4.5). -/
@[expose] def geometryErrorCost (J D : ℕ) (C c X : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  geometryError J D C c X a n * sourceTheta J C (scaleSequence J X) n^60

/-- At a normal stage the amplitude ratio is bounded by its normal form. -/
private theorem epsilon_succ_le (J : ℕ) (hJ : 1 ≤ J) (X a : ℝ)
    (ha : 0 ≤ a) (ha₂ : a ≤ 2) (n : ℕ) :
    epsilon J X a (n+1) ≤ sourceEpsilon J (scaleSequence J X) (n+1) := by
  unfold epsilon sourceEpsilon
  rw [previousShear_succ_eq J hJ X n]
  have hh := epsilon_of_shear_bound (L := scaleSequence J X (n+1)/((J-1+(n+1) : ℕ) : ℝ)^7) ha ha₂
  convert! hh using 1
  congr 2
  ring

/-- At the first stage the amplitude ratio is at most `2 X^(-500)`. -/
private theorem epsilon_zero_le (J : ℕ) {X a : ℝ} (hX : 0 < X) (ha : 0 ≤ a) (ha₂ : a ≤ 2) :
    epsilon J X a 0 ≤ 2*X^(-500 : ℝ) := by
  have hp : X^1000 = exp ((1000:ℝ)*log X) := by
    simpa only [Nat.cast_ofNat, exp_log hX] using (exp_natCast_mul 1000 (log X)).symm
  have hh := epsilon_of_shear_bound (L := 1000*log X) ha ha₂
  change sqrt (a/X^1000) ≤ _
  rw [hp]
  refine hh.trans_eq ?_
  rw [rpow_def_of_pos hX]
  congr 2
  ring

/-- At a normal stage the prior error equals its normal form. -/
private theorem priorError_succ_eq (J D : ℕ) (hJ : 1 ≤ J) (X : ℝ) (n : ℕ) :
    priorError J D X (n+1) = sourcePriorError J (scaleSequence J X) (n+1) := by
  unfold priorError
  rw [previousFrequency_succ_eq J D hJ X n, ← exp_mul]
  unfold sourcePriorError
  congr 1
  ring

/-- At the first stage the prior error is `X^(-D/4)`. -/
private theorem priorError_zero_eq (J D : ℕ) {X : ℝ} (hX : 0 < X) :
    priorError J D X 0 = X^(-(D:ℝ)/4) := by
  unfold priorError previousFrequency
  rw [← rpow_natCast, ← rpow_mul hX.le]
  congr 1
  ring

/-- The neighbor error is bounded by its normal form once the initial shear and frequency are
dominated by the normal-form exponentials. -/
private theorem neighborError_le (J D : ℕ) (hJ : 1 ≤ J) (X c : ℝ) (hX : 0 < X) (hc : 0 ≤ c)
    (hbaseH : X ^ 1000 ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 7))
    (hbaseK : X ^ D ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 4)) (n : ℕ) :
    neighborError J D X c n ≤ sourceNeighborError J c (scaleSequence J X) n := by
  have hK := rpow_le_rpow (previousFrequency_pos J D hX n).le
    (previousFrequency_le_normal J D hJ X hbaseK n) hc
  have hH := rpow_le_rpow (previousShear_pos J hX n).le
    (previousShear_le_normal J hJ X hbaseH n) hc
  have hs : 0 ≤ supportScale J X n := (exp_pos _).le
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hK hs) hH
    (rpow_nonneg (previousShear_pos J hX n).le c) (by positivity)
  change neighborError J D X c n ≤
    supportScale J X n * exp (scaleSequence J X n/((J-1+n : ℕ) : ℝ)^4)^c *
      exp (scaleSequence J X n/((J-1+n : ℕ) : ℝ)^7)^c at hh
  refine hh.trans_eq ?_
  rw [← exp_mul, ← exp_mul]
  unfold supportScale sourceNeighborError
  rw [← exp_add, ← exp_add]
  congr 1
  ring

/-- The geometric error is nonnegative. -/
theorem geometryError_nonneg (J D : ℕ) (C c X : ℝ) (a : ℕ → ℝ) (n : ℕ)
    (hC : 0 ≤ C) (hX : 0 < X) : 0 ≤ geometryError J D C c X a n := by
  have hH := (previousShear_pos J hX n).le
  have hK := (previousFrequency_pos J D hX n).le
  unfold geometryError epsilon sourceTheta priorError neighborError supportScale
  positivity

/-- At a normal stage the geometric error is bounded by sixteen times the normal-form coefficient
error. -/
private theorem geometryError_succ_le (J D : ℕ) (hJ : 3 ≤ J) (C c X : ℝ) (hC : 1 ≤ C)
    (hX : 1 ≤ X) (hc : 0 ≤ c) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (ha₂ : ∀ n, a n ≤ 2)
    (hbaseH : X ^ 1000 ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 7))
    (hbaseK : X ^ D ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 4)) (n : ℕ) :
    geometryError J D C c X a (n+1) ≤ 16*sourceCoefficientError J C c (scaleSequence J X) (n+1) :=
        by
  have hJ1 : 1 ≤ J := by omega
  have hXp : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hx1 := quadratic_growth_one_le J hJ1 (scaleSequence J X) hX (scaleSequence_succ J X)
  have hθ : 0 ≤ sourceTheta J C (scaleSequence J X) (n+1) :=
    le_trans zero_le_one (sourceTheta_bounds hJ1 hC hx1 (n+1)).1
  have he := epsilon_succ_le J hJ1 X (a (n+1)) (ha (n+1)) (ha₂ (n+1)) n
  have hg := olderShear_le_normal J hJ X hXp.le hbaseH (n+1)
  have hg₀ : 0 ≤ 1+olderShear J X (n+1) := by
    change 0 ≤ 1+previousShear J X n
    linarith only [previousShear_pos J hXp n]
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_right he hθ)
    (pow_le_pow_left₀ hg₀ hg 2) (sq_nonneg _)
    (mul_nonneg
      (show 0 ≤ sourceEpsilon J (scaleSequence J X) (n+1) by unfold sourceEpsilon; positivity) hθ)
  have hn := neighborError_le J D hJ1 X c hXp hc hbaseH hbaseK (n+1)
  have hp₀ : 0 ≤ sourcePriorError J (scaleSequence J X) (n+1) := (exp_pos _).le
  have hn₀ : 0 ≤ sourceNeighborError J c (scaleSequence J X) (n+1) := (exp_pos _).le
  unfold geometryError sourceCoefficientError
  rw [priorError_succ_eq J D hJ1 X n]
  nlinarith only [hprod, hn, hp₀, hn₀]

/-- At the first stage the geometric error is bounded by the explicit base terms. -/
private theorem geometryError_zero_le (J D : ℕ) (hJ : 3 ≤ J) (C c X : ℝ) (hC : 1 ≤ C)
    (hX : 1 ≤ X) (hc : 0 ≤ c) (a : ℕ → ℝ) (ha : 0 ≤ a 0) (ha₂ : a 0 ≤ 2)
    (hbaseH : X ^ 1000 ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 7))
    (hbaseK : X ^ D ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 4)) :
    geometryError J D C c X a 0 ≤
      16*(128*X^(-500 : ℝ)*sourceTheta J C (scaleSequence J X) 0+X^(-(D:ℝ)/4))+
        sourceCoefficientError J C c (scaleSequence J X) 0 := by
  have hJ1 : 1 ≤ J := by omega
  have hXp : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hx1 := quadratic_growth_one_le J hJ1 (scaleSequence J X) hX (scaleSequence_succ J X)
  have hθ : 0 ≤ sourceTheta J C (scaleSequence J X) 0 :=
    le_trans zero_le_one (sourceTheta_bounds hJ1 hC hx1 0).1
  have he := mul_le_mul_of_nonneg_right (epsilon_zero_le J hXp ha ha₂) hθ
  have hn := neighborError_le J D hJ1 X c hXp hc hbaseH hbaseK 0
  have hp₀ : 0 ≤ sourcePriorError J (scaleSequence J X) 0 := (exp_pos _).le
  have hs₀ : 0 ≤ sourceEpsilon J (scaleSequence J X) 0*sourceTheta J C (scaleSequence J X) 0*
      sourceOlderGradient J (scaleSequence J X) 0^2 := by
    unfold sourceEpsilon
    positivity
  unfold geometryError sourceCoefficientError
  rw [priorError_zero_eq J D hXp]
  norm_num only [olderShear]
  nlinarith only [he, hn, hp₀, hs₀]

/-- Stagewise bound of the geometric error cost by the normal-form cost, with `baseErrorCost` at
stage zero. -/
theorem geometryErrorCost_bound (J D : ℕ) (hJ : 3 ≤ J) (C c X : ℝ) (hC : 1 ≤ C)
    (hX : 1 ≤ X) (hc : 0 ≤ c) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (ha₂ : ∀ n, a n ≤ 2)
    (hbaseH : X ^ 1000 ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 7))
    (hbaseK : X ^ D ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 4)) (n : ℕ) :
    geometryErrorCost J D C c X a n ≤
      16*coefficientCost J C c 60 (scaleSequence J X) n +
          if n=0 then baseErrorCost J D C X else 0 := by
  have hx1 := quadratic_growth_one_le J (by omega) (scaleSequence J X) hX (scaleSequence_succ J X)
  have hθ : 0 ≤ sourceTheta J C (scaleSequence J X) n :=
    le_trans zero_le_one (sourceTheta_bounds (by omega : 1 ≤ J) hC hx1 n).1
  cases n with
  | zero =>
    have hh := mul_le_mul_of_nonneg_right
      (geometryError_zero_le J D hJ C c X hC hX hc a (ha 0) (ha₂ 0) hbaseH hbaseK)
      (pow_nonneg hθ 60)
    have he₀ : 0 ≤ sourceCoefficientError J C c (scaleSequence J X) 0 := by
      unfold sourceCoefficientError sourceEpsilon sourcePriorError sourceNeighborError
      positivity
    have hc₀ := mul_nonneg he₀ (pow_nonneg hθ 60)
    simp only [ite_true]
    unfold geometryErrorCost coefficientCost baseErrorCost
    nlinarith only [hh, hc₀]
  | succ n =>
    have hh := mul_le_mul_of_nonneg_right
      (geometryError_succ_le J D hJ C c X hC hX hc a ha ha₂ hbaseH hbaseK n)
      (pow_nonneg hθ 60)
    simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, add_zero,
      geometryErrorCost, coefficientCost, mul_assoc] using hh

/-- The base error cost is nonnegative. -/
theorem baseErrorCost_nonneg (J D : ℕ) (C X : ℝ) (hC : 0 ≤ C) (hX : 0 ≤ X) :
    0 ≤ baseErrorCost J D C X := by
  unfold baseErrorCost sourceTheta
  positivity

/-- The two exceptional polynomial terms tend to zero as `X` grows, for `D0 = 1000` and any base
frequency power `D ≥ 1000`. -/
theorem baseErrorCost_tendsto_zero (J D : ℕ) (hJ : 1 ≤ J) (hD : 1000 ≤ D)
    (C : ℝ) (hC : 1 ≤ C) : Tendsto (baseErrorCost J D C) atTop (𝓝 0) := by
  let T : ℝ := 2*C*(J:ℝ)^2
  have hDr : (1000:ℝ) ≤ D := by exact_mod_cast hD
  have h₁ := (power_decay T (-500) 61 0 (by norm_num)).const_mul 128
  have h₂ := power_decay T (-(D:ℝ)/4) 60 0 (by norm_num; linarith only [hDr])
  have hh := (h₁.add h₂).const_mul 16
  simp only [mul_zero, add_zero] at hh
  have hlim : Tendsto (fun X : ℝ ↦
      16*(128*X^(-500 : ℝ)*(T*X^2)+X^(-(D:ℝ)/4))*(T*X^2)^60) atTop (𝓝 0) := by grind
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with X hX
    exact baseErrorCost_nonneg J D C X (le_trans zero_le_one hC) hX
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
    have hx1 := quadratic_growth_one_le J hJ (scaleSequence J X) hX (scaleSequence_succ J X)
    have hθ₀ : 0 ≤ sourceTheta J C (scaleSequence J X) 0 :=
      le_trans zero_le_one (sourceTheta_bounds hJ hC hx1 0).1
    have hθ : sourceTheta J C (scaleSequence J X) 0 ≤ T*X^2 := by
      simpa only [T, Nat.add_zero, scaleSequence_zero] using (sourceTheta_bounds hJ hC hx1 0).2
    have hinner : 16*(128*X^(-500 : ℝ)*sourceTheta J C (scaleSequence J X) 0+X^(-(D:ℝ)/4)) ≤
        16*(128*X^(-500 : ℝ)*(T*X^2)+X^(-(D:ℝ)/4)) := by
      gcongr
    exact mul_le_mul hinner (pow_le_pow_left₀ hθ₀ hθ 60) (pow_nonneg hθ₀ 60) (by positivity)

/-- Hypotheses on the initial scale `X` under which the source scale sequences satisfy the
normal-form bounds and have summable geometric error. -/
structure NormalFormBounds (J D : ℕ) (C c X δ : ℝ) : Prop where
  /-- The normal-form sequences satisfy the uniform bounds with cost power 60. -/
  normal : UniformBounds J C c 60 (scaleSequence J X) δ
  /-- The initial shear `X^1000` is dominated by the first normal-form shear. -/
  initial_shear : X^1000 ≤ exp (X/((J-1 : ℕ) : ℝ)^7)
  /-- The initial frequency `X^D` is dominated by the first normal-form frequency. -/
  initial_frequency : X^D ≤ exp (X/((J-1 : ℕ) : ℝ)^4)
  /-- For every amplitude sequence with values in `[0, 2]`, the geometric error cost is a small
    series. -/
  coefficient : ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → (∀ n, a n ≤ 2) →
    SmallSeries (geometryErrorCost J D C c X a) δ

end Euler.PacketSourceScaleNormalForm
