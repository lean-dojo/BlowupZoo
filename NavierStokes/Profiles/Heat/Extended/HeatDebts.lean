/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral

public import NavierStokes.Profiles.Heat.ProfileExtension
public import NavierStokes.Profiles.Terminal.ParametricCompensation

/-!
# Heat debts on an open parameter neighborhood

The terminal heat replacement (A.39) of Proposition A.7 multiplies the outgoing profile beyond
`K` by the heat factor of Lemma A.6 with diffusion `ν = 1 - η²`. For `|η| > 1` the diffusion
is negative, and there the edit uses the smooth extension of the heat factor from
`Profiles/Heat/ProfileExtension.lean`. The three debts `physicalPressure`, `physicalEnergy` and
`physicalAngular` are the improper integrals `∫_K^∞ Δ(E²)/X`, `∫_K^∞ Δ(E²)` and
`∫_K^∞ √(2X)ΔE` of the edited profile, bounded in (A.40)-(A.42). They are smooth
in `η` on all of `ℝ`, with jet bounds `C/K`, `C` and `C√K` on the enlarged band
`[-3/2, 3/2]` (`exists_physical_debt_jet_bounds`), so the normalized debt vector is `C¹` with
size `C/K` there (`exists_normalized_C1_within_bounds`). On `[-1, 1]` the debts agree with the
physical debts of `ParametricHeatTail` (`physicalDebt_eq_original`). The analytic tool is
`ChainDominated`: a chain of parameter derivatives dominated locally uniformly passes under
the integral (`contDiff_integral_chain`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition A.7: the debts (A.40) to (A.42) of the replacement (A.39), smooth
  in `η` on an open band around `[-1, 1]`.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.ExtendedHeatDebts

open HeatTailEdit OutgoingTail
open ParametricHeatTail (jetProduct jetProduct_nonneg jetProduct_continuousOn
  jetProduct_bound tailWeight tailDecay tailSize tailSize_nonneg tailWeight_continuousOn
  tailWeight_bound diffusion diffusion_contDiff diffusion_hasDerivAt)

/-! ## Dominated derivative chains on the entire real parameter line -/

section IntegralChain

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {J : ℕ → ℝ → α → ℝ}

/-- A chain `J n` of integrands is dominated when, for each `n` and `L > 0`, one integrable function
bounds `‖J n ν‖` for all `|ν| ≤ L`. -/
@[expose] noncomputable def ChainDominated (J : ℕ → ℝ → α → ℝ) (μ : Measure α) : Prop :=
  ∀ n L, 0 < L → ∃ b : α → ℝ, Integrable b μ ∧
    ∀ᵐ t ∂μ, ∀ ν : ℝ, |ν| ≤ L → ‖J n ν t‖ ≤ b t

variable
  (hJ : ∀ᵐ t ∂μ, ∀ n ν, HasDerivAt (fun u ↦ J n u t) (J (n + 1) ν t) ν)
  (hm : ∀ n ν, AEStronglyMeasurable (J n ν) μ)
  (hb : ChainDominated J μ)

include hm hb

/-- Each member of a dominated chain is integrable. -/
theorem chain_integrable (n : ℕ) (ν : ℝ) : Integrable (J n ν) μ := by
  obtain ⟨b, hi, hbound⟩ := hb n (|ν| + 1) (by positivity)
  exact hi.mono' (hm n ν) (hbound.mono fun t ht ↦ ht ν (by linarith))

include hJ

/-- If `J (n+1)` is the `ν`-derivative of `J n`, then `∫ J (n+1) ν` is the derivative of
`u ↦ ∫ J n u`. -/
theorem integral_chain_hasDerivAt (n : ℕ) (ν : ℝ) :
    HasDerivAt (fun u ↦ ∫ t, J n u t ∂μ) (∫ t, J (n + 1) ν t ∂μ) ν := by
  obtain ⟨b, hi, hbound⟩ := hb (n + 1) (|ν| + 1) (by positivity)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u t ↦ J n u t) (F' := fun u t ↦ J (n + 1) u t)
    (bound := b) (μ := μ) (Metric.ball_mem_nhds ν (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall (hm n)) (chain_integrable hm hb n ν) (hm (n + 1) ν)
    (hbound.mono fun t ht u hu ↦
      ht u (norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hu))) hi
    (hJ.mono fun t ht u _ ↦ ht n u)).2

/-- The `n`-th derivative of `u ↦ ∫ J 0 u` is `∫ J n`. -/
private theorem iteratedDeriv_integral_chain (n : ℕ) (ν : ℝ) :
    iteratedDeriv n (fun u ↦ ∫ t, J 0 u t ∂μ) ν = ∫ t, J n ν t ∂μ := by
  induction n generalizing ν with
  | zero => rfl
  | succ n ih =>
      rw [iteratedDeriv_succ, funext ih]
      exact (integral_chain_hasDerivAt hJ hm hb n ν).deriv

/-- For a dominated derivative chain, `u ↦ ∫ J 0 u` is smooth. -/
private theorem contDiff_integral_chain : ContDiff ℝ ∞ (fun u ↦ ∫ t, J 0 u t ∂μ) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [funext (iteratedDeriv_integral_chain hJ hm hb n)]
  exact fun ν ↦ (integral_chain_hasDerivAt hJ hm hb n ν).differentiableAt

end IntegralChain

/-! ## The extended edit and all its diffusion derivatives -/

/-- The multiplier correction `switch(K, X)·(H_ext(2ν/X) - 1)` with the extended heat factor. -/
@[expose] noncomputable def correction (h K ν X : ℝ) : ℝ :=
  switch K X * (HeatProfileExtension.scaledProfile (1 + h) X ν - 1)

/-- The heat multiplier `1 + correction`. -/
@[expose] noncomputable def multiplier (h ν K X : ℝ) : ℝ := 1 + correction h K ν X

/-- The edited profile `E(X)·multiplier`. -/
@[expose] noncomputable def edit (E : ℝ → ℝ) (h ν K X : ℝ) : ℝ := E X * multiplier h ν K X

/-- The change `edit - E` of the profile. -/
@[expose] noncomputable def change (E : ℝ → ℝ) (h ν K X : ℝ) : ℝ := edit E h ν K X - E X

/-- The square change `edit² - E²`. -/
@[expose] noncomputable def squareChange (E : ℝ → ℝ) (h ν K X : ℝ) : ℝ :=
  edit E h ν K X ^ 2 - E X ^ 2

/-- The `n`-th `ν`-derivative of the correction. -/
@[expose] noncomputable def correctionJet (h K : ℝ) (n : ℕ) (ν X : ℝ) : ℝ :=
  iteratedDeriv n (fun u ↦ correction h K u X) ν

/-- Bound for the `n`-th correction jet: `2·D₁·L` for `n = 0` and `2ⁿ·Dₙ` otherwise, with `Dₙ` the
derivative bounds of the extended heat factor. -/
noncomputable def correctionBound (h L : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 2 * HeatProfileExtension.derivativeBound (1 + h) 1 * L
  else 2 ^ n * HeatProfileExtension.derivativeBound (1 + h) n

/-- For `h > 0` the correction is smooth in `ν`. -/
private theorem correction_contDiff {h : ℝ} (hh : 0 < h) (K X : ℝ) :
    ContDiff ℝ ∞ (fun ν ↦ correction h K ν X) :=
  contDiff_const.mul (((HeatProfileExtension.extension_contDiff (a := 1 + h) (by linarith)).comp
    ((contDiff_const.mul contDiff_id).div_const X)).sub contDiff_const)

/-- Each correction jet has the next jet as its `ν`-derivative. -/
private theorem correctionJet_hasDerivAt {h : ℝ} (hh : 0 < h) (K X : ℝ) (n : ℕ) (ν : ℝ) :
    HasDerivAt (fun u ↦ correctionJet h K n u X) (correctionJet h K (n + 1) ν X) ν := by
  have hd := (correction_contDiff hh K X).differentiable_iteratedDeriv n
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n) ν
  simpa only [correctionJet, iteratedDeriv_succ] using hd.hasDerivAt

/-- The zeroth correction jet is the correction. -/
theorem correctionJet_zero (h K ν X : ℝ) : correctionJet h K 0 ν X = correction h K ν X := by rfl

/-- The `(n+1)`-th correction jet is `switch(K, X)·(2/X)^{n+1}·H_ext^{(n+1)}(2ν/X)`. -/
private theorem correctionJet_succ {h : ℝ} (hh : 0 < h) (K X ν : ℝ) (n : ℕ) :
    correctionJet h K (n + 1) ν X = switch K X * (2 / X) ^ (n + 1) *
      iteratedDeriv (n + 1) (HeatProfileExtension.extension (1 + h)) (2 * ν / X) := by
  have hc : ContDiff ℝ ∞ (HeatProfileExtension.scaledProfile (1 + h) X) :=
    (HeatProfileExtension.extension_contDiff (a := 1 + h) (by linarith)).comp
      ((contDiff_const.mul contDiff_id).div_const X)
  unfold correctionJet correction
  rw [iteratedDeriv_const_mul _ ((hc.sub contDiff_const).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl (n + 1))).contDiffAt]
  rw [show (fun x ↦ HeatProfileExtension.scaledProfile (1 + h) X x - 1) =
    (fun x ↦ (-1 : ℝ) + HeatProfileExtension.scaledProfile (1 + h) X x) by funext x; ring,
    iteratedDeriv_const_add (Nat.succ_pos n),
    HeatProfileExtension.iteratedDeriv_scaledProfile (a := 1 + h) (by linarith)]
  simp only [Nat.succ_eq_add_one, mul_assoc]

/-- The correction bounds are nonnegative for `L ≥ 0`. -/
private theorem correctionBound_nonneg (h : ℝ) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    0 ≤ correctionBound h L n := by
  unfold correctionBound
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) (HeatProfileExtension.derivativeBound_nonneg _ _)) hL
  · exact mul_nonneg (by positivity) (HeatProfileExtension.derivativeBound_nonneg _ _)

/-- For `h, K > 0` each correction jet is continuous in `X` on `(0, ∞)`. -/
private theorem correctionJet_continuousOn_X {h K : ℝ} (hh : 0 < h) (hK : 0 < K)
    (n : ℕ) (ν : ℝ) : ContinuousOn (fun X ↦ correctionJet h K n ν X) (Ioi 0) := by
  have hr : ContinuousOn (fun X : ℝ ↦ 2 * ν / X) (Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun X hX ↦ (show 0 < X from hX).ne')
  have hH := HeatProfileExtension.extension_contDiff (a := 1 + h) (by linarith)
  cases n with
  | zero =>
      exact (switch_contDiffOn hK).continuousOn.mul
        ((hH.continuous.comp_continuousOn hr).sub continuousOn_const)
  | succ n =>
      simp_rw [correctionJet_succ hh]
      have hratio : ContinuousOn (fun X : ℝ ↦ (2 : ℝ) / X) (Ioi 0) :=
        continuousOn_const.div continuousOn_id (fun X hX ↦ (show 0 < X from hX).ne')
      exact ((switch_contDiffOn hK).continuousOn.mul
        (hratio.pow (n + 1))).mul
        ((hH.continuous_iteratedDeriv (n + 1)
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).comp_continuousOn hr)

/-- For `X ≥ 1` and `|ν| ≤ L`, the `n`-th correction jet is at most `correctionBound/X`. -/
private theorem correctionJet_bound {h K L ν X : ℝ} (hh : 0 < h) (hX : 1 ≤ X)
    (hν : |ν| ≤ L) (n : ℕ) : |correctionJet h K n ν X| ≤ correctionBound h L n / X := by
  have hXp : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hsw := switch_bounds K X
  cases n with
  | zero =>
      change |switch K X * (HeatProfileExtension.scaledProfile (1 + h) X ν - 1)| ≤ _
      rw [abs_mul, abs_of_nonneg hsw.1]
      calc
        _ ≤ 1 * |HeatProfileExtension.scaledProfile (1 + h) X ν - 1| :=
          mul_le_mul_of_nonneg_right hsw.2 (abs_nonneg _)
        _ ≤ 2 * HeatProfileExtension.derivativeBound (1 + h) 1 * |ν| / X := by
          simpa only [one_mul] using HeatProfileExtension.scaledProfile_sub_one_bound
            (a := 1 + h) (by linarith) hXp ν
        _ ≤ correctionBound h L 0 / X := by
          change 2 * HeatProfileExtension.derivativeBound (1 + h) 1 * |ν| / X ≤
            (2 * HeatProfileExtension.derivativeBound (1 + h) 1 * L) / X
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hν (mul_nonneg (by norm_num)
              (HeatProfileExtension.derivativeBound_nonneg _ _))) hXp.le
  | succ n =>
      have hp : (2 / X) ^ (n + 1) ≤ 2 ^ (n + 1) / X := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (by positivity) hXp (le_self_pow₀ hX (by omega))
      rw [correctionJet_succ hh, abs_mul, abs_mul, abs_of_nonneg hsw.1,
        abs_of_nonneg (pow_nonneg (div_nonneg (by norm_num) hXp.le) _)]
      have hj := HeatProfileExtension.extension_derivative_bound (a := 1 + h)
        (by linarith) (n + 1) (2 * ν / X)
      rw [Real.norm_eq_abs] at hj
      calc
        _ ≤ 1 * (2 ^ (n + 1) / X) * HeatProfileExtension.derivativeBound (1 + h) (n + 1) := by
          gcongr
          exact hsw.2
        _ = correctionBound h L (n + 1) / X := by cas

/-- The `n`-th `ν`-derivative of `multiplier² - 1 = 2c + c²`, by the Leibniz rule. -/
noncomputable def squareCorrectionJet (h K : ℝ) (n : ℕ) (ν X : ℝ) : ℝ :=
  2 * correctionJet h K n ν X +
    jetProduct (fun i ↦ correctionJet h K i ν X) (fun i ↦ correctionJet h K i ν X) n

/-- The bound for the square correction jet, from the correction bounds and the Leibniz rule. -/
noncomputable def squareCorrectionBound (h L : ℝ) (n : ℕ) : ℝ :=
  2 * correctionBound h L n + jetProduct (correctionBound h L) (correctionBound h L) n

/-- The zeroth square correction jet is `multiplier² - 1`. -/
theorem squareCorrectionJet_zero (h K ν X : ℝ) :
    squareCorrectionJet h K 0 ν X = multiplier h ν K X ^ 2 - 1 := by
  simp only [squareCorrectionJet, jetProduct, correctionJet_zero, multiplier]
  ring

/-- For `X ≥ 1` and `|ν| ≤ L`, the `n`-th square correction jet is at most its bound over `X`. -/
private theorem squareCorrectionJet_bound {h K L ν X : ℝ} (hh : 0 < h) (hX : 1 ≤ X)
    (hν : |ν| ≤ L) (n : ℕ) :
    |squareCorrectionJet h K n ν X| ≤ squareCorrectionBound h L n / X := by
  have hL : 0 ≤ L := (abs_nonneg ν).trans hν
  calc
    _ ≤ |2 * correctionJet h K n ν X| +
        |jetProduct (fun i ↦ correctionJet h K i ν X) (fun i ↦ correctionJet h K i ν X) n| :=
      abs_add_le _ _
    _ ≤ 2 * (correctionBound h L n / X) +
        jetProduct (correctionBound h L) (correctionBound h L) n / X := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left (correctionJet_bound hh hX hν n) (by norm_num))
        (jetProduct_bound hX (correctionBound_nonneg h hL) (correctionBound_nonneg h hL)
          (fun i ↦ correctionJet_bound hh hX hν i) (fun i ↦ correctionJet_bound hh hX hν i) n)
    _ = _ := by unfold squareCorrectionBound; ring

/-- The correction jet, or the square correction jet when `square` holds. -/
@[expose] noncomputable def editJet (square : Bool) (h K : ℝ) (n : ℕ) (ν X : ℝ) : ℝ :=
  if square then squareCorrectionJet h K n ν X else correctionJet h K n ν X

/-- The matching bound for `editJet`. -/
noncomputable def editBound (square : Bool) (h L : ℝ) (n : ℕ) : ℝ :=
  if square then squareCorrectionBound h L n else correctionBound h L n

/-- Each edit jet has the next as its `ν`-derivative. -/
theorem editJet_hasDerivAt {h : ℝ} (hh : 0 < h) (K X : ℝ) (square : Bool) (n : ℕ) (ν : ℝ) :
    HasDerivAt (fun u ↦ editJet square h K n u X) (editJet square h K (n + 1) ν X) ν := by
  cases square
  · exact correctionJet_hasDerivAt hh K X n ν
  · have hp := ParametricHeatTail.jetProduct_hasDerivWithinAt (s := univ)
      (fun i ↦ (correctionJet_hasDerivAt hh K X i ν).hasDerivWithinAt)
      (fun i ↦ (correctionJet_hasDerivAt hh K X i ν).hasDerivWithinAt) n
    exact ((correctionJet_hasDerivAt hh K X n ν).const_mul 2).add
      (by simpa only [hasDerivWithinAt_univ] using hp)

/-- Each edit jet is continuous in `X` on `(0, ∞)`. -/
theorem editJet_continuousOn_X {h K : ℝ} (hh : 0 < h) (hK : 0 < K)
    (square : Bool) (n : ℕ) (ν : ℝ) : ContinuousOn (fun X ↦ editJet square h K n ν X) (Ioi 0) := by
  cases square
  · exact correctionJet_continuousOn_X hh hK n ν
  · exact (continuousOn_const.mul (correctionJet_continuousOn_X hh hK n ν)).add
      (jetProduct_continuousOn (fun i ↦ correctionJet_continuousOn_X hh hK i ν)
        (fun i ↦ correctionJet_continuousOn_X hh hK i ν) n)

/-- The edit bounds are nonnegative for `L ≥ 0`. -/
private theorem editBound_nonneg (square : Bool) (h : ℝ) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    0 ≤ editBound square h L n := by
  cases square
  · exact correctionBound_nonneg h hL n
  · exact add_nonneg (mul_nonneg (by norm_num) (correctionBound_nonneg h hL n))
      (jetProduct_nonneg (correctionBound_nonneg h hL) (correctionBound_nonneg h hL) n)

/-- For `X ≥ 1` and `|ν| ≤ L`, the `n`-th edit jet is at most `editBound/X`. -/
theorem editJet_bound {h K L ν X : ℝ} (hh : 0 < h) (hX : 1 ≤ X)
    (hν : |ν| ≤ L) (square : Bool) (n : ℕ) :
    |editJet square h K n ν X| ≤ editBound square h L n / X := by
  cases square
  · exact correctionJet_bound hh hX hν n
  · exact squareCorrectionJet_bound hh hX hν n

/-! ## Weighted improper integrals -/

/-- The weighted jet `X^q·W(X)·editJet`. -/
noncomputable def weightedJet (W : ℝ → ℝ) (square : Bool) (h K q : ℝ)
    (n : ℕ) (ν X : ℝ) : ℝ := X ^ q * W X * editJet square h K n ν X

/-- The weighted debt jet `∫_K^∞ X^q·W(X)·editJet dX`. -/
noncomputable def weightedDebtJet (W : ℝ → ℝ) (square : Bool) (h K q : ℝ)
    (n : ℕ) (ν : ℝ) : ℝ := ∫ X in Ioi K, weightedJet W square h K q n ν X

/-- A weight bound `|W| ≤ B (X/K)^p` on `(K, ∞)` with `K ≥ 1` forces `0 ≤ B`: at `X = K + 1` the
power is positive. -/
private theorem weight_constant_nonneg {W : ℝ → ℝ} {K p B : ℝ} (hK : 1 ≤ K)
    (hweight : ∀ X ∈ Ioi K, |W X| ≤ B * (X / K) ^ p) : 0 ≤ B := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hpos : 0 < ((K + 1) / K) ^ p := Real.rpow_pos_of_pos (div_pos (by linarith) hK0) p
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hweight _ (by simp))) hpos

section Weighted

variable {W : ℝ → ℝ} {h K p q B : ℝ}
  (hh : 0 < h) (hK : 1 ≤ K) (hW : ContinuousOn W (Ioi K))
  (hweight : ∀ X ∈ Ioi K, |W X| ≤ B * (X / K) ^ p)
  (hpq : p + q < 0)

include hh

/-- Almost everywhere on `(K, ∞)` each weighted jet has the next as its `ν`-derivative. -/
private theorem weightedJet_derivative (square : Bool) :
    ∀ᵐ X ∂volume.restrict (Ioi K), ∀ n ν,
      HasDerivAt (fun u ↦ weightedJet W square h K q n u X)
        (weightedJet W square h K q (n + 1) ν X) ν := by
  exact Eventually.of_forall fun X n ν ↦
    (editJet_hasDerivAt hh K X square n ν).const_mul (X ^ q * W X)

include hK hW

/-- Each weighted jet is continuous on `(K, ∞)`. -/
private theorem weightedJet_continuousOn (square : Bool) (n : ℕ) (ν : ℝ) :
    ContinuousOn (weightedJet W square h K q n ν) (Ioi K) := by
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  exact ((continuousOn_id.rpow_const (fun X hX ↦ Or.inl (hKp.trans hX).ne')).mul hW).mul
    ((editJet_continuousOn_X hh hKp square n ν).mono (Ioi_subset_Ioi hKp.le))

/-- Each weighted jet is a.e. strongly measurable on `(K, ∞)`. -/
private theorem weightedJet_measurable (square : Bool) (n : ℕ) (ν : ℝ) :
    AEStronglyMeasurable (weightedJet W square h K q n ν) (volume.restrict (Ioi K)) :=
  (weightedJet_continuousOn hh hK hW square n ν).aestronglyMeasurable measurableSet_Ioi

include hweight

omit hW in
/-- For `|ν| ≤ L` the weighted jet is bounded by `B·editBound` times the weighted kernel
`X^q (X/K)^p / X`. -/
private theorem weightedJet_bound (square : Bool) (n : ℕ) {L ν X : ℝ}
    (hν : |ν| ≤ L) (hX : X ∈ Ioi K) :
    ‖weightedJet W square h K q n ν X‖ ≤
      (B * editBound square h L n) * weightedKernel K p q X := by
  have hB := weight_constant_nonneg hK hweight
  have hXp : 0 < X := lt_of_lt_of_le zero_lt_one (hK.trans hX.le)
  rw [weightedJet, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hXp q)]
  calc
    _ ≤ X ^ q * (B * (X / K) ^ p) * (editBound square h L n / X) := by
      gcongr
      · exact hweight X hX
      · exact editJet_bound hh (hK.trans hX.le) hν square n
    _ = _ := by unfold weightedKernel; ring

include hpq

omit hW in
/-- When `|W| ≤ B(X/K)^p` and `p + q < 0`, the weighted jets form a dominated chain on `(K, ∞)`. -/
private theorem weightedJet_dominated (square : Bool) :
    ChainDominated (weightedJet W square h K q) (volume.restrict (Ioi K)) := by
  intro n L _
  refine ⟨fun X ↦ (B * editBound square h L n) * weightedKernel K p q X,
    (weightedKernel_integrable (lt_of_lt_of_le zero_lt_one hK) hpq).const_mul _, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
  intro ν hν
  exact weightedJet_bound hh hK hweight square n hν hX

omit hW in
/-- For `|ν| ≤ L`, `|weightedDebtJet n ν| ≤ B·editBound·K^q/(-p - q)`. -/
private theorem weightedDebtJet_bound (square : Bool) (n : ℕ) {L ν : ℝ}
    (hν : |ν| ≤ L) :
    |weightedDebtJet W square h K q n ν| ≤
      B * editBound square h L n * K ^ q / (-p - q) := by
  have hi := (weightedKernel_integrable (lt_of_lt_of_le zero_lt_one hK) hpq).const_mul
    (B * editBound square h L n)
  have hb' := norm_integral_le_of_norm_le hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    exact weightedJet_bound hh hK hweight square n hν hX)
  simpa only [weightedDebtJet, Real.norm_eq_abs, integral_const_mul,
    integral_weightedKernel (lt_of_lt_of_le zero_lt_one hK) hpq, mul_div_assoc] using hb'

/-- The `n`-th derivative of the weighted debt is the `n`-th weighted debt jet. -/
private theorem weightedDebtJet_eq_iteratedDeriv (square : Bool) (n : ℕ) (ν : ℝ) :
    iteratedDeriv n (weightedDebtJet W square h K q 0) ν =
      weightedDebtJet W square h K q n ν :=
  iteratedDeriv_integral_chain (weightedJet_derivative hh square)
    (weightedJet_measurable hh hK hW square)
    (weightedJet_dominated hh hK hweight hpq square) n ν

/-- The weighted debt is smooth in `ν`. -/
private theorem weightedDebt_contDiff (square : Bool) :
    ContDiff ℝ ∞ (weightedDebtJet W square h K q 0) :=
  contDiff_integral_chain (weightedJet_derivative hh square)
    (weightedJet_measurable hh hK hW square)
    (weightedJet_dominated hh hK hweight hpq square)

end Weighted

/-! ## Specialization to the outgoing profile -/

/-- The constant `tailSize·editBound/(-tailDecay - q)` in the tail debt jet bound. -/
noncomputable def nuConstant (d : TailData) (L : ℝ) (square : Bool) (q : ℝ) (n : ℕ) : ℝ :=
  tailSize d square * editBound square d.h L n / (-tailDecay d square - q)

/-- The tail constant is nonnegative when `tailDecay + q < 0`. -/
private theorem nuConstant_nonneg (d : TailData) {L : ℝ} (hL : 0 ≤ L) (square : Bool) {q : ℝ}
    (hq : tailDecay d square + q < 0) (n : ℕ) : 0 ≤ nuConstant d L square q n := by
  exact div_nonneg (mul_nonneg (tailSize_nonneg d square)
    (editBound_nonneg square d.h hL n)) (by linarith)

/-- The pressure debt `∫_K^∞ Δ(E²)/X dX`. -/
@[expose] noncomputable def physicalPressure (d : TailData) (K η : ℝ) : ℝ :=
  ∫ X in Ioi K, squareChange (outgoingProfile d K η) d.h (diffusion η) K X / X

/-- The energy debt `∫_K^∞ Δ(E²) dX`. -/
@[expose] noncomputable def physicalEnergy (d : TailData) (K η : ℝ) : ℝ :=
  ∫ X in Ioi K, squareChange (outgoingProfile d K η) d.h (diffusion η) K X

/-- The angular debt `∫_K^∞ √(2X)·ΔE dX`. -/
@[expose] noncomputable def physicalAngular (d : TailData) (K η : ℝ) : ℝ :=
  ∫ X in Ioi K, Real.sqrt (2 * X) * change (outgoingProfile d K η) d.h (diffusion η) K X

/-- Beyond `K` the pressure integrand `Δ(E²)/X` is the squared weighted jet with `q = -1`. -/
private theorem pressure_integrand_eq (d : TailData) {K X : ℝ} (hK : 0 < K) (hX : K < X) (η : ℝ) :
    squareChange (outgoingProfile d K η) d.h (diffusion η) K X / X =
      weightedJet (tailWeight d K true) true d.h K (-1) 0 (diffusion η) X := by
  simp only [weightedJet, tailWeight, editJet, ite_true]
  rw [squareCorrectionJet_zero]
  unfold squareChange edit
  rw [outgoingProfile_eq_powerTail d hK hX.le η, Real.rpow_neg_one]
  ring

/-- Beyond `K` the energy integrand `Δ(E²)` is the squared weighted jet with `q = 0`. -/
private theorem energy_integrand_eq (d : TailData) {K X : ℝ} (hK : 0 < K) (hX : K < X) (η : ℝ) :
    squareChange (outgoingProfile d K η) d.h (diffusion η) K X =
      weightedJet (tailWeight d K true) true d.h K 0 0 (diffusion η) X := by
  simp only [weightedJet, tailWeight, editJet, ite_true]
  rw [squareCorrectionJet_zero, Real.rpow_zero]
  unfold squareChange edit
  rw [outgoingProfile_eq_powerTail d hK hX.le η]
  ring

/-- Beyond `K` the angular integrand `√(2X)ΔE` is `√2` times the unsquared weighted jet with
`q = 1/2`. -/
private theorem angular_integrand_eq (d : TailData) {K X : ℝ} (hK : 0 < K) (hX : K < X) (η : ℝ) :
    Real.sqrt (2 * X) * change (outgoingProfile d K η) d.h (diffusion η) K X =
      Real.sqrt 2 * weightedJet (tailWeight d K false) false d.h K (1 / 2) 0 (diffusion η) X := by
  simp only [weightedJet, tailWeight, editJet, Bool.false_eq_true, ite_false, correctionJet_zero]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [Real.sqrt_eq_rpow]
  unfold change edit multiplier
  rw [outgoingProfile_eq_powerTail d hK hX.le η]
  ring

/-- The weighted debt with the tail weight of `d` at `ν = 1 - η²`, as a function of `η`. -/
noncomputable def etaDebt (d : TailData) (K : ℝ) (square : Bool) (q η : ℝ) : ℝ :=
  weightedDebtJet (tailWeight d K square) square d.h K q 0 (diffusion η)

/-- The pressure debt is the `η`-debt with `q = -1`. -/
private theorem physicalPressure_eq (d : TailData) {K : ℝ} (hK : 0 < K) (η : ℝ) :
    physicalPressure d K η = etaDebt d K true (-1) η :=
  setIntegral_congr_fun measurableSet_Ioi fun _ hX ↦ pressure_integrand_eq d hK hX η

/-- The energy debt is the `η`-debt with `q = 0`. -/
private theorem physicalEnergy_eq (d : TailData) {K : ℝ} (hK : 0 < K) (η : ℝ) :
    physicalEnergy d K η = etaDebt d K true 0 η :=
  setIntegral_congr_fun measurableSet_Ioi fun _ hX ↦ energy_integrand_eq d hK hX η

/-- The angular debt is `√2` times the unsquared `η`-debt with `q = 1/2`. -/
private theorem physicalAngular_eq (d : TailData) {K : ℝ} (hK : 0 < K) (η : ℝ) :
    physicalAngular d K η = Real.sqrt 2 * etaDebt d K false (1 / 2) η := by
  unfold physicalAngular etaDebt weightedDebtJet
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hX ↦ angular_integrand_eq d hK hX η

/-- For `K ≥ 1` and `tailDecay + q < 0` the `η`-debt is smooth. -/
private theorem etaDebt_contDiff (d : TailData) {K : ℝ} (hK : 1 ≤ K) (square : Bool)
    {q : ℝ} (hq : tailDecay d square + q < 0) : ContDiff ℝ ∞ (etaDebt d K square q) :=
  (weightedDebt_contDiff d.h_pos hK
    (tailWeight_continuousOn d (lt_of_lt_of_le zero_lt_one hK) square)
    (tailWeight_bound d (lt_of_lt_of_le zero_lt_one hK) square)
    hq square).comp diffusion_contDiff

/-- For `K ≥ 1` the three debts are smooth in `η`. -/
private theorem physicalDebt_contDiff (d : TailData) {K : ℝ} (hK : 1 ≤ K) :
    ContDiff ℝ ∞ (physicalPressure d K) ∧ ContDiff ℝ ∞ (physicalEnergy d K) ∧
      ContDiff ℝ ∞ (physicalAngular d K) := by
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  rw [funext (physicalPressure_eq d hKp), funext (physicalEnergy_eq d hKp),
    funext (physicalAngular_eq d hKp)]
  exact ⟨etaDebt_contDiff d hK true (ParametricHeatTail.pressure_decay d),
    etaDebt_contDiff d hK true (ParametricHeatTail.energy_decay d),
    contDiff_const.mul (etaDebt_contDiff d hK false (ParametricHeatTail.angular_decay d))⟩

/-! ## Uniform estimates on a fixed enlarged physical band -/

/-- The enlarged compact band `[-3/2, 3/2]`. -/
@[expose] noncomputable def enlargedBand : Set ℝ := Icc (-(3 / 2 : ℝ)) (3 / 2)

/-- For `|η| ≤ L`, `|1 - η²| ≤ 1 + L²`. -/
private theorem diffusion_abs_bound {L η : ℝ} (hη : |η| ≤ L) : |diffusion η| ≤ 1 + L ^ 2 := by
  have hp : 0 ≤ (L - η) * (L + η) :=
    mul_nonneg (by linarith [(abs_le.mp hη).2]) (by linarith [(abs_le.mp hη).1])
  rw [abs_le]
  dsimp [diffusion]
  constructor <;> nlinarith [sq_nonneg η, sq_nonneg L]

/-- For `|η| ≤ L`, `‖Dⁿ(1 - η²)‖ ≤ (2(L + 1))ⁿ` for `n ≥ 1`. -/
private theorem diffusion_iterated_bound {L η : ℝ} (hL : 0 ≤ L) (hη : |η| ≤ L)
    (n : ℕ) (hn : 1 ≤ n) : ‖iteratedFDeriv ℝ n diffusion η‖ ≤ (2 * (L + 1)) ^ n := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · rw [iteratedDeriv_one, ParametricHeatTail.diffusion_deriv, Real.norm_eq_abs]
    norm_num only [Nat.zero_add, pow_one]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hη).2], by linarith [(abs_le.mp hη).1]⟩
  rcases n with _ | n
  · rw [ParametricHeatTail.diffusion_second]
    norm_num
    nlinarith
  · rw [show n + 1 + 1 + 1 = n + 3 by omega, ParametricHeatTail.diffusion_higher]
    simp only [norm_zero]
    positivity

/-- The constant `n!·(Σ_{i ≤ n} nuConstant(13/4, i))·5ⁿ` in the `η`-jet bounds. -/
noncomputable def etaConstant (d : TailData) (square : Bool) (q : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (∑ i ∈ Finset.range (n + 1), nuConstant d (13 / 4) square q i) * 5 ^ n

/-- The `η`-jet constant is nonnegative. -/
private theorem etaConstant_nonneg (d : TailData) (square : Bool) {q : ℝ}
    (hq : tailDecay d square + q < 0) (n : ℕ) : 0 ≤ etaConstant d square q n := by
  unfold etaConstant
  exact mul_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ nuConstant_nonneg d (by norm_num) square hq i)) (by positivity)

/-- On the enlarged band the `n`-th `η`-derivative of the debt is at most `etaConstant·K^q`. -/
private theorem etaDebt_jet_bound (d : TailData) {K : ℝ} (hK : 1 ≤ K) (square : Bool)
    {q : ℝ} (hq : tailDecay d square + q < 0) (n : ℕ) {η : ℝ} (hη : η ∈ enlargedBand) :
    |iteratedDeriv n (etaDebt d K square q) η| ≤ etaConstant d square q n * K ^ q := by
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hη' : |η| ≤ 3 / 2 := abs_le.mpr hη
  have hc := tailWeight_continuousOn d hKp square
  have hw := tailWeight_bound d hKp square
  have hb' := norm_iteratedFDeriv_comp_le
    (weightedDebt_contDiff d.h_pos hK hc hw hq square)
    diffusion_contDiff (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) η
    (C := (∑ i ∈ Finset.range (n + 1), nuConstant d (13 / 4) square q i) * K ^ q)
    (D := 5) (n := n) ?_ ?_
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hb'
    change |iteratedDeriv n (etaDebt d K square q) η| ≤ _ at hb'
    convert! hb' using 1
    unfold etaConstant
    ring
  · intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
      weightedDebtJet_eq_iteratedDeriv d.h_pos hK hc hw hq square]
    calc _ ≤ tailSize d square * editBound square d.h (13 / 4) i * K ^ q /
          (-tailDecay d square - q) :=
          weightedDebtJet_bound d.h_pos hK hw hq square i
            ((diffusion_abs_bound hη').trans (by norm_num))
      _ = nuConstant d (13 / 4) square q i * K ^ q := by unfold nuConstant; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ nuConstant_nonneg d (by norm_num) square hq j)
            (Finset.mem_range.mpr (by omega))) (Real.rpow_nonneg hKp.le q)
  · intro i hi _
    exact (diffusion_iterated_bound (by norm_num) hη' i hi).trans_eq (by norm_num)

/-- For each `n` one constant `C` bounds the `n`-th derivatives of the three debts by `C/K`, `C` and
`C√K` on the enlarged band, uniformly in `K ≥ 1`. -/
private theorem exists_physical_debt_jet_bounds (d : TailData) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 1 ≤ K → ∀ η ∈ enlargedBand,
      |iteratedDeriv n (physicalPressure d K) η| ≤ C / K ∧
      |iteratedDeriv n (physicalEnergy d K) η| ≤ C ∧
      |iteratedDeriv n (physicalAngular d K) η| ≤ C * Real.sqrt K := by
  let CP := etaConstant d true (-1) n
  let CS := etaConstant d true 0 n
  let CI := Real.sqrt 2 * etaConstant d false (1 / 2) n
  have hp : 0 ≤ CP := etaConstant_nonneg d true (ParametricHeatTail.pressure_decay d) n
  have hs : 0 ≤ CS := etaConstant_nonneg d true (ParametricHeatTail.energy_decay d) n
  have hi : 0 ≤ CI := mul_nonneg (Real.sqrt_nonneg 2)
    (etaConstant_nonneg d false (ParametricHeatTail.angular_decay d) n)
  refine ⟨1 + CP + CS + CI, by linarith, fun K hK η hη ↦ ?_⟩
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hP := etaDebt_jet_bound d hK true (ParametricHeatTail.pressure_decay d) n hη
  have hE := etaDebt_jet_bound d hK true (ParametricHeatTail.energy_decay d) n hη
  have hA := etaDebt_jet_bound d hK false (ParametricHeatTail.angular_decay d) n hη
  rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hP
  rw [Real.rpow_zero, mul_one] at hE
  rw [← Real.sqrt_eq_rpow] at hA
  rw [funext (physicalPressure_eq d hKp), funext (physicalEnergy_eq d hKp),
    funext (physicalAngular_eq d hKp), iteratedDeriv_const_mul _
      ((etaDebt_contDiff d hK false (ParametricHeatTail.angular_decay d)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffAt,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  refine ⟨hP.trans (div_le_div_of_nonneg_right (show CP ≤ 1 + CP + CS + CI by linarith) hKp.le),
    hE.trans (show CS ≤ 1 + CP + CS + CI by linarith), ?_⟩
  calc _ ≤ Real.sqrt 2 * (etaConstant d false (1 / 2) n * Real.sqrt K) := by gcongr
    _ = CI * Real.sqrt K := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg K)

/-- The debt vector (pressure, energy, angular). -/
@[expose] noncomputable def physicalDebt (d : TailData) (K η : ℝ) : TerminalCompensation.Coeff :=
  ![physicalPressure d K η, physicalEnergy d K η, physicalAngular d K η]

/-- The debt vector rescaled by `TerminalCompensation.scaledDebt K`. -/
@[expose] noncomputable def normalizedDebt (d : TailData) (K η : ℝ) : TerminalCompensation.Coeff :=
  TerminalCompensation.scaledDebt K (physicalDebt d K η)

/-- For `K ≥ 1` the normalized debt is smooth in `η`. -/
theorem normalizedDebt_contDiff (d : TailData) {K : ℝ} (hK : 1 ≤ K) :
    ContDiff ℝ ∞ (normalizedDebt d K) := by
  obtain ⟨hP, hE, hA⟩ := physicalDebt_contDiff d hK
  refine contDiff_pi.mpr fun j ↦ ?_
  fin_cases j
  exacts [hP, hE.div_const K, hA.div_const (K * Real.sqrt (2 * K))]

/-- The enlarged band is compact. -/
theorem enlargedBand_isCompact : IsCompact enlargedBand := isCompact_Icc

/-- Derivatives within the enlarged band are unique. -/
theorem enlargedBand_uniqueDiffOn : UniqueDiffOn ℝ enlargedBand :=
  uniqueDiffOn_Icc (by norm_num)

/-- `[-1, 1] ⊆ (-3/2, 3/2)`. -/
theorem physicalBand_subset_openNeighborhood :
    Icc (-1 : ℝ) 1 ⊆ Ioo (-(3 / 2 : ℝ)) (3 / 2) := by grind

/-- The normalized debt and its derivative within the enlarged band are at most `C/K`, uniformly in
`K ≥ 1`. This is the input to the compact-parameter compensation solver. -/
theorem exists_normalized_C1_within_bounds (d : TailData) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 1 ≤ K → ∀ η ∈ enlargedBand,
      ‖normalizedDebt d K η‖ ≤ C / K ∧
      ‖derivWithin (normalizedDebt d K) enlargedBand η‖ ≤ C / K := by
  obtain ⟨C0, hC0, hb0⟩ := exists_physical_debt_jet_bounds d 0
  obtain ⟨C1, hC1, hb1⟩ := exists_physical_debt_jet_bounds d 1
  refine ⟨C0 + C1, by linarith, fun K hK η hη ↦ ?_⟩
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  obtain ⟨hP, hE, hA⟩ := physicalDebt_contDiff d hK
  obtain ⟨hp0, he0, hi0⟩ := hb0 K hK η hη
  obtain ⟨hp1, he1, hi1⟩ := hb1 K hK η hη
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at hp0 he0 hi0 hp1 he1 hi1
  have hd : HasDerivAt (normalizedDebt d K) (TerminalCompensation.scaledDebt K
      ![deriv (physicalPressure d K) η, deriv (physicalEnergy d K) η,
        deriv (physicalAngular d K) η]) η := by
    refine hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact (hP.differentiable (by simp) η).hasDerivAt
    · exact (hE.differentiable (by simp) η).hasDerivAt.div_const K
    · exact (hA.differentiable (by simp) η).hasDerivAt.div_const (K * Real.sqrt (2 * K))
  rw [hd.hasDerivWithinAt.derivWithin (enlargedBand_uniqueDiffOn η hη)]
  exact ⟨(ParametricTerminalCompensation.scaled_triple_norm_bound hKp hC0.le hp0 he0 hi0).trans
      (div_le_div_of_nonneg_right (by linarith) hKp.le),
    (ParametricTerminalCompensation.scaled_triple_norm_bound hKp hC1.le hp1 he1 hi1).trans
      (div_le_div_of_nonneg_right (by linarith) hKp.le)⟩
/-! ## Every η-derivative passes under the integral -/

/-- If `F` is smooth on `ℝ × (K, ∞)`, so is its `n`-th partial derivative in the first variable. -/
private theorem partial_iteratedDeriv_contDiffOn {F : ℝ × ℝ → ℝ} {K : ℝ}
    (hF : ContDiffOn ℝ ∞ F ((univ : Set ℝ) ×ˢ Ioi K)) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv n (fun η ↦ F (η, p.2)) p.1)
      ((univ : Set ℝ) ×ˢ Ioi K) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
      intro p hp
      have hc := ih.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds hp)
      have hf : ContDiffAt ℝ ∞
          (Function.uncurry (fun q : ℝ × ℝ ↦ fun η : ℝ ↦
            iteratedDeriv n (fun u ↦ F (u, q.2)) η)) (p, p.1) :=
        hc.comp (p, p.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
      have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦
          fderiv ℝ (fun η ↦ iteratedDeriv n (fun u ↦ F (u, q.2)) η) q.1) p :=
        hf.fderiv (g := fun q : ℝ × ℝ ↦ q.1) contDiffAt_fst (by simp)
      have hda : ContDiffAt ℝ ∞
          (fun q : ℝ × ℝ ↦ deriv (fun η ↦ iteratedDeriv n (fun u ↦ F (u, q.2)) η) q.1) p :=
        hd.clm_apply contDiffAt_const
      simpa only [iteratedDeriv_succ] using hda.contDiffWithinAt

/-- The `n`-th `ν`-derivative of the zeroth weighted jet is the `n`-th weighted jet. -/
private theorem iteratedDeriv_weightedJet {h : ℝ} (hh : 0 < h) (W : ℝ → ℝ)
    (K q X : ℝ) (square : Bool) (n : ℕ) (ν : ℝ) :
    iteratedDeriv n (fun u ↦ weightedJet W square h K q 0 u X) ν =
      weightedJet W square h K q n ν X := by
  induction n generalizing ν with
  | zero => rfl
  | succ n ih =>
      rw [iteratedDeriv_succ, funext ih]
      exact ((editJet_hasDerivAt hh K X square n ν).const_mul (X ^ q * W X)).deriv

/-- The tail-weighted integrand at `ν = 1 - η²` is jointly smooth in `(η, X)` on `ℝ × (K, ∞)`. -/
private theorem integrand_joint_contDiffOn (d : TailData) {K : ℝ} (hK : 1 ≤ K)
    (square : Bool) (q : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
      weightedJet (tailWeight d K square) square d.h K q 0 (diffusion p.1) p.2)
      ((univ : Set ℝ) ×ˢ Ioi K) := by
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hW : ContDiffOn ℝ ∞ (tailWeight d K square) (Ioi 0) := by
    have hw := powerTail_contDiffOn hKp d.h (outgoingAmplitude d) (outgoingShape_contDiff d)
    cases square
    · exact hw
    · exact hw.pow 2
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ switch K p.2)
      ((univ : Set ℝ) ×ˢ Ioi K) :=
    (switch_contDiffOn hKp).comp contDiffOn_snd (fun p hp ↦ hKp.trans hp.2)
  have hh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
      HeatProfileExtension.scaledProfile (1 + d.h) p.2 p.1)
      ((univ : Set ℝ) ×ˢ Ioi K) :=
    (HeatProfileExtension.scaledProfile_contDiffOn (a := 1 + d.h) (by linarith [d.h_pos])).comp
      (contDiffOn_snd.prodMk contDiffOn_fst) (fun p hp ↦ ⟨hKp.trans hp.2, mem_univ _⟩)
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ correction d.h K p.1 p.2)
      ((univ : Set ℝ) ×ˢ Ioi K) := hs.mul (hh.sub contDiffOn_const)
  have he : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ editJet square d.h K 0 p.1 p.2)
      ((univ : Set ℝ) ×ˢ Ioi K) := by
    cases square
    · exact hc
    · exact (contDiffOn_const.mul hc).add (hc.mul hc)
  have hn : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
      weightedJet (tailWeight d K square) square d.h K q 0 p.1 p.2)
      ((univ : Set ℝ) ×ˢ Ioi K) :=
    ((contDiffOn_snd.rpow_const_of_ne (fun p hp ↦ (hKp.trans (And.right hp)).ne')).mul
      (hW.comp contDiffOn_snd (fun p hp ↦ hKp.trans (And.right hp)))).mul he
  exact hn.comp ((diffusion_contDiff.comp_contDiffOn contDiffOn_fst).prodMk contDiffOn_snd)
    (fun p hp ↦ ⟨mem_univ _, hp.2⟩)

/-- The `n`-th `η`-derivative of the tail-weighted integrand at `ν = 1 - η²`. -/
noncomputable def etaIntegrandJet (d : TailData) (K : ℝ) (square : Bool) (q : ℝ)
    (n : ℕ) (η X : ℝ) : ℝ :=
  iteratedDeriv n (fun θ ↦ weightedJet (tailWeight d K square) square d.h K q 0 (diffusion θ) X) η

/-- Each `η`-integrand jet is a.e. strongly measurable on `(K, ∞)`. -/
private theorem etaIntegrandJet_measurable (d : TailData) {K : ℝ} (hK : 1 ≤ K)
    (square : Bool) (q : ℝ) (n : ℕ) (η : ℝ) :
    AEStronglyMeasurable (etaIntegrandJet d K square q n η) (volume.restrict (Ioi K)) := by
  have hc :=
      (partial_iteratedDeriv_contDiffOn (integrand_joint_contDiffOn d hK square q) n).continuousOn
  have hi : ContinuousOn (fun X : ℝ ↦ (η, X)) (Ioi K) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hcx := hc.comp hi (fun X (hX : X ∈ Ioi K) ↦
    (show (η, X) ∈ (univ : Set ℝ) ×ˢ Ioi K from ⟨mem_univ _, hX⟩))
  unfold etaIntegrandJet
  simpa only [Function.comp_def] using hcx.aestronglyMeasurable measurableSet_Ioi

/-- The `η`-integrand jets form a dominated chain on `(K, ∞)`. -/
private theorem etaIntegrandJet_dominated (d : TailData) {K : ℝ} (hK : 1 ≤ K)
    (square : Bool) {q : ℝ} (hq : tailDecay d square + q < 0) :
    ChainDominated (etaIntegrandJet d K square q) (volume.restrict (Ioi K)) := by
  intro n L hL
  let S := ∑ i ∈ Finset.range (n + 1), editBound square d.h (1 + L ^ 2) i
  let C := (n.factorial : ℝ) * (tailSize d square * S) * (2 * (L + 1)) ^ n
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine ⟨fun X ↦ C * weightedKernel K (tailDecay d square) q X,
    (weightedKernel_integrable hKp hq).const_mul C, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
  intro η hη
  have hXp : 0 < X := hKp.trans hX
  have hw : 0 ≤ weightedKernel K (tailDecay d square) q X := by
    unfold weightedKernel
    positivity
  have hJ : ContDiff ℝ ∞ (fun ν ↦ weightedJet (tailWeight d K square) square d.h K q 0 ν X) := by
    refine contDiff_const.mul ?_
    have hc := correction_contDiff d.h_pos K X
    cases square
    · exact hc
    · exact (contDiff_const.mul hc).add (hc.mul hc)
  have hc := norm_iteratedFDeriv_comp_le hJ diffusion_contDiff
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) η
    (C := (tailSize d square * S) * weightedKernel K (tailDecay d square) q X)
    (D := 2 * (L + 1)) (n := n) ?_ ?_
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hc
    change ‖etaIntegrandJet d K square q n η X‖ ≤ _ at hc
    convert! hc using 1
    dsimp [C]
    ring
  · intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_weightedJet d.h_pos (tailWeight d K square) K q X square i (diffusion η)]
    apply (weightedJet_bound d.h_pos hK
      (tailWeight_bound d hKp square) square i (diffusion_abs_bound hη) hX).trans
    apply mul_le_mul_of_nonneg_right _ hw
    apply mul_le_mul_of_nonneg_left _ (tailSize_nonneg d square)
    exact Finset.single_le_sum (fun j _ ↦ editBound_nonneg square d.h (by positivity) j)
      (Finset.mem_range.mpr (by omega))
  · intro i hi _
    exact diffusion_iterated_bound hL.le hη i hi

/-- Each `η`-integrand jet is integrable on `(K, ∞)`. -/
private theorem etaIntegrandJet_integrable (d : TailData) {K : ℝ} (hK : 1 ≤ K)
    (square : Bool) {q : ℝ} (hq : tailDecay d square + q < 0) (n : ℕ) (η : ℝ) :
    IntegrableOn (etaIntegrandJet d K square q n η) (Ioi K) :=
  chain_integrable (etaIntegrandJet_measurable d hK square q)
    (etaIntegrandJet_dominated d hK square hq) n η

/-- For `K ≥ 1` the three debt integrands are integrable on `(K, ∞)`. -/
theorem physical_debts_integrable (d : TailData) {K : ℝ} (hK : 1 ≤ K) (η : ℝ) :
    IntegrableOn (fun X ↦ squareChange (outgoingProfile d K η) d.h (diffusion η) K X / X) (Ioi K) ∧
    IntegrableOn (squareChange (outgoingProfile d K η) d.h (diffusion η) K) (Ioi K) ∧
    IntegrableOn (fun X ↦ Real.sqrt (2 * X) *
      change (outgoingProfile d K η) d.h (diffusion η) K X) (Ioi K) := by
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  constructor
  · apply (etaIntegrandJet_integrable d hK true (ParametricHeatTail.pressure_decay d) 0 η).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    exact (pressure_integrand_eq d hKp hX η).symm
  constructor
  · apply (etaIntegrandJet_integrable d hK true (ParametricHeatTail.energy_decay d) 0 η).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    exact (energy_integrand_eq d hKp hX η).symm
  · apply ((etaIntegrandJet_integrable d hK false (ParametricHeatTail.angular_decay d) 0
      η).const_mul
      (Real.sqrt 2)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    exact (angular_integrand_eq d hKp hX η).symm


/-- On `[-1, 1]` the debt vector equals the physical debt of `ParametricTerminalCompensation`. -/
theorem physicalDebt_eq_original (d : TailData) {K η : ℝ} (hK : 0 < K)
    (hη : η ∈ Icc (-1 : ℝ) 1) :
    physicalDebt d K η = ParametricTerminalCompensation.physicalDebt d K η := by
  have he : ∀ X ∈ Ioi K, edit (outgoingProfile d K η) d.h (diffusion η) K X =
      HeatTailEdit.edit (outgoingProfile d K η) d.h (diffusion η) K X := fun X hX ↦ by
    unfold edit multiplier correction
    rw [HeatProfileExtension.scaledProfile_eq_profile (1 + d.h) (hK.trans hX)
      (ParametricHeatTail.diffusion_mem hη).1]
    rfl
  ext j
  fin_cases j <;> refine setIntegral_congr_fun measurableSet_Ioi fun X hX ↦ ?_ <;>
    simp only [squareChange, HeatTailEdit.squareChange, change, HeatTailEdit.change, he X hX]

end NavierStokes.ExtendedHeatDebts
