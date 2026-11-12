/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral

public import NavierStokes.Profiles.Heat.Tail.Edit
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The heat edit with physical diffusion `1 - eta ^ 2`

In the heat exterior of Appendix A.6 of the paper, the outgoing power tail is replaced by a solution
of the radial heat equation. The diffusion variable is `d = 1 - eta ^ 2` from (4.1), which vanishes
at the endpoints `eta = ±1`, so every derivative is taken within the closed interval `[-1, 1]` and
no extension to negative diffusion is used.

The first part differentiates improper integrals of dominated derivative chains on the half-line
`ν ≥ 0`. The second part computes the diffusion jets of the switched heat multiplier and of its
square through an explicit Leibniz product, with bounds of order `1 / X`. Weighted against the
outgoing tail, these give smooth pressure, energy and angular debts with the scales `1 / K`, `1` and
`sqrt K`.

Composition with `1 - eta ^ 2` then uses only the derivatives `-2 eta` and `-2`, so no division by
`d` occurs, as in the closed-interval smoothness argument after (A.37). The last results identify
the edit with the similarity carrier `s ^ (-A) H (2 τ / s)` of (A.33).

## Main definitions

* `ChainDominated`: a dominated chain of derivatives on the half-line.
* `jetProduct`: the recursive Leibniz product of two jet bounds.
* `diffusion`, `physicalPressure`, `physicalEnergy`, `physicalAngular`: the physical diffusion
  and the three debts.
* `physicalEdit`: the heat-edited outgoing profile.

## Main results

* `contDiffOn_integral_chain`: the integral of a dominated chain is smooth on `[0, ∞)`.
* `jetProduct_bound`: the Leibniz product of `1 / X` bounds.
* `physical_debts_integrable`: the debt integrands are integrable for `eta ∈ [-1, 1]`.
* `physicalEdit_heat_carrier`, `physicalEdit_eventual_heat_carrier`: the edit is a constant times
  the heat carrier.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.6: the heat factor (A.32) and the field (A.33) of Lemma A.6, and the closed-interval
  smoothness in its proof.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.ParametricHeatTail

/-! ## Differentiation of dominated derivative chains on the closed half-line -/

section IntegralChain

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {J : ℕ → ℝ → α → ℝ}

/-- The domination is uniform in the parameter on each bounded interval. -/
def ChainDominated (J : ℕ → ℝ → α → ℝ) (μ : Measure α) : Prop :=
  ∀ n L, 0 < L → ∃ b : α → ℝ, Integrable b μ ∧
    ∀ᵐ t ∂μ, ∀ ν ∈ Icc (0 : ℝ) L, ‖J n ν t‖ ≤ b t

variable
  (hJ : ∀ᵐ t ∂μ, ∀ n ν, 0 ≤ ν →
    HasDerivWithinAt (fun u ↦ J n u t) (J (n + 1) ν t) (Ici 0) ν)
  (hm : ∀ n ν, 0 ≤ ν → AEStronglyMeasurable (J n ν) μ)
  (hb : ChainDominated J μ)

include hJ hm hb

omit hJ in
/-- Each member of a dominated chain is integrable at every nonnegative parameter. -/
theorem chain_integrable (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    Integrable (J n ν) μ := by
  obtain ⟨b, hi, hbound⟩ := hb n (ν + 1) (by linarith)
  exact hi.mono' (hm n ν hν)
    (hbound.mono fun t ht ↦ ht ν ⟨hν, by linarith⟩)

/-- The integral of each chain member is continuous on `[0, ∞)`. -/
private theorem integral_chain_continuousOn (n : ℕ) :
    ContinuousOn (fun ν ↦ ∫ t, J n ν t ∂μ) (Ici 0) := by
  intro ν hν
  obtain ⟨b, hi, hbound⟩ := hb n (ν + 1) (by linarith [show 0 ≤ ν from hν])
  have hev : ∀ᶠ u in 𝓝[Ici 0] ν, u ∈ Icc (0 : ℝ) (ν + 1) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show ν < ν + 1 by linarith)).filter_mono nhdsWithin_le_nhds]
      with u hu hu'
    exact ⟨hu, hu'.le⟩
  apply tendsto_integral_filter_of_dominated_convergence b
  · exact hev.mono fun u hu ↦ hm n u hu.1
  · exact hev.mono fun u hu ↦ hbound.mono fun t ht ↦ ht u hu
  · exact hi
  · filter_upwards [hJ] with t ht
    exact (ht n ν hν).continuousWithinAt

/-- At a positive parameter, the integral of the `n`-th member has the integral of the next member
as derivative. -/
theorem integral_chain_hasDerivAt (n : ℕ) {ν : ℝ} (hν : 0 < ν) :
    HasDerivAt (fun u ↦ ∫ t, J n u t ∂μ) (∫ t, J (n + 1) ν t ∂μ) ν := by
  obtain ⟨b, hi, hbound⟩ := hb (n + 1) (2 * ν + 1) (by linarith)
  have hball : ∀ u ∈ Metric.ball ν (ν / 2), 0 < u ∧ u ≤ 2 * ν + 1 := fun u hu ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
    constructor <;> linarith
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u t ↦ J n u t) (F' := fun u t ↦ J (n + 1) u t)
    (bound := b) (μ := μ) (Metric.ball_mem_nhds ν (show 0 < ν / 2 by linarith))
    (by
      filter_upwards [isOpen_Ioi.mem_nhds hν] with u hu
      exact hm n u (show 0 < u from hu).le)
    (chain_integrable hm hb n hν.le) (hm (n + 1) ν hν.le)
    (hbound.mono fun t ht u hu ↦ ht u ⟨(hball u hu).1.le, (hball u hu).2⟩)
    hi (by
      filter_upwards [hJ] with t ht
      intro u hu
      exact (ht n u (hball u hu).1.le).hasDerivAt (Ici_mem_nhds (hball u hu).1))).2

/-- The same derivative identity within `[0, ∞)`, including the endpoint `0`. -/
private theorem integral_chain_hasDerivWithinAt (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    HasDerivWithinAt (fun u ↦ ∫ t, J n u t ∂μ) (∫ t, J (n + 1) ν t ∂μ)
      (Ici 0) ν := by
  rcases eq_or_lt_of_le hν with rfl | hν
  · apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    · intro u hu
      exact (integral_chain_hasDerivAt hJ hm hb n hu).differentiableAt.differentiableWithinAt
    · exact (integral_chain_continuousOn hJ hm hb n 0 (by simp)).mono Ioi_subset_Ici_self
    · exact self_mem_nhdsWithin
    · have hc := (integral_chain_continuousOn hJ hm hb (n + 1) 0 (by simp)).mono
        Ioi_subset_Ici_self
      apply hc.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (integral_chain_hasDerivAt hJ hm hb n hu).deriv.symm
  · exact (integral_chain_hasDerivAt hJ hm hb n hν).hasDerivWithinAt

/-- The `n`-th derivative within `[0, ∞)` of the integral of the first member is the integral of the
`n`-th member. -/
private theorem iteratedDerivWithin_integral_chain (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    iteratedDerivWithin n (fun u ↦ ∫ t, J 0 u t ∂μ) (Ici 0) ν =
      ∫ t, J n ν t ∂μ := by
  induction n generalizing ν with
  | zero => rfl
  | succ n ih =>
      rw [iteratedDerivWithin_succ]
      exact ((integral_chain_hasDerivWithinAt hJ hm hb n hν).congr_of_mem
        (fun u hu ↦ ih hu) hν).derivWithin ((uniqueDiffOn_Ici 0) ν hν)

/-- The integral of the first member of a dominated chain is smooth on `[0, ∞)`. -/
theorem contDiffOn_integral_chain :
    ContDiffOn ℝ ∞ (fun ν ↦ ∫ t, J 0 ν t ∂μ) (Ici 0) := by
  apply contDiffOn_of_differentiableOn_deriv
  intro n _ ν hν
  exact ((integral_chain_hasDerivWithinAt hJ hm hb n hν).congr_of_mem
    (fun u hu ↦ iteratedDerivWithin_integral_chain hJ hm hb n hu) hν).differentiableWithinAt

end IntegralChain

/-! ## Explicit algebra of derivative chains -/

/-- Recursive Leibniz product, with derivative identity `jetProduct_hasDerivWithinAt`. -/
@[expose] noncomputable def jetProduct (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0 * b 0
  | n + 1 => jetProduct (fun i ↦ a (i + 1)) b n +
      jetProduct a (fun i ↦ b (i + 1)) n

/-- The Leibniz product of nonnegative jets is nonnegative. -/
theorem jetProduct_nonneg {a b : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    0 ≤ jetProduct a b n := by
  induction n generalizing a b with
  | zero => exact mul_nonneg (ha 0) (hb 0)
  | succ n ih =>
      exact add_nonneg (ih (fun i ↦ ha (i + 1)) hb)
        (ih ha (fun i ↦ hb (i + 1)))

/-- Differentiating the Leibniz product of two derivative chains raises its order by one. -/
theorem jetProduct_hasDerivWithinAt {a b : ℕ → ℝ → ℝ} {s : Set ℝ} {ν : ℝ}
    (ha : ∀ i, HasDerivWithinAt (a i) (a (i + 1) ν) s ν)
    (hb : ∀ i, HasDerivWithinAt (b i) (b (i + 1) ν) s ν) (n : ℕ) :
    HasDerivWithinAt (fun u ↦ jetProduct (fun i ↦ a i u) (fun i ↦ b i u) n)
      (jetProduct (fun i ↦ a i ν) (fun i ↦ b i ν) (n + 1)) s ν := by
  induction n generalizing a b with
  | zero => exact (ha 0).mul (hb 0)
  | succ n ih =>
      exact (ih (fun i ↦ ha (i + 1)) hb).add (ih ha (fun i ↦ hb (i + 1)))

/-- The Leibniz product of continuous chains is continuous. -/
theorem jetProduct_continuousOn {a b : ℕ → ℝ → ℝ} {s : Set ℝ}
    (ha : ∀ i, ContinuousOn (a i) s) (hb : ∀ i, ContinuousOn (b i) s) (n : ℕ) :
    ContinuousOn (fun x ↦ jetProduct (fun i ↦ a i x) (fun i ↦ b i x) n) s := by
  induction n generalizing a b with
  | zero => exact (ha 0).mul (hb 0)
  | succ n ih => exact (ih (fun i ↦ ha (i + 1)) hb).add (ih ha (fun i ↦ hb (i + 1)))

/-- If both jets are bounded by `A i / X` and `B i / X` with `X ≥ 1`, their Leibniz product is
bounded by `jetProduct A B n / X`. -/
theorem jetProduct_bound {a b A B : ℕ → ℝ} {X : ℝ} (hX : 1 ≤ X)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (ha : ∀ i, |a i| ≤ A i / X) (hb : ∀ i, |b i| ≤ B i / X) (n : ℕ) :
    |jetProduct a b n| ≤ jetProduct A B n / X := by
  have hXp : 0 < X := lt_of_lt_of_le zero_lt_one hX
  induction n generalizing a b A B with
  | zero =>
      change |a 0 * b 0| ≤ A 0 * B 0 / X
      rw [abs_mul]
      calc
        _ ≤ (A 0 / X) * (B 0 / X) :=
          mul_le_mul (ha 0) (hb 0) (abs_nonneg _) (div_nonneg (hA 0) hXp.le)
        _ ≤ A 0 * B 0 / X := by
          rw [div_mul_div_comm]
          exact div_le_div_of_nonneg_left (mul_nonneg (hA 0) (hB 0)) hXp
            (by nlinarith)
  | succ n ih =>
      calc
        _ ≤ |jetProduct (fun i ↦ a (i + 1)) b n| +
            |jetProduct a (fun i ↦ b (i + 1)) n| := abs_add_le _ _
        _ ≤ jetProduct (fun i ↦ A (i + 1)) B n / X +
            jetProduct A (fun i ↦ B (i + 1)) n / X :=
          add_le_add (ih (fun i ↦ hA (i + 1)) hB (fun i ↦ ha (i + 1)) hb)
            (ih hA (fun i ↦ hB (i + 1)) ha (fun i ↦ hb (i + 1)))
        _ = _ := by rw [← add_div]; rfl

/-! ## The diffusion jets of the switched multiplier -/

open HeatTailEdit

/-- The bound for the `n`-th derivative of the radial heat profile, from its Gamma-function
representation. -/
noncomputable def heatJetBound (h : ℝ) (n : ℕ) : ℝ :=
  |(Real.Gamma (1 + h))⁻¹ * RadialHeatProfile.derivativeCoeff (1 + h) n| *
    Real.Gamma (1 + h + (n : ℝ))

/-- The heat jet bound is nonnegative. -/
theorem heatJetBound_nonneg {h : ℝ} (hh : 0 < h) (n : ℕ) :
    0 ≤ heatJetBound h n :=
  mul_nonneg (abs_nonneg _)
    (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + h + (n : ℝ))).le

/-! ## The outgoing shape and the three physical debts -/

open OutgoingTail

/-- The outgoing power tail, or its square for the square edit. -/
@[expose] noncomputable def tailWeight (d : TailData) (K : ℝ) (square : Bool) (X : ℝ) : ℝ :=
  if square then (powerTail d.h (outgoingAmplitude d) K (outgoingShape d) X) ^ 2
  else powerTail d.h (outgoingAmplitude d) K (outgoingShape d) X

/-- The power decay rate of the selected tail weight. -/
noncomputable def tailDecay (d : TailData) (square : Bool) : ℝ :=
  if square then -2 * exponent d.h else -exponent d.h

/-- The amplitude of the selected tail weight. -/
noncomputable def tailSize (d : TailData) (square : Bool) : ℝ :=
  if square then outgoingAmplitude d ^ 2 else outgoingAmplitude d

/-- The tail amplitude is nonnegative. -/
theorem tailSize_nonneg (d : TailData) (square : Bool) : 0 ≤ tailSize d square := by
  cases square
  · exact (outgoingAmplitude_pos d).le
  · exact sq_nonneg _

/-- The tail weight is continuous on `X > K`. -/
theorem tailWeight_continuousOn (d : TailData) {K : ℝ} (hK : 0 < K) (square : Bool) :
    ContinuousOn (tailWeight d K square) (Ioi K) := by
  have hc :=
    (powerTail_contDiffOn hK d.h (outgoingAmplitude d) (outgoingShape_contDiff d)).continuousOn
  cases square
  · exact hc.mono (Ioi_subset_Ioi hK.le)
  · exact (hc.pow 2).mono (Ioi_subset_Ioi hK.le)

/-- The tail weight is bounded by its amplitude times `(X / K) ^ tailDecay`. -/
theorem tailWeight_bound (d : TailData) {K : ℝ} (hK : 0 < K) (square : Bool)
    (X : ℝ) (hX : X ∈ Ioi K) :
    |tailWeight d K square X| ≤ tailSize d square * (X / K) ^ tailDecay d square := by
  cases square
  · simpa only [tailWeight, Bool.false_eq_true, ite_false, tailSize, tailDecay, mul_one] using
      powerTail_bound hK (outgoingAmplitude_pos d).le hX.le d.h
        (M := 1) (fun t _ ↦ outgoingShape_bound d t)
  · simp only [tailWeight, ite_true, tailSize, tailDecay]
    rw [abs_of_nonneg (sq_nonneg (powerTail d.h (outgoingAmplitude d) K (outgoingShape d) X))]
    simpa only [one_pow, mul_one] using
      powerTail_square_bound hK (outgoingAmplitude_pos d).le (show (0 : ℝ) ≤ 1 by norm_num)
        hX.le d.h (fun t _ ↦ outgoingShape_bound d t)

/-- The physical diffusion `1 - eta ^ 2`. -/
@[expose] noncomputable def diffusion (eta : ℝ) : ℝ := 1 - eta ^ 2

/-- The pressure debt of the heat edit at diffusion `1 - eta ^ 2`. -/
@[expose] noncomputable def physicalPressure (d : TailData) (K eta : ℝ) : ℝ :=
  pressureDebt (outgoingProfile d K eta) d.h (diffusion eta) K

/-- The energy debt of the heat edit at diffusion `1 - eta ^ 2`. -/
@[expose] noncomputable def physicalEnergy (d : TailData) (K eta : ℝ) : ℝ :=
  energyDebt (outgoingProfile d K eta) d.h (diffusion eta) K

/-- The angular debt of the heat edit at diffusion `1 - eta ^ 2`. -/
@[expose] noncomputable def physicalAngular (d : TailData) (K eta : ℝ) : ℝ :=
  angularDebt (outgoingProfile d K eta) d.h (diffusion eta) K

/-! ## Composition with the physical diffusion `1 - eta^2` -/

/-- The physical diffusion is smooth. -/
theorem diffusion_contDiff : ContDiff ℝ ∞ diffusion :=
  contDiff_const.sub (contDiff_id.pow 2)

/-- On `[-1, 1]` the physical diffusion lies in `[0, 1]`. -/
theorem diffusion_mem {eta : ℝ} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    diffusion eta ∈ Icc (0 : ℝ) 1 := by
  have hp := mul_nonneg (show 0 ≤ 1 - eta by linarith [hη.2])
    (show 0 ≤ 1 + eta by linarith [hη.1])
  dsimp [diffusion]
  constructor <;> nlinarith [sq_nonneg eta]

/-- The derivative of the physical diffusion is `-2 eta`. -/
theorem diffusion_hasDerivAt (eta : ℝ) : HasDerivAt diffusion (-2 * eta) eta := by cas

/-- The derivative of the physical diffusion as a function. -/
theorem diffusion_deriv : deriv diffusion = fun eta ↦ -2 * eta :=
  funext fun eta ↦ (diffusion_hasDerivAt eta).deriv

/-- The second derivative of the physical diffusion is `-2`. -/
theorem diffusion_second : iteratedDeriv 2 diffusion = fun _ ↦ -2 := by
  rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, diffusion_deriv]
  funext eta
  simp

/-- All derivatives of order at least three of the physical diffusion vanish. -/
theorem diffusion_higher (n : ℕ) : iteratedDeriv (n + 3) diffusion = fun _ ↦ 0 := by
  induction n with
  | zero => rw [iteratedDeriv_succ, diffusion_second, deriv_const']
  | succ n ih => rw [iteratedDeriv_succ, ih, deriv_const']

/-- The pressure weight gives a negative decay rate. -/
theorem pressure_decay (d : TailData) : tailDecay d true + (-1) < 0 := by
  dsimp [tailDecay, exponent]
  linarith [d.h_pos]

/-- The energy weight gives a negative decay rate. -/
theorem energy_decay (d : TailData) : tailDecay d true + 0 < 0 := by
  dsimp [tailDecay, exponent]
  linarith [d.h_pos]

/-- The angular weight gives a negative decay rate. -/
theorem angular_decay (d : TailData) : tailDecay d false + (1 / 2) < 0 := by
  dsimp [tailDecay, exponent]
  linarith [d.h_pos]

/-! ## Endpoint jets and the velocity in physical units -/

/-- At zero diffusion the heat multiplier is one. -/
private theorem multiplier_zero {h : ℝ} (hh : 0 < h) (K X : ℝ) : multiplier h 0 K X = 1 := by
  simp [multiplier, RadialHeatProfile.profile_zero (a := 1 + h) (by linarith)]

/-- The three debt integrands of the outgoing profile are integrable on `X > K`. -/
private theorem outgoing_debts_integrable (d : TailData) {K ν : ℝ} (hK : 0 < K) (hν : 0 ≤ ν)
    (eta : ℝ) :
    IntegrableOn (fun X ↦ squareChange (outgoingProfile d K eta) d.h ν K X / X) (Ioi K) ∧
    IntegrableOn (squareChange (outgoingProfile d K eta) d.h ν K) (Ioi K) ∧
    IntegrableOn (fun X ↦ Real.sqrt (2 * X) * change (outgoingProfile d K eta) d.h ν K X)
      (Ioi K) := by
  rcases eq_or_lt_of_le hν with rfl | hν
  · have hsq : squareChange (outgoingProfile d K eta) d.h 0 K = fun _ ↦ 0 := by
      funext X
      simp only [squareChange, edit, multiplier_zero d.h_pos, mul_one, sub_self]
    simp only [hsq, change, edit, multiplier_zero d.h_pos, mul_one, sub_self,
      zero_div, mul_zero]
    exact ⟨integrableOn_zero, integrableOn_zero, integrableOn_zero⟩
  · exact ⟨(outgoing_pressure d hν hK eta).1, (outgoing_energy d hν hK eta).1,
      (outgoing_angular d hν hK eta).1⟩

/-- The three debt integrands are integrable at the physical diffusion for `eta ∈ [-1, 1]`. -/
theorem physical_debts_integrable (d : TailData) {K eta : ℝ} (hK : 0 < K)
    (hη : eta ∈ Icc (-1 : ℝ) 1) :
    IntegrableOn (fun X ↦ squareChange (outgoingProfile d K eta) d.h (diffusion eta) K X / X)
      (Ioi K) ∧
    IntegrableOn (squareChange (outgoingProfile d K eta) d.h (diffusion eta) K) (Ioi K) ∧
    IntegrableOn (fun X ↦ Real.sqrt (2 * X) *
      change (outgoingProfile d K eta) d.h (diffusion eta) K X) (Ioi K) :=
  outgoing_debts_integrable d hK (diffusion_mem hη).1 eta

/-- The heat-edited outgoing profile at the physical diffusion. -/
@[expose] noncomputable def physicalEdit (d : TailData) (K eta X : ℝ) : ℝ :=
  outgoingEdit d (diffusion eta) K eta X

/-- The similarity ratio `2 τ / s` is invariant under rescaling by `q`. -/
theorem heat_ratio_physical {q s τ : ℝ} (hq : 0 < q) (hs : 0 < s) :
    2 * (τ / q) / (s / q) = 2 * τ / s := by grind

/-- The similarity prefactor cancels all powers of `q`. The carrier is
exactly a constant times `s^(-A) H(2 tau / s)`. -/
theorem physicalEdit_heat_carrier (d : TailData) {K q s τ eta : ℝ}
    (hK : 0 < K) (hq : 0 < q) (hs : 0 < s) (hν : diffusion eta = τ / q)
    (hfull : 1 / 2 ≤ Real.log ((s / q) / K) + 1 / 5) :
    q ^ (-exponent d.h) * physicalEdit d K eta (s / q) =
      (outgoingAmplitude d * K ^ exponent d.h) *
        RadialHeatProfile.spatialProfile (1 + d.h) τ s *
          tailShape d (Real.log ((s / q) / K) + 1 / 5) := by
  unfold physicalEdit
  rw [outgoingEdit_heat_factorization d (diffusion eta) eta hK (div_pos hs hq) hfull, hν]
  have hexp : RadialHeatProfile.spatialExponent (1 + d.h) = -exponent d.h := by
    unfold RadialHeatProfile.spatialExponent exponent
    ring
  have hp : (s / q) ^ (-exponent d.h) = s ^ (-exponent d.h) * q ^ exponent d.h := by cas
  have hcancel : q ^ (-exponent d.h) * q ^ exponent d.h = 1 := by cas
  simp only [RadialHeatProfile.spatialProfile, hexp, heat_ratio_physical hq hs, hp]
  calc
    _ = (q ^ (-exponent d.h) * q ^ exponent d.h) *
        ((outgoingAmplitude d * K ^ exponent d.h) *
          (s ^ (-exponent d.h) * RadialHeatProfile.profile (1 + d.h) (2 * τ / s)) *
            tailShape d (Real.log ((s / q) / K) + 1 / 5)) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- Once the tail shape equals one, the rescaled edit is exactly a constant times the heat
carrier. -/
theorem physicalEdit_eventual_heat_carrier (d : TailData) {K q s τ eta : ℝ}
    (hK : 0 < K) (hq : 0 < q) (hs : 0 < s) (hν : diffusion eta = τ / q)
    (hlate : 3 ≤ Real.log ((s / q) / K) + 1 / 5) :
    q ^ (-exponent d.h) * physicalEdit d K eta (s / q) =
      (outgoingAmplitude d * K ^ exponent d.h) *
        RadialHeatProfile.spatialProfile (1 + d.h) τ s := by
  rw [physicalEdit_heat_carrier d hK hq hs hν (by linarith), tailShape_late d hlate, mul_one]

end NavierStokes.ParametricHeatTail
