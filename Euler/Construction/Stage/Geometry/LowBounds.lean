/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Amplification.Growth

public import Euler.Construction.Stage.Geometry.Source.Growth

/-!
# Size and sign of the primary packet on the low half ball

The primary amplitude is the one fixed by the normalization `α · targetSize = δ hchild` of
(4.13). On the good interval `s ∈ [1, H]` the size ratio is at most `64 e⁶` and the pressure flux
`⟨r, M w⟩` is positive (4.9). On the early interval `s ∈ [0, 1]` the ratio carries the factor
`exp(-1/(4σ))`. Before the activation time the packet is the stationary history, whose size is
bounded by `historySizeCost`. These three pieces combine into `bad_primary_size`, which covers
every time with `s ≤ 1`. The inner cutoff contributes the factor `cutoffBound`.

## Main definitions

* `cutoffBound`: a sup bound for the inner cutoff.
* `Euler.PacketSourceGeometry.Guards.lowGeometry`: the stage of the guards on the half ball.
* `Euler.PacketSourceGeometry.Guards.primaryAmplitude`: the primary amplitude of that stage.
* `goodRatio`, `Euler.PacketSourceGeometry.Guards.earlyRatio`,
  `Euler.PacketSourceGeometry.Guards.historyRatio`, `Euler.PacketSourceGeometry.Guards.badRatio`:
  the size ratios on the good, early, history and bad intervals.

## Main results

* `Euler.PacketSourceGeometry.Guards.good_primary_size`: the size bound for `s ≥ 1`.
* `Euler.PacketSourceGeometry.Guards.good_primary_flux`: the flux sign for `s ≥ 1`.
* `Euler.PacketSourceGeometry.Guards.bad_primary_size`: the size bound for `s ≤ 1`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2.1 and 3.1.
-/

public section

noncomputable section

namespace Euler.PacketGeometryLowBounds

open Set InnerProductSpace ContinuousLinearMap Euler.SpatialCutoffs Euler.GevreyCutoff Euler.Gevrey
  Euler.PacketMovingFrame

/-- A sup bound for the inner cutoff, read off its zeroth Gevrey estimate. -/
def cutoffBound : ℝ := 1+(9/rawBump 0)^3

/-- The cutoff bound is positive. -/
theorem cutoffBound_pos : 0 < cutoffBound := by
  unfold cutoffBound
  positivity [rawBump_pos_zero]

/-- The inner cutoff is at most `cutoffBound`. -/
theorem cutoff_le (x : ℝ^3) : innerCutoff x ≤ cutoffBound := by
  have h := innerCutoff_gevrey 0 x
  simp only [norm_iteratedFDeriv_zero, majorant, Nat.zero_add, Nat.factorial_zero,
    Nat.cast_one, pow_zero, one_pow, mul_one] at h
  have he := (le_abs_self (innerCutoff x)).trans (by simpa only [Real.norm_eq_abs] using h)
  exact he.trans (by unfold cutoffBound; linarith)

/-- A point where the inner cutoff does not vanish lies in the closed ball of radius `1 / 2`. -/
private theorem norm_le_half_of_innerCutoff_ne_zero {x : ℝ^3} (hx : innerCutoff x ≠ 0) :
    ‖x‖ ≤ (1 / 2 : ℝ) := by
  have hm := innerCutoff_support (subset_tsupport _ (Function.mem_support.mpr hx))
  exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hm)

/-- A bound `a ≤ B` with `0 ≤ B` that holds when `‖x‖ ≤ 1 / 2` gives
`innerCutoff x * a ≤ cutoffBound * B` at every point `x`. -/
theorem innerCutoff_mul_le {x : ℝ^3} {a B : ℝ} (hB : 0 ≤ B) (ha : ‖x‖ ≤ (1 / 2 : ℝ) → a ≤ B) :
    innerCutoff x * a ≤ cutoffBound * B := by
  by_cases hcut : innerCutoff x = 0
  · rw [hcut, zero_mul]
    exact mul_nonneg cutoffBound_pos.le hB
  exact (mul_le_mul_of_nonneg_left (ha (norm_le_half_of_innerCutoff_ne_zero hcut))
    (innerCutoff_nonneg x)).trans (mul_le_mul_of_nonneg_right (cutoff_le x) hB)

/-- A sign `0 ≤ a` that holds when `‖x‖ ≤ 1 / 2` gives `0 ≤ innerCutoff x * a` at every point
`x`. -/
theorem innerCutoff_mul_nonneg {x : ℝ^3} {a : ℝ} (ha : ‖x‖ ≤ (1 / 2 : ℝ) → 0 ≤ a) :
    0 ≤ innerCutoff x * a := by
  by_cases hcut : innerCutoff x = 0
  · simp only [hcut, zero_mul, le_refl]
  exact mul_nonneg (innerCutoff_nonneg x) (ha (norm_le_half_of_innerCutoff_ne_zero hcut))

/-- The good-interval size ratio `cutoffBound · 64 e⁶`. -/
@[expose] def goodRatio : ℝ := cutoffBound*(64*Real.exp 6)

/-- The good ratio is positive. -/
theorem goodRatio_pos : 0 < goodRatio := by unfold goodRatio; positivity [cutoffBound_pos]

variable {ι : Type*} (G : PhysicalGeometryData ι)

/-- A bound `value / targetSize ≤ R` gives `α · value ≤ δ hchild R`. -/
private theorem amplitude_size_of_ratio (value R : ℝ) (h : value / G.targetSize ≤ R) :
    G.amplitude*value ≤ G.δ*G.hchild*R := by
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg G.delta_nonneg G.child_nonneg)
  calc
    _ = (G.δ*G.hchild)*(value/G.targetSize) := by
      unfold PhysicalGeometryData.amplitude primaryAmplitude PhysicalGeometryData.targetSize
        PhysicalGeometryData.size PhysicalGeometryData.targetTime
      ring
    _ ≤ _ := hh

/-- On the good interval the amplitude times the size is at most `64 e⁶ δ hchild`. -/
theorem good_amplitude_size (x : ι) (s : ℝ) (hs : s ∈ Icc 1 G.H) :
    G.amplitude*G.size x s ≤ G.δ*G.hchild*(64*Real.exp 6) := by
  obtain ⟨F, F1, Z, Z1, J⟩ := G.exists_geometry
  have hh := mul_le_mul_of_nonneg_left (J.horizon_size x s hs) J.amplitude_nonneg
  calc
    _ ≤ G.amplitude*(64*Real.exp 6*G.targetSize) := hh
    _ = (64*Real.exp 6)*(G.amplitude*G.targetSize) := by ring
    _ = _ := by rw [J.amplitude_normalization]; ring

/-- On the early interval the amplitude times the size is at most
`8232 e⁹ Θ⁵ exp(-1/(4σ)) δ hchild`. -/
theorem early_amplitude_size (x : ι) (s : ℝ) (hs : s ∈ Icc 0 1) :
    G.amplitude*G.size x s ≤ G.δ*G.hchild*
      (earlyPrefactor*G.Θ^5*Real.exp (-(1/(4*G.σ)))) := by
  obtain ⟨F, F1, Z, Z1, J⟩ := G.exists_geometry
  exact amplitude_size_of_ratio G _ _ (J.early_size x s hs)

/-- The primary amplitude is nonnegative. -/
theorem amplitude_nonneg : 0 ≤ G.amplitude := by
  obtain ⟨F, F1, Z, Z1, J⟩ := G.exists_geometry
  exact J.amplitude_nonneg

/-- The pressure flux of the stage is positive on the good interval. -/
theorem good_flux (x : ι) (s : ℝ) (hs : s ∈ Icc 1 G.H) :
    0 < ⟪G.r x (G.time s), G.M x (G.time s) (G.w x (G.time s))⟫_ℝ := by
  obtain ⟨F, F1, Z, Z1, J⟩ := G.exists_geometry
  exact J.positive_pressure x s hs

end Euler.PacketGeometryLowBounds

namespace Euler.PacketSourceGeometry.Guards

open Set InnerProductSpace ContinuousLinearMap Euler.SpatialCutoffs Euler.PacketMovingFrame
  Euler.PacketPrimaryFactorization Euler.PacketActivationHistory Euler.TransversePacketProvider
  Euler.PacketGeometryLowBounds

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T} {P : ParentFrame D τ}
  {H : HistoryData (D.initial τ hτ hτT.le)} (A : Guards hτ hτT P H)
  (hball : (1 / 2 : ℝ) ≤ A.radius)

/-- The geometry stage of the guards restricted to the half ball `‖x‖ ≤ 1/2`. -/
@[expose] def lowGeometry : PhysicalGeometryData {x : ℝ^3 // ‖x‖ ≤ (1/2 : ℝ)} :=
  A.geometryData {x | ‖x‖ ≤ (1/2 : ℝ)} (by norm_num) (fun _ hx ↦ hx.trans hball)

/-- The primary amplitude of the half-ball stage. -/
@[expose] def primaryAmplitude : ℝ := (A.lowGeometry hball).amplitude

/-- The primary amplitude is nonnegative. -/
theorem primaryAmplitude_nonneg : 0 ≤ A.primaryAmplitude hball :=
  Euler.PacketGeometryLowBounds.amplitude_nonneg (A.lowGeometry hball)

/-- The early-interval ratio `cutoffBound · 8232 e⁹ Θ⁵ exp(-1/(4σ))`. -/
def earlyRatio (_A : Guards hτ hτT P H) : ℝ :=
  cutoffBound*(earlyPrefactor*P.horizon^5*Real.exp (-(1/(4*P.sigma))))

omit [CompleteSpace U] in
/-- The early ratio is nonnegative. -/
theorem earlyRatio_nonneg : 0 ≤ A.earlyRatio := by
  unfold earlyRatio
  positivity [cutoffBound_pos, A.horizon_lower, earlyPrefactor_pos]

include A in
omit [CompleteSpace U] in
/-- Scaled time never exceeds the horizon on `[0, T]`. -/
private theorem scaledTime_upper (t : Icc (0 : ℝ) D.T) :
    scaledTime τ P.a P.epsilon t ≤ P.horizon := by
  have ha := A.a_pos
  have he := A.epsilon_pos
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 τ) (div_nonneg ha.le he.le)
  calc
    _ ≤ (P.a/P.epsilon)*(D.T-τ) := hh
    _ = _ := by unfold ParentFrame.horizon; ring

/-- The size of the half-ball stage at scaled time is the product of the normal and uncut velocity
norms. -/
theorem lowGeometry_size (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (hx : ‖x‖ ≤ (1 / 2 : ℝ)) :
    (A.lowGeometry hball).size ⟨x, hx⟩ (scaledTime τ P.a P.epsilon t) =
      ‖D.normal.field t x‖*‖uncutVelocity τ hτ hτT H A.terminal t x‖ := by
  change ‖D.normal.field (D.clamp (physicalTime τ P.a P.epsilon (scaledTime τ P.a P.epsilon t))) x‖*
    ‖uncutVelocity τ hτ hτT H A.terminal
        (physicalTime τ P.a P.epsilon (scaledTime τ P.a P.epsilon t)) x‖ = _
  rw [physicalTime_scaledTime A.a_pos.ne' A.epsilon_pos.ne', Data.clamp_coe]

/-- Passing from the uncut to the cut-off velocity multiplies the size by the inner cutoff. -/
theorem cutoff_amplitude_size (t : Icc (0 : ℝ) D.T) (x : ℝ^3)
    (hs : tsupport innerCutoff ⊆ D.support) :
    A.primaryAmplitude hball*(‖D.normal.field t x‖*‖canonicalVelocity τ hτ hτT H A.terminal hs t x‖)
        =
      innerCutoff
          x*(A.primaryAmplitude
              hball*(‖D.normal.field t x‖*‖uncutVelocity τ hτ hτT H A.terminal t x‖)) := by
  rw [canonicalVelocity_eq_cutoff_uncut, norm_smul, Real.norm_of_nonneg (innerCutoff_nonneg x)]
  ring

/-- For `s ≥ 1` the primary packet size is at most `δ hchild goodRatio`. -/
theorem good_primary_size (t : Icc (0 : ℝ) D.T)
    (ht : 1 ≤ scaledTime τ P.a P.epsilon t) (x : ℝ^3)
    (hs : tsupport innerCutoff ⊆ D.support) :
    A.primaryAmplitude hball*(‖D.normal.field t x‖*‖canonicalVelocity τ hτ hτT H A.terminal hs t x‖)
        ≤
      A.δ*A.hchild*goodRatio := by
  rw [A.cutoff_amplitude_size hball t x hs]
  calc
    _ ≤ cutoffBound*(A.δ*A.hchild*(64*Real.exp 6)) :=
      innerCutoff_mul_le (by positivity [A.delta_nonneg, A.child_nonneg]) fun hx ↦ by
        have hg := good_amplitude_size (A.lowGeometry hball) ⟨x, hx⟩
          (scaledTime τ P.a P.epsilon t) ⟨ht, A.scaledTime_upper t⟩
        rw [A.lowGeometry_size hball t x hx] at hg
        exact hg
    _ = _ := by unfold goodRatio; ring

include hball in
/-- For `s ≥ 1` the pressure flux of the cut-off primary packet is nonnegative. -/
theorem good_primary_flux (t : Icc (0 : ℝ) D.T)
    (ht : 1 ≤ scaledTime τ P.a P.epsilon t) (x : ℝ^3)
    (hs : tsupport innerCutoff ⊆ D.support) :
    0 ≤ ⟪D.normal.field t x, D.M.field t x (canonicalVelocity τ hτ hτT H A.terminal hs t x)⟫_ℝ := by
  rw [canonicalVelocity_eq_cutoff_uncut, map_smul, real_inner_smul_right]
  refine innerCutoff_mul_nonneg fun hx ↦ ?_
  have hg := good_flux (A.lowGeometry hball) ⟨x, hx⟩ (scaledTime τ P.a P.epsilon t)
    ⟨ht, A.scaledTime_upper t⟩
  change 0 <
      ⟪D.normal.field (D.clamp (physicalTime τ P.a P.epsilon (scaledTime τ P.a P.epsilon t))) x,
    D.M.field (D.clamp (physicalTime τ P.a P.epsilon (scaledTime τ P.a P.epsilon t))) x
      (uncutVelocity τ hτ hτT H A.terminal
        (physicalTime τ P.a P.epsilon (scaledTime τ P.a P.epsilon t)) x)⟫_ℝ at hg
  rw [physicalTime_scaledTime A.a_pos.ne' A.epsilon_pos.ne', Data.clamp_coe] at hg
  exact hg.le

/-- For `s ∈ [0, 1]` the primary packet size is at most `δ hchild earlyRatio`. -/
theorem early_primary_size (t : Icc (0 : ℝ) D.T)
    (ht : scaledTime τ P.a P.epsilon t ∈ Icc 0 1) (x : ℝ^3)
    (hs : tsupport innerCutoff ⊆ D.support) :
    A.primaryAmplitude hball*(‖D.normal.field t x‖*‖canonicalVelocity τ hτ hτT H A.terminal hs t x‖)
        ≤
      A.δ*A.hchild*A.earlyRatio := by
  rw [A.cutoff_amplitude_size hball t x hs]
  calc
    _ ≤ cutoffBound*(A.δ*A.hchild*(earlyPrefactor*P.horizon^5*Real.exp (-(1/(4*P.sigma))))) :=
      innerCutoff_mul_le
        (by positivity [A.delta_nonneg, A.child_nonneg, A.horizon_lower, earlyPrefactor_pos])
        fun hx ↦ by
          have hg := early_amplitude_size (A.lowGeometry hball) ⟨x, hx⟩
            (scaledTime τ P.a P.epsilon t) ht
          rw [A.lowGeometry_size hball t x hx] at hg
          exact hg
    _ = _ := by unfold earlyRatio; ring

/-- The size bound on the history interval, built from the stationary endpoint operator. The good
interval keeps its sharper universal ratio. -/
@[expose] def historySizeCost : ℝ :=
  D.inverseBound*historyLabelSizeCost H*P.terminalBound A.CM A.CH

/-- The history size cost is nonnegative. -/
private theorem historySizeCost_nonneg : 0 ≤ A.historySizeCost := by
  have hh : 0 ≤ historyLabelSizeCost H :=
    (norm_nonneg (H.coefficients.labelVelocity 0)).trans (labelVelocity_norm H 0)
  unfold historySizeCost
  positivity [D.inverseBound_pos, A.terminalBound_nonneg]

/-- The history-interval ratio `cutoffBound · 4 Θ historySizeCost / rayScale · exp(-1/(4σ))`. -/
def historyRatio : ℝ :=
  cutoffBound*(4*P.horizon*A.historySizeCost/(P.rayScale hτ hτT))*
    Real.exp (-(1/(4*P.sigma)))

/-- The history ratio is nonnegative. -/
private theorem historyRatio_nonneg : 0 ≤ A.historyRatio := by
  unfold historyRatio
  positivity [cutoffBound_pos, A.horizon_lower, A.historySizeCost_nonneg, rayScale_pos hτ hτT P]

/-- The ratio covering all times with `s ≤ 1`: the early ratio plus the history ratio. -/
def badRatio : ℝ := A.earlyRatio+A.historyRatio

/-- The bad ratio is nonnegative. -/
theorem badRatio_nonneg : 0 ≤ A.badRatio := add_nonneg A.earlyRatio_nonneg A.historyRatio_nonneg

omit [CompleteSpace U] in
/-- Closed form of the bad ratio with the common factor `exp(-1/(4σ))` pulled out. -/
theorem badRatio_formula : A.badRatio = cutoffBound*
    (earlyPrefactor*P.horizon^5+4*P.horizon*A.historySizeCost/(P.rayScale hτ hτT))*
      Real.exp (-(1/(4*P.sigma))) := by cas

/-- Before activation the uncut packet size is at most `historySizeCost`. -/
private theorem history_uncut_size (t : Icc (0 : ℝ) D.T) (ht : (t : ℝ) ≤ τ) (x : ℝ^3) :
    ‖D.normal.field t x‖*‖uncutVelocity τ hτ hτT H A.terminal t x‖ ≤ A.historySizeCost := by
  have hn : ‖D.normal.field t x‖ ≤ D.inverseBound := by
    change ‖(D.FInv.field t x).adjoint D.m₀‖ ≤ _
    calc
      _ ≤ ‖(D.FInv.field t x).adjoint‖*‖D.m₀‖ := (D.FInv.field t x).adjoint.le_opNorm _
      _ = ‖D.FInv.field t x‖ := by rw [ContinuousLinearMap.adjoint.norm_map, D.m₀_unit, mul_one]
      _ ≤ _ := D.inverse_norm t x
  have hv : ‖uncutVelocity τ hτ hτT H A.terminal t x‖ ≤
      historyLabelSizeCost H*P.terminalBound A.CM A.CH := by
    rw [uncutVelocity_history τ hτ hτT H A.terminal ⟨t, t.property.1, ht⟩ x]
    calc
      _ ≤ ‖H.coefficients.labelVelocity x A.terminal‖ :=
        (H.coefficients.labelVelocity x A.terminal).norm_coe_le_norm _
      _ ≤ historyLabelSizeCost H*P.terminalBound A.CM A.CH :=
        (H.coefficients.labelVelocity x).le_of_opNorm_le_of_le (labelVelocity_norm H x)
          A.terminal_properties.2.2.2.1
  calc
    _ ≤ D.inverseBound*(historyLabelSizeCost H*P.terminalBound A.CM A.CH) :=
      mul_le_mul hn hv (norm_nonneg _) D.inverseBound_pos.le
    _ = _ := by unfold historySizeCost; ring

/-- Before activation the primary packet size is at most `δ hchild historyRatio`. -/
private theorem history_primary_size (t : Icc (0 : ℝ) D.T) (ht : (t : ℝ) ≤ τ) (x : ℝ^3)
    (hs : tsupport innerCutoff ⊆ D.support) :
    A.primaryAmplitude hball*(‖D.normal.field t x‖*‖canonicalVelocity τ hτ hτT H A.terminal hs t x‖)
        ≤
      A.δ*A.hchild*A.historyRatio := by
  let G := A.lowGeometry hball
  obtain ⟨F, F1, Z, Z1, J⟩ := G.exists_geometry
  have hr := (ratio_bound_from_target_growth G.ray_scale_pos G.Theta_pos
    A.historySizeCost_nonneg (A.history_uncut_size t ht x) J.target_growth).2
  have ha := amplitude_size_of_ratio G _ _ hr
  change A.primaryAmplitude hball*(‖D.normal.field t x‖*‖uncutVelocity τ hτ hτT H A.terminal t x‖) ≤
    A.δ*A.hchild*((4*P.horizon*A.historySizeCost/(P.rayScale hτ hτT))*Real.exp
        (-(1/(4*P.sigma)))) at ha
  rw [A.cutoff_amplitude_size hball t x hs]
  calc
    _ ≤
        cutoffBound*(A.δ*A.hchild*((4*P.horizon*A.historySizeCost/(P.rayScale hτ hτT))*Real.exp
            (-(1/(4*P.sigma))))) :=
      innerCutoff_mul_le
        (by positivity
          [A.delta_nonneg, A.child_nonneg, A.horizon_lower, A.historySizeCost_nonneg,
            rayScale_pos hτ hτT P])
        fun _ ↦ ha
    _ = _ := by unfold historyRatio; ring

/-- For every time with `s ≤ 1`, including the stationary history, the primary packet size is at
most `δ hchild badRatio`. -/
theorem bad_primary_size (t : Icc (0 : ℝ) D.T)
    (ht : scaledTime τ P.a P.epsilon t ≤ 1) (x : ℝ^3)
    (hs : tsupport innerCutoff ⊆ D.support) :
    A.primaryAmplitude hball*(‖D.normal.field t x‖*‖canonicalVelocity τ hτ hτT H A.terminal hs t x‖)
        ≤
      A.δ*A.hchild*A.badRatio := by
  by_cases hh : (t : ℝ) ≤ τ
  · exact (A.history_primary_size hball t hh x hs).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left A.earlyRatio_nonneg)
        (mul_nonneg A.delta_nonneg A.child_nonneg))
  · have htime : 0 ≤ scaledTime τ P.a P.epsilon t := by
      unfold scaledTime
      exact mul_nonneg (div_nonneg A.a_pos.le A.epsilon_pos.le) (sub_nonneg.mpr (le_of_not_ge hh))
    exact (A.early_primary_size hball t ⟨htime, ht⟩ x hs).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right A.historyRatio_nonneg)
        (mul_nonneg A.delta_nonneg A.child_nonneg))

end Euler.PacketSourceGeometry.Guards
