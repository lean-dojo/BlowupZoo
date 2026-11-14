/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Parent.Budgets.History.FrequencyGuard
public import Euler.Construction.Parent.Budgets.Packet.Neighbor.ScaleGuard

/-!
# Frequency thresholds for the neighbouring-label guard

The neighbouring-label guard asks that the strain difference cost of the parent, times `ℓ ρ`, stay
below the neighbour error of the stage. This is the variation across the new packet support in
the geometric stability step of §5.5 of the paper. The cost is at most `constant (1 + K)^degree`
for the neighbour polynomial, so once the frequency `k` exceeds a fixed threshold and dominates
`K^(1/80)`, the cost is at most `k^c` for every `c ≥ 80 degree + 1`.

## Main definitions

* `forwardThreshold`, `joinedThreshold CM CH`: the frequency thresholds of the forward and joined
  steps, and `commonThreshold`, their maximum.
* `requiredExponent`: the exponent `80 degree + 1`.

## Main results

* `strainDifferenceCost_power`: the strain difference cost is at most `constant (1 + K)^degree`.
* `strainDifferenceCost_monomial`: past the forward threshold it is at most `k^c`.
* `forward_neighbor_error_of_source_scales`: at the previous frequency of the source scale sequence
  the scaled strain difference cost is below the neighbour error; the only parent input is its
  label bound.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

namespace Euler.ParentNeighborThreshold

open Real Euler.ParentNeighborCost Euler.PacketSourceScaleSequence
  Euler.ParentHistoryFrequency

/-- The frequency threshold `constant * 4^degree` of the forward step. -/
def forwardThreshold : ℝ := constant*4^degree

/-- The frequency threshold `constant (2 (1 + CM + CH))^degree 4^degree` of the joined step. -/
@[expose] def joinedThreshold (CM CH : ℝ) : ℝ :=
  (constant*(2*(1+CM+CH))^degree)*4^degree

/-- The larger of the forward and joined thresholds. -/
def commonThreshold (CM CH : ℝ) : ℝ :=
  max forwardThreshold (joinedThreshold CM CH)

/-- The exponent `80 degree + 1` of the monomial bound. -/
@[expose] def requiredExponent : ℕ := 80*degree+1

/-- The degree is at most the required exponent. -/
theorem degree_le_requiredExponent : degree ≤ requiredExponent := by
  unfold requiredExponent
  omega

/-- The forward threshold is at most the common threshold. -/
theorem forwardThreshold_le_common (CM CH : ℝ) :
    forwardThreshold ≤ commonThreshold CM CH := le_max_left _ _

/-- The joined threshold is at most the common threshold. -/
theorem joinedThreshold_le_common (CM CH : ℝ) :
    joinedThreshold CM CH ≤ commonThreshold CM CH := le_max_right _ _

end Euler.ParentNeighborThreshold

namespace Euler.ParentPacketFrames.LabelData

open Set Real Euler.ParentNeighborCost Euler.PacketSourceScaleSequence
  Euler.PacketSourceScaleNormalForm Euler.ParentNeighborThreshold Euler.ParentHistoryFrequency

variable {G : Parent} (L : LabelData G)

/-- The strain difference cost is at most `constant (1 + K)^degree`. -/
private theorem strainDifferenceCost_power :
    L.strainDifferenceCost ≤ constant*(1+L.K)^degree := by
  simpa only [envelope,formula,strainDifferenceCost,mul_zero,add_zero] using
    envelope_power L.K 0 0 0 0 0 (zero_le_one.trans L.K_one)
      le_rfl le_rfl le_rfl le_rfl le_rfl

/-- If `1 ≤ k`, `K ≤ k^80` and `k` passes the forward threshold, the strain difference cost is at
most `k^c` for every `c ≥ requiredExponent`. -/
private theorem strainDifferenceCost_monomial (k : ℝ) (c : ℕ)
    (hk : 1 ≤ k) (hKk : L.K ≤ k ^ 80)
    (hcost : forwardThreshold ≤ k) (hc : requiredExponent ≤ c) :
    L.strainDifferenceCost ≤ k^c := by
  have hconst := constant_pos
  have hn : degree ≤ c := degree_le_requiredExponent.trans hc
  have he : 80*degree+1 ≤ c := hc
  have hb := polynomial_le_monomial constant L.K 0 0 k 1 degree 80 c
    hconst.le (zero_le_one.trans L.K_one) le_rfl le_rfl hk le_rfl hKk
    (pow_nonneg (zero_le_one.trans hk) 80) zero_le_one hcost he hn
  exact L.strainDifferenceCost_power.trans (by
    simpa only [add_zero,one_pow,mul_one] using hb)

/-- At the previous frequency of the source scale sequence, the scaled strain difference cost is
below the neighbour error, provided the parent scale is at most the support scale. -/
theorem forward_neighbor_error_of_source_scales (J D : ℕ) (hJ : 3 ≤ J)
    (X ρ : ℝ) (hX : 1 ≤ X)
    (hbase : X ^ D ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 4)) (n c : ℕ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hKk : L.K ≤ previousFrequency J D X n ^ 80)
    (hcost : forwardThreshold ≤ previousFrequency J D X n)
    (hc : requiredExponent ≤ c) (hscale : G.ell ≤ supportScale J X n) :
    L.strainDifferenceCost*G.ell*ρ ≤ neighborError J D X (c : ℝ) n := by
  have hk := previousFrequency_one_le J D hJ X hX hbase n
  have hh : 1 ≤ previousShear J X n := by
    cases n with
    | zero => exact one_le_pow₀ hX
    | succ n =>
      apply one_le_exp
      exact div_nonneg
        ((zero_le_one.trans hX).trans
          (Euler.PacketSourceScaleChoice.le_scaleSequence J (by omega) X
            (zero_le_one.trans hX) n)) (by positivity)
  have hb := L.strainDifferenceCost_monomial (previousFrequency J D X n) c hk hKk hcost hc
  have hkn : 0 ≤ previousFrequency J D X n^c := pow_nonneg (zero_le_one.trans hk) c
  have hhn : 0 ≤ previousShear J X n^c := pow_nonneg (zero_le_one.trans hh) c
  have hb' : L.strainDifferenceCost ≤ previousFrequency J D X n^c*previousShear J X n^c :=
    hb.trans (le_mul_of_one_le_right hkn (one_le_pow₀ hh))
  have hprod : 0 ≤ previousFrequency J D X n^c*previousShear J X n^c := mul_nonneg hkn hhn
  calc
    _ ≤ (previousFrequency J D X n^c*previousShear J X n^c)*G.ell*ρ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' G.ell_pos.le) hρ
    _ ≤ (previousFrequency J D X n^c*previousShear J X n^c)*G.ell := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hρ1
        (mul_nonneg hprod G.ell_pos.le)
    _ ≤ (previousFrequency J D X n^c*previousShear J X n^c)*supportScale J X n :=
      mul_le_mul_of_nonneg_left hscale hprod
    _ = neighborError J D X (c : ℝ) n := by
      simp only [neighborError,rpow_natCast]
      ring

end Euler.ParentPacketFrames.LabelData
