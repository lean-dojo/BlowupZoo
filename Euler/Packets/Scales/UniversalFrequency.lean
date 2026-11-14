/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Scales.Uniform.FrequencyMargin
public import Euler.Packets.Child.Physical.SourceBound
public import Euler.Packets.Terminal.Datum

/-!
# Frequency conditions independent of the parent

After the source costs are compared uniformly, the remaining conditions on the frequency `k` are a
fixed list of numerical inequalities that do not depend on the parent packet: lower bounds on `k`,
on the expansion factor and on a few roots of `k`, and an upper bound on `delta`. The record
`UniversalFrequency` collects them, and they all hold above one threshold.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketSourceFrequency

open Filter Euler.PacketCorrectionScalar Euler.PacketTerminalDatum
  Euler.PacketParentLabelBounds Euler.SobolevSourceExponent

/-- The numerical frequency conditions that do not depend on the parent
packet. Every large `k` satisfies all of them, see
`universal_frequency_eventually`. -/
structure UniversalFrequency (k : ℝ) : Prop where
  /-- The frequency k is at least four. -/
  four : 4 ≤ k
  /-- The truncation expansion parameter is at least 64. -/
  expansion_bound : 64 ≤ expansion k
  /-- The natural logarithm of k is at least one. -/
  log_bound : 1 ≤ Real.log k
  /-- The remainder factor delta at expansion k is at most k^(-3). -/
  delta_bound : delta (expansion k) ≤ k^(-(3 : ℝ))
  /-- The fourth root of k is at least sixteen. -/
  root_bound : 16 ≤ k^(1/4 : ℝ)
  /-- The frequency power k^(1/24) covers both 71 and the period-dependent trace factor
  sqrt(2/period+2period). -/
  trace_bound : max 71 (Real.sqrt (2/period+2*period)) ≤ k^(1/24 : ℝ)
  /-- The frequency k is at least 69 for the child estimates. -/
  child_bound : 69 ≤ k
  /-- The frequency k absorbs 2 + 45 embeddingCost. -/
  embedding_bound : 2+45*embeddingCost ≤ k
  /-- The frequency k absorbs fixedCost at derivative order six. -/
  derivative_bound : fixedCost 6 ≤ k

/-- All universal frequency conditions hold for large `k`. -/
theorem universal_frequency_eventually : ∀ᶠ k : ℝ in atTop, UniversalFrequency k := by
  filter_upwards [universal_margin_eventually (Real.sqrt (2/period+2*period)),
    eventually_ge_atTop (69 : ℝ), eventually_ge_atTop (2+45*embeddingCost),
    eventually_ge_atTop (fixedCost 6)] with k h hk he hd
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hk, he, hd⟩

namespace UniversalFrequency

variable {k : ℝ} (h : UniversalFrequency k)

include h

/-- A universal frequency is at least one. -/
theorem one_le : 1 ≤ k := by linarith [h.four]
/-- A universal frequency is positive. -/
theorem pos : 0 < k := zero_lt_one.trans_le h.one_le
end UniversalFrequency
end Euler.PacketSourceFrequency
