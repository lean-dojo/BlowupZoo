/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Correction.RapidDecay

/-!
# The lifted amplitude

The flow bootstrap (3.57) of §3.8 needs the amplitude `B` of the transport field
`b = (κz, m₀·z)`, `z = z^a + e`, to satisfy `B ≤ 2k^{-1/2}` and `B R_b S ≤ 1/8`. The
lifted amplitude of a packet is `C/k + E·δ(expansion k)`, where `C` and `E` are fixed by the
correction target and do not depend on `k`. Its smallness for large `k` is
`Euler.PacketSourceFrequency.liftedAmplitude_small_of_costs` in
`Euler.Packets.Scales.Uniform.FrequencyMargin`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

namespace Euler.PacketSourceFrequency

open Real Filter Euler.PacketCorrectionScalar
open scoped Topology

/-- The lifted amplitude `C/k + E·δ(expansion k)`. -/
@[expose] def liftedAmplitude (C E k : ℝ) : ℝ := C/k + E*delta (expansion k)

end Euler.PacketSourceFrequency
