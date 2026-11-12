/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HS123.DS3_Params

/-!
# HS67 (cells 6 and 7): Small chunk parameters

The perturbation box, the launch box and the parameter boxes of the dressed Small over-tilt chunks
of HS67 (cells 6 and 7), for perturbations in the Small box `|εᵢ| ≤ 0.0008`, `|η| ≤ 0.0002`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HS67

/-- Perturbation box of the Small dressed chunks, that of HS123. -/
@[expose] def dOmSmall : Array FixedInterval := BoussinesqBlowup.Num.Cert.HS123.dOmSmall
/-- Launch box `(C, Φ, r)` of the Small chunks of HS67 (cells 6 and 7). -/
@[expose]
def ds3_init : Array FixedInterval := #[⟨1152883073557025438, 1152921504606846976⟩, ⟨1612093815050395622, 1618827302650860836⟩, ⟨337569333276931428, 342303366010525126⟩]
/-- Parameter box of the Small θ chunk: `e`, `T`, `σ` and about `D ∈ [1.543974, 1.547974]`. -/
@[expose]
def ds3_theta_1p5439742_1p5479742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1780081052404940800, 1784692739179282432⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [0.27, 0.45]`. -/
@[expose]
def ds3_pos_0p27_0p45_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨311288806243848683, 518814677073081140⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [0.45, 0.65]`. -/
@[expose]
def ds3_pos_0p45_0p65_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨518814677073081139, 749398977994450535⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [0.65, 0.9]`. -/
@[expose]
def ds3_pos_0p65_0p9_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨749398977994450534, 1037629354146162279⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [0.9, 1.15]`. -/
@[expose]
def ds3_pos_0p9_1p15_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1037629354146162278, 1325859730297874023⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.15, 1.4]`. -/
@[expose]
def ds3_pos_1p15_1p4_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1325859730297874022, 1614090106449585767⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.4, 1.45]`. -/
@[expose]
def ds3_pos_1p4_1p45_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1614090106449585766, 1671736181679928116⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.45, 1.48]`. -/
@[expose]
def ds3_pos_1p45_1p48_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1671736181679928115, 1706323826818133525⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.48, 1.5]`. -/
@[expose]
def ds3_pos_1p48_1p5_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1706323826818133524, 1729382256910270464⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.5, 1.505]`. -/
@[expose]
def ds3_pos_1p5_1p505_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1729382256910270464, 1735146864433304699⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.505, 1.51]`. -/
@[expose]
def ds3_pos_1p505_1p51_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1735146864433304698, 1740911471956338934⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.51, 1.515]`. -/
@[expose]
def ds3_pos_1p51_1p515_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1740911471956338933, 1746676079479373169⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.515, 1.52]`. -/
@[expose]
def ds3_pos_1p515_1p52_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1746676079479373168, 1752440687002407404⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and about `D ∈ [1.52, 1.523974]`. -/
@[expose]
def ds3_pos_1p52_1p5239742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1752440687002407403, 1757022622559764480⟩]
/-- Parameter box of the Small landing chunk: `e`, `T`, `σ` and about `D ∈ [1.523974, 1.53]`. -/
@[expose]
def ds3_land_1p5239742_1p53_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1757022622559764480, 1763969902048475874⟩]
/-- Parameter box of the Small landing chunk: `e`, `T`, `σ` and about `D ∈ [1.53, 1.543974]`. -/
@[expose]
def ds3_land_1p53_1p5439742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1763969902048475873, 1780081052404940800⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and about `D = 1.543974`. -/
@[expose]
def ds3_neg_1p5439742_1p5439742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1780081052404940800, 1780081052404940800⟩]
/-- Parameter box `(e, T, σ, D)` of the Small negative chunk about `D ∈ [1.543974, 1.544974]`. -/
@[expose]
def ds3_neg_1p5439742_1p5449742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1780081052404940800, 1781233979242759722⟩]
/-- Parameter box `(e, T, σ, D)` of the Small negative chunk about `D ∈ [1.544974, 1.546974]`. -/
@[expose]
def ds3_neg_1p5449742_1p5469742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1781233979242759721, 1783539822251973416⟩]
/-- Parameter box `(e, T, σ, D)` of the Small negative chunk about `D ∈ [1.546974, 1.552974]`. -/
@[expose]
def ds3_neg_1p5469742_1p5529742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1783539822251973415, 1790457351279614498⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and about `D ∈ [1.552974, 1.56]`. -/
@[expose]
def ds3_neg_1p5529742_1p56_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1790457351279614497, 1798557547186681283⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.56, 1.58]`. -/
@[expose]
def ds3_neg_1p56_1p58_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1798557547186681282, 1821615977278818223⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.58, 1.61]`. -/
@[expose]
def ds3_neg_1p58_1p61_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1821615977278818222, 1856203622417023632⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.61, 1.66]`. -/
@[expose]
def ds3_neg_1p61_1p66_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1856203622417023631, 1913849697647365981⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.66, 1.705]`. -/
@[expose]
def ds3_neg_1p66_1p705_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1913849697647365980, 1965731165354674095⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.705, 1.75]`. -/
@[expose]
def ds3_neg_1p705_1p75_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1611863230749474252, 1619111857814694975⟩, ⟨1965731165354674094, 2017612633061982208⟩]

end BoussinesqBlowup.Num.Cert.HS67
