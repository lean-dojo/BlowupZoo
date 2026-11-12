/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.OverTiltCertP

/-!
# HB01234 (cells 0 to 4): Big chunk parameters

The perturbation box, the launch box and the parameter boxes of the dressed Big over-tilt chunks of
HB01234 (cells 0 to 4), for perturbations in the Big box `|εᵢ| ≤ 0.0015`, `|η| ≤ 0.002`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB01234

/-- Perturbation box of the Big dressed chunks: `η`, `ε₁`, `ε₂`, `ε₃`. -/
@[expose]
def dOmBig : Array FixedInterval := #[⟨(-2305843009213695), 2305843009213695⟩, ⟨(-1729382256910272), 1729382256910272⟩, ⟨(-1729382256910272), 1729382256910272⟩, ⟨(-1729382256910272), 1729382256910272⟩]
/-- Launch box `(C, Φ, r)` of the Big chunks of HB01234 (cells 0 to 4). -/
@[expose]
def db3_init : Array FixedInterval := #[⟨1152883073557025438, 1152921504606846976⟩, ⟨1610670212520274595, 1629523230451152655⟩, ⟨332505151730003441, 345959899426558925⟩]
/-- Parameter box of the Big θ chunk: `e`, `T`, `σ` and about `D ∈ [1.553974, 1.557974]`. -/
@[expose]
def db3_theta_1p5539742_1p5579742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨1791610267193311232, 1796221954236088320⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [0.27, 0.45]`. -/
@[expose]
def db3_pos_0p27_0p45_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨311288806243848683, 518814677073081140⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [0.45, 0.65]`. -/
@[expose]
def db3_pos_0p45_0p65_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨518814677073081139, 749398977994450535⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [0.65, 0.9]`. -/
@[expose]
def db3_pos_0p65_0p9_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨749398977994450534, 1037629354146162279⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [0.9, 1.15]`. -/
@[expose]
def db3_pos_0p9_1p15_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨1037629354146162278, 1325859730297874023⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [1.15, 1.4]`. -/
@[expose]
def db3_pos_1p15_1p4_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨1325859730297874022, 1614090106449585767⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [1.4, 1.45]`. -/
@[expose]
def db3_pos_1p4_1p45_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨1614090106449585766, 1671736181679928116⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [1.45, 1.48]`. -/
@[expose]
def db3_pos_1p45_1p48_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨1671736181679928115, 1706323826818133525⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [1.48, 1.5]`. -/
@[expose]
def db3_pos_1p48_1p5_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨1706323826818133524, 1729382256910270464⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and about `D ∈ [1.5, 1.505974]`. -/
@[expose]
def db3_pos_1p5_1p5059742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨1729382256910270464, 1736270035564888064⟩]
/-- Parameter box of the Big landing chunk: `e`, `T`, `σ` and about `D ∈ [1.505974, 1.51]`. -/
@[expose]
def db3_land_1p5059742_1p51_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨1736270035564888064, 1740911471956338934⟩]
/-- Parameter box of the Big landing chunk: `e`, `T`, `σ` and `D ∈ [1.51, 1.52]`. -/
@[expose]
def db3_land_1p51_1p52_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨1740911471956338933, 1752440687002407404⟩]
/-- Parameter box of the Big landing chunk: `e`, `T`, `σ` and `D ∈ [1.52, 1.53]`. -/
@[expose]
def db3_land_1p52_1p53_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨1752440687002407403, 1763969902048475874⟩]
/-- Parameter box of the Big landing chunk: `e`, `T`, `σ` and `D ∈ [1.53, 1.54]`. -/
@[expose]
def db3_land_1p53_1p54_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨1763969902048475873, 1775499117094544344⟩]
/-- Parameter box of the Big landing chunk: `e`, `T`, `σ` and about `D ∈ [1.54, 1.553974]`. -/
@[expose]
def db3_land_1p54_1p5539742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨1775499117094544343, 1791610267193311232⟩]
/-- Parameter box of the Big negative chunk: `e`, `T`, `σ` and about `D = 1.553974`. -/
@[expose]
def db3_neg_1p5539742_1p5539742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1608364369511060901, 1631883470047375732⟩, ⟨1791610267193311232, 1791610267193311232⟩]

end BoussinesqBlowup.Num.Cert.HB01234
