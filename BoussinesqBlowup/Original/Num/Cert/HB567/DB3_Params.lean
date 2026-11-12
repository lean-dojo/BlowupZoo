/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_Params

/-!
# HB567 (cells 5 to 7): Big chunk parameters

The perturbation box, the launch box and the parameter boxes of the dressed Big over-tilt chunks of
HB567 (cells 5 to 7), for perturbations in the Big box `|εᵢ| ≤ 0.0015`, `|η| ≤ 0.002`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB567

/-- Perturbation box of the Big dressed chunks, that of HS123. -/
@[expose] def dOmBig : Array FixedInterval := BoussinesqBlowup.Num.Cert.HB01234.dOmBig
/-- Launch box `(C, Φ, r)` of the Big chunks of HB567 (cells 5 to 7). -/
@[expose]
def db3_init : Array FixedInterval := #[⟨1152883073557025438, 1152921504606846976⟩, ⟨1607590787681773644, 1624387369882757838⟩, ⟨333270811881835219, 346409261760539832⟩]
/-- Parameter box of the Big θ chunk: `e`, `T`, `σ` and about `D ∈ [1.557974, 1.557974]`. -/
@[expose]
def db3_theta_1p5579742_1p5579742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨1796221953162346496, 1796221954236088320⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [0.27, 0.45]`. -/
@[expose]
def db3_pos_0p27_0p45_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨311288806243848683, 518814677073081140⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [0.45, 0.65]`. -/
@[expose]
def db3_pos_0p45_0p65_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨518814677073081139, 749398977994450535⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [0.65, 0.9]`. -/
@[expose]
def db3_pos_0p65_0p9_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨749398977994450534, 1037629354146162279⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [0.9, 1.15]`. -/
@[expose]
def db3_pos_0p9_1p15_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨1037629354146162278, 1325859730297874023⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [1.15, 1.4]`. -/
@[expose]
def db3_pos_1p15_1p4_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨1325859730297874022, 1614090106449585767⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [1.4, 1.45]`. -/
@[expose]
def db3_pos_1p4_1p45_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨1614090106449585766, 1671736181679928116⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [1.45, 1.48]`. -/
@[expose]
def db3_pos_1p45_1p48_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨1671736181679928115, 1706323826818133525⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [1.48, 1.5]`. -/
@[expose]
def db3_pos_1p48_1p5_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨1706323826818133524, 1729382256910270464⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and `D ∈ [1.5, 1.505]`. -/
@[expose]
def db3_pos_1p5_1p505_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨1729382256910270464, 1735146864433304699⟩]
/-- Parameter box of the Big positive chunk: `e`, `T`, `σ` and about `D ∈ [1.505, 1.509974]`. -/
@[expose]
def db3_pos_1p505_1p5099742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨1735146864433304698, 1740881721533923328⟩]
/-- Parameter box of the Big landing chunk: `e`, `T`, `σ` and about `D ∈ [1.509974, 1.52]`. -/
@[expose]
def db3_land_1p5099742_1p52_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨1740881721533923328, 1752440687002407404⟩]
/-- Parameter box of the Big landing chunk: `e`, `T`, `σ` and `D ∈ [1.52, 1.53]`. -/
@[expose]
def db3_land_1p52_1p53_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨1752440687002407403, 1763969902048475874⟩]
/-- Parameter box of the Big landing chunk: `e`, `T`, `σ` and `D ∈ [1.53, 1.54]`. -/
@[expose]
def db3_land_1p53_1p54_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨1763969902048475873, 1775499117094544344⟩]
/-- Parameter box of the Big landing chunk: `e`, `T`, `σ` and `D ∈ [1.54, 1.55]`. -/
@[expose]
def db3_land_1p54_1p55_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨1775499117094544343, 1787028332140612813⟩]
/-- Parameter box of the Big landing chunk: `e`, `T`, `σ` and about `D ∈ [1.55, 1.557974]`. -/
@[expose]
def db3_land_1p55_1p5579742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨1787028332140612812, 1796221953162346496⟩]
/-- Parameter box of the Big negative chunk: `e`, `T`, `σ` and about `D = 1.557974`. -/
@[expose]
def db3_neg_1p5579742_1p5579742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1605284944672559950, 1626747438276438430⟩, ⟨1796221953162346496, 1796221953162346496⟩]

end BoussinesqBlowup.Num.Cert.HB567
