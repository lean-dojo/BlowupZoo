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
# Dressed cell 0, Small chunk parameters

The launch box and the parameter boxes of the dressed Small over-tilt chunks of cell 0, which has
its own Small chunks.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- Perturbation box of the Small dressed chunks, that of HS123. -/
@[expose] def dOmSmall : Array FixedInterval := BoussinesqBlowup.Num.Cert.HS123.dOmSmall
/-- Launch box `(C, Φ, r)` of the Small chunks of cell 0. -/
@[expose]
def ds3_init : Array FixedInterval := #[⟨1152883073557025438, 1152921504606846976⟩, ⟨1619274289567820955, 1624989548993886646⟩, ⟨336658703476246916, 341245005897501455⟩]
/-- Parameter box of the Small θ chunk: `e`, `T`, `σ` and about `D ∈ [1.535974, 1.547974]`. -/
@[expose]
def ds3_theta_1p5359742_1p5479742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1770857680466870272, 1784692739179282432⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [0.27, 0.45]`. -/
@[expose]
def ds3_pos_0p27_0p45_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨311288806243848683, 518814677073081140⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [0.45, 0.65]`. -/
@[expose]
def ds3_pos_0p45_0p65_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨518814677073081139, 749398977994450535⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [0.65, 0.9]`. -/
@[expose]
def ds3_pos_0p65_0p9_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨749398977994450534, 1037629354146162279⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [0.9, 1.15]`. -/
@[expose]
def ds3_pos_0p9_1p15_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1037629354146162278, 1325859730297874023⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.15, 1.4]`. -/
@[expose]
def ds3_pos_1p15_1p4_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1325859730297874022, 1614090106449585767⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.4, 1.45]`. -/
@[expose]
def ds3_pos_1p4_1p45_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1614090106449585766, 1671736181679928116⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.45, 1.48]`. -/
@[expose]
def ds3_pos_1p45_1p48_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1671736181679928115, 1706323826818133525⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.48, 1.5]`. -/
@[expose]
def ds3_pos_1p48_1p5_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1706323826818133524, 1729382256910270464⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.5, 1.505]`. -/
@[expose]
def ds3_pos_1p5_1p505_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1729382256910270464, 1735146864433304699⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.505, 1.51]`. -/
@[expose]
def ds3_pos_1p505_1p51_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1735146864433304698, 1740911471956338934⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.51, 1.515]`. -/
@[expose]
def ds3_pos_1p51_1p515_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1740911471956338933, 1746676079479373169⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and about `D ∈ [1.515, 1.519974]`. -/
@[expose]
def ds3_pos_1p515_1p5199742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1746676079479373168, 1752410936590729216⟩]
/-- Parameter box of the Small landing chunk: `e`, `T`, `σ` and about `D ∈ [1.519974, 1.53]`. -/
@[expose]
def ds3_land_1p5199742_1p53_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1752410936590729216, 1763969902048475874⟩]
/-- Parameter box of the Small landing chunk: `e`, `T`, `σ` and about `D ∈ [1.53, 1.535974]`. -/
@[expose]
def ds3_land_1p53_1p5359742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1763969902048475873, 1770857680466870272⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and about `D = 1.535974`. -/
@[expose]
def ds3_neg_1p5359742_1p5359742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1770857680466870272, 1770857680466870272⟩]
/-- Parameter box `(e, T, σ, D)` of the Small negative chunk about `D ∈ [1.535974, 1.536974]`. -/
@[expose]
def ds3_neg_1p5359742_1p5369742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1770857680466870272, 1772010607205904946⟩]
/-- Parameter box `(e, T, σ, D)` of the Small negative chunk about `D ∈ [1.536974, 1.538974]`. -/
@[expose]
def ds3_neg_1p5369742_1p5389742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1772010607205904945, 1774316450215118640⟩]
/-- Parameter box `(e, T, σ, D)` of the Small negative chunk about `D ∈ [1.538974, 1.544974]`. -/
@[expose]
def ds3_neg_1p5389742_1p5449742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1774316450215118639, 1781233979242759722⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and about `D ∈ [1.544974, 1.56]`. -/
@[expose]
def ds3_neg_1p5449742_1p56_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1781233979242759721, 1798557547186681283⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.56, 1.58]`. -/
@[expose]
def ds3_neg_1p56_1p58_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1798557547186681282, 1821615977278818223⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.58, 1.61]`. -/
@[expose]
def ds3_neg_1p58_1p61_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1821615977278818222, 1856203622417023632⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.61, 1.66]`. -/
@[expose]
def ds3_neg_1p61_1p66_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1856203622417023631, 1913849697647365981⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.66, 1.705]`. -/
@[expose]
def ds3_neg_1p66_1p705_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1913849697647365980, 1965731165354674095⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.705, 1.75]`. -/
@[expose]
def ds3_neg_1p705_1p75_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1619043705266899585, 1625274309574559364⟩, ⟨1965731165354674094, 2017612633061982208⟩]

end BoussinesqBlowup.Num.Cert.SubBox0
