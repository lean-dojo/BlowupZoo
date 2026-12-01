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
# HS123 (cells 1 to 3): Small chunk parameters

The perturbation box, the launch box and the parameter boxes of the dressed Small over-tilt chunks
of HS123 (cells 1 to 3), for perturbations in the Small box `|εᵢ| ≤ 0.0008`, `|η| ≤ 0.0002`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HS123

/-- Perturbation box of the Small dressed chunks: `η`, `ε₁`, `ε₂`, `ε₃`. -/
@[expose]
def dOmSmall : Array FixedInterval := #[⟨(-230584300921371), 230584300921371⟩, ⟨(-922337203685479), 922337203685479⟩, ⟨(-922337203685479), 922337203685479⟩, ⟨(-922337203685479), 922337203685479⟩]
/-- Launch box `(C, Φ, r)` of the Small chunks of HS123 (cells 1 to 3). -/
@[expose]
def ds3_init : Array FixedInterval := #[⟨1152883073557025438, 1152921504606846976⟩, ⟨1616202593308530681, 1623963975138226063⟩, ⟨336808983649251067, 341698773178676502⟩]
/-- Parameter box of the Small θ chunk: `e`, `T`, `σ` and about `D ∈ [1.539974, 1.547974]`. -/
@[expose]
def ds3_theta_1p5399742_1p5479742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1775469366435905536, 1784692739179282432⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [0.27, 0.45]`. -/
@[expose]
def ds3_pos_0p27_0p45_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨311288806243848683, 518814677073081140⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [0.45, 0.65]`. -/
@[expose]
def ds3_pos_0p45_0p65_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨518814677073081139, 749398977994450535⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [0.65, 0.9]`. -/
@[expose]
def ds3_pos_0p65_0p9_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨749398977994450534, 1037629354146162279⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [0.9, 1.15]`. -/
@[expose]
def ds3_pos_0p9_1p15_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1037629354146162278, 1325859730297874023⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.15, 1.4]`. -/
@[expose]
def ds3_pos_1p15_1p4_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1325859730297874022, 1614090106449585767⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.4, 1.45]`. -/
@[expose]
def ds3_pos_1p4_1p45_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1614090106449585766, 1671736181679928116⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.45, 1.48]`. -/
@[expose]
def ds3_pos_1p45_1p48_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1671736181679928115, 1706323826818133525⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.48, 1.5]`. -/
@[expose]
def ds3_pos_1p48_1p5_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1706323826818133524, 1729382256910270464⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.5, 1.505]`. -/
@[expose]
def ds3_pos_1p5_1p505_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1729382256910270464, 1735146864433304699⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.505, 1.51]`. -/
@[expose]
def ds3_pos_1p505_1p51_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1735146864433304698, 1740911471956338934⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and `D ∈ [1.51, 1.515]`. -/
@[expose]
def ds3_pos_1p51_1p515_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1740911471956338933, 1746676079479373169⟩]
/-- Parameter box of the Small positive chunk: `e`, `T`, `σ` and about `D ∈ [1.515, 1.519974]`. -/
@[expose]
def ds3_pos_1p515_1p5199742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1746676079479373168, 1752410936590729216⟩]
/-- Parameter box of the Small landing chunk: `e`, `T`, `σ` and about `D ∈ [1.519974, 1.53]`. -/
@[expose]
def ds3_land_1p5199742_1p53_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1752410936590729216, 1763969902048475874⟩]
/-- Parameter box of the Small landing chunk: `e`, `T`, `σ` and about `D ∈ [1.53, 1.539974]`. -/
@[expose]
def ds3_land_1p53_1p5399742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1763969902048475873, 1775469366435905536⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and about `D = 1.539974`. -/
@[expose]
def ds3_neg_1p5399742_1p5399742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1775469366435905536, 1775469366435905536⟩]
/-- Parameter box `(e, T, σ, D)` of the Small negative chunk about `D ∈ [1.539974, 1.540974]`. -/
@[expose]
def ds3_neg_1p5399742_1p5409742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1775469366435905536, 1776622293224332334⟩]
/-- Parameter box `(e, T, σ, D)` of the Small negative chunk about `D ∈ [1.540974, 1.542974]`. -/
@[expose]
def ds3_neg_1p5409742_1p5429742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1776622293224332333, 1778928136233546028⟩]
/-- Parameter box `(e, T, σ, D)` of the Small negative chunk about `D ∈ [1.542974, 1.548974]`. -/
@[expose]
def ds3_neg_1p5429742_1p5489742_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1778928136233546027, 1785845665261187110⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and about `D ∈ [1.548974, 1.56]`. -/
@[expose]
def ds3_neg_1p5489742_1p56_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1785845665261187109, 1798557547186681283⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.56, 1.58]`. -/
@[expose]
def ds3_neg_1p56_1p58_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1798557547186681282, 1821615977278818223⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.58, 1.61]`. -/
@[expose]
def ds3_neg_1p58_1p61_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1821615977278818222, 1856203622417023632⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.61, 1.66]`. -/
@[expose]
def ds3_neg_1p61_1p66_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1856203622417023631, 1913849697647365981⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.66, 1.705]`. -/
@[expose]
def ds3_neg_1p66_1p705_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1913849697647365980, 1965731165354674095⟩]
/-- Parameter box of the Small negative chunk: `e`, `T`, `σ` and `D ∈ [1.705, 1.75]`. -/
@[expose]
def ds3_neg_1p705_1p75_P : Array FixedInterval := #[⟨0, 115292150460685⟩, ⟨1152921504606846976, 1152959936937757311⟩, ⟨1615972009007609311, 1624248701531667789⟩, ⟨1965731165354674094, 2017612633061982208⟩]

end BoussinesqBlowup.Num.Cert.HS123
