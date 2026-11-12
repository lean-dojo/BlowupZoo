/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i00
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i01
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i02
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i03
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i04
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i05
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i06
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i07
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i08
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i09
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i10
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i11
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i12
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i13
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_i14
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_p140
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_p145
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_p148
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_p150
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_p1505
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_l151
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_l152
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_l153
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_l154
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_e155
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.Pre

/-!
# Sub-box SB0, launching the undressed over-tilt chunks

For each OT3H chunk the kernel decides `OTChunk.ok` against the crossing of sub-box SB0: the chunk's
chain and barrier, that its launch box contains the crossing state read off `pre`, and that its
parameter box contains `ψ₀²`, `tan ψ₀ / ψ₀`, `σ` and the chunk's hump lengths. The pieces themselves
are checked once, in the OT3H files.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- `OTChunk.ok`: OT3H chunk `ch_i00`, `D ∈ [0.0005, 0.001]`, launches from the crossing of SB0. -/
theorem ch_i00_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i00).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_i01`, `D ∈ [0.001, 0.002]`, launches from the crossing of SB0. -/
theorem ch_i01_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i01).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_i02`, `D ∈ [0.002, 0.004]`, launches from the crossing of SB0. -/
theorem ch_i02_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i02).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_i03`, `D ∈ [0.004, 0.008]`, launches from the crossing of SB0. -/
theorem ch_i03_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i03).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_i04`, `D ∈ [0.008, 0.016]`, launches from the crossing of SB0. -/
theorem ch_i04_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i04).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_i05`, `D ∈ [0.016, 0.032]`, launches from the crossing of SB0. -/
theorem ch_i05_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i05).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_i06`, `D ∈ [0.032, 0.064]`, launches from the crossing of SB0. -/
theorem ch_i06_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i06).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_i07`, `D ∈ [0.064, 0.128]`, launches from the crossing of SB0. -/
theorem ch_i07_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i07).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_i08`, `D ∈ [0.128, 0.2]`, launches from the crossing of SB0. -/
theorem ch_i08_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i08).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_i09`, `D ∈ [0.2, 0.3]`, launches from the crossing of SB0. -/
theorem ch_i09_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i09).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_i10`, `D ∈ [0.3, 0.45]`, launches from the crossing of SB0. -/
theorem ch_i10_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i10).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_i11`, `D ∈ [0.45, 0.65]`, launches from the crossing of SB0. -/
theorem ch_i11_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i11).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_i12`, `D ∈ [0.65, 0.9]`, launches from the crossing of SB0. -/
theorem ch_i12_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i12).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_i13`, `D ∈ [0.9, 1.15]`, launches from the crossing of SB0. -/
theorem ch_i13_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i13).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_i14`, `D ∈ [1.15, 1.4]`, launches from the crossing of SB0. -/
theorem ch_i14_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_i14).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_p140`, `D ∈ [1.4, 1.45]`, launches from the crossing of SB0. -/
theorem ch_p140_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_p140).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_p145`, `D ∈ [1.45, 1.48]`, launches from the crossing of SB0. -/
theorem ch_p145_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_p145).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_p148`, `D ∈ [1.48, 1.5]`, launches from the crossing of SB0. -/
theorem ch_p148_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_p148).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_p150`, `D ∈ [1.5, 1.505]`, launches from the crossing of SB0. -/
theorem ch_p150_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_p150).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_p1505`, `D ∈ [1.505, 1.51]`, launches from the crossing of SB0. -/
theorem ch_p1505_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_p1505).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_l151`, `D ∈ [1.51, 1.52]`, launches from the crossing of SB0. -/
theorem ch_l151_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_l151).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_l152`, `D ∈ [1.52, 1.53]`, launches from the crossing of SB0. -/
theorem ch_l152_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_l152).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_l153`, `D ∈ [1.53, 1.54]`, launches from the crossing of SB0. -/
theorem ch_l153_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_l153).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_l154`, `D ∈ [1.54, 1.55]`, launches from the crossing of SB0. -/
theorem ch_l154_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_l154).ok hTab pre = true := by
  decide +kernel

/-- `OTChunk.ok`: OT3H chunk `ch_e155`, `D = 1.55`, launches from the crossing of SB0. -/
theorem ch_e155_ok : (BoussinesqBlowup.Num.Cert.OT3H.ch_e155).ok hTab pre = true := by
  decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
