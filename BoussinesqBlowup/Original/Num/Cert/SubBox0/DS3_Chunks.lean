/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Num.DressedRows
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_theta_1p5359742_1p5479742
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_0p27_0p45
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_0p45_0p65
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_0p65_0p9
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_0p9_1p15
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_1p15_1p4
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_1p4_1p45
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_1p45_1p48
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_1p48_1p5
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_1p5_1p505
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_1p505_1p51
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_1p51_1p515
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_1p515_1p5199742
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_land_1p5199742_1p53
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_land_1p53_1p5359742
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p5359742_1p5359742
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p5359742_1p5369742
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p5369742_1p5389742
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p5389742_1p5449742
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p5449742_1p56
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p56_1p58
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p58_1p61
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p61_1p66
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p66_1p705
import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p705_1p75

/-!
# Dressed cell 0, Small over-tilt chunks

The dressed Small chunks of cell 0 against the Small crossing data `cS` of cell 0: `ODChunk.ok` for
each chunk and `okS_all` for all of them. The chunk lists, their covers and the sign, landing and W5
checks for the cells that share these chunks are proved here once.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- Lower end of the Small landing bracket, about `1.519974`, the value of `rsZlo` here. -/
@[expose] def zloSq : ℚ := (6528239461 : ℚ) / 4294967296
/-- Upper end of the Small landing bracket, about `1.535974`, the value of `rsZhi` here. -/
@[expose] def zhiSq : ℚ := (6596958937 : ℚ) / 4294967296
/-- The Small dressed chunks of the θ cover, used by cell 0. -/
def thS : List ODChunk := [dchS_pos_0p27_0p45, dchS_pos_0p45_0p65, dchS_pos_0p65_0p9, dchS_pos_0p9_1p15, dchS_pos_1p15_1p4, dchS_pos_1p4_1p45, dchS_pos_1p45_1p48, dchS_pos_1p48_1p5, dchS_pos_1p5_1p505, dchS_pos_1p505_1p51, dchS_pos_1p51_1p515, dchS_pos_1p515_1p5199742, dchS_land_1p5199742_1p53, dchS_land_1p53_1p5359742, dchS_theta_1p5359742_1p5479742]
/-- The Small dressed chunks of the positive cover, used by cell 0. -/
def posS : List ODChunk := [dchS_pos_0p27_0p45, dchS_pos_0p45_0p65, dchS_pos_0p65_0p9, dchS_pos_0p9_1p15, dchS_pos_1p15_1p4, dchS_pos_1p4_1p45, dchS_pos_1p45_1p48, dchS_pos_1p48_1p5, dchS_pos_1p5_1p505, dchS_pos_1p505_1p51, dchS_pos_1p51_1p515, dchS_pos_1p515_1p5199742]
/-- The Small dressed chunks of the landing cover, used by cell 0. -/
def landS : List ODChunk := [dchS_land_1p5199742_1p53, dchS_land_1p53_1p5359742]
/-- The Small dressed chunks of the negative cover, used by cell 0. -/
def negS : List ODChunk := [dchS_neg_1p5359742_1p5359742, dchS_neg_1p5359742_1p5369742, dchS_neg_1p5369742_1p5389742, dchS_neg_1p5389742_1p5449742, dchS_neg_1p5449742_1p56, dchS_neg_1p56_1p58, dchS_neg_1p58_1p61, dchS_neg_1p61_1p66, dchS_neg_1p66_1p705, dchS_neg_1p705_1p75]

/-- `dChunksCover`: the Small θ chunks cover `[0.27, 6648498547 / 2^32]`. -/
theorem thS_cov : dChunksCover thS 0.27 (6648498547 / 2 ^ 32) = true := by decide +kernel
/-- `dChunksCover`: the Small positive chunks cover `[0.27, zloSq]`. -/
theorem posS_cov : dChunksCover posS 0.27 zloSq = true := by decide +kernel
/-- `dChunksCover`: the Small landing chunks cover `[zloSq, zhiSq]`. -/
theorem landS_cov : dChunksCover landS zloSq zhiSq = true := by decide +kernel
/-- `dChunksCover`: the Small negative chunks cover `[zhiSq, 1.75]`. -/
theorem negS_cov : dChunksCover negS zhiSq 1.75 = true := by decide +kernel

/-- Every Small dressed chunk passes `ODChunk.ok` for cell 0 and `pCheckPiece` piecewise. -/
theorem okS_all : ∀ ch ∈ thS ++ posS ++ negS ++ landS, ch.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true ∧ ∀ pc ∈ ch.pcs, pCheckPiece (otField3P hTab) ch.Om ch.P pc = true := by
  unfold thS posS landS negS
  simp only [List.cons_append, List.nil_append]
  exact List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p27_0p45_ok, ds3_pos_0p27_0p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p45_0p65_ok, ds3_pos_0p45_0p65_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p65_0p9_ok, ds3_pos_0p65_0p9_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p9_1p15_ok, ds3_pos_0p9_1p15_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p15_1p4_ok, ds3_pos_1p15_1p4_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p4_1p45_ok, ds3_pos_1p4_1p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p45_1p48_ok, ds3_pos_1p45_1p48_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p48_1p5_ok, ds3_pos_1p48_1p5_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p5_1p505_ok, ds3_pos_1p5_1p505_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p505_1p51_ok, ds3_pos_1p505_1p51_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p51_1p515_ok, ds3_pos_1p51_1p515_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p515_1p5199742_ok, ds3_pos_1p515_1p5199742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_land_1p5199742_1p53_ok, ds3_land_1p5199742_1p53_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_land_1p53_1p5359742_ok, ds3_land_1p53_1p5359742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_theta_1p5359742_1p5479742_ok, ds3_theta_1p5359742_1p5479742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p27_0p45_ok, ds3_pos_0p27_0p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p45_0p65_ok, ds3_pos_0p45_0p65_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p65_0p9_ok, ds3_pos_0p65_0p9_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p9_1p15_ok, ds3_pos_0p9_1p15_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p15_1p4_ok, ds3_pos_1p15_1p4_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p4_1p45_ok, ds3_pos_1p4_1p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p45_1p48_ok, ds3_pos_1p45_1p48_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p48_1p5_ok, ds3_pos_1p48_1p5_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p5_1p505_ok, ds3_pos_1p5_1p505_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p505_1p51_ok, ds3_pos_1p505_1p51_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p51_1p515_ok, ds3_pos_1p51_1p515_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p515_1p5199742_ok, ds3_pos_1p515_1p5199742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5359742_1p5359742_ok, ds3_neg_1p5359742_1p5359742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5359742_1p5369742_ok, ds3_neg_1p5359742_1p5369742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5369742_1p5389742_ok, ds3_neg_1p5369742_1p5389742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5389742_1p5449742_ok, ds3_neg_1p5389742_1p5449742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5449742_1p56_ok, ds3_neg_1p5449742_1p56_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p56_1p58_ok, ds3_neg_1p56_1p58_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p58_1p61_ok, ds3_neg_1p58_1p61_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p61_1p66_ok, ds3_neg_1p61_1p66_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p66_1p705_ok, ds3_neg_1p66_1p705_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p705_1p75_ok, ds3_neg_1p705_1p75_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_land_1p5199742_1p53_ok, ds3_land_1p5199742_1p53_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_land_1p53_1p5359742_ok, ds3_land_1p53_1p5359742_all⟩, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Every Small positive chunk passes `posOK`. -/
theorem posS_all : ∀ ch ∈ posS, ch.posOK = true := by
  unfold posS
  exact List.forall_mem_cons.mpr ⟨dchS_pos_0p27_0p45_pos, List.forall_mem_cons.mpr ⟨dchS_pos_0p45_0p65_pos, List.forall_mem_cons.mpr ⟨dchS_pos_0p65_0p9_pos, List.forall_mem_cons.mpr ⟨dchS_pos_0p9_1p15_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p15_1p4_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p4_1p45_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p45_1p48_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p48_1p5_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p5_1p505_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p505_1p51_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p51_1p515_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p515_1p5199742_pos, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Every Small landing chunk passes `landOK`. -/
theorem landS_all : ∀ ch ∈ landS, ch.landOK hTab = true := by
  unfold landS
  exact List.forall_mem_cons.mpr ⟨dchS_land_1p5199742_1p53_land, List.forall_mem_cons.mpr ⟨dchS_land_1p53_1p5359742_land, List.forall_mem_nil _⟩⟩

/-- Every Small landing chunk passes the Small W5 reading `rsW5ReadOK`. -/
theorem w5S_all : ∀ ch ∈ landS, rsW5ReadOK hTab ch.P ch.pcs ch.whi = true := by
  unfold landS
  exact List.forall_mem_cons.mpr ⟨dchS_land_1p5199742_1p53_w5, List.forall_mem_cons.mpr ⟨dchS_land_1p53_1p5359742_w5, List.forall_mem_nil _⟩⟩

/-- Every Small negative chunk passes `negOK`. -/
theorem negS_all : ∀ ch ∈ negS, ch.negOK = true := by
  unfold negS
  exact List.forall_mem_cons.mpr ⟨dchS_neg_1p5359742_1p5359742_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p5359742_1p5369742_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p5369742_1p5389742_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p5389742_1p5449742_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p5449742_1p56_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p56_1p58_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p58_1p61_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p61_1p66_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p66_1p705_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p705_1p75_neg, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end BoussinesqBlowup.Num.Cert.SubBox0
