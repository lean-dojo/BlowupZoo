/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox6.DPreSmall
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_theta_1p5439742_1p5479742
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_pos_0p27_0p45
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_pos_0p45_0p65
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_pos_0p65_0p9
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_pos_0p9_1p15
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_pos_1p15_1p4
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_pos_1p4_1p45
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_pos_1p45_1p48
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_pos_1p48_1p5
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_pos_1p5_1p505
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_pos_1p505_1p51
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_pos_1p51_1p515
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_pos_1p515_1p52
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_pos_1p52_1p5239742
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_land_1p5239742_1p53
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_land_1p53_1p5439742
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_neg_1p5439742_1p5439742
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_neg_1p5439742_1p5449742
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_neg_1p5449742_1p5469742
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_neg_1p5469742_1p5529742
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_neg_1p5529742_1p56
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_neg_1p56_1p58
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_neg_1p58_1p61
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_neg_1p61_1p66
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_neg_1p66_1p705
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_neg_1p705_1p75

/-!
# Dressed cell 6, Small over-tilt chunks

The dressed Small chunks of HS67 against the Small crossing data `cS` of cell 6: `ODChunk.ok` for
each chunk and `okS_all` for all of them. The chunk lists, their covers and the sign, landing and W5
checks for the cells that share these chunks are proved here once.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox6
open BoussinesqBlowup.Num.Cert.HS67

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.543974, 1.547974]`, against cell 6. -/
theorem dchS_theta_1p5439742_1p5479742_ok : dchS_theta_1p5439742_1p5479742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [0.27, 0.45]` of HS67 launches from cell 6's crossing. -/
theorem dchS_pos_0p27_0p45_ok : dchS_pos_0p27_0p45.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [0.45, 0.65]` of HS67 launches from cell 6's crossing. -/
theorem dchS_pos_0p45_0p65_ok : dchS_pos_0p45_0p65.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [0.65, 0.9]` of HS67 launches from cell 6's crossing. -/
theorem dchS_pos_0p65_0p9_ok : dchS_pos_0p65_0p9.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [0.9, 1.15]` of HS67 launches from cell 6's crossing. -/
theorem dchS_pos_0p9_1p15_ok : dchS_pos_0p9_1p15.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.15, 1.4]` of HS67 launches from cell 6's crossing. -/
theorem dchS_pos_1p15_1p4_ok : dchS_pos_1p15_1p4.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.4, 1.45]` of HS67 launches from cell 6's crossing. -/
theorem dchS_pos_1p4_1p45_ok : dchS_pos_1p4_1p45.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.45, 1.48]` of HS67 launches from cell 6's crossing. -/
theorem dchS_pos_1p45_1p48_ok : dchS_pos_1p45_1p48.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.48, 1.5]` of HS67 launches from cell 6's crossing. -/
theorem dchS_pos_1p48_1p5_ok : dchS_pos_1p48_1p5.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.5, 1.505]` of HS67 launches from cell 6's crossing. -/
theorem dchS_pos_1p5_1p505_ok : dchS_pos_1p5_1p505.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.505, 1.51]` of HS67 launches from cell 6's crossing. -/
theorem dchS_pos_1p505_1p51_ok : dchS_pos_1p505_1p51.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.51, 1.515]` of HS67 launches from cell 6's crossing. -/
theorem dchS_pos_1p51_1p515_ok : dchS_pos_1p51_1p515.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.515, 1.52]` of HS67 launches from cell 6's crossing. -/
theorem dchS_pos_1p515_1p52_ok : dchS_pos_1p515_1p52.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.52, 1.523974]`, against cell 6. -/
theorem dchS_pos_1p52_1p5239742_ok : dchS_pos_1p52_1p5239742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.523974, 1.53]`, against cell 6. -/
theorem dchS_land_1p5239742_1p53_ok : dchS_land_1p5239742_1p53.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.53, 1.543974]`, against cell 6. -/
theorem dchS_land_1p53_1p5439742_ok : dchS_land_1p53_1p5439742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk about `D = 1.543974` of HS67 launches from cell 6's crossing. -/
theorem dchS_neg_1p5439742_1p5439742_ok : dchS_neg_1p5439742_1p5439742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.543974, 1.544974]`, against cell 6. -/
theorem dchS_neg_1p5439742_1p5449742_ok : dchS_neg_1p5439742_1p5449742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.544974, 1.546974]`, against cell 6. -/
theorem dchS_neg_1p5449742_1p5469742_ok : dchS_neg_1p5449742_1p5469742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.546974, 1.552974]`, against cell 6. -/
theorem dchS_neg_1p5469742_1p5529742_ok : dchS_neg_1p5469742_1p5529742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.552974, 1.56]`, against cell 6. -/
theorem dchS_neg_1p5529742_1p56_ok : dchS_neg_1p5529742_1p56.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.56, 1.58]` of HS67 launches from cell 6's crossing. -/
theorem dchS_neg_1p56_1p58_ok : dchS_neg_1p56_1p58.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.58, 1.61]` of HS67 launches from cell 6's crossing. -/
theorem dchS_neg_1p58_1p61_ok : dchS_neg_1p58_1p61.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.61, 1.66]` of HS67 launches from cell 6's crossing. -/
theorem dchS_neg_1p61_1p66_ok : dchS_neg_1p61_1p66.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.66, 1.705]` of HS67 launches from cell 6's crossing. -/
theorem dchS_neg_1p66_1p705_ok : dchS_neg_1p66_1p705.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.705, 1.75]` of HS67 launches from cell 6's crossing. -/
theorem dchS_neg_1p705_1p75_ok : dchS_neg_1p705_1p75.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- Lower end of the Small landing bracket, about `1.523974`, the value of `rsZlo` here. -/
@[expose] def zloSq : ℚ := (3272709665 : ℚ) / 2147483648
/-- Upper end of the Small landing bracket, about `1.543974`, the value of `rsZhi` here. -/
@[expose] def zhiSq : ℚ := (6631318675 : ℚ) / 4294967296
/-- The dressed chunks of the small tube for the θ cover. These lists and their covers are
the same for sub-boxes 6 to 7, which use them from here. -/
@[expose]
def thS : List ODChunk := [dchS_pos_0p27_0p45, dchS_pos_0p45_0p65, dchS_pos_0p65_0p9, dchS_pos_0p9_1p15, dchS_pos_1p15_1p4, dchS_pos_1p4_1p45, dchS_pos_1p45_1p48, dchS_pos_1p48_1p5, dchS_pos_1p5_1p505, dchS_pos_1p505_1p51, dchS_pos_1p51_1p515, dchS_pos_1p515_1p52, dchS_pos_1p52_1p5239742, dchS_land_1p5239742_1p53, dchS_land_1p53_1p5439742, dchS_theta_1p5439742_1p5479742]
/-- The Small dressed chunks of the positive cover, used by cells 6 and 7. -/
@[expose]
def posS : List ODChunk := [dchS_pos_0p27_0p45, dchS_pos_0p45_0p65, dchS_pos_0p65_0p9, dchS_pos_0p9_1p15, dchS_pos_1p15_1p4, dchS_pos_1p4_1p45, dchS_pos_1p45_1p48, dchS_pos_1p48_1p5, dchS_pos_1p5_1p505, dchS_pos_1p505_1p51, dchS_pos_1p51_1p515, dchS_pos_1p515_1p52, dchS_pos_1p52_1p5239742]
/-- The Small dressed chunks of the landing cover, used by cells 6 and 7. -/
@[expose] def landS : List ODChunk := [dchS_land_1p5239742_1p53, dchS_land_1p53_1p5439742]
/-- The Small dressed chunks of the negative cover, used by cells 6 and 7. -/
@[expose]
def negS : List ODChunk := [dchS_neg_1p5439742_1p5439742, dchS_neg_1p5439742_1p5449742, dchS_neg_1p5449742_1p5469742, dchS_neg_1p5469742_1p5529742, dchS_neg_1p5529742_1p56, dchS_neg_1p56_1p58, dchS_neg_1p58_1p61, dchS_neg_1p61_1p66, dchS_neg_1p66_1p705, dchS_neg_1p705_1p75]

/-- `dChunksCover`: the Small θ chunks cover `[0.27, 6648498547 / 2^32]`. -/
theorem thS_cov : dChunksCover thS 0.27 (6648498547 / 2 ^ 32) = true := by decide +kernel
/-- `dChunksCover`: the Small positive chunks cover `[0.27, zloSq]`. -/
theorem posS_cov : dChunksCover posS 0.27 zloSq = true := by decide +kernel
/-- `dChunksCover`: the Small landing chunks cover `[zloSq, zhiSq]`. -/
theorem landS_cov : dChunksCover landS zloSq zhiSq = true := by decide +kernel
/-- `dChunksCover`: the Small negative chunks cover `[zhiSq, 1.75]`. -/
theorem negS_cov : dChunksCover negS zhiSq 1.75 = true := by decide +kernel

/-- Every Small dressed chunk passes `ODChunk.ok` for cell 6 and `pCheckPiece` piecewise. -/
theorem okS_all : ∀ ch ∈ thS ++ posS ++ negS ++ landS, ch.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true ∧ ∀ pc ∈ ch.pcs, pCheckPiece (otField3P hTab) ch.Om ch.P pc = true := by
  unfold thS posS landS negS
  simp only [List.cons_append, List.nil_append]
  exact List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p27_0p45_ok, ds3_pos_0p27_0p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p45_0p65_ok, ds3_pos_0p45_0p65_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p65_0p9_ok, ds3_pos_0p65_0p9_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p9_1p15_ok, ds3_pos_0p9_1p15_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p15_1p4_ok, ds3_pos_1p15_1p4_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p4_1p45_ok, ds3_pos_1p4_1p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p45_1p48_ok, ds3_pos_1p45_1p48_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p48_1p5_ok, ds3_pos_1p48_1p5_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p5_1p505_ok, ds3_pos_1p5_1p505_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p505_1p51_ok, ds3_pos_1p505_1p51_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p51_1p515_ok, ds3_pos_1p51_1p515_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p515_1p52_ok, ds3_pos_1p515_1p52_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p52_1p5239742_ok, ds3_pos_1p52_1p5239742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_land_1p5239742_1p53_ok, ds3_land_1p5239742_1p53_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_land_1p53_1p5439742_ok, ds3_land_1p53_1p5439742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_theta_1p5439742_1p5479742_ok, ds3_theta_1p5439742_1p5479742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p27_0p45_ok, ds3_pos_0p27_0p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p45_0p65_ok, ds3_pos_0p45_0p65_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p65_0p9_ok, ds3_pos_0p65_0p9_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p9_1p15_ok, ds3_pos_0p9_1p15_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p15_1p4_ok, ds3_pos_1p15_1p4_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p4_1p45_ok, ds3_pos_1p4_1p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p45_1p48_ok, ds3_pos_1p45_1p48_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p48_1p5_ok, ds3_pos_1p48_1p5_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p5_1p505_ok, ds3_pos_1p5_1p505_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p505_1p51_ok, ds3_pos_1p505_1p51_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p51_1p515_ok, ds3_pos_1p51_1p515_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p515_1p52_ok, ds3_pos_1p515_1p52_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p52_1p5239742_ok, ds3_pos_1p52_1p5239742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5439742_1p5439742_ok, ds3_neg_1p5439742_1p5439742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5439742_1p5449742_ok, ds3_neg_1p5439742_1p5449742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5449742_1p5469742_ok, ds3_neg_1p5449742_1p5469742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5469742_1p5529742_ok, ds3_neg_1p5469742_1p5529742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5529742_1p56_ok, ds3_neg_1p5529742_1p56_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p56_1p58_ok, ds3_neg_1p56_1p58_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p58_1p61_ok, ds3_neg_1p58_1p61_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p61_1p66_ok, ds3_neg_1p61_1p66_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p66_1p705_ok, ds3_neg_1p66_1p705_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p705_1p75_ok, ds3_neg_1p705_1p75_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_land_1p5239742_1p53_ok, ds3_land_1p5239742_1p53_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_land_1p53_1p5439742_ok, ds3_land_1p53_1p5439742_all⟩, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Every Small positive chunk passes `posOK`. -/
theorem posS_all : ∀ ch ∈ posS, ch.posOK = true := by
  unfold posS
  exact List.forall_mem_cons.mpr ⟨dchS_pos_0p27_0p45_pos, List.forall_mem_cons.mpr ⟨dchS_pos_0p45_0p65_pos, List.forall_mem_cons.mpr ⟨dchS_pos_0p65_0p9_pos, List.forall_mem_cons.mpr ⟨dchS_pos_0p9_1p15_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p15_1p4_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p4_1p45_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p45_1p48_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p48_1p5_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p5_1p505_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p505_1p51_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p51_1p515_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p515_1p52_pos, List.forall_mem_cons.mpr ⟨dchS_pos_1p52_1p5239742_pos, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Every Small landing chunk passes `landOK`. -/
theorem landS_all : ∀ ch ∈ landS, ch.landOK hTab = true := by
  unfold landS
  exact List.forall_mem_cons.mpr ⟨dchS_land_1p5239742_1p53_land, List.forall_mem_cons.mpr ⟨dchS_land_1p53_1p5439742_land, List.forall_mem_nil _⟩⟩

/-- Every Small landing chunk passes the Small W5 reading `rsW5ReadOK`. -/
theorem w5S_all : ∀ ch ∈ landS, rsW5ReadOK hTab ch.P ch.pcs ch.whi = true := by
  unfold landS
  exact List.forall_mem_cons.mpr ⟨dchS_land_1p5239742_1p53_w5, List.forall_mem_cons.mpr ⟨dchS_land_1p53_1p5439742_w5, List.forall_mem_nil _⟩⟩

/-- Every Small negative chunk passes `negOK`. -/
theorem negS_all : ∀ ch ∈ negS, ch.negOK = true := by
  unfold negS
  exact List.forall_mem_cons.mpr ⟨dchS_neg_1p5439742_1p5439742_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p5439742_1p5449742_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p5449742_1p5469742_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p5469742_1p5529742_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p5529742_1p56_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p56_1p58_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p58_1p61_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p61_1p66_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p66_1p705_neg, List.forall_mem_cons.mpr ⟨dchS_neg_1p705_1p75_neg, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end BoussinesqBlowup.Num.Cert.SubBox6
