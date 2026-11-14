/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox7.DPreSmall
public import BoussinesqBlowup.Original.Num.Cert.SubBox6.DS3_Chunks

/-!
# Dressed cell 7, Small over-tilt chunks

The dressed Small chunks of HS67 against the Small crossing data `cS` of cell 7: `ODChunk.ok` for
each chunk and `okS_all` for all of them.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox7
open BoussinesqBlowup.Num.Cert.HS67

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.543974, 1.547974]`, against cell 7. -/
theorem dchS_theta_1p5439742_1p5479742_ok : dchS_theta_1p5439742_1p5479742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [0.27, 0.45]` of HS67 launches from cell 7's crossing. -/
theorem dchS_pos_0p27_0p45_ok : dchS_pos_0p27_0p45.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [0.45, 0.65]` of HS67 launches from cell 7's crossing. -/
theorem dchS_pos_0p45_0p65_ok : dchS_pos_0p45_0p65.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [0.65, 0.9]` of HS67 launches from cell 7's crossing. -/
theorem dchS_pos_0p65_0p9_ok : dchS_pos_0p65_0p9.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [0.9, 1.15]` of HS67 launches from cell 7's crossing. -/
theorem dchS_pos_0p9_1p15_ok : dchS_pos_0p9_1p15.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.15, 1.4]` of HS67 launches from cell 7's crossing. -/
theorem dchS_pos_1p15_1p4_ok : dchS_pos_1p15_1p4.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.4, 1.45]` of HS67 launches from cell 7's crossing. -/
theorem dchS_pos_1p4_1p45_ok : dchS_pos_1p4_1p45.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.45, 1.48]` of HS67 launches from cell 7's crossing. -/
theorem dchS_pos_1p45_1p48_ok : dchS_pos_1p45_1p48.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.48, 1.5]` of HS67 launches from cell 7's crossing. -/
theorem dchS_pos_1p48_1p5_ok : dchS_pos_1p48_1p5.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.5, 1.505]` of HS67 launches from cell 7's crossing. -/
theorem dchS_pos_1p5_1p505_ok : dchS_pos_1p5_1p505.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.505, 1.51]` of HS67 launches from cell 7's crossing. -/
theorem dchS_pos_1p505_1p51_ok : dchS_pos_1p505_1p51.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.51, 1.515]` of HS67 launches from cell 7's crossing. -/
theorem dchS_pos_1p51_1p515_ok : dchS_pos_1p51_1p515.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.515, 1.52]` of HS67 launches from cell 7's crossing. -/
theorem dchS_pos_1p515_1p52_ok : dchS_pos_1p515_1p52.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.52, 1.523974]`, against cell 7. -/
theorem dchS_pos_1p52_1p5239742_ok : dchS_pos_1p52_1p5239742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.523974, 1.53]`, against cell 7. -/
theorem dchS_land_1p5239742_1p53_ok : dchS_land_1p5239742_1p53.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.53, 1.543974]`, against cell 7. -/
theorem dchS_land_1p53_1p5439742_ok : dchS_land_1p53_1p5439742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk about `D = 1.543974` of HS67 launches from cell 7's crossing. -/
theorem dchS_neg_1p5439742_1p5439742_ok : dchS_neg_1p5439742_1p5439742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.543974, 1.544974]`, against cell 7. -/
theorem dchS_neg_1p5439742_1p5449742_ok : dchS_neg_1p5439742_1p5449742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.544974, 1.546974]`, against cell 7. -/
theorem dchS_neg_1p5449742_1p5469742_ok : dchS_neg_1p5449742_1p5469742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.546974, 1.552974]`, against cell 7. -/
theorem dchS_neg_1p5469742_1p5529742_ok : dchS_neg_1p5469742_1p5529742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.552974, 1.56]`, against cell 7. -/
theorem dchS_neg_1p5529742_1p56_ok : dchS_neg_1p5529742_1p56.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.56, 1.58]` of HS67 launches from cell 7's crossing. -/
theorem dchS_neg_1p56_1p58_ok : dchS_neg_1p56_1p58.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.58, 1.61]` of HS67 launches from cell 7's crossing. -/
theorem dchS_neg_1p58_1p61_ok : dchS_neg_1p58_1p61.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.61, 1.66]` of HS67 launches from cell 7's crossing. -/
theorem dchS_neg_1p61_1p66_ok : dchS_neg_1p61_1p66.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.66, 1.705]` of HS67 launches from cell 7's crossing. -/
theorem dchS_neg_1p66_1p705_ok : dchS_neg_1p66_1p705.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Small chunk `D ∈ [1.705, 1.75]` of HS67 launches from cell 7's crossing. -/
theorem dchS_neg_1p705_1p75_ok : dchS_neg_1p705_1p75.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- Every Small dressed chunk passes `ODChunk.ok` for cell 7 and `pCheckPiece` piecewise. -/
theorem okS_all : ∀ ch ∈ SubBox6.thS ++ SubBox6.posS ++ SubBox6.negS ++ SubBox6.landS, ch.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true ∧ ∀ pc ∈ ch.pcs, pCheckPiece (otField3P hTab) ch.Om ch.P pc = true := by
  unfold SubBox6.thS SubBox6.posS SubBox6.landS SubBox6.negS
  simp only [List.cons_append, List.nil_append]
  exact List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p27_0p45_ok, ds3_pos_0p27_0p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p45_0p65_ok, ds3_pos_0p45_0p65_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p65_0p9_ok, ds3_pos_0p65_0p9_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p9_1p15_ok, ds3_pos_0p9_1p15_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p15_1p4_ok, ds3_pos_1p15_1p4_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p4_1p45_ok, ds3_pos_1p4_1p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p45_1p48_ok, ds3_pos_1p45_1p48_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p48_1p5_ok, ds3_pos_1p48_1p5_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p5_1p505_ok, ds3_pos_1p5_1p505_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p505_1p51_ok, ds3_pos_1p505_1p51_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p51_1p515_ok, ds3_pos_1p51_1p515_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p515_1p52_ok, ds3_pos_1p515_1p52_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p52_1p5239742_ok, ds3_pos_1p52_1p5239742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_land_1p5239742_1p53_ok, ds3_land_1p5239742_1p53_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_land_1p53_1p5439742_ok, ds3_land_1p53_1p5439742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_theta_1p5439742_1p5479742_ok, ds3_theta_1p5439742_1p5479742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p27_0p45_ok, ds3_pos_0p27_0p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p45_0p65_ok, ds3_pos_0p45_0p65_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p65_0p9_ok, ds3_pos_0p65_0p9_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_0p9_1p15_ok, ds3_pos_0p9_1p15_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p15_1p4_ok, ds3_pos_1p15_1p4_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p4_1p45_ok, ds3_pos_1p4_1p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p45_1p48_ok, ds3_pos_1p45_1p48_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p48_1p5_ok, ds3_pos_1p48_1p5_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p5_1p505_ok, ds3_pos_1p5_1p505_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p505_1p51_ok, ds3_pos_1p505_1p51_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p51_1p515_ok, ds3_pos_1p51_1p515_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p515_1p52_ok, ds3_pos_1p515_1p52_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_pos_1p52_1p5239742_ok, ds3_pos_1p52_1p5239742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5439742_1p5439742_ok, ds3_neg_1p5439742_1p5439742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5439742_1p5449742_ok, ds3_neg_1p5439742_1p5449742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5449742_1p5469742_ok, ds3_neg_1p5449742_1p5469742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5469742_1p5529742_ok, ds3_neg_1p5469742_1p5529742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p5529742_1p56_ok, ds3_neg_1p5529742_1p56_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p56_1p58_ok, ds3_neg_1p56_1p58_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p58_1p61_ok, ds3_neg_1p58_1p61_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p61_1p66_ok, ds3_neg_1p61_1p66_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p66_1p705_ok, ds3_neg_1p66_1p705_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_neg_1p705_1p75_ok, ds3_neg_1p705_1p75_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_land_1p5239742_1p53_ok, ds3_land_1p5239742_1p53_all⟩, List.forall_mem_cons.mpr ⟨⟨dchS_land_1p53_1p5439742_ok, ds3_land_1p53_1p5439742_all⟩, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end BoussinesqBlowup.Num.Cert.SubBox7
