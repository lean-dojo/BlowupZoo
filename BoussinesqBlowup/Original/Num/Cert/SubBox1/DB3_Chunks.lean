/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox1.DPreBig
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DB3_Chunks

/-!
# Dressed cell 1, Big over-tilt chunks

For each dressed Big chunk of HB01234 the kernel decides `ODChunk.ok` against the Big crossing data
`cB` of cell 1: chain, barriers, launch, parameter and perturbation boxes. `okB_all` collects them
with the piece checks of HB01234.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox1
open BoussinesqBlowup.Num.Cert.HB01234

/-- `ODChunk.ok` for this Big chunk, about `D ∈ [1.553974, 1.557974]`, against cell 1. -/
theorem dchB_theta_1p5539742_1p5579742_ok : dchB_theta_1p5539742_1p5579742.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [0.27, 0.45]` of HB01234 launches from cell 1's crossing. -/
theorem dchB_pos_0p27_0p45_ok : dchB_pos_0p27_0p45.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [0.45, 0.65]` of HB01234 launches from cell 1's crossing. -/
theorem dchB_pos_0p45_0p65_ok : dchB_pos_0p45_0p65.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [0.65, 0.9]` of HB01234 launches from cell 1's crossing. -/
theorem dchB_pos_0p65_0p9_ok : dchB_pos_0p65_0p9.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [0.9, 1.15]` of HB01234 launches from cell 1's crossing. -/
theorem dchB_pos_0p9_1p15_ok : dchB_pos_0p9_1p15.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.15, 1.4]` of HB01234 launches from cell 1's crossing. -/
theorem dchB_pos_1p15_1p4_ok : dchB_pos_1p15_1p4.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.4, 1.45]` of HB01234 launches from cell 1's crossing. -/
theorem dchB_pos_1p4_1p45_ok : dchB_pos_1p4_1p45.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.45, 1.48]` of HB01234 launches from cell 1's crossing. -/
theorem dchB_pos_1p45_1p48_ok : dchB_pos_1p45_1p48.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.48, 1.5]` of HB01234 launches from cell 1's crossing. -/
theorem dchB_pos_1p48_1p5_ok : dchB_pos_1p48_1p5.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Big chunk, about `D ∈ [1.5, 1.505974]`, against cell 1. -/
theorem dchB_pos_1p5_1p5059742_ok : dchB_pos_1p5_1p5059742.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Big chunk, about `D ∈ [1.505974, 1.51]`, against cell 1. -/
theorem dchB_land_1p5059742_1p51_ok : dchB_land_1p5059742_1p51.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.51, 1.52]` of HB01234 launches from cell 1's crossing. -/
theorem dchB_land_1p51_1p52_ok : dchB_land_1p51_1p52.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.52, 1.53]` of HB01234 launches from cell 1's crossing. -/
theorem dchB_land_1p52_1p53_ok : dchB_land_1p52_1p53.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.53, 1.54]` of HB01234 launches from cell 1's crossing. -/
theorem dchB_land_1p53_1p54_ok : dchB_land_1p53_1p54.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Big chunk, about `D ∈ [1.54, 1.553974]`, against cell 1. -/
theorem dchB_land_1p54_1p5539742_ok : dchB_land_1p54_1p5539742.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk about `D = 1.553974` of HB01234 launches from cell 1's crossing. -/
theorem dchB_neg_1p5539742_1p5539742_ok : dchB_neg_1p5539742_1p5539742.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- Every Big dressed chunk passes `ODChunk.ok` for cell 1 and `pCheckPiece` piecewise. -/
theorem okB_all : ∀ ch ∈ SubBox0.thB ++ SubBox0.posB ++ SubBox0.landB ++ [SubBox0.negB], ch.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true ∧ ∀ pc ∈ ch.pcs, pCheckPiece (otField3P hTab) ch.Om ch.P pc = true := by
  unfold SubBox0.thB SubBox0.posB SubBox0.landB
  simp only [List.cons_append, List.nil_append]
  exact List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p27_0p45_ok, db3_pos_0p27_0p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p45_0p65_ok, db3_pos_0p45_0p65_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p65_0p9_ok, db3_pos_0p65_0p9_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p9_1p15_ok, db3_pos_0p9_1p15_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p15_1p4_ok, db3_pos_1p15_1p4_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p4_1p45_ok, db3_pos_1p4_1p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p45_1p48_ok, db3_pos_1p45_1p48_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p48_1p5_ok, db3_pos_1p48_1p5_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p5_1p5059742_ok, db3_pos_1p5_1p5059742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p5059742_1p51_ok, db3_land_1p5059742_1p51_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p51_1p52_ok, db3_land_1p51_1p52_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p52_1p53_ok, db3_land_1p52_1p53_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p53_1p54_ok, db3_land_1p53_1p54_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p54_1p5539742_ok, db3_land_1p54_1p5539742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_theta_1p5539742_1p5579742_ok, db3_theta_1p5539742_1p5579742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p27_0p45_ok, db3_pos_0p27_0p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p45_0p65_ok, db3_pos_0p45_0p65_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p65_0p9_ok, db3_pos_0p65_0p9_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p9_1p15_ok, db3_pos_0p9_1p15_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p15_1p4_ok, db3_pos_1p15_1p4_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p4_1p45_ok, db3_pos_1p4_1p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p45_1p48_ok, db3_pos_1p45_1p48_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p48_1p5_ok, db3_pos_1p48_1p5_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p5_1p5059742_ok, db3_pos_1p5_1p5059742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p5059742_1p51_ok, db3_land_1p5059742_1p51_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p51_1p52_ok, db3_land_1p51_1p52_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p52_1p53_ok, db3_land_1p52_1p53_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p53_1p54_ok, db3_land_1p53_1p54_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p54_1p5539742_ok, db3_land_1p54_1p5539742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_neg_1p5539742_1p5539742_ok, db3_neg_1p5539742_1p5539742_all⟩, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end BoussinesqBlowup.Num.Cert.SubBox1
