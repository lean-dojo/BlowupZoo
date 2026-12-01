/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DPreBig
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_theta_1p5579742_1p5579742
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_pos_0p27_0p45
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_pos_0p45_0p65
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_pos_0p65_0p9
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_pos_0p9_1p15
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_pos_1p15_1p4
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_pos_1p4_1p45
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_pos_1p45_1p48
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_pos_1p48_1p5
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_pos_1p5_1p505
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_pos_1p505_1p5099742
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_land_1p5099742_1p52
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_land_1p52_1p53
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_land_1p53_1p54
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_land_1p54_1p55
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_land_1p55_1p5579742
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_neg_1p5579742_1p5579742

/-!
# Dressed cell 5, Big over-tilt chunks

For each dressed Big chunk of HB567 the kernel decides `ODChunk.ok` against the Big crossing data
`cB` of cell 5: chain, barriers, launch, parameter and perturbation boxes. `okB_all` collects them
with the piece checks of HB567. The chunk lists, their covers and the sign, landing and W5 checks
are the same for all cells of HB567 and are proved here once.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox5
open BoussinesqBlowup.Num.Cert.HB567

/-- `ODChunk.ok` for this Big chunk, about `D ∈ [1.557974, 1.557974]`, against cell 5. -/
theorem dchB_theta_1p5579742_1p5579742_ok : dchB_theta_1p5579742_1p5579742.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [0.27, 0.45]` of HB567 launches from cell 5's crossing. -/
theorem dchB_pos_0p27_0p45_ok : dchB_pos_0p27_0p45.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [0.45, 0.65]` of HB567 launches from cell 5's crossing. -/
theorem dchB_pos_0p45_0p65_ok : dchB_pos_0p45_0p65.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [0.65, 0.9]` of HB567 launches from cell 5's crossing. -/
theorem dchB_pos_0p65_0p9_ok : dchB_pos_0p65_0p9.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [0.9, 1.15]` of HB567 launches from cell 5's crossing. -/
theorem dchB_pos_0p9_1p15_ok : dchB_pos_0p9_1p15.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.15, 1.4]` of HB567 launches from cell 5's crossing. -/
theorem dchB_pos_1p15_1p4_ok : dchB_pos_1p15_1p4.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.4, 1.45]` of HB567 launches from cell 5's crossing. -/
theorem dchB_pos_1p4_1p45_ok : dchB_pos_1p4_1p45.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.45, 1.48]` of HB567 launches from cell 5's crossing. -/
theorem dchB_pos_1p45_1p48_ok : dchB_pos_1p45_1p48.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.48, 1.5]` of HB567 launches from cell 5's crossing. -/
theorem dchB_pos_1p48_1p5_ok : dchB_pos_1p48_1p5.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.5, 1.505]` of HB567 launches from cell 5's crossing. -/
theorem dchB_pos_1p5_1p505_ok : dchB_pos_1p5_1p505.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Big chunk, about `D ∈ [1.505, 1.509974]`, against cell 5. -/
theorem dchB_pos_1p505_1p5099742_ok : dchB_pos_1p505_1p5099742.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Big chunk, about `D ∈ [1.509974, 1.52]`, against cell 5. -/
theorem dchB_land_1p5099742_1p52_ok : dchB_land_1p5099742_1p52.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.52, 1.53]` of HB567 launches from cell 5's crossing. -/
theorem dchB_land_1p52_1p53_ok : dchB_land_1p52_1p53.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.53, 1.54]` of HB567 launches from cell 5's crossing. -/
theorem dchB_land_1p53_1p54_ok : dchB_land_1p53_1p54.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk `D ∈ [1.54, 1.55]` of HB567 launches from cell 5's crossing. -/
theorem dchB_land_1p54_1p55_ok : dchB_land_1p54_1p55.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok` for this Big chunk, about `D ∈ [1.55, 1.557974]`, against cell 5. -/
theorem dchB_land_1p55_1p5579742_ok : dchB_land_1p55_1p5579742.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- `ODChunk.ok`: Big chunk about `D = 1.557974` of HB567 launches from cell 5's crossing. -/
theorem dchB_neg_1p5579742_1p5579742_ok : dchB_neg_1p5579742_1p5579742.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true := by
  decide +kernel

/-- Lower end of the Big landing bracket, about `1.509974`, the value of `rbZlo` here. -/
@[expose] def zloBq : ℚ := (1621322447 : ℚ) / 1073741824
/-- Upper end of the Big landing bracket, about `1.557974`, the value of `rbZhi` here. -/
@[expose] def zhiBq : ℚ := (836431027 : ℚ) / 536870912
/-- The dressed chunks of the big tube for the θ cover. These lists and their covers are
the same for sub-boxes 5 to 7, which use them from here. -/
@[expose]
def thB : List ODChunk := [dchB_pos_0p27_0p45, dchB_pos_0p45_0p65, dchB_pos_0p65_0p9, dchB_pos_0p9_1p15, dchB_pos_1p15_1p4, dchB_pos_1p4_1p45, dchB_pos_1p45_1p48, dchB_pos_1p48_1p5, dchB_pos_1p5_1p505, dchB_pos_1p505_1p5099742, dchB_land_1p5099742_1p52, dchB_land_1p52_1p53, dchB_land_1p53_1p54, dchB_land_1p54_1p55, dchB_land_1p55_1p5579742, dchB_theta_1p5579742_1p5579742]
/-- The Big dressed chunks of the positive cover, used by cells 5 to 7. -/
@[expose]
def posB : List ODChunk := [dchB_pos_0p27_0p45, dchB_pos_0p45_0p65, dchB_pos_0p65_0p9, dchB_pos_0p9_1p15, dchB_pos_1p15_1p4, dchB_pos_1p4_1p45, dchB_pos_1p45_1p48, dchB_pos_1p48_1p5, dchB_pos_1p5_1p505, dchB_pos_1p505_1p5099742]
/-- The Big dressed chunks of the landing cover, used by cells 5 to 7. -/
@[expose]
def landB : List ODChunk := [dchB_land_1p5099742_1p52, dchB_land_1p52_1p53, dchB_land_1p53_1p54, dchB_land_1p54_1p55, dchB_land_1p55_1p5579742]
/-- The Big dressed chunk that contains `zhiBq`, where the landing slope is negative. -/
@[expose] def negB : ODChunk := dchB_neg_1p5579742_1p5579742

/-- `dChunksCover`: the Big θ chunks cover `[0.27, 6691448220 / 2^32]`. -/
theorem thB_cov : dChunksCover thB 0.27 (6691448220 / 2 ^ 32) = true := by decide +kernel
/-- `dChunksCover`: the Big positive chunks cover `[0.27, zloBq]`. -/
theorem posB_cov : dChunksCover posB 0.27 zloBq = true := by decide +kernel
/-- `dChunksCover`: the Big landing chunks cover `[zloBq, zhiBq]`. -/
theorem landB_cov : dChunksCover landB zloBq zhiBq = true := by decide +kernel
/-- The Big negative chunk contains `zhiBq`. -/
theorem negB_z : negB.Da ≤ zhiBq ∧ zhiBq ≤ negB.Db := by decide +kernel
/-- The Big negative chunk passes `negOK`. -/
theorem dchB_neg_ok : negB.negOK = true := dchB_neg_1p5579742_1p5579742_neg

/-- Every Big dressed chunk passes `ODChunk.ok` for cell 5 and `pCheckPiece` piecewise. -/
theorem okB_all : ∀ ch ∈ thB ++ posB ++ landB ++ [negB], ch.ok hTab cB (0.0015 : ℚ) (0.002 : ℚ) = true ∧ ∀ pc ∈ ch.pcs, pCheckPiece (otField3P hTab) ch.Om ch.P pc = true := by
  unfold thB posB landB
  simp only [List.cons_append, List.nil_append]
  exact List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p27_0p45_ok, db3_pos_0p27_0p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p45_0p65_ok, db3_pos_0p45_0p65_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p65_0p9_ok, db3_pos_0p65_0p9_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p9_1p15_ok, db3_pos_0p9_1p15_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p15_1p4_ok, db3_pos_1p15_1p4_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p4_1p45_ok, db3_pos_1p4_1p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p45_1p48_ok, db3_pos_1p45_1p48_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p48_1p5_ok, db3_pos_1p48_1p5_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p5_1p505_ok, db3_pos_1p5_1p505_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p505_1p5099742_ok, db3_pos_1p505_1p5099742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p5099742_1p52_ok, db3_land_1p5099742_1p52_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p52_1p53_ok, db3_land_1p52_1p53_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p53_1p54_ok, db3_land_1p53_1p54_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p54_1p55_ok, db3_land_1p54_1p55_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p55_1p5579742_ok, db3_land_1p55_1p5579742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_theta_1p5579742_1p5579742_ok, db3_theta_1p5579742_1p5579742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p27_0p45_ok, db3_pos_0p27_0p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p45_0p65_ok, db3_pos_0p45_0p65_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p65_0p9_ok, db3_pos_0p65_0p9_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_0p9_1p15_ok, db3_pos_0p9_1p15_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p15_1p4_ok, db3_pos_1p15_1p4_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p4_1p45_ok, db3_pos_1p4_1p45_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p45_1p48_ok, db3_pos_1p45_1p48_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p48_1p5_ok, db3_pos_1p48_1p5_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p5_1p505_ok, db3_pos_1p5_1p505_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_pos_1p505_1p5099742_ok, db3_pos_1p505_1p5099742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p5099742_1p52_ok, db3_land_1p5099742_1p52_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p52_1p53_ok, db3_land_1p52_1p53_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p53_1p54_ok, db3_land_1p53_1p54_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p54_1p55_ok, db3_land_1p54_1p55_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_land_1p55_1p5579742_ok, db3_land_1p55_1p5579742_all⟩, List.forall_mem_cons.mpr ⟨⟨dchB_neg_1p5579742_1p5579742_ok, db3_neg_1p5579742_1p5579742_all⟩, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Every Big positive chunk passes `posOK`. -/
theorem posB_all : ∀ ch ∈ posB, ch.posOK = true := by
  unfold posB
  exact List.forall_mem_cons.mpr ⟨dchB_pos_0p27_0p45_pos, List.forall_mem_cons.mpr ⟨dchB_pos_0p45_0p65_pos, List.forall_mem_cons.mpr ⟨dchB_pos_0p65_0p9_pos, List.forall_mem_cons.mpr ⟨dchB_pos_0p9_1p15_pos, List.forall_mem_cons.mpr ⟨dchB_pos_1p15_1p4_pos, List.forall_mem_cons.mpr ⟨dchB_pos_1p4_1p45_pos, List.forall_mem_cons.mpr ⟨dchB_pos_1p45_1p48_pos, List.forall_mem_cons.mpr ⟨dchB_pos_1p48_1p5_pos, List.forall_mem_cons.mpr ⟨dchB_pos_1p5_1p505_pos, List.forall_mem_cons.mpr ⟨dchB_pos_1p505_1p5099742_pos, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Every Big landing chunk passes `landOK`. -/
theorem landB_all : ∀ ch ∈ landB, ch.landOK hTab = true := by
  unfold landB
  exact List.forall_mem_cons.mpr ⟨dchB_land_1p5099742_1p52_land, List.forall_mem_cons.mpr ⟨dchB_land_1p52_1p53_land, List.forall_mem_cons.mpr ⟨dchB_land_1p53_1p54_land, List.forall_mem_cons.mpr ⟨dchB_land_1p54_1p55_land, List.forall_mem_cons.mpr ⟨dchB_land_1p55_1p5579742_land, List.forall_mem_nil _⟩⟩⟩⟩⟩

/-- Every Big landing chunk passes the realized W5 reading `w5PReadOK`. -/
theorem w5B_all : ∀ ch ∈ landB, w5PReadOK hTab 0.0015 0.00175 0.0015 ch.P ch.pcs ch.whi = true := by
  unfold landB
  exact List.forall_mem_cons.mpr ⟨dchB_land_1p5099742_1p52_w5, List.forall_mem_cons.mpr ⟨dchB_land_1p52_1p53_w5, List.forall_mem_cons.mpr ⟨dchB_land_1p53_1p54_w5, List.forall_mem_cons.mpr ⟨dchB_land_1p54_1p55_w5, List.forall_mem_cons.mpr ⟨dchB_land_1p55_1p5579742_w5, List.forall_mem_nil _⟩⟩⟩⟩⟩

end BoussinesqBlowup.Num.Cert.SubBox5
