/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Leaves.R06
import AffineCore.Gauge.Framework.Ladder.RowV34

/-!
# Proposition 4.11, row E4: `sin` of the older tilts

From the ladders of the tilts (`V3_1`) and their small size (`V3_small`), `sin φ_p` is laddered on
both phases with the Bell constants `C.bell` and the same sizes and weights
(`VorticitySinTiltMemberStatement.proof`).
-/

public section

noncomputable section
open Set

namespace AffineCore

namespace VorticitySinTiltMemberStatement

open MasterRun Ladders TimeRegularity

/-- If `f` is laddered with size `S` and `2 Ŝ ≤ 1`, then `sin f` is laddered with constants
`C.bell`. -/
private theorem V3_2_part {C : CSeq} {n : ℕ} {a b : ℝ} {f : ℝ → ℝ} {S : ℝ} {Lam : Ladder}
    (hf : LadderMem C n a b f S Lam) (hsmall : 2 * hatS S Lam ≤ 1) :
    LadderMem C.bell n a b (fun t ↦ Real.sin (f t)) S Lam :=
  hf.sin_small (le_hatS_right S Lam) hsmall fun _ ht ↦ Real.abs_sin_le_abs.trans (hf.size_abs ht)

end VorticitySinTiltMemberStatement

/-- The leaf `V3_2` of Proposition 4.11. -/
theorem VorticitySinTiltMemberStatement.proof : VorticitySinTiltMemberStatement :=
  fun _ _ _ _ _ _ _ _ _ hphi hsmall ↦
    ⟨AffineCore.VorticitySinTiltMemberStatement.V3_2_part hphi.1 hsmall.1,
      AffineCore.VorticitySinTiltMemberStatement.V3_2_part hphi.2 hsmall.2⟩

end AffineCore

end
