/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Facts

/-!
# Facts about the constants built from the letters

We prove `ConstsFactsOfLetters`: for valid windows and stage letters and an error size small enough,
the constants `HypConsts.ofLetters` of the induction hypothesis have positive clock and length
floors below their ceilings, a positive vertical floor and a positive frame constant.
-/

public section

noncomputable section

namespace AffineCore
namespace Leaves

/-- The constants built from valid letters with `SmallEnough` satisfy `ConstsFacts`. -/
theorem ConstsFactsOfLetters.proof : ConstsFactsOfLetters := by
  intro W L P ε εs hW hL hεs hsmall
  have hz : L.kZetaLen * εs ≤ 1 / 2 := hsmall.zetaLen_half
  have hk : 0 < L.kZetaLen * εs := mul_pos hL.kZetaLen_pos hεs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < W.cSig
    exact Real.exp_pos _
  · change W.cSig ≤ W.CSig
    unfold LemmaSWindows.cSig LemmaSWindows.CSig
    have hI := Skeleton.StageAux.I0_le_one
    have h1 : W.Glo ≤ W.Ghi := by linarith [hW.Glo_lt, hW.Ghi_gt, hW.vbar_gt]
    have h2 : Real.exp W.Glo ≤ Real.exp W.Ghi := Real.exp_le_exp.2 h1
    have h3 : (1 : ℝ) ≤ W.zetaHi := by linarith [hW.zetaHi_gt]
    calc Real.exp W.Glo ≤ 1 * Real.exp W.Ghi := by simpa using h2
      _ ≤ W.zetaHi * Real.exp W.Ghi := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  · change 0 < 1 - L.kZetaLen * εs
    linarith
  · change 1 - L.kZetaLen * εs ≤ 3 / 2 + L.kZetaLen * εs
    linarith
  · change 0 < W.zeta2Lo
    exact hW.zeta2Lo_pos
  · change 0 < W.CK
    unfold LemmaSWindows.CK
    exact div_pos (by linarith [hW.zetaHi_gt]) (pow_pos hW.zetaLo_pos 2)

end Leaves
end AffineCore
