/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth

/-!
# Arithmetic for the steer frame boxes

Small inequalities that turn normalised bands into the edges of the steer boxes: a vorticity `Ω / σ`
in `[wLo, wHi]` gives `Ω` in `[omLo σ, omHi σ]`, a log drift `r` of the covector length gives the
window `[lo e^{-r}, hi e^r]`, and a ratio `z / χ1` in its band gives the covector length edges.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverSFrame

/-- If `Ω / σ ≥ wLo ≥ omLo` with `σ > 0`, then `Ω ≥ omLo σ`. -/
theorem omegaPrev_lower_of {σ Ω wLo omLo : ℝ} (hσ : 0 < σ) (hW : wLo ≤ Ω / σ) (hbud : omLo ≤ wLo) :
    omLo * σ ≤ Ω := by
  have h := (le_div_iff₀ hσ).1 (hbud.trans hW)
  linarith

/-- If `Ω / σ ≤ wHi ≤ omHi` with `σ > 0`, then `Ω ≤ omHi σ`. -/
theorem omegaPrev_upper_of {σ Ω wHi omHi : ℝ} (hσ : 0 < σ) (hW : Ω / σ ≤ wHi) (hbud : wHi ≤ omHi) :
    Ω ≤ omHi * σ := by
  have h := (div_le_iff₀ hσ).1 (hW.trans hbud)
  linarith

/-- If `χa ∈ [lo, hi]` and `|log χ1 - log χa| ≤ r`, then `χ1 ∈ [lo e^{-r}, hi e^r]`. -/
theorem chi1_window_of {χa χ1 lo hi r : ℝ} (hlo : 0 < lo) (ha : lo ≤ χa ∧ χa ≤ hi) (hχ1 : 0 < χ1)
    (hρ : -r ≤ Real.log χ1 - Real.log χa ∧ Real.log χ1 - Real.log χa ≤ r) :
    lo * Real.exp (-r) ≤ χ1 ∧ χ1 ≤ hi * Real.exp r := by
  have hχa : 0 < χa := lt_of_lt_of_le hlo ha.1
  have hlog : Real.log χ1 - Real.log χa = Real.log (χ1 / χa) := (Real.log_div hχ1.ne' hχa.ne').symm
  rw [hlog] at hρ
  have hq : 0 < χ1 / χa := div_pos hχ1 hχa
  have h1 : Real.exp (-r) ≤ χ1 / χa := by
    rw [← Real.exp_log hq]
    exact Real.exp_le_exp.2 hρ.1
  have h2 : χ1 / χa ≤ Real.exp r := by
    rw [← Real.exp_log hq]
    exact Real.exp_le_exp.2 hρ.2
  rw [le_div_iff₀ hχa] at h1
  rw [div_le_iff₀ hχa] at h2
  constructor
  · calc lo * Real.exp (-r) ≤ χa * Real.exp (-r) :=
        mul_le_mul_of_nonneg_right ha.1 (Real.exp_pos _).le
      _ = Real.exp (-r) * χa := mul_comm _ _
      _ ≤ χ1 := h1
  · calc χ1 ≤ Real.exp r * χa := h2
      _ ≤ Real.exp r * hi := mul_le_mul_of_nonneg_left ha.2 (Real.exp_pos _).le
      _ = hi * Real.exp r := mul_comm _ _

/-- If `z / χ1 ≥ rLo ≥ 0`, `χ1 ≥ χlo` and `lenLo ≤ rLo χlo`, then `z ≥ lenLo`. -/
theorem zetaLen_lower_of {z χ1 rLo χlo lenLo : ℝ} (hχ1 : 0 < χ1) (hr : rLo ≤ z / χ1) (hr0 : 0 ≤ rLo)
    (hχ : χlo ≤ χ1) (hbud : lenLo ≤ rLo * χlo) : lenLo ≤ z := by
  have h := (le_div_iff₀ hχ1).1 hr
  nlinarith

/-- If `z / χ1 ≤ rHi`, `χ1 ≤ χhi` and `rHi χhi ≤ lenHi`, then `z ≤ lenHi`. -/
theorem zetaLen_upper_of {z χ1 rHi χhi lenHi : ℝ} (hχ1 : 0 < χ1) (hz : 0 ≤ z) (hr : z / χ1 ≤ rHi)
    (hχ : χ1 ≤ χhi) (hbud : rHi * χhi ≤ lenHi) : z ≤ lenHi := by
  have h := (div_le_iff₀ hχ1).1 hr
  nlinarith

end RecoverSFrame
end StageAux
end Skeleton
end AffineCore
