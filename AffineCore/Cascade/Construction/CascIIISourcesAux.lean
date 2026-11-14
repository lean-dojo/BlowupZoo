/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Construction.CascIIITableAux
public import AffineCore.Cascade.Framework.Operators
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The sources in their classes for part (iii)

From the uniform bounds of Proposition 5.7 (i), the temperature and vorticity sources of every level
`1 ≤ n < 4k_m + 21` lie in `YMem` at every order `kk ≤ k_m` with amplitude
`sfrak n kk Ystar δ^n piL⁻²` (`casc_iii_src_sources`). The order budget fits because
`kk + 2n + 1 ≤ rStar k m`.
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Construction.Cascade.CascIIISourcesAux

open AffineCore AffineCore.Cascade AffineCore.Construction.Cascade.CascIIITableAux

/-- `kk + 2n + 1 ≤ rStar k m` for `kk ≤ k_m` and `n < 4k_m + 21`. -/
private theorem casc_iii_src_budget {k : ℕ → ℕ} {m kk n : ℕ} (hkk : kk ≤ k m)
    (hn : n < 4 * k m + 21) :
    kk + 2 * n + 1 ≤ rStar k m := by
  have : rStar k m = 9 * k m + 41 := rfl
  omega

/-- `n ≤ 2J + 4` for `n < 4k_m + 21`. -/
private theorem casc_iii_src_le_twoJ {k : ℕ → ℕ} {m n : ℕ} (hn : n < 4 * k m + 21) :
    n ≤ 2 * J k m + 4 := by
  have : J k m = 2 * k m + 8 := rfl
  omega

/-- The `δ` of the layer scales is the level gain of the stage. -/
private theorem casc_iii_src_delta_eq {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout} {m : ℕ}
    {Sc : CascadeClasses.Scales} (hSc : IsLayerScales P N1 S m Sc) :
    Sc.delta = levelGain P N1 m := by
  obtain ⟨⟨-, -, -, -, hpi, -⟩, hN, -, -, -⟩ := hSc
  change Sc.toFrame.piL ^ 5 * Sc.N ^ (-(7 : ℝ) / 8)
    = gaugePi P N1 m ^ levelGainExp * N P N1 m ^ (-thetaStarExp)
  rw [hpi, hN]
  simp only [levelGainExp, thetaStarExp]
  norm_num

/-- Given Proposition 5.7 (i) at stage `m`, the two sources of every level `1 ≤ n < 4k_m + 21` lie
in `YMem` at every order `kk ≤ k_m` with amplitude `sfrak n kk Ystar δ^n piL⁻²`. -/
theorem casc_iii_src_sources {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb : ℕ → ℝ} {LC : LevelTableCoeffs} (hLC : LC.CoeffsNonneg)
    {L : LayerCoeffs} {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair}
    (hSc : IsLayerScales P N1 S m Sc)
    (h57 : LevelBounds Sc.toFrame L (levelGain P N1 m) Sc.Ystar (J k m) (rStar k m) (k m)
      LC (pfrak W Cb) (truncLv Y (J k m + 1))) :
    ∀ kk : ℕ, kk ≤ k m → ∀ n ∈ Finset.Ico 1 (4 * k m + 21),
      AffineCore.CascadeClasses.YMem Sc.toFrame Sc.wt
          ((casc_iii_coeffsOf LC hLC).sfrak n kk * Sc.Ystar * Sc.delta ^ n
            * (Sc.piL ^ 2)⁻¹) kk (Stheta L (truncLv Y (J k m + 1)) n) ∧
        AffineCore.CascadeClasses.YMem Sc.toFrame Sc.wt
          ((casc_iii_coeffsOf LC hLC).sfrak n kk * Sc.Ystar * Sc.delta ^ n
            * (Sc.piL ^ 2)⁻¹) kk (Stomega L (truncLv Y (J k m + 1)) n) := by
  intro kk hkk n hn
  obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.1 hn
  have hr : kk + 2 * n + 1 ≤ rStar k m := casc_iii_src_budget hkk hn2
  have hamp : (casc_iii_coeffsOf LC hLC).sfrak n kk * Sc.Ystar * Sc.delta ^ n
        * (Sc.piL ^ 2)⁻¹
      = LC.frakS n kk * Sc.Ystar * levelGain P N1 m ^ n * (Sc.toFrame.piL ^ 2)⁻¹ := by
    rw [← casc_iii_frakS_eq, casc_iii_src_delta_eq hSc]
  rw [hamp]
  by_cases hJ : n ≤ J k m
  · obtain ⟨h1, h2⟩ := h57.2.2.1 n kk hn1 hJ hr
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := h57.2.2.2 n kk (not_le.1 hJ) (casc_iii_src_le_twoJ hn2) hr
    exact ⟨h1, h2⟩

end AffineCore.Construction.Cascade.CascIIISourcesAux
