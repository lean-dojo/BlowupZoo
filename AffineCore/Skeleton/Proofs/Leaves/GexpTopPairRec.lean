/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ScheduleAux

public import AffineCore.Skeleton.Leaves.GExpansionRec

/-!
# The top pair along the growth phase

We prove `GexpTopPairRec`: along a generic growth run on which `-Θ > 0` and the slope `Ω/Θ` lies in
`[0, (1 + ν) u*]`, and with the window `1 ± K_u εs` for `u*`, the vorticity of the top layer obeys
`|Ω| ≤ (1 + K εs) N (-Θ) / σ` whenever `(1 + ν)(1 + K_u εs)(1 + 2 kGrowthDrift εs) ≤ 1 + K εs`.
-/

public section

open Set

namespace AffineCore.Leaves

open Protocol Skeleton.StageAux Skeleton.StageAux.RecoverGTop in
open Skeleton.StageAux.BoxesGrowth in
/-- The top pair bound `TopPairAlong` follows from the slope tracking, the `u*` window and the
budget on `ν`, `K_u` and `K`. -/
theorem GexpTopPairRec.proof : GexpTopPairRec := by
  intro d c x ν Ku K hst hA htrack hU hν hKu hprod
  have hF := hA.2.2.2
  have hv := growthValues_ofLetters d hst.hcGeq
  have hεs : 0 < d.epsS := hst.hεs
  have hσ : 0 < sigJ d := by
    unfold sigJ
    exact hst.hH.sigma_pos d.j (Nat.lt_succ_self _)
  have hN : 0 ≤ NTopG d := by
    unfold NTopG
    exact zero_le_one.trans (ScheduleAux.one_le_N d.P d.N1
      (ScheduleAux.one_le_N0 d.P hst.hP.one_le_A0) hst.hN1.le (d.j + 1))
  intro t ht
  set χ := ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖
  set P := Readings.Pamp (x t) (Fin.last d.j) with hPdef
  set u := Readings.slope (x t) (Fin.last d.j) with hudef
  set us := Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)
  obtain ⟨hP, hu0, hu⟩ := htrack t ht
  have hχ : χ ≤ 1 + 2 * (d.L.kGrowthDrift * d.epsS) := by
    have h2 := (hF t ht).chi.2
    have hhi : (specChi d.cG d.pd d.j).hi' = d.cG.box.chiHiR := rfl
    have hf : (specChi d.cG d.pd d.j).f (x t) = χ := rfl
    rw [hhi, hf, hv.chiHiR] at h2
    exact h2
  have hΘ : (x t).Theta (Fin.last d.j) = -P := by
    simp only [hPdef, Readings.Pamp, neg_neg]
  have habs : |(x t).Omega (Fin.last d.j)| = u * P := by
    have hΘne : (x t).Theta (Fin.last d.j) ≠ 0 := by rw [hΘ]; linarith
    have hΩ : (x t).Omega (Fin.last d.j) = u * (x t).Theta (Fin.last d.j) := by
      simp only [hudef, Readings.slope]; field_simp
    rw [hΩ, hΘ, mul_neg, abs_neg, abs_of_nonneg (mul_nonneg hu0 hP.le)]
  obtain ⟨-, hus⟩ := hU t ht
  have h1 : 0 ≤ 1 + Ku * d.epsS := by nlinarith
  have hbase : 0 ≤ NTopG d / sigJ d := div_nonneg hN hσ.le
  have hus' :
      us ≤ (1 + Ku * d.epsS) * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) * (NTopG d / sigJ d) := by
    calc us ≤ (1 + Ku * d.epsS) * (NTopG d * χ / sigJ d) := hus
      _ = (1 + Ku * d.epsS) * χ * (NTopG d / sigJ d) := by ring
      _ ≤ (1 + Ku * d.epsS) * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) * (NTopG d / sigJ d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχ h1) hbase
  have huK : u ≤ (1 + K * d.epsS) * (NTopG d / sigJ d) := by
    calc u ≤ (1 + ν) * us := hu
      _ ≤ (1 + ν) * ((1 + Ku * d.epsS) * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) *
            (NTopG d / sigJ d)) := mul_le_mul_of_nonneg_left hus' (by linarith)
      _ = ((1 + ν) * (1 + Ku * d.epsS) * (1 + 2 * (d.L.kGrowthDrift * d.epsS))) *
            (NTopG d / sigJ d) := by ring
      _ ≤ (1 + K * d.epsS) * (NTopG d / sigJ d) := mul_le_mul_of_nonneg_right hprod hbase
  rw [habs]
  calc u * P ≤ (1 + K * d.epsS) * (NTopG d / sigJ d) * P := mul_le_mul_of_nonneg_right huK hP.le
    _ = (1 + K * d.epsS) * NTopG d * P / sigJ d := by field_simp

end AffineCore.Leaves
