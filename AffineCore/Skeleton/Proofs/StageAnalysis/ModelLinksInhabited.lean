/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Proofs.StageAnalysis.ModelLinksInhabited.Witness

/-!
# Stage letters from the parts of Lemma 4.15

We prove `ModelLinksInhabited.proof`: given the parts of Lemma 4.15, every valid window and
admissible compatible design have valid stage letters that dominate them, and an `εs₀ > 0` with
`ModelLinks` for every `0 < εs ≤ εs₀`. The `link` lemmas (`link_landingW_0`, `link_C12_1`,
`link_steerMass_0`, ...) check that the witness letters absorb `K` times the model error
`1 + kRed + kChi1 + kW0 + kV0`, and `aux_le`, `aux_lt` turn the cap `εs₀` into the bound of that
error by each range `δ₀`. The witness letters are defined in
`AffineCore.Skeleton.Proofs.StageAnalysis.ModelLinksInhabited.Witness`.
-/

public section

noncomputable section
open Set Real MeasureTheory
namespace AffineCore
namespace StageAnalysis
namespace ModelLinksInhabited

/-- Link 0 of the `landingW` estimate: `K_landingW` times the model error
`1 + kRed + kChi1 + kW0 + kV0` plus `kBlendPrev` is at most `kOmegaLand` for the witness letters. -/
private theorem link_landingW_0 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.landingW * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendPrev W) ≤ modelLinksInhabitedKOmegaLand W P κ := by
  show κ.landingW * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendPrev W) ≤ modelLinksInhabitedKOmegaLand W P κ
  exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- Link 1 of the `landingW` estimate: `K_landingW` times the model error
`1 + kRed + kChi1 + kW0 + kV0` plus `kSigmaEps` is at most `kWitness` for the witness letters. -/
private theorem link_landingW_1 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.landingW * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKSigmaEps W P) ≤ modelLinksInhabitedKWitness W P κ := by
  show κ.landingW * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKSigmaEps W P) ≤ modelLinksInhabitedKWitness W P κ
  exact le_trans (le_rfl) (le_max_right _ _)

/-- Link 2 of the `landingW` estimate: `K_landingW` times the model error
`1 + kRed + kChi1 + kW0 + kV0` is at most `kDsym` divided by `3` for the witness letters. -/
private theorem link_landingW_2 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.landingW * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKDsym W P κ / 3 := by
  rw [le_div_iff₀ (show (0 : ℝ) < 3 by norm_num)]
  change (κ.landingW * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))) * 3 ≤
      modelLinksInhabitedKDsym W P κ
  exact le_trans (le_max_of_le_right (le_max_left _ _)) (le_max_right _ _)

/-- Link 0 of the `rhoSteer` estimate: `K_rhoSteer` times the model error
`1 + kRed + kChi1 + kW0 + kV0` is at most `kRhoLand` for the witness letters. -/
private theorem link_rhoSteer_0 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.rhoSteer * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKRhoLand W P κ := by
  show κ.rhoSteer * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKRhoLand W P κ
  exact le_trans (le_rfl) (le_max_right _ _)

/-- Link 0 of the `landingGain` estimate: `K_landingGain` times the model error
`1 + kRed + kChi1 + kW0 + kV0` plus `kBlendGain` is at most `kGain` for the witness letters. -/
private theorem link_landingGain_0 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.landingGain * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendGain W P) ≤ modelLinksInhabitedKGain W P κ := by
  show κ.landingGain * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendGain W P) ≤ modelLinksInhabitedKGain W P κ
  exact le_trans (le_rfl) (le_max_right _ _)

/-- Link 1 of the `landingGain` estimate: `K_landingGain` times the model error
`1 + kRed + kChi1 + kW0 + kV0` plus `kBlendGain` is at most `kGainAll` for the witness letters. -/
private theorem link_landingGain_1 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.landingGain * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendGain W P) ≤ modelLinksInhabitedKGainAll W P κ := by
  show κ.landingGain * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendGain W P) ≤ modelLinksInhabitedKGainAll W P κ
  exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- Link 2 of the `landingGain` estimate: `K_landingGain` times the model error
`1 + kRed + kChi1 + kW0 + kV0` plus `kBlendGain` and `kChi1` is at most `kAmpLand` divided by `2`
for the witness letters. -/
private theorem link_landingGain_2 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.landingGain * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendGain W P) + (kChi1 W) ≤
      modelLinksInhabitedKAmpLand W P κ / 2 := by
  rw [le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)]
  change (κ.landingGain * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendGain W P) + (kChi1 W)) * 2 ≤
      modelLinksInhabitedKAmpLand W P κ
  exact le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) (le_max_right _ _)

/-- Link 0 of the `mu` estimate: `K_mu` times the model error `1 + kRed + kChi1 + kW0 + kV0` is at
most `kMu` for the witness letters. -/
private theorem link_mu_0 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.mu * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKMu W P κ := by
  show κ.mu * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKMu W P κ
  exact le_trans (le_rfl) (le_max_right _ _)

/-- Link 0 of the `C1` estimate: `K_C1` times the model error `1 + kRed + kChi1 + kW0 + kV0` plus
`kBlendPrev` is at most `kOmegaPrev` divided by `3` for the witness letters. -/
private theorem link_C1_0 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.C1 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendPrev W) ≤ modelLinksInhabitedKOmegaPrev W P κ / 3 := by
  rw [le_div_iff₀ (show (0 : ℝ) < 3 by norm_num)]
  change (κ.C1 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendPrev W)) * 3 ≤ modelLinksInhabitedKOmegaPrev W P κ
  exact le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
      (le_max_right _ _)

/-- Link 0 of the `C2` estimate: `K_C2` times the model error `1 + kRed + kChi1 + kW0 + kV0` is at
most `kChi` divided by `3` for the witness letters. -/
private theorem link_C2_0 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.C2 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKChi W P κ / 3 := by
  rw [le_div_iff₀ (show (0 : ℝ) < 3 by norm_num)]
  change (κ.C2 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))) * 3 ≤
      modelLinksInhabitedKChi W P κ
  exact le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) (le_max_right _ _)

/-- Link 1 of the `C2` estimate: `K_C2` times the model error `1 + kRed + kChi1 + kW0 + kV0` plus
`kE4` and `kKappa` is at most `kPhiSteer` for the witness letters. -/
private theorem link_C2_1 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.C2 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKE4 W) + (modelLinksInhabitedKKappa W) ≤
      modelLinksInhabitedKPhiSteer W P κ := by
  show κ.C2 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKE4 W) + (modelLinksInhabitedKKappa W) ≤
      modelLinksInhabitedKPhiSteer W P κ
  exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)

/-- Link 0 of the `C3` estimate: `K_C3` times the model error `1 + kRed + kChi1 + kW0 + kV0` plus
`kBlendPrev` is at most `kOmegaLand` for the witness letters. -/
private theorem link_C3_0 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.C3 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendPrev W) ≤ modelLinksInhabitedKOmegaLand W P κ := by
  show κ.C3 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendPrev W) ≤ modelLinksInhabitedKOmegaLand W P κ
  exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)

/-- Link 0 of the `C5` estimate: `K_C5` times the model error `1 + kRed + kChi1 + kW0 + kV0` plus
`1` is at most `kSteerMass` for the witness letters. -/
private theorem link_C5_0 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.C5 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) + 1 ≤
      modelLinksInhabitedKSteerMass W P κ := by
  show κ.C5 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) + 1 ≤
      modelLinksInhabitedKSteerMass W P κ
  exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- Link 0 of the `C11` estimate: `K_C11` times the model error `1 + kRed + kChi1 + kW0 + kV0` is at
most `kOmegaPrev` divided by `3` for the witness letters. -/
private theorem link_C11_0 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.C11 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKOmegaPrev W P κ / 3 := by
  rw [le_div_iff₀ (show (0 : ℝ) < 3 by norm_num)]
  change (κ.C11 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))) * 3 ≤
      modelLinksInhabitedKOmegaPrev W P κ
  exact le_trans (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
      (le_max_right _ _)

/-- Link 1 of the `C11` estimate: `K_C11` times the model error `1 + kRed + kChi1 + kW0 + kV0` is at
most `kDsym` divided by `3` for the witness letters. -/
private theorem link_C11_1 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.C11 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKDsym W P κ / 3 := by
  rw [le_div_iff₀ (show (0 : ℝ) < 3 by norm_num)]
  change (κ.C11 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))) * 3 ≤
      modelLinksInhabitedKDsym W P κ
  exact le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) (le_max_right _ _)

/-- Link 0 of the `C12` estimate: `K_C12` times the model error `1 + kRed + kChi1 + kW0 + kV0` is at
most `kChi` divided by `3` for the witness letters. -/
private theorem link_C12_0 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKChi W P κ / 3 := by
  rw [le_div_iff₀ (show (0 : ℝ) < 3 by norm_num)]
  change (κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))) * 3 ≤
      modelLinksInhabitedKChi W P κ
  exact le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_rfl))))
      (le_max_right _ _)

/-- Link 1 of the `C12` estimate: `kKappa + kChi1 + 1` plus `K_C12` times the model error
`1 + kRed + kChi1 + kW0 + kV0` is at most `kVarthetaLand` for the witness letters. -/
private theorem link_C12_1 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    (modelLinksInhabitedKKappa W) + (kChi1 W) + 1 +
      κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKVarthetaLand W P κ := by
  show (modelLinksInhabitedKKappa W) + (kChi1 W) + 1 +
      κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKVarthetaLand W P κ
  exact le_trans (le_rfl) (le_max_right _ _)

/-- Link 2 of the `C12` estimate: `kKappa + 1` plus `K_C12` times the model error
`1 + kRed + kChi1 + kW0 + kV0` is at most `kVarthetaHi` for the witness letters. -/
private theorem link_C12_2 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    (modelLinksInhabitedKKappa W) + 1 +
      κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKVarthetaHi W P κ := by
  show (modelLinksInhabitedKKappa W) + 1 +
      κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKVarthetaHi W P κ
  exact le_trans (le_max_of_le_right (le_max_of_le_right (le_rfl))) (le_max_right _ _)

/-- Link 3 of the `C12` estimate: `kKappa + 1` plus `K_C12` times the model error
`1 + kRed + kChi1 + kW0 + kV0` is at most `kVarthetaFloor` for the witness letters. -/
private theorem link_C12_3 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    (modelLinksInhabitedKKappa W) + 1 +
      κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKVarthetaFloor W P κ := by
  show (modelLinksInhabitedKKappa W) + 1 +
      κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKVarthetaFloor W P κ
  exact le_trans (le_max_of_le_right (le_max_of_le_right (le_rfl))) (le_max_right _ _)

/-- Link 4 of the `C12` estimate: `K_C12` times the model error `1 + kRed + kChi1 + kW0 + kV0` plus
`kChi1` is at most `kAmpLand` divided by `2` for the witness letters. -/
private theorem link_C12_4 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (kChi1 W) ≤ modelLinksInhabitedKAmpLand W P κ / 2 := by
  rw [le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)]
  change (κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (kChi1 W)) * 2 ≤ modelLinksInhabitedKAmpLand W P κ
  exact le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_rfl))))
      (le_max_right _ _)

/-- Link 0 of the `C13` estimate: `K_C13` times the model error `1 + kRed + kChi1 + kW0 + kV0` is at
most `kOmegaPrev` divided by `3` for the witness letters. -/
private theorem link_C13_0 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.C13 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKOmegaPrev W P κ / 3 := by
  rw [le_div_iff₀ (show (0 : ℝ) < 3 by norm_num)]
  change (κ.C13 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))) * 3 ≤
      modelLinksInhabitedKOmegaPrev W P κ
  exact le_trans (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_rfl))))))
      (le_max_right _ _)

/-- Link 1 of the `C13` estimate: `K_C13` times the model error `1 + kRed + kChi1 + kW0 + kV0` is at
most `kVsteer` for the witness letters. -/
private theorem link_C13_1 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.C13 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKVsteer W P κ := by
  show κ.C13 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKVsteer W P κ
  exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)

/-- Link 2 of the `C13` estimate: `K_C13` times the model error `1 + kRed + kChi1 + kW0 + kV0` is at
most `kDsym` divided by `3` for the witness letters. -/
private theorem link_C13_2 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.C13 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKDsym W P κ / 3 := by
  rw [le_div_iff₀ (show (0 : ℝ) < 3 by norm_num)]
  change (κ.C13 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))) * 3 ≤
      modelLinksInhabitedKDsym W P κ
  exact le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
      (le_max_right _ _)

/-- Link 0 of the `C14` estimate: `K_C14` times the model error `1 + kRed + kChi1 + kW0 + kV0` is at
most `kGainAll` for the witness letters. -/
private theorem link_C14_0 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.C14 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKGainAll W P κ := by
  show κ.C14 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKGainAll W P κ
  exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)

/-- Link 0 of the `steerMass` estimate: `K_steerMass` times the model error
`1 + kRed + kChi1 + kW0 + kV0` plus `2 kEpsA + 9 (2 kGrowthDrift + kBlendDrift) + 3 kOldGrad`
and `2 kBlendPrev + kE4 + 4 kChi1 + kGamma + 2` is at most `kSteerMass` for the witness letters. -/
private theorem link_steerMass_0 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.steerMass * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      2 * (modelLinksInhabitedKEpsA W) +
      9 * (2 * (modelLinksInhabitedKGrowthDrift W) + (modelLinksInhabitedKBlendDrift W)) +
      3 * (kOldGrad W) + 2 * (modelLinksInhabitedKBlendPrev W) +
      (modelLinksInhabitedKE4 W) + 4 * (kChi1 W) +
      (modelLinksInhabitedKGamma W) + 2 ≤ modelLinksInhabitedKSteerMass W P κ := by
  show κ.steerMass * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      2 * (modelLinksInhabitedKEpsA W) +
      9 * (2 * (modelLinksInhabitedKGrowthDrift W) + (modelLinksInhabitedKBlendDrift W)) +
      3 * (kOldGrad W) + 2 * (modelLinksInhabitedKBlendPrev W) +
      (modelLinksInhabitedKE4 W) + 4 * (kChi1 W) +
      (modelLinksInhabitedKGamma W) + 2 ≤ modelLinksInhabitedKSteerMass W P κ
  exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)

/-- Link 1 of the `steerMass` estimate: `K_steerMass` times the model error
`1 + kRed + kChi1 + kW0 + kV0` is at most `kDsym` for the witness letters. -/
private theorem link_steerMass_1 (W : StageWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    κ.steerMass * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKDsym W P κ := by
  show κ.steerMass * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) ≤
      modelLinksInhabitedKDsym W P κ
  exact le_trans (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_rfl))))) (le_max_right _ _)

/-- If `e ≤ d / (C + 1)` with `C ≥ 0` and `d > 0` then `C e ≤ d`, the step that turns the cap on
`εs` into `K δ ≤ δ₀`-type bounds. -/
private theorem aux_le {C d e : ℝ} (hC : 0 ≤ C) (hd : 0 < d)
    (h : e ≤ d / (C + 1)) : C * e ≤ d := by
  have h1 : C * e ≤ C * (d / (C + 1)) := mul_le_mul_of_nonneg_left h hC
  have h2 : C * (d / (C + 1)) ≤ d := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  exact h1.trans h2

/-- If `e ≤ d / (2 (C + 1))` with `C ≥ 0` and `d > 0` then `C e < d`, the strict form of
`aux_le`. -/
private theorem aux_lt {C d e : ℝ} (hC : 0 ≤ C) (hd : 0 < d)
    (h : e ≤ d / (2 * (C + 1))) : C * e < d := by
  have h1 : C * e ≤ C * (d / (2 * (C + 1))) := mul_le_mul_of_nonneg_left h hC
  have h2 : C * (d / (2 * (C + 1))) < d := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  exact lt_of_le_of_lt h1 h2

/-- Finitely many positive reals have a positive common lower bound. -/
private theorem exists_pos_le_all :
    ∀ l : List ℝ, (∀ x ∈ l, 0 < x) → ∃ ε₀ > 0, ∀ x ∈ l, ε₀ ≤ x
  | [], _ => ⟨1, one_pos, fun _ hx ↦ absurd hx List.not_mem_nil⟩
  | a :: l, h => by
    obtain ⟨ε, hε, hle⟩ := exists_pos_le_all l fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    refine ⟨min a ε, lt_min (h a List.mem_cons_self) hε, fun x hx ↦ ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle x hx)

end ModelLinksInhabited

open StageAnalysis.ModelLinksInhabited in
/-- The parts of Lemma 4.15 give valid dominating stage letters and a cap `εs₀ > 0` with
`ModelLinks` below it, for every valid window and admissible compatible design. -/
theorem ModelLinksInhabited.proof : ModelLinksInhabited := by
  intro W P hW hP hPW hLW hRho hLG hMu hES hC1 hC2 hC3 hC5 hC7 hC10 hC11 hC12 hC13 hC14 hSM
  have hpc : ProfileConditions (⟨P.eta, P.eta2⟩ : SteerProfiles) :=
    ⟨hP.eta_smooth, hP.eta_mono, hP.eta_zero, hP.eta_one, hP.eta2_smooth, hP.eta2_nonneg,
      hP.eta2_support, hP.eta2_integral⟩
  have hv := hW.vbar_gt
  have hvc := hPW.vbar_lt_cLam
  have hcv := hPW.cv_gt
  obtain ⟨K_landingW, hK_landingW, δ_landingW, hδ_landingW, hb_landingW⟩ :=
    hLW (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam W.vbar hpc hv
  obtain ⟨K_rhoSteer, hK_rhoSteer, δ_rhoSteer, hδ_rhoSteer, hb_rhoSteer⟩ :=
    hRho (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam hpc
  obtain ⟨K_landingGain, hK_landingGain, δ_landingGain, hδ_landingGain, hb_landingGain⟩ :=
    hLG (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam W.vbar hpc hv
  obtain ⟨K_mu, hK_mu, δ_mu, hδ_mu, hb_mu⟩ :=
    hMu (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam W.vbar hpc hv
  obtain ⟨K_endSign, hK_endSign, δ_endSign, hδ_endSign, hb_endSign⟩ :=
    hES (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam W.vbar hpc hv hvc
  obtain ⟨K_C1, hK_C1, δ_C1, hδ_C1, hb_C1⟩ := hC1 (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam hpc
  obtain ⟨K_C2, hK_C2, δ_C2, hδ_C2, hb_C2⟩ := hC2 (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam hpc
  obtain ⟨K_C3, hK_C3, δ_C3, hδ_C3, hb_C3⟩ := hC3 (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam hpc
  obtain ⟨K_C5, hK_C5, δ_C5, hδ_C5, hb_C5⟩ := hC5 (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam hpc
  obtain ⟨δ_C7, hδ_C7, hb_C7⟩ := hC7 (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam W.vbar hpc hv
  obtain ⟨δ_C10, hδ_C10, hb_C10⟩ := hC10 (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam hpc
  obtain ⟨K_C11, hK_C11, δ_C11, hδ_C11, hb_C11⟩ := hC11 (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam hpc
  obtain ⟨K_C12, hK_C12, δ_C12, hδ_C12, hb_C12⟩ := hC12 (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam hpc
  obtain ⟨K_C13, hK_C13, δ_C13, hδ_C13, hb_C13⟩ :=
    hC13 (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam W.vbar W.cv hpc hv hcv
  obtain ⟨K_C14, hK_C14, δ_C14, hδ_C14, hb_C14⟩ :=
    hC14 (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam W.vbar hpc hv
  obtain ⟨K_steerMass, hK_steerMass, δ_steerMass, hδ_steerMass, hb_steerMass⟩ :=
    hSM (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam hpc
  set κ : ModelLinksInhabitedKs :=
    ⟨K_landingW, K_rhoSteer, K_landingGain, K_mu, K_endSign, K_C1, K_C2, K_C3, K_C5, K_C11, K_C12,
        K_C13, K_C14, K_steerMass⟩
  set M : ℝ := 1 + modelLinksInhabitedKRed W P + kChi1 W + modelLinksInhabitedKW0 W +
    modelLinksInhabitedKV0 W P
  have hBnn : 0 ≤ M := by
    linarith [kRed_ge W P, kChi1_ge W, kW0_ge W, kV0_ge W P]
  have hKe : 0 ≤ κ.endSign * M := mul_nonneg hK_endSign hBnn
  have hKs : 0 ≤ κ.steerMass * M := mul_nonneg hK_steerMass hBnn
  have hEA : 0 ≤ modelLinksInhabitedKEpsA W + 2 * modelLinksInhabitedKGrowthDrift W +
      modelLinksInhabitedKBlendDrift W := by
    linarith [kEpsA_ge W, kGrowthDrift_ge W, kBlendDrift_ge W]
  have hChi : 0 ≤ kChi1 W := by linarith [kChi1_ge W]
  have hcv' : 0 < P.cLam - W.vbar := sub_pos.2 hvc
  obtain ⟨εs₀, hεs₀, hcap⟩ := exists_pos_le_all
    [δ_landingW / (M + 1), δ_rhoSteer / (M + 1), δ_landingGain / (M + 1), δ_mu / (M + 1),
      1 / 2 / (2 * (κ.endSign * M + 1)), (P.cLam - W.vbar) / (2 * (κ.endSign * M + 1)),
      δ_endSign / (M + 1), δ_C1 / (M + 1), δ_C2 / (M + 1), δ_C3 / (M + 1), δ_C5 / (M + 1),
      δ_C7 / (M + 1), δ_C10 / (M + 1), δ_C11 / (M + 1), δ_C12 / (M + 1), δ_C13 / (M + 1),
      δ_C14 / (M + 1), 1 / (κ.steerMass * M + 1),
      1 / 2 / (modelLinksInhabitedKEpsA W + 2 * modelLinksInhabitedKGrowthDrift W +
        modelLinksInhabitedKBlendDrift W + 1),
      1 / 2 / (kChi1 W + 1), δ_steerMass / (M + 1)] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity)
  refine ⟨modelLinksInhabitedWit W P κ, wit_valid W P κ, wit_dominates W P κ, εs₀, hεs₀,
    fun εs _ hle ↦ ?_⟩
  have he_landingW_3 : M * εs ≤ δ_landingW :=
    aux_le hBnn hδ_landingW (hle.trans (hcap _ (by simp)))
  have he_rhoSteer_1 : M * εs ≤ δ_rhoSteer :=
    aux_le hBnn hδ_rhoSteer (hle.trans (hcap _ (by simp)))
  have he_landingGain_3 : M * εs ≤ δ_landingGain :=
    aux_le hBnn hδ_landingGain (hle.trans (hcap _ (by simp)))
  have he_mu_1 : M * εs ≤ δ_mu := aux_le hBnn hδ_mu (hle.trans (hcap _ (by simp)))
  have he_endSign_0 : κ.endSign * M * εs < 1 / 2 :=
    aux_lt hKe (by norm_num) (hle.trans (hcap _ (by simp)))
  have he_endSign_1 : κ.endSign * M * εs < P.cLam - W.vbar :=
    aux_lt hKe hcv' (hle.trans (hcap _ (by simp)))
  have he_endSign_2 : M * εs ≤ δ_endSign :=
    aux_le hBnn hδ_endSign (hle.trans (hcap _ (by simp)))
  have he_C1_1 : M * εs ≤ δ_C1 := aux_le hBnn hδ_C1 (hle.trans (hcap _ (by simp)))
  have he_C2_2 : M * εs ≤ δ_C2 := aux_le hBnn hδ_C2 (hle.trans (hcap _ (by simp)))
  have he_C3_1 : M * εs ≤ δ_C3 := aux_le hBnn hδ_C3 (hle.trans (hcap _ (by simp)))
  have he_C5_1 : M * εs ≤ δ_C5 := aux_le hBnn hδ_C5 (hle.trans (hcap _ (by simp)))
  have he_C7_0 : M * εs ≤ δ_C7 := aux_le hBnn hδ_C7 (hle.trans (hcap _ (by simp)))
  have he_C10_0 : M * εs ≤ δ_C10 := aux_le hBnn hδ_C10 (hle.trans (hcap _ (by simp)))
  have he_C11_2 : M * εs ≤ δ_C11 := aux_le hBnn hδ_C11 (hle.trans (hcap _ (by simp)))
  have he_C12_5 : M * εs ≤ δ_C12 := aux_le hBnn hδ_C12 (hle.trans (hcap _ (by simp)))
  have he_C13_3 : M * εs ≤ δ_C13 := aux_le hBnn hδ_C13 (hle.trans (hcap _ (by simp)))
  have he_C14_1 : M * εs ≤ δ_C14 := aux_le hBnn hδ_C14 (hle.trans (hcap _ (by simp)))
  have he_steerMass_2 : κ.steerMass * M * εs ≤ 1 :=
    aux_le hKs one_pos (hle.trans (hcap _ (by simp)))
  have he_steerMass_3 : (modelLinksInhabitedKEpsA W + 2 * modelLinksInhabitedKGrowthDrift W +
      modelLinksInhabitedKBlendDrift W) * εs ≤ 1 / 2 :=
    aux_le hEA (by norm_num) (hle.trans (hcap _ (by simp)))
  have he_steerMass_4 : kChi1 W * εs ≤ 1 / 2 :=
    aux_le hChi (by norm_num) (hle.trans (hcap _ (by simp)))
  have he_steerMass_5 : M * εs ≤ δ_steerMass :=
    aux_le hBnn hδ_steerMass (hle.trans (hcap _ (by simp)))
  exact {
    landingW := ⟨K_landingW, δ_landingW, hK_landingW, hδ_landingW, hb_landingW,
        link_landingW_0 W P κ, link_landingW_1 W P κ,
        link_landingW_2 W P κ, he_landingW_3⟩
    rhoSteer := ⟨K_rhoSteer, δ_rhoSteer, hK_rhoSteer, hδ_rhoSteer, hb_rhoSteer,
        link_rhoSteer_0 W P κ, he_rhoSteer_1⟩
    landingGain := ⟨K_landingGain, δ_landingGain, hK_landingGain, hδ_landingGain, hb_landingGain,
        link_landingGain_0 W P κ,
        link_landingGain_1 W P κ,
        link_landingGain_2 W P κ, he_landingGain_3⟩
    mu := ⟨K_mu, δ_mu, hK_mu, hδ_mu, hb_mu, link_mu_0 W P κ, he_mu_1⟩
    endSign := ⟨K_endSign, δ_endSign, hK_endSign, hδ_endSign, hb_endSign, he_endSign_0,
        he_endSign_1, he_endSign_2⟩
    C1 := ⟨K_C1, δ_C1, hK_C1, hδ_C1, hb_C1, link_C1_0 W P κ, he_C1_1⟩
    C2 := ⟨K_C2, δ_C2, hK_C2, hδ_C2, hb_C2, link_C2_0 W P κ,
        link_C2_1 W P κ, he_C2_2⟩
    C3 := ⟨K_C3, δ_C3, hK_C3, hδ_C3, hb_C3, link_C3_0 W P κ, he_C3_1⟩
    C5 := ⟨K_C5, δ_C5, hK_C5, hδ_C5, hb_C5, link_C5_0 W P κ, he_C5_1⟩
    C7 := ⟨δ_C7, hδ_C7, hb_C7, he_C7_0⟩
    C10 := ⟨δ_C10, hδ_C10, hb_C10, he_C10_0⟩
    C11 := ⟨K_C11, δ_C11, hK_C11, hδ_C11, hb_C11, link_C11_0 W P κ,
        link_C11_1 W P κ, he_C11_2⟩
    C12 := ⟨K_C12, δ_C12, hK_C12, hδ_C12, hb_C12, link_C12_0 W P κ,
        link_C12_1 W P κ, link_C12_2 W P κ,
        link_C12_3 W P κ, link_C12_4 W P κ, he_C12_5⟩
    C13 := ⟨K_C13, δ_C13, hK_C13, hδ_C13, hb_C13, link_C13_0 W P κ,
        link_C13_1 W P κ, link_C13_2 W P κ, he_C13_3⟩
    C14 := ⟨K_C14, δ_C14, hK_C14, hδ_C14, hb_C14, link_C14_0 W P κ, he_C14_1⟩
    steerMass := ⟨K_steerMass, δ_steerMass, hK_steerMass, hδ_steerMass, hb_steerMass,
        link_steerMass_0 W P κ, link_steerMass_1 W P κ,
        he_steerMass_2, he_steerMass_3, he_steerMass_4, he_steerMass_5⟩ }

end StageAnalysis
end AffineCore
