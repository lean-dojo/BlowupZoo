/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Merging closed forms of the cascade lemma

The closed forms of the parts of the cascade lemma (`CascMergeClosed`) each choose a level table
`LC` and a sequence `rfrak` before the readout, which fix the master thresholds `masterK` that the
cascade hypotheses must meet. Since the hypotheses get weaker when the thresholds decrease
(`casc_merge_hyp_anti`), two closed parts can be merged into one by taking the larger thresholds
(`cascMergeRfrak`, `casc_merge_and`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CascMergeAux

open BoussinesqBlowup AffineCore AffineCore.Cascade AffineCore.CascadeClasses

/-- The master threshold is monotone in `(1 + r j)(1 + calM j)`. -/
private theorem casc_merge_masterK_le {K0 : ℝ} {CRc Cbar r r' : ℕ → ℝ} {LC LC' : LevelTableCoeffs}
    (hK0 : 0 ≤ K0) (hC : ∀ j : ℕ, 0 ≤ CRc j)
    (hdom : ∀ j : ℕ, (1 + r j) * (1 + LC.calM j) ≤ (1 + r' j) * (1 + LC'.calM j)) (k : ℕ) :
    masterK K0 CRc Cbar r LC k ≤ masterK K0 CRc Cbar r' LC' k := by
  unfold masterK
  refine Finset.sup'_le _ _ (fun j hj ↦ ?_)
  refine le_trans ?_ (Finset.le_sup' (fun k' ↦ K0 * (1 + CRc k') * (max 1 (frakX Cbar k')) ^ k'
    * (1 + r' k') * (1 + LC'.calM k')) hj)
  have hA : 0 ≤ K0 * (1 + CRc j) * (max 1 (frakX Cbar j)) ^ j :=
    mul_nonneg (mul_nonneg hK0 (by linarith [hC j])) (pow_nonneg (by positivity) _)
  have := mul_le_mul_of_nonneg_left (hdom j) hA
  calc K0 * (1 + CRc j) * (max 1 (frakX Cbar j)) ^ j * (1 + r j) * (1 + LC.calM j)
      = K0 * (1 + CRc j) * (max 1 (frakX Cbar j)) ^ j * ((1 + r j) * (1 + LC.calM j)) := by ring
    _ ≤ K0 * (1 + CRc j) * (max 1 (frakX Cbar j)) ^ j * ((1 + r' j) * (1 + LC'.calM j)) := this
    _ = K0 * (1 + CRc j) * (max 1 (frakX Cbar j)) ^ j * (1 + r' j) * (1 + LC'.calM j) := by ring

/-- The sequence whose master thresholds dominate those of `(r₁, LC₁)` and of `(r₂, LC₂)` when used
with `LC₁`. -/
def cascMergeRfrak (r₁ r₂ : ℕ → ℝ) (LC₁ LC₂ : LevelTableCoeffs) : ℕ → ℝ :=
  fun j ↦ max ((1 + r₁ j) * (1 + LC₁.calM j)) ((1 + r₂ j) * (1 + LC₂.calM j)) - 1

/-- The merged sequence is nonnegative. -/
theorem casc_merge_rfrak_nonneg {r₁ r₂ : ℕ → ℝ} {LC₁ LC₂ : LevelTableCoeffs}
    (h₁ : ∀ j, 0 ≤ r₁ j) (hLC₁ : LC₁.CoeffsNonneg) (j : ℕ) :
    0 ≤ cascMergeRfrak r₁ r₂ LC₁ LC₂ j := by
  have hM := LevelTableCoeffs.calM_nonneg hLC₁.1 j
  have : (1 : ℝ) ≤ (1 + r₁ j) * (1 + LC₁.calM j) := by nlinarith [h₁ j]
  unfold cascMergeRfrak
  linarith [le_max_left ((1 + r₁ j) * (1 + LC₁.calM j)) ((1 + r₂ j) * (1 + LC₂.calM j))]

/-- The merged sequence dominates the first pair. -/
theorem casc_merge_dom_left {r₁ r₂ : ℕ → ℝ} {LC₁ LC₂ : LevelTableCoeffs}
    (h₁ : ∀ j, 0 ≤ r₁ j) (hLC₁ : LC₁.CoeffsNonneg) (j : ℕ) :
    (1 + r₁ j) * (1 + LC₁.calM j) ≤ (1 + cascMergeRfrak r₁ r₂ LC₁ LC₂ j) * (1 + LC₁.calM j) := by
  have hM := LevelTableCoeffs.calM_nonneg hLC₁.1 j
  have hr := casc_merge_rfrak_nonneg (r₂ := r₂) (LC₂ := LC₂) h₁ hLC₁ j
  have h1 : (1 + r₁ j) * (1 + LC₁.calM j) ≤ 1 + cascMergeRfrak r₁ r₂ LC₁ LC₂ j := by cas
  nlinarith [h1, hM, hr]

/-- The merged sequence dominates the second pair. -/
theorem casc_merge_dom_right {r₁ r₂ : ℕ → ℝ} {LC₁ LC₂ : LevelTableCoeffs}
    (h₁ : ∀ j, 0 ≤ r₁ j) (hLC₁ : LC₁.CoeffsNonneg) (j : ℕ) :
    (1 + r₂ j) * (1 + LC₂.calM j) ≤ (1 + cascMergeRfrak r₁ r₂ LC₁ LC₂ j) * (1 + LC₁.calM j) := by
  have hM := LevelTableCoeffs.calM_nonneg hLC₁.1 j
  have hr := casc_merge_rfrak_nonneg (r₂ := r₂) (LC₂ := LC₂) h₁ hLC₁ j
  have h1 : (1 + r₂ j) * (1 + LC₂.calM j) ≤ 1 + cascMergeRfrak r₁ r₂ LC₁ LC₂ j := by cas
  nlinarith [h1, hM, hr]

/-- `H0p` with larger master thresholds implies `H0p` with smaller ones. -/
private theorem casc_merge_H0p_anti {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {CRc Km Km' : ℕ → ℝ}
    (hC : ∀ j : ℕ, 0 ≤ CRc j) (hle : ∀ j : ℕ, Km j ≤ Km' j)
    (h : CascadeHypH0p W Lc P B ε N1 k S m CRc Km') :
    CascadeHypH0p W Lc P B ε N1 k S m CRc Km := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun k' hk' ↦ ?_, h9⟩
  have : 3 * (1 + CRc k') * Km k' ≤ 3 * (1 + CRc k') * Km' k' :=
    mul_le_mul_of_nonneg_left (hle k') (by linarith [hC k'])
  exact this.trans (h8 k' hk')

/-- The cascade hypotheses with larger master thresholds imply those with smaller ones. -/
private theorem casc_merge_hyp_anti {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc Km Km' : ℕ → ℝ} {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ}
    (hle : ∀ j : ℕ, Km j ≤ Km' j)
    (h : CascadeHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Km' Θb Ψb) :
    CascadeHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Km Θb Ψb := by
  obtain ⟨⟨⟨h0p, hrest⟩, h7, h8, hsec⟩, h6⟩ := h
  have hC : ∀ j : ℕ, 0 ≤ CRc j := fun j ↦ (h7 j).1.1
  exact ⟨⟨⟨casc_merge_H0p_anti hC hle h0p, hrest⟩, h7, h8, hsec⟩, h6⟩

/-- The level gain is nonnegative under `H0p`. -/
private theorem casc_merge_levelGain_nonneg {W : StageWindows} {Lc : CascadeLetters}
    {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {CRc Km : ℕ → ℝ}
    (h : CascadeHypH0p W Lc P B ε N1 k S m CRc Km) : 0 ≤ levelGain P N1 m := by
  obtain ⟨h1, -, -, -, -, -, -, -, hN, hell, -⟩ := h
  have hPi : 0 ≤ gaugePi P N1 m := le_trans (inv_pos.2 hell).le h1
  unfold levelGain
  exact mul_nonneg (pow_nonneg hPi _) (Real.rpow_nonneg (zero_le_one.trans hN.le) _)

/-- The closed form of a part `C` of the cascade lemma: for all letters there are a table and a
sequence `rfrak` such that, for every readout and stage under the standing hypotheses, the cascade
lemma hypotheses with the master thresholds of `rfrak` give `C`. -/
@[expose] def CascMergeClosed
    (C : StageWindows → DesignParams → ℝ → (ℕ → ℕ) → SkeletonReadout → ℕ →
      (ℝ → R2 → ℝ) → (ℝ → R2 → ℝ) → LayerCoeffs → (ℕ → LevelPair) → Prop) : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
      (P : DesignParams)
    (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m → ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2)
          (ah bh : ℝ → ℝ) (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh
                Sc Y →
              C W P N1 k S m Θb Ψb L Y

/-- Two closed parts give the closed form of their conjunction. -/
theorem casc_merge_and
    {C₁ C₂ : StageWindows → DesignParams → ℝ → (ℕ → ℕ) → SkeletonReadout → ℕ →
      (ℝ → R2 → ℝ) → (ℝ → R2 → ℝ) → LayerCoeffs → (ℕ → LevelPair) → Prop}
    (h₁ : CascMergeClosed C₁) (h₂ : CascMergeClosed C₂) :
    CascMergeClosed (fun W P N1 k S m Θb Ψb L Y ↦ C₁ W P N1 k S m Θb Ψb L Y ∧
      C₂ W P N1 k S m Θb Ψb L Y) := by
  intro W Lc A Cb P B ε Cprime cj CRc
  obtain ⟨LC₁, hLC₁, r₁, hr₁, N₁, H₁⟩ := h₁ W Lc A Cb P B ε Cprime cj CRc
  obtain ⟨LC₂, _, r₂, _, N₂, H₂⟩ := h₂ W Lc A Cb P B ε Cprime cj CRc
  refine ⟨LC₁, hLC₁, cascMergeRfrak r₁ r₂ LC₁ LC₂, casc_merge_rfrak_nonneg hr₁ hLC₁, max N₁ N₂,
    fun N1 k S hStd hLc hcK hN m hm K Θb Ψb L Minv ah bh Sc Y hhyp ↦ ?_⟩
  have hK0 : 0 ≤ Lc.cK := le_trans (by positivity) hcK
  obtain ⟨hcas, hgain, hrest⟩ := hhyp
  have hC : ∀ j : ℕ, 0 ≤ CRc j := fun j ↦ (hcas.1.2.1 j).1.1
  have hδ : 0 ≤ levelGain P N1 m := casc_merge_levelGain_nonneg hcas.1.1.1
  have hle₁ := casc_merge_masterK_le (Cbar := Cbar Cb) hK0 hC
    (casc_merge_dom_left (r₂ := r₂) (LC₂ := LC₂) hr₁ hLC₁)
  have hle₂ := casc_merge_masterK_le (Cbar := Cbar Cb) hK0 hC
    (casc_merge_dom_right (r₂ := r₂) (LC₂ := LC₂) hr₁ hLC₁)
  constructor
  · refine H₁ N1 k S hStd hLc hcK ((le_max_left _ _).trans hN) m hm K Θb Ψb L Minv ah bh Sc Y
      ⟨casc_merge_hyp_anti hle₁ hcas, ?_, hrest⟩
    exact le_trans (by nlinarith [hle₁ 0, hδ]) hgain
  · refine H₂ N1 k S hStd hLc hcK ((le_max_right _ _).trans hN) m hm K Θb Ψb L Minv ah bh Sc Y
      ⟨casc_merge_hyp_anti hle₂ hcas, ?_, hrest⟩
    exact le_trans (by nlinarith [hle₂ 0, hδ]) hgain

end AffineCore.Construction.Cascade.CascMergeAux
