/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.Bridge

/-!
# Schedule facts for the compact recovery of the blend

Helpers of `AffineCore.Construction.StageAnalysis.RecoverBCompactRootAux`: facts about the gradient
scales and the stage inputs of a datum in standing. From the clock law up to the stage
(`GenStanding.clockLaw`), the scales are increasing and dominated by the last one
(`rbcs_sigma_mono`, `rbcs_sum_sigAt_lt_le`), and the inputs of the stage satisfy `Γ = σ_j sin s`,
`s σ_j = L σ_{j-1}`, `0 < s ≤ εs`, `εs L ≥ 1` and a blend of one clock unit (`rbcs_setup_facts`).
-/

public section

noncomputable section

open Set

namespace AffineCore.Construction.StageAnalysis.RecoverBCompactSchedAux

open AffineCore.Leaves AffineCore.Protocol AffineCore.Skeleton AffineCore.Skeleton.StageAux

/-- `s ≤ 4/3 sin s` for `0 < s ≤ 1`. -/
theorem rbcs_le_sin {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : s ≤ 4 / 3 * Real.sin s := by
  have h := Real.sin_gt_sub_cube hs
  have : s ^ 3 ≤ s := by
    have : s ^ 3 = s * (s * s) := by ring
    nlinarith
  nlinarith

/-- The box scale `sigAt pd i` is the readout scale `σ_{i+1}`. -/
theorem rbcs_sigAt_eq (d : LeafData) (i : ℕ) : BoxesGeneric.sigAt d.pd i = d.S.sigma (i + 1) := by
  rfl

/-- In standing, `(1 - εs) Σ_{p ≤ q} σ_p ≤ σ_q` for `q ≤ j`. -/
private theorem rbcs_sum_sigma_le (d : LeafData) (hst : GenStanding d) {q : ℕ} (hq : q ≤ d.j) :
    (1 - d.epsS) * ∑ p ∈ Finset.range (q + 1), d.S.sigma p ≤ d.S.sigma q :=
  ((hst.hschedF (d.j + 1) hst.clockLaw).1.2.2.2.2.1 q (by omega)).1

/-- In standing, the scales increase: `σ_p ≤ σ_q` for `p ≤ q ≤ j`. -/
theorem rbcs_sigma_mono (d : LeafData) (hst : GenStanding d) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤
d.j) :
    d.S.sigma p ≤ d.S.sigma q := by
  induction q with
  | zero => rw [Nat.le_zero.1 hpq]
  | succ n ih =>
    rcases Nat.lt_or_ge p (n + 1) with hlt | hge
    · have hsep : d.S.sigma n ≤ d.epsS * d.S.sigma (n + 1) :=
        ((hst.hschedF (d.j + 1) hst.clockLaw).1.1 (n + 1) (by omega) (by omega)).2
      have hpos : 0 < d.S.sigma (n + 1) := hst.sigma_pos hq
      have hεh := hst.hsmall.epss_le_half
      exact (ih (by omega) (by omega)).trans (by nlinarith)
    · rw [le_antisymm hpq hge]

/-- The box scales below layer `i` sum to at most `σ_i / (1 - εs)`. -/
theorem rbcs_sum_sigAt_lt_le (d : LeafData) (hst : GenStanding d) {n : ℕ} (i : Fin (n + 1))
    (hi : i.val ≤ d.j) :
    ∑ k : Fin (n + 1), (if k.val < i.val then BoxesGeneric.sigAt d.pd k else 0) ≤
      d.S.sigma i.val / (1 - d.epsS) := by
  have hεh := hst.hsmall.epss_le_half
  have h1 : 0 < 1 - d.epsS := by linarith
  have hle : ∑ k : Fin (n + 1), (if k.val < i.val then BoxesGeneric.sigAt d.pd k else 0) ≤
      ∑ p ∈ Finset.range (i.val + 1), d.S.sigma p := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k.val < i.val), BoxesGeneric.sigAt d.pd k
        = ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k.val < i.val), d.S.sigma (k.val + 1) :=
          Finset.sum_congr rfl fun k _ ↦ rbcs_sigAt_eq d k
      _ ≤ ∑ p ∈ Finset.range (i.val + 1), d.S.sigma p := by
          rw [← Finset.sum_image (f := fun p ↦ d.S.sigma p)
            (s := Finset.univ.filter (fun k : Fin (n + 1) ↦ k.val < i.val)) (g := fun k ↦ k.val
              + 1)
            (by intro a _ b _ h; exact Fin.ext (by simpa using h))]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ ↦
            (hst.sigma_pos (by have := Finset.mem_range.1 hp; omega)).le)
          intro p hp
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨k, hk, rfl⟩ := hp
          exact Finset.mem_range.2 (by omega)
  rw [le_div_iff₀ h1]
  calc (∑ k : Fin (n + 1), if k.val < i.val then BoxesGeneric.sigAt d.pd k else 0) * (1 - d.epsS)
      ≤ (∑ p ∈ Finset.range (i.val + 1), d.S.sigma p) * (1 - d.epsS) :=
        mul_le_mul_of_nonneg_right hle h1.le
    _ ≤ d.S.sigma i.val := by rw [mul_comm]; exact rbcs_sum_sigma_le d hst hi

/-- Stage inputs in standing: `Γ = σ_j sin s`, `s σ_j = L_{j+1} σ_{j-1}`, `0 < s ≤ εs`,
`1 ≤ εs L_{j+1}` and blend length one. -/
theorem rbcs_setup_facts (d : LeafData) (hst : GenStanding d) :
    (BoxesGeneric.setupAt d.pd d.j).inp.Gam =
        d.S.sigma d.j * Real.sin (BoxesGeneric.tiltScaleAt d.pd d.j) ∧
      BoxesGeneric.tiltScaleAt d.pd d.j * d.S.sigma d.j =
        logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1) ∧
      0 < BoxesGeneric.tiltScaleAt d.pd d.j ∧ BoxesGeneric.tiltScaleAt d.pd d.j ≤ d.epsS ∧
      1 ≤ d.epsS * logGain d.P d.N1 d.k (d.j + 1) ∧
      (BoxesGeneric.setupAt d.pd d.j).inp.blendLen = 1 := by
  have hj := hst.one_le
  have hσ : 0 < d.S.sigma d.j := hst.sigma_pos le_rfl
  obtain ⟨-, -, hS3, -, hS5, -⟩ := hst.hschedF (d.j + 1) hst.clockLaw
  have hs : BoxesGeneric.tiltScaleAt d.pd d.j = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).sAngle = (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k
      (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  have hs' : d.S.sTilt d.P d.N1 d.k (d.j + 1) =
      logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1) / d.S.sigma d.j := by
    change stageTilt d.P (d.j + 1) _ (d.S.sigma (d.j + 1 - 2)) (d.S.sigma (d.j + 1 - 1)) = _
    unfold stageTilt
    rw [ite_eq_right (by omega), show d.j + 1 - 2 = d.j - 1 by omega, Nat.add_sub_cancel]
  have hG : (BoxesGeneric.setupAt d.pd d.j).inp.Gam = d.S.Gam d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).Gam = (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j
      + 1)
    rw [ReadoutDict.readout_Gam_succ]; rfl
  have hG' : d.S.Gam d.P d.N1 d.k (d.j + 1) =
      d.S.sigma d.j * Real.sin (d.S.sTilt d.P d.N1 d.k (d.j + 1)) := by rfl
  have htilt : tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1) = d.S.sTilt d.P d.N1 d.k (d.j + 1) := rfl
  have h3 := hS3.1 (d.j + 1) (by omega) le_rfl
  rw [htilt] at h3
  have h5 := (hS5.1 (d.j + 1) (by omega) le_rfl).2.1
  have hbl : (BoxesGeneric.setupAt d.pd d.j).inp.blendLen = 1 := by rfl
  refine ⟨by rw [hG, hG', hs], ?_, ?_, ?_, h5, hbl⟩
  · rw [hs, hs', div_mul_cancel₀ _ hσ.ne']
  · rw [hs]; exact h3.1
  · rw [hs]; exact h3.2.1

end AffineCore.Construction.StageAnalysis.RecoverBCompactSchedAux
