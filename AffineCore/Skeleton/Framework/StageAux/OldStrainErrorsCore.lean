/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.OldStrain
import BoussinesqBlowup.ReducedSystem.Prufer
public import CAS.CEGA
import AffineCore.Skeleton.Framework.ReadoutDict
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Lemma 4.13 (b): the error terms of a later stage

We prove the core of Lemma 4.13 (b), `main`, which gives `OldStrainErrors` at a stage `m ≥ 2` under
the hypotheses `hypH` and the bootstrap `BootB`. The error terms `E1`, `E2`, `E3` of the identities
of Lemma 4.1 are bounded by multiples of `frakS`, the strain sums `SigmaK` of the older layers are
nonnegative and small, the feedback of the flat layer below the newest is `-SigmaK`, the old
gradient seen by the newest layer is small, and the blend term `Fblend` is bounded.

The bounds rest on the older vorticities lying in `[0, 2 CW sigma i]` and the angles `thetaPair`
between layers lying in `[0, 5/2 Cvth sTilt (i + 1)]`, and on the sum
`Σ sigma i sTilt (i + 1) ≤ 2 frakS` (`sum_sigma_sTilt_le`), which uses that the tilts are
`logGain sigma (i - 1) / sigma i` and the scales grow geometrically.
-/

public section

namespace AffineCore.Skeleton.StageAux.OldStrainErrorsCore

open BoussinesqBlowup Set AffineCore.StageAnalysis

/-- A monotone step that is `0` on `(-∞, 0]` and `1` on `[1, ∞)` takes values in `[0, 1]`. -/
theorem eta_mem (η : ℝ → ℝ) (hmono : Monotone η)
    (hzero : ∀ t : ℝ, t ≤ 0 → η t = 0) (hone : ∀ t : ℝ, 1 ≤ t → η t = 1) (x : ℝ) :
    0 ≤ η x ∧ η x ≤ 1 := by
  constructor
  · rcases le_or_gt x 0 with hx | hx
    · rw [hzero x hx]
    · rw [← hzero 0 le_rfl]
      exact hmono hx.le
  · rcases le_or_gt 1 x with hx | hx
    · rw [hone x hx]
    · rw [← hone 1 le_rfl]
      exact hmono hx.le

/-- If `eta` takes values in `[0, 1]`, so does the ramp of every layer. -/
private theorem ramp_mem (S : SkeletonReadout) (P : DesignParams)
    (heta : ∀ x : ℝ, 0 ≤ P.eta x ∧ P.eta x ≤ 1) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) (t : ℝ) :
    0 ≤ S.ramp P N1 k j t ∧ S.ramp P N1 k j t ≤ 1 := by
  unfold SkeletonReadout.ramp
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact heta _

/-- With nonnegative older vorticities and ramps in `[0, 1]`, the strain sum `SigmaK` is
nonnegative. -/
private theorem SigmaK_nonneg (S : SkeletonReadout) (P : DesignParams)
    (heta : ∀ x : ℝ, 0 ≤ P.eta x ∧ P.eta x ≤ 1) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) (t : ℝ)
    (hΩ : ∀ i : ℕ, 1 ≤ i → i < j → 0 ≤ S.Omega i t) : 0 ≤ S.SigmaK P N1 k j t := by
  unfold SkeletonReadout.SigmaK
  refine Finset.sum_nonneg fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  exact mul_nonneg (mul_nonneg (ramp_mem S P heta N1 k i t).1 (hΩ i hi.1 hi.2))
    (sq_nonneg _)

/-- When the tilt `phi j` is the arcsine of the horizontal unit covector and the covector points up,
the readout unit covector `ehat j` is `unitVec (zeta j)`. -/
private theorem ehat_eq (S : SkeletonReadout) (j : ℕ) (t : ℝ) (hj : 1 ≤ j)
    (hphi : S.phi j t = Real.arcsin ((Mat2.unitVec (S.zeta j t)) 0))
    (hpos : 0 < (S.zeta j t) 1) : S.ehat j t = Mat2.unitVec (S.zeta j t) := by
  have hne : S.zeta j t ≠ 0 := by
    intro h
    rw [h] at hpos
    simp at hpos
  have hn := @ReadoutDict.norm_unitVec_of_ne_zero _ hne
  have hsq : (Mat2.unitVec (S.zeta j t)) 0 ^ 2 + (Mat2.unitVec (S.zeta j t)) 1 ^ 2 = 1 := by
    rw [← normSq_coord, hn, one_pow]
  have hu1 : 0 < (Mat2.unitVec (S.zeta j t)) 1 := by
    unfold Mat2.unitVec
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_pos (by positivity) hpos
  have hle : |(Mat2.unitVec (S.zeta j t)) 0| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg ((Mat2.unitVec (S.zeta j t)) 1)]
  have hsin : Real.sin (S.phi j t) = (Mat2.unitVec (S.zeta j t)) 0 := by
    rw [hphi, Real.sin_arcsin (abs_le.mp hle).1 (abs_le.mp hle).2]
  have hcos : Real.cos (S.phi j t) = (Mat2.unitVec (S.zeta j t)) 1 := by
    rw [hphi, Real.cos_arcsin]
    have h1 : 1 - (Mat2.unitVec (S.zeta j t)) 0 ^ 2 = (Mat2.unitVec (S.zeta j t)) 1 ^ 2 := by
      linarith
    rw [h1, Real.sqrt_sq hu1.le]
  have hj0 : j ≠ 0 := by omega
  apply Mat2.ext_coord
  · rw [SkeletonReadout.ehat, ite_eq_right hj0, (Mat2.unitAt_coord _).1, hsin]
  · rw [SkeletonReadout.ehat, ite_eq_right hj0, (Mat2.unitAt_coord _).2, hcos]

/-- A layer with zero tilt and upward covector has horizontal covector component `0` and vertical
component equal to its positive length. -/
private theorem zeta_of_phi_zero (S : SkeletonReadout) (j : ℕ) (t : ℝ) (hj : 1 ≤ j)
    (hphi : S.phi j t = Real.arcsin ((Mat2.unitVec (S.zeta j t)) 0))
    (hpos : 0 < (S.zeta j t) 1) (h0 : S.phi j t = 0) :
    (S.zeta j t) 0 = 0 ∧ (S.zeta j t) 1 = ‖S.zeta j t‖ ∧ 0 < ‖S.zeta j t‖ := by
  have hne : S.zeta j t ≠ 0 := by
    intro h
    rw [h] at hpos
    simp at hpos
  have hnpos : 0 < ‖S.zeta j t‖ := norm_pos_iff.mpr hne
  have he := ehat_eq S j t hj hphi hpos
  have hj0 : j ≠ 0 := by omega
  have he0 : (S.ehat j t) 0 = 0 := by
    rw [SkeletonReadout.ehat, ite_eq_right hj0, (Mat2.unitAt_coord _).1, h0, Real.sin_zero]
  have he1 : (S.ehat j t) 1 = 1 := by
    rw [SkeletonReadout.ehat, ite_eq_right hj0, (Mat2.unitAt_coord _).2, h0, Real.cos_zero]
  rw [he] at he0 he1
  unfold Mat2.unitVec at he0 he1
  rw [PiLp.smul_apply, smul_eq_mul] at he0 he1
  have hinv : (1 / ‖S.zeta j t‖) ≠ 0 := by positivity
  refine ⟨?_, ?_, hnpos⟩
  · rcases mul_eq_zero.mp he0 with h | h
    · exact absurd h hinv
    · exact h
  · field_simp at he1
    linarith

/-- For a flat layer, zero tilt and upward covector, the feedback is `-SigmaK`. -/
private theorem feedback_eq (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (j : ℕ) (t : ℝ) (hj : 1 ≤ j)
    (hphi : S.phi j t = Real.arcsin ((Mat2.unitVec (S.zeta j t)) 0))
    (hpos : 0 < (S.zeta j t) 1) (h0 : S.phi j t = 0) :
    S.feedback P N1 k j t = -S.SigmaK P N1 k j t := by
  obtain ⟨hz0, hz1, hnpos⟩ := zeta_of_phi_zero S j t hj hphi hpos h0
  have hj0 : j ≠ 0 := by omega
  unfold SkeletonReadout.feedback SkeletonReadout.SigmaK
  rw [neg_div, neg_inj, hz1, div_eq_iff hnpos.ne', Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  have hi0 : i ≠ 0 := by omega
  have hθ : S.thetaPair i j t = -S.phi i t := by
    simp only [SkeletonReadout.thetaPair, SkeletonReadout.tilt, ite_eq_right hj0,
        ite_eq_right hi0, h0]
    ring
  rw [inner_coord, (Mat2.perp_coord _).1, (Mat2.perp_coord _).2, hz0, hz1, hθ,
    SkeletonReadout.ehat, ite_eq_right hi0, (Mat2.unitAt_coord _).1, (Mat2.unitAt_coord _).2,
    Real.sin_neg]
  ring

/-- The parts of Lemma 4.13 (b) that need no letters: under `hypH` and `BootB` on `[tIn m, t']`,
every `SigmaK j` for `j ≤ m - 1` is nonnegative and, when layer `m - 1` is flat, its feedback is
`-SigmaK (m - 1) ≤ 0`. -/
private theorem kfree (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ)
    (hcW : 0 < W.cW) (heta : ∀ x : ℝ, 0 ≤ P.eta x ∧ P.eta x ≤ 1)
    (hphi : ∀ (j : ℕ) (t : ℝ), S.phi j t = Real.arcsin ((Mat2.unitVec (S.zeta j t)) 0))
    (hm : 2 ≤ m) (hH : hypH W L P ε εs N1 k S m) (hB : BootB W P ε N1 k S m t')
    (t : ℝ) (ht : t ∈ Icc (S.tIn m) t') :
    (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → 0 ≤ S.SigmaK P N1 k j t) ∧
    (S.phi (m - 1) t = 0 →
      S.feedback P N1 k (m - 1) t = -S.SigmaK P N1 k (m - 1) t ∧
      S.feedback P N1 k (m - 1) t ≤ 0) := by
  have hB2 := hB.2 t ht
  have hΩ : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 → 0 ≤ S.Omega i t := by
    intro i hi him
    have h := (hB2.1 i hi him).1
    have hσ : 0 < S.sigma i := hH.1.sigma_pos i (by omega)
    nlinarith
  have hSig : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → 0 ≤ S.SigmaK P N1 k j t := fun j _ hjm ↦
    SigmaK_nonneg S P heta N1 k j t (fun i hi hij ↦ hΩ i hi (by omega))
  refine ⟨hSig, fun h0 ↦ ?_⟩
  have hpos : 0 < (S.zeta (m - 1) t) 1 := by
    have h := (hB2.2.1 (m - 1) (by omega) le_rfl).2.2
    linarith
  have heq := feedback_eq S P N1 k (m - 1) t (by omega) (hphi (m - 1) t) hpos h0
  refine ⟨heq, ?_⟩
  rw [heq, neg_nonpos]
  exact hSig (m - 1) (by omega) le_rfl

/-- For `j ≥ 2` the tilt of layer `j` is `logGain j · sigma (j - 2) / sigma (j - 1)`. -/
private theorem sTilt_eq (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (j : ℕ) (hj : 2 ≤ j) :
    S.sTilt P N1 k j = logGain P N1 k j * S.sigma (j - 2) / S.sigma (j - 1) := by
  unfold SkeletonReadout.sTilt stageTilt
  rw [ite_eq_right (by omega)]

/-- `sigma i · sTilt (i + 1) = logGain (i + 1) · sigma (i - 1)` for `i ≥ 1` with `sigma i ≠ 0`. -/
private theorem sigma_mul_sTilt (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (i : ℕ) (hi : 1 ≤ i) (hσ : S.sigma i ≠ 0) :
    S.sigma i * S.sTilt P N1 k (i + 1) = logGain P N1 k (i + 1) * S.sigma (i - 1) := by
  rw [sTilt_eq S P N1 k (i + 1) (by omega)]
  have h1 : i + 1 - 2 = i - 1 := by omega
  have h2 : i + 1 - 1 = i := by omega
  rw [h1, h2]
  field_simp

/-- For `m ≥ 3`, `frakS m = logGain (m - 1) · sigma (m - 3)`. -/
private theorem frakS_eq (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (hm : 3 ≤ m) (hσ : S.sigma (m - 2) ≠ 0) :
    frakS P N1 k S m = logGain P N1 k (m - 1) * S.sigma (m - 3) := by
  unfold frakS
  rw [ite_eq_right (by omega), sTilt_eq S P N1 k (m - 1) (by omega)]
  have h1 : m - 1 - 2 = m - 3 := by omega
  have h2 : m - 1 - 1 = m - 2 := by omega
  rw [h1, h2]
  field_simp

/-- `frakS m = 0` for `m ≤ 2`. -/
private theorem frakS_two (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (hm : m ≤ 2) : frakS P N1 k S m = 0 := by
  unfold frakS
  rw [ite_eq_left hm]

/-- With positive scales, log gains increasing up to `m - 1` and the clock law
`(1 - εs) Σ sigma p ≤ sigma (m - 3)`, the sum of `sigma i sTilt (i + 1)` over the older layers is at
most `2 frakS m`. -/
private theorem sum_sigma_sTilt_le (S : SkeletonReadout) (P : DesignParams) (N1 εs : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (hm : 2 ≤ m)
    (hσpos : ∀ i : ℕ, i ≤ m - 2 → 0 < S.sigma i)
    (hLmono : ∀ l : ℕ, 2 ≤ l → l ≤ m - 1 → logGain P N1 k l ≤ logGain P N1 k (m - 1))
    (hLnn : 0 ≤ logGain P N1 k (m - 1))
    (hclock : 3 ≤ m → (1 - εs) * ∑ p ∈ Finset.range (m - 2), S.sigma p ≤ S.sigma (m - 3))
    (hεs : εs ≤ 1 / 2) :
    ∑ i ∈ Finset.Icc 1 (m - 2), S.sigma i * S.sTilt P N1 k (i + 1) ≤ 2 * frakS P N1 k S m := by
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · have h2 : m = 2 := by omega
    subst h2
    rw [frakS_two S P N1 k 2 le_rfl]
    simp
  · rw [frakS_eq S P N1 k m hm3 (hσpos (m - 2) le_rfl).ne']
    calc ∑ i ∈ Finset.Icc 1 (m - 2), S.sigma i * S.sTilt P N1 k (i + 1)
        = ∑ i ∈ Finset.Icc 1 (m - 2), logGain P N1 k (i + 1) * S.sigma (i - 1) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          exact sigma_mul_sTilt S P N1 k i hi.1 (hσpos i hi.2).ne'
      _ ≤ ∑ i ∈ Finset.Icc 1 (m - 2), logGain P N1 k (m - 1) * S.sigma (i - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          exact mul_le_mul_of_nonneg_right (hLmono (i + 1) (by omega) (by omega))
            (hσpos (i - 1) (by omega)).le
      _ = logGain P N1 k (m - 1) * ∑ p ∈ Finset.range (m - 2), S.sigma p := by
          rw [← Finset.mul_sum]
          congr 1
          refine (Finset.sum_nbij' (fun i ↦ i - 1) (fun p ↦ p + 1) ?_ ?_ ?_ ?_ ?_)
          · intro i hi
            rw [Finset.mem_Icc] at hi
            rw [Finset.mem_range]
            omega
          · intro p hp
            rw [Finset.mem_range] at hp
            rw [Finset.mem_Icc]
            omega
          · intro i hi
            rw [Finset.mem_Icc] at hi
            omega
          · intro p _
            omega
          · intro i _
            rfl
      _ ≤ logGain P N1 k (m - 1) * (2 * S.sigma (m - 3)) := by
          refine mul_le_mul_of_nonneg_left ?_ hLnn
          have hc := hclock hm3
          have hs : 0 ≤ ∑ p ∈ Finset.range (m - 2), S.sigma p :=
            Finset.sum_nonneg fun p hp ↦ (hσpos p (by rw [Finset.mem_range] at hp; omega)).le
          nlinarith
      _ = 2 * (logGain P N1 k (m - 1) * S.sigma (m - 3)) := by ring

/-- A sum of `w i * Omega i * sin (θ i) * cos (θ i)` over the older layers, with weights in
`[0, 1]`, is at most `K * frakS` under the Omega and tilt bounds. -/
private theorem abs_sum_Omega_sin_cos_le (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ)
    (m : ℕ) (t : ℝ) (CW Cvth K : ℝ) (hCW : 0 ≤ CW) (hCv : 0 ≤ Cvth) (hK : 10 * CW * Cvth ≤ K)
    {w θ : ℕ → ℝ} (hw : ∀ i : ℕ, 0 ≤ w i ∧ w i ≤ 1)
    (hΩ : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 → 0 ≤ S.Omega i t ∧ S.Omega i t ≤ 2 * CW * S.sigma i)
    (hθ : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 → 0 ≤ θ i ∧ θ i ≤ 5 / 2 * Cvth * S.sTilt P N1 k (i + 1))
    (hσ : ∀ i : ℕ, i ≤ m - 2 → 0 ≤ S.sigma i)
    (hsum : ∑ i ∈ Finset.Icc 1 (m - 2), S.sigma i * S.sTilt P N1 k (i + 1) ≤ 2 * frakS P N1 k S m)
    (hfrak : 0 ≤ frakS P N1 k S m) :
    |∑ i ∈ Finset.Icc 1 (m - 2), w i * S.Omega i t * Real.sin (θ i) * Real.cos (θ i)| ≤
      K * frakS P N1 k S m := by
  calc |∑ i ∈ Finset.Icc 1 (m - 2), w i * S.Omega i t * Real.sin (θ i) * Real.cos (θ i)|
      ≤ ∑ i ∈ Finset.Icc 1 (m - 2), |w i * S.Omega i t * Real.sin (θ i) * Real.cos (θ i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc 1 (m - 2), 5 * CW * Cvth * (S.sigma i * S.sTilt P N1 k (i + 1)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        obtain ⟨hΩ0, hΩ1⟩ := hΩ i hi.1 hi.2
        obtain ⟨hθ0, hθ1⟩ := hθ i hi.1 hi.2
        obtain ⟨hw0, hw1⟩ := hw i
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hΩ0]
        have hsin : |Real.sin (θ i)| ≤ 5 / 2 * Cvth * S.sTilt P N1 k (i + 1) :=
          (Real.abs_sin_le_abs).trans (by rwa [abs_of_nonneg hθ0])
        have hcos : |Real.cos (θ i)| ≤ 1 := Real.abs_cos_le_one _
        have hσi : 0 ≤ S.sigma i := hσ i hi.2
        calc w i * S.Omega i t * |Real.sin (θ i)| * |Real.cos (θ i)|
            ≤ 1 * S.Omega i t * |Real.sin (θ i)| * 1 := by
              refine mul_le_mul ?_ hcos (abs_nonneg _) ?_
              · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw1 hΩ0)
                  (abs_nonneg _)
              · exact mul_nonneg (mul_nonneg zero_le_one hΩ0) (abs_nonneg _)
          _ = S.Omega i t * |Real.sin (θ i)| := by ring
          _ ≤ (2 * CW * S.sigma i) * (5 / 2 * Cvth * S.sTilt P N1 k (i + 1)) :=
              mul_le_mul hΩ1 hsin (abs_nonneg _) (mul_nonneg (mul_nonneg two_pos.le hCW) hσi)
          _ = 5 * CW * Cvth * (S.sigma i * S.sTilt P N1 k (i + 1)) := by ring
    _ = 5 * CW * Cvth * ∑ i ∈ Finset.Icc 1 (m - 2), S.sigma i * S.sTilt P N1 k (i + 1) := by
        rw [Finset.mul_sum]
    _ ≤ 5 * CW * Cvth * (2 * frakS P N1 k S m) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ K * frakS P N1 k S m := by nlinarith

/-- With the older vorticities in `[0, 2 CW sigma i]` and angles in `[0, 5/2 Cvth sTilt (i + 1)]`,
the stretching term satisfies `|E2| ≤ K frakS` whenever `10 CW Cvth ≤ K`. -/
private theorem E2_le (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (t : ℝ) (CW Cvth K : ℝ) (hCW : 0 ≤ CW) (hCv : 0 ≤ Cvth) (hK : 10 * CW * Cvth ≤ K)
    (hΩ : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 → 0 ≤ S.Omega i t ∧ S.Omega i t ≤ 2 * CW * S.sigma i)
    (hθ : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 →
      0 ≤ S.thetaPair i m t ∧ S.thetaPair i m t ≤ 5 / 2 * Cvth * S.sTilt P N1 k (i + 1))
    (hσ : ∀ i : ℕ, i ≤ m - 2 → 0 ≤ S.sigma i)
    (hsum : ∑ i ∈ Finset.Icc 1 (m - 2), S.sigma i * S.sTilt P N1 k (i + 1) ≤ 2 * frakS P N1 k S m)
    (hfrak : 0 ≤ frakS P N1 k S m) :
    |S.E2 m t| ≤ K * frakS P N1 k S m := by
  unfold SkeletonReadout.E2
  simpa only [one_mul] using abs_sum_Omega_sin_cos_le S P N1 k m t CW Cvth K hCW hCv hK
    (w := fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) hΩ hθ hσ hsum hfrak

/-- Under `hypH` at stage `m` the scales satisfy the clock law of the schedule at `m - 1`. -/
theorem clockLaw (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (hH : hypH W L P ε εs N1 k S m) :
    SchedClockLaw W P N1 S.sigma (m - 1) := by
  refine ⟨hH.1.sigma_zero, fun j hj hjm ↦ ?_⟩
  have hc := hH.1.clock_all j hj hjm
  have h2 := hH.1.two_le
  exact ⟨hH.1.sigma_pos j (by omega), hc.1, hc.2⟩

/-- Under the schedule fact `SchedS5`, the log gains increase in the stage index up to `m`. -/
private theorem logGain_mono (W : StageWindows) (P : DesignParams) (εs N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (hS5 : SchedS5 W P εs N1 k m) (l n : ℕ) (hl : 1 ≤ l) (hln : l ≤ n)
    (hnm : n ≤ m) : logGain P N1 k l ≤ logGain P N1 k n := by
  induction n, hln using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have h := (hS5.2 (n + 1) (by omega) hnm).1
    rw [Nat.add_sub_cancel] at h
    exact (ih (by omega)).trans h

/-- Under the same vorticity and angle bounds at layer `m - 1`, `|E3| ≤ K frakS` when
`10 CW Cvth ≤ K`. -/
private theorem E3_le (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (t : ℝ) (CW Cvth K : ℝ) (hCW : 0 ≤ CW) (hCv : 0 ≤ Cvth) (hK : 10 * CW * Cvth ≤ K)
    (hw : ∀ i : ℕ, 0 ≤ S.ramp P N1 k i t ∧ S.ramp P N1 k i t ≤ 1)
    (hΩ : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 → 0 ≤ S.Omega i t ∧ S.Omega i t ≤ 2 * CW * S.sigma i)
    (hθ : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 →
      0 ≤ S.thetaPair i (m - 1) t ∧
        S.thetaPair i (m - 1) t ≤ 5 / 2 * Cvth * S.sTilt P N1 k (i + 1))
    (hσ : ∀ i : ℕ, i ≤ m - 2 → 0 ≤ S.sigma i)
    (hsum : ∑ i ∈ Finset.Icc 1 (m - 2), S.sigma i * S.sTilt P N1 k (i + 1) ≤ 2 * frakS P N1 k S m)
    (hfrak : 0 ≤ frakS P N1 k S m) :
    |S.E3 P N1 k m t| ≤ K * frakS P N1 k S m := by
  unfold SkeletonReadout.E3 SkeletonReadout.rhoDotExpr
  have hIco : Finset.Ico 1 (m - 1) = Finset.Icc 1 (m - 2) := by rfl
  rw [hIco]
  exact abs_sum_Omega_sin_cos_le S P N1 k m t CW Cvth K hCW hCv hK hw hΩ hθ hσ hsum hfrak

/-- Under the vorticity and angle bounds at `m` and `m - 1` and `0 ≤ vartheta m ≤ 2 Cvth sTilt m`,
the tilt term satisfies `|E1| ≤ K sTilt m frakS` when `40 CW Cvth^2 ≤ K`. -/
private theorem E1_le (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (t : ℝ) (CW Cvth K : ℝ) (hCW : 0 ≤ CW) (hK : 40 * CW * Cvth ^ 2 ≤ K)
    (hΩ : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 → 0 ≤ S.Omega i t ∧ S.Omega i t ≤ 2 * CW * S.sigma i)
    (hθ : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 →
      0 ≤ S.thetaPair i m t ∧ S.thetaPair i m t ≤ 5 / 2 * Cvth * S.sTilt P N1 k (i + 1))
    (hθ' : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 →
      0 ≤ S.thetaPair i (m - 1) t ∧
        S.thetaPair i (m - 1) t ≤ 5 / 2 * Cvth * S.sTilt P N1 k (i + 1))
    (hϑ : 0 ≤ S.vartheta m t ∧ S.vartheta m t ≤ 2 * Cvth * S.sTilt P N1 k m)
    (hσ : ∀ i : ℕ, i ≤ m - 2 → 0 ≤ S.sigma i)
    (hsum : ∑ i ∈ Finset.Icc 1 (m - 2), S.sigma i * S.sTilt P N1 k (i + 1) ≤ 2 * frakS P N1 k S m)
    (hfrak : 0 ≤ frakS P N1 k S m) (hs : 0 ≤ S.sTilt P N1 k m) :
    |S.E1 m t| ≤ K * S.sTilt P N1 k m * frakS P N1 k S m := by
  unfold SkeletonReadout.E1
  have hdiff : ∀ i : ℕ, 1 ≤ i → S.thetaPair i m t - S.thetaPair i (m - 1) t = S.vartheta m t := by
    intro i _
    simp only [SkeletonReadout.thetaPair, SkeletonReadout.vartheta]
    ring
  calc |∑ i ∈ Finset.Icc 1 (m - 2), S.Omega i t *
            (Real.sin (S.thetaPair i m t) ^ 2 - Real.sin (S.thetaPair i (m - 1) t) ^ 2)|
      ≤ ∑ i ∈ Finset.Icc 1 (m - 2), |S.Omega i t *
            (Real.sin (S.thetaPair i m t) ^ 2 - Real.sin (S.thetaPair i (m - 1) t) ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc 1 (m - 2),
          20 * CW * Cvth ^ 2 * S.sTilt P N1 k m * (S.sigma i * S.sTilt P N1 k (i + 1)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        obtain ⟨hΩ0, hΩ1⟩ := hΩ i hi.1 hi.2
        obtain ⟨hθ0, hθ1⟩ := hθ i hi.1 hi.2
        obtain ⟨hθ0', hθ1'⟩ := hθ' i hi.1 hi.2
        have hσi : 0 ≤ S.sigma i := hσ i hi.2
        rw [ReducedSystem.prufer_unique_aux2, hdiff i hi.1, abs_mul, abs_mul, abs_of_nonneg hΩ0]
        have h1 : |Real.sin (S.thetaPair i m t + S.thetaPair i (m - 1) t)|
            ≤ 5 * Cvth * S.sTilt P N1 k (i + 1) := by
          refine (Real.abs_sin_le_abs).trans ?_
          rw [abs_of_nonneg (by linarith)]
          linarith
        have h2 : |Real.sin (S.vartheta m t)| ≤ 2 * Cvth * S.sTilt P N1 k m := by
          refine (Real.abs_sin_le_abs).trans ?_
          rw [abs_of_nonneg hϑ.1]
          exact hϑ.2
        calc S.Omega i t * (|Real.sin (S.thetaPair i m t + S.thetaPair i (m - 1) t)| *
              |Real.sin (S.vartheta m t)|)
            ≤ (2 * CW * S.sigma i) * ((5 * Cvth * S.sTilt P N1 k (i + 1)) *
                (2 * Cvth * S.sTilt P N1 k m)) :=
              mul_le_mul hΩ1 (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                (mul_nonneg (mul_nonneg two_pos.le hCW) hσi)
          _ = 20 * CW * Cvth ^ 2 * S.sTilt P N1 k m * (S.sigma i * S.sTilt P N1 k (i + 1)) := by
              linarith
    _ = 20 * CW * Cvth ^ 2 * S.sTilt P N1 k m *
          ∑ i ∈ Finset.Icc 1 (m - 2), S.sigma i * S.sTilt P N1 k (i + 1) := by
        rw [Finset.mul_sum]
    _ ≤ 20 * CW * Cvth ^ 2 * S.sTilt P N1 k m * (2 * frakS P N1 k S m) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ K * S.sTilt P N1 k m * frakS P N1 k S m := by
        have : 0 ≤ S.sTilt P N1 k m * frakS P N1 k S m := mul_nonneg hs hfrak
        nlinarith

/-- The angle from layer `m - 1` to layer `m` is `vartheta m`. -/
theorem thetaPair_top (S : SkeletonReadout) (m : ℕ) (t : ℝ) :
    S.thetaPair (m - 1) m t = S.vartheta m t := by rfl

/-- With the vorticity and angle bounds, including
`|Omega (m - 1)| ≤ (1/2 + 2 CWall) sigma (m - 1)`, each strain sum `|SigmaK j|` for `j ≤ m` is at
most `K` times the sum of `sigma i sTilt (i + 1)^2` over `1 ≤ i < j`, when
`16 Cvth^2 (CW + CWall + 1) ≤ K`. -/
private theorem SigmaK_abs_le (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (m j : ℕ) (t : ℝ) (CW CWall Cvth K : ℝ) (hCW : 0 ≤ CW) (hCWall : 0 ≤ CWall)
    (hK : 16 * Cvth ^ 2 * (CW + CWall + 1) ≤ K) (hjm : j ≤ m)
    (hw : ∀ i : ℕ, 0 ≤ S.ramp P N1 k i t ∧ S.ramp P N1 k i t ≤ 1)
    (hΩ : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 → 0 ≤ S.Omega i t ∧ S.Omega i t ≤ 2 * CW * S.sigma i)
    (hΩtop : |S.Omega (m - 1) t| ≤ (1 / 2 + 2 * CWall) * S.sigma (m - 1))
    (hθ : ∀ i j' : ℕ, 1 ≤ i → i < j' → j' ≤ m → i ≤ m - 2 →
      0 ≤ S.thetaPair i j' t ∧ S.thetaPair i j' t ≤ 5 / 2 * Cvth * S.sTilt P N1 k (i + 1))
    (hϑ : 0 ≤ S.vartheta m t ∧ S.vartheta m t ≤ 2 * Cvth * S.sTilt P N1 k m)
    (hσ : ∀ i : ℕ, i ≤ m - 1 → 0 ≤ S.sigma i) :
    |S.SigmaK P N1 k j t| ≤ K * ∑ i ∈ Finset.Ico 1 j, S.sigma i * S.sTilt P N1 k (i + 1) ^ 2 := by
  unfold SkeletonReadout.SigmaK
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  obtain ⟨hw0, hw1⟩ := hw i
  have hσi := hσ i (by omega)
  have hss : 0 ≤ S.sigma i * S.sTilt P N1 k (i + 1) ^ 2 := mul_nonneg hσi (sq_nonneg _)
  rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg (sq_nonneg (Real.sin (S.thetaPair i j t)))]
  rcases Nat.lt_or_ge i (m - 1) with him | him
  · obtain ⟨hΩ0, hΩ1⟩ := hΩ i hi.1 (by omega)
    obtain ⟨hθ0, hθ1⟩ := hθ i j hi.1 hi.2 hjm (by omega)
    rw [abs_of_nonneg hΩ0]
    have hsin : Real.sin (S.thetaPair i j t) ^ 2 ≤ (5 / 2 * Cvth * S.sTilt P N1 k (i + 1)) ^ 2 := by
      have h := Real.abs_sin_le_abs (x := S.thetaPair i j t)
      rw [abs_of_nonneg hθ0] at h
      nlinarith [abs_nonneg (Real.sin (S.thetaPair i j t)), sq_abs (Real.sin (S.thetaPair i j t))]
    calc S.ramp P N1 k i t * S.Omega i t * Real.sin (S.thetaPair i j t) ^ 2
        ≤ 1 * (2 * CW * S.sigma i) * (5 / 2 * Cvth * S.sTilt P N1 k (i + 1)) ^ 2 :=
          mul_le_mul (mul_le_mul hw1 hΩ1 hΩ0 zero_le_one) hsin (sq_nonneg _)
            (mul_nonneg zero_le_one (mul_nonneg (mul_nonneg two_pos.le hCW) hσi))
      _ = (25 / 2 * CW * Cvth ^ 2) * (S.sigma i * S.sTilt P N1 k (i + 1) ^ 2) := by ring
      _ ≤ K * (S.sigma i * S.sTilt P N1 k (i + 1) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hss
          nlinarith [sq_nonneg Cvth, mul_nonneg (sq_nonneg Cvth) hCWall,
            mul_nonneg (sq_nonneg Cvth) hCW]
  · have hieq : m - 1 = i := by omega
    have hjeq : m = j := by omega
    subst hieq hjeq
    rw [thetaPair_top]
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1]
    rw [hm1] at hss
    have hsin : Real.sin (S.vartheta m t) ^ 2 ≤ (2 * Cvth * S.sTilt P N1 k m) ^ 2 := by
      have h := Real.abs_sin_le_abs (x := S.vartheta m t)
      rw [abs_of_nonneg hϑ.1] at h
      nlinarith [abs_nonneg (Real.sin (S.vartheta m t)), sq_abs (Real.sin (S.vartheta m t))]
    calc S.ramp P N1 k (m - 1) t * |S.Omega (m - 1) t| * Real.sin (S.vartheta m t) ^ 2
        ≤ 1 * ((1 / 2 + 2 * CWall) * S.sigma (m - 1)) * (2 * Cvth * S.sTilt P N1 k m) ^ 2 :=
          mul_le_mul (mul_le_mul hw1 hΩtop (abs_nonneg _) zero_le_one) hsin (sq_nonneg _)
            (mul_nonneg zero_le_one (by positivity))
      _ = ((2 + 8 * CWall) * Cvth ^ 2) * (S.sigma (m - 1) * S.sTilt P N1 k m ^ 2) := by ring
      _ ≤ K * (S.sigma (m - 1) * S.sTilt P N1 k m ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hss
          nlinarith [sq_nonneg Cvth, mul_nonneg (sq_nonneg Cvth) hCWall,
            mul_nonneg (sq_nonneg Cvth) hCW]

/-- The old gradient projected on the newest layer is small: with the older amplitudes at most
`3/2 sigma i ^ 2`, a base amplitude and a tail sum at most `εs sigma (m - 1)^2 sTilt m`, the sum of
`Aamp i sin (thetaPair i m)` over `i < m - 1` is at most `K εs sigma (m - 1)^2 sTilt m`. -/
private theorem oldGrad_le (S : SkeletonReadout) (P : DesignParams) (N1 εs : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (t : ℝ) (Cvth K : ℝ) (hCv : 0 ≤ Cvth) (hK : 4 * Cvth + 2 ≤ K) (hm : 2 ≤ m)
    (hA0 : 0 ≤ P.A0) (hbase : P.A0 ≤ εs * (S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m))
    (hA : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 →
      0 ≤ S.Aamp P N1 i t ∧ S.Aamp P N1 i t ≤ 3 / 2 * S.sigma i ^ 2)
    (hθ : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 →
      0 ≤ S.thetaPair i m t ∧ S.thetaPair i m t ≤ 5 / 2 * Cvth * S.sTilt P N1 k (i + 1))
    (htail : ∑ i ∈ Finset.Icc 1 (m - 2), S.sigma i ^ 2 * S.sTilt P N1 k (i + 1) ≤
      εs * (S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m)) :
    |∑ i ∈ Finset.range (m - 1), S.Aamp P N1 i t * Real.sin (S.thetaPair i m t)| ≤
      K * εs * S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m := by
  have hsplit : Finset.range (m - 1) = insert 0 (Finset.Icc 1 (m - 2)) := by grind
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 (m - 2) := by simp
  rw [hsplit, Finset.sum_insert h0]
  refine (abs_add_le _ _).trans ?_
  have hbase' : |S.Aamp P N1 0 t * Real.sin (S.thetaPair 0 m t)| ≤
      εs * (S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m) := by
    rw [abs_mul]
    have hA00 : S.Aamp P N1 0 t = P.A0 := by simp [SkeletonReadout.Aamp]
    rw [hA00, abs_of_nonneg hA0]
    exact (mul_le_of_le_one_right hA0 (Real.abs_sin_le_one _)).trans hbase
  have htail' : |∑ i ∈ Finset.Icc 1 (m - 2), S.Aamp P N1 i t * Real.sin (S.thetaPair i m t)| ≤
      15 / 4 * Cvth * (εs * (S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.Icc 1 (m - 2), |S.Aamp P N1 i t * Real.sin (S.thetaPair i m t)|
        ≤ ∑ i ∈ Finset.Icc 1 (m - 2), 15 / 4 * Cvth * (S.sigma i ^ 2 * S.sTilt P N1 k (i + 1)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          obtain ⟨hA0', hA1⟩ := hA i hi.1 hi.2
          obtain ⟨hθ0, hθ1⟩ := hθ i hi.1 hi.2
          rw [abs_mul, abs_of_nonneg hA0']
          have hsin : |Real.sin (S.thetaPair i m t)| ≤ 5 / 2 * Cvth * S.sTilt P N1 k (i + 1) :=
            (Real.abs_sin_le_abs).trans (by rwa [abs_of_nonneg hθ0])
          calc S.Aamp P N1 i t * |Real.sin (S.thetaPair i m t)|
              ≤ (3 / 2 * S.sigma i ^ 2) * (5 / 2 * Cvth * S.sTilt P N1 k (i + 1)) :=
                mul_le_mul hA1 hsin (abs_nonneg _) (by positivity)
            _ = 15 / 4 * Cvth * (S.sigma i ^ 2 * S.sTilt P N1 k (i + 1)) := by ring
      _ = 15 / 4 * Cvth * ∑ i ∈ Finset.Icc 1 (m - 2), S.sigma i ^ 2 * S.sTilt P N1 k (i + 1) := by
          rw [Finset.mul_sum]
      _ ≤ 15 / 4 * Cvth * (εs * (S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
  nlinarith

/-- `|tan x| ≤ 2 |x|` for `|x| ≤ 1/2`. -/
theorem abs_tan_le (x : ℝ) (hx : |x| ≤ 1 / 2) : |Real.tan x| ≤ 2 * |x| := by
  have hcos : 1 / 2 ≤ Real.cos x := by cas
  have hcpos : 0 < Real.cos x := by linarith
  rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos]
  have hs := Real.abs_sin_le_abs (x := x)
  nlinarith [abs_nonneg (Real.sin x), abs_nonneg x]

/-- The blend term is bounded: from the bounds on `E1`, `E2`, `E3`, tilts at most `1/2` and the tilt
relation `phi m = phi (m - 1) + vartheta m`, `|Fblend| ≤ K (s fs + fs |phi (m - 1)|)`. -/
private theorem F_le (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (t : ℝ) (Cvth kE1 kE23 K s fs : ℝ) (hCv : 0 ≤ Cvth) (hkE1 : 0 ≤ kE1) (hkE23 : 0 ≤ kE23)
    (hK : kE1 + 4 * (Cvth + 1) * kE23 ≤ K) (hs : 0 ≤ s) (hfs : 0 ≤ fs)
    (hη : 0 ≤ S.etaBlend P N1 k m t ∧ S.etaBlend P N1 k m t ≤ 1)
    (hE1 : |S.E1 m t| ≤ kE1 * s * fs) (hE2 : |S.E2 m t| ≤ kE23 * fs)
    (hE3 : |S.E3 P N1 k m t| ≤ kE23 * fs)
    (hφp : |S.phi (m - 1) t| ≤ 1 / 2) (hφ : |S.phi m t| ≤ 1 / 2)
    (hsum : S.phi m t = S.phi (m - 1) t + S.vartheta m t)
    (hϑ : 0 ≤ S.vartheta m t ∧ S.vartheta m t ≤ 2 * Cvth * s) :
    |S.Fblend P N1 k m t| ≤ K * (s * fs + fs * |S.phi (m - 1) t|) := by
  unfold SkeletonReadout.Fblend
  obtain ⟨hη0, hη1⟩ := hη
  have htanp := abs_tan_le _ hφp
  have htan := abs_tan_le _ hφ
  have hφle : |S.phi m t| ≤ |S.phi (m - 1) t| + 2 * Cvth * s := by grind
  have h1 : |S.etaBlend P N1 k m t * S.E1 m t| ≤ kE1 * s * fs := by
    rw [abs_mul, abs_of_nonneg hη0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hη1).trans hE1
  have h2 : |S.etaBlend P N1 k m t * S.E2 m t * Real.tan (S.phi m t)| ≤
      kE23 * fs * (2 * (|S.phi (m - 1) t| + 2 * Cvth * s)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hη0]
    refine mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hη1).trans hE2)
      (htan.trans (by linarith)) (abs_nonneg _) (by positivity)
  have h3 : |(1 - S.etaBlend P N1 k m t) * S.E3 P N1 k m t * Real.tan (S.phi (m - 1) t)| ≤
      kE23 * fs * (2 * |S.phi (m - 1) t|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith)]
    refine mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hE3)
      htanp (abs_nonneg _) (by positivity)
  have habs := abs_nonneg (S.phi (m - 1) t)
  calc |S.etaBlend P N1 k m t * S.E1 m t - S.etaBlend P N1 k m t * S.E2 m t * Real.tan (S.phi m t) -
          (1 - S.etaBlend P N1 k m t) * S.E3 P N1 k m t * Real.tan (S.phi (m - 1) t)|
      ≤ |S.etaBlend P N1 k m t * S.E1 m t| +
          |S.etaBlend P N1 k m t * S.E2 m t * Real.tan (S.phi m t)|
          + |(1 - S.etaBlend P N1 k m t) * S.E3 P N1 k m t * Real.tan (S.phi (m - 1) t)| := by
        refine (abs_sub _ _).trans ?_
        linarith [abs_sub (S.etaBlend P N1 k m t * S.E1 m t)
          (S.etaBlend P N1 k m t * S.E2 m t * Real.tan (S.phi m t))]
    _ ≤ kE1 * s * fs + kE23 * fs * (2 * (|S.phi (m - 1) t| + 2 * Cvth * s)) +
          kE23 * fs * (2 * |S.phi (m - 1) t|) := by linarith
    _ = (kE1 + 4 * Cvth * kE23) * (s * fs) + (4 * kE23) * (fs * |S.phi (m - 1) t|) := by ring
    _ ≤ K * (s * fs) + K * (fs * |S.phi (m - 1) t|) := by
        have hK1 : kE1 + 4 * Cvth * kE23 ≤ K := by nlinarith
        have hK2 : 4 * kE23 ≤ K := by nlinarith
        exact add_le_add (mul_le_mul_of_nonneg_right hK1 (mul_nonneg hs hfs))
          (mul_le_mul_of_nonneg_right hK2 (mul_nonneg hfs habs))
    _ = K * (s * fs + fs * |S.phi (m - 1) t|) := by ring

/-- The schedule quantities along the readout scales are the readout's tilt, rate and tilt
amplitude. -/
private theorem along (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    tiltAlong P N1 k S.sigma = S.sTilt P N1 k ∧ rateAlong P N1 k S.sigma = S.Gam P N1 k ∧
      tiltAmpAlong P N1 k S.sigma = S.varpi P N1 k :=
  ⟨funext fun _ ↦ rfl, funext fun _ ↦ rfl, funext fun _ ↦ rfl⟩

/-- With the tail and separation conditions on the scales, the sum of `sigma i ^ 2 sTilt (i + 1)`
over the older layers is at most `εs sigma (m - 1)^2 sTilt m`. -/
private theorem gradTail_le (S : SkeletonReadout) (P : DesignParams) (N1 εs : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (hεs : εs ≤ 1 / 2)
    (hiii : (1 - εs) * ∑ i ∈ Finset.Icc 1 (m - 2), S.sTilt P N1 k (i + 1) * S.sigma i ^ 2 ≤
      S.sTilt P N1 k (m - 1) * S.sigma (m - 2) ^ 2)
    (hii : S.sigma (m - 2) * S.sTilt P N1 k (m - 1) ≤ εs * (S.sigma (m - 1) * S.sTilt P N1 k m))
    (hsep : S.sigma (m - 2) ≤ εs * S.sigma (m - 1))
    (hσ2 : 0 ≤ S.sigma (m - 2)) (hσ1 : 0 ≤ S.sigma (m - 1)) (hs : 0 ≤ S.sTilt P N1 k m) :
    ∑ i ∈ Finset.Icc 1 (m - 2), S.sigma i ^ 2 * S.sTilt P N1 k (i + 1) ≤
      εs * (S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m) := by
  have hcomm : ∑ i ∈ Finset.Icc 1 (m - 2), S.sigma i ^ 2 * S.sTilt P N1 k (i + 1) =
      ∑ i ∈ Finset.Icc 1 (m - 2), S.sTilt P N1 k (i + 1) * S.sigma i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcomm]
  have h4 : 0 ≤ S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m := mul_nonneg (sq_nonneg _) hs
  -- A negative `εs` forces `σ (m - 2) = σ (m - 1) = 0`, and then `hiii` gives the bound.
  rcases lt_or_ge εs 0 with hεneg | hεs0
  · have hεσ : εs * S.sigma (m - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hεneg.le hσ1
    have hσm2 : S.sigma (m - 2) = 0 := le_antisymm (hsep.trans hεσ) hσ2
    have hσm1 : S.sigma (m - 1) = 0 := by
      have h0 : εs * S.sigma (m - 1) = 0 := by linarith
      exact (mul_eq_zero.1 h0).resolve_left hεneg.ne
    rw [hσm2, zero_pow two_ne_zero, mul_zero] at hiii
    rw [hσm1, zero_pow two_ne_zero, zero_mul, mul_zero]
    nlinarith
  -- A negative sum is below the nonnegative right side.
  rcases lt_or_ge (∑ i ∈ Finset.Icc 1 (m - 2), S.sTilt P N1 k (i + 1) * S.sigma i ^ 2) 0 with
    hneg | hsum0
  · exact hneg.le.trans (mul_nonneg hεs0 h4)
  have h1 : ∑ i ∈ Finset.Icc 1 (m - 2), S.sTilt P N1 k (i + 1) * S.sigma i ^ 2 ≤
      2 * (S.sTilt P N1 k (m - 1) * S.sigma (m - 2) ^ 2) := by nlinarith
  have h2 : S.sTilt P N1 k (m - 1) * S.sigma (m - 2) ^ 2 ≤
      εs * (S.sigma (m - 2) * (S.sigma (m - 1) * S.sTilt P N1 k m)) :=
    calc S.sTilt P N1 k (m - 1) * S.sigma (m - 2) ^ 2
        = S.sigma (m - 2) * (S.sigma (m - 2) * S.sTilt P N1 k (m - 1)) := by ring
      _ ≤ S.sigma (m - 2) * (εs * (S.sigma (m - 1) * S.sTilt P N1 k m)) :=
          mul_le_mul_of_nonneg_left hii hσ2
      _ = εs * (S.sigma (m - 2) * (S.sigma (m - 1) * S.sTilt P N1 k m)) := by ring
  have h3 : S.sigma (m - 2) * (S.sigma (m - 1) * S.sTilt P N1 k m) ≤
      εs * (S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m) :=
    calc S.sigma (m - 2) * (S.sigma (m - 1) * S.sTilt P N1 k m)
        ≤ (εs * S.sigma (m - 1)) * (S.sigma (m - 1) * S.sTilt P N1 k m) :=
          mul_le_mul_of_nonneg_right hsep (mul_nonneg hσ1 hs)
      _ = εs * (S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m) := by ring
  calc ∑ i ∈ Finset.Icc 1 (m - 2), S.sTilt P N1 k (i + 1) * S.sigma i ^ 2
      ≤ 2 * (εs * (εs * (S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m))) := by nlinarith
    _ = (2 * εs) * (εs * (S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m)) := by ring
    _ ≤ 1 * (εs * (S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hεs0 h4)
    _ = εs * (S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m) := one_mul _

/-- Lemma 4.13 (b) at stage `m ≥ 2`: under the window and design facts, the domination of the
letters `kE23`, `kE1`, `kSigmaSum` and the others, `hypH` and the bootstrap, `OldStrainErrors` holds
up to `t'`. -/
theorem main (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ)
    (hcW : 0 < W.cW) (hCW : 0 ≤ W.CW) (hcv : 0 < W.cvth) (hCv : 0 ≤ W.Cvth) (hCWall : 0 ≤ W.CWall)
    (hε4 : ε ≤ 1 / 4) (hεs : 0 < εs) (hεs2 : εs ≤ 1 / 2)
    (hsStar0 : 0 < P.sStar) (hsStar : P.sStar ≤ 1 / 8) (hA0 : 0 ≤ P.A0)
    (heta : ∀ x : ℝ, 0 ≤ P.eta x ∧ P.eta x ≤ 1)
    (hkE23 : 0 ≤ L.kE23) (hkE1 : 0 ≤ L.kE1) (hkSig : 0 ≤ L.kSigmaSum)
    (dE23 : 10 * W.CW * W.Cvth ≤ L.kE23) (dE1 : 40 * W.CW * W.Cvth ^ 2 ≤ L.kE1)
    (dSig : 16 * W.Cvth ^ 2 * (W.CW + W.CWall + 1) ≤ L.kSigmaSum) (dEps : L.kSigmaSum ≤ L.kSigmaEps)
    (dOld : 4 * W.Cvth + 2 ≤ L.kOldGrad) (dF : L.kE1 + 4 * (W.Cvth + 1) * L.kE23 ≤ L.kF)
    (hphi : ∀ (j : ℕ) (t : ℝ), S.phi j t = Real.arcsin ((Mat2.unitVec (S.zeta j t)) 0))
    (hSF : ScheduleFacts W P εs N1 k S.sigma) (ha : OldStrainAngles W L P ε εs N1 k S m t') :
    OldStrainErrors W L P ε εs N1 k S m t' := by
  intro hm hJ hH hB t ht
  have hat := (ha hm hJ hH hB t ht).2.1
  have hσpos : ∀ i : ℕ, i ≤ m - 1 → 0 < S.sigma i := fun i hi ↦ hH.1.sigma_pos i (by omega)
  have hsched := hSF m (clockLaw W L P ε εs N1 k S m hH)
  obtain ⟨halong1, halong2, halong3⟩ := along S P N1 k
  rw [halong1, halong2, halong3] at hsched
  obtain ⟨hS1, -, hS3, -, hS5, -, -, -, -, -, -, -, -, hS14, -⟩ := hsched
  have hspos : ∀ j : ℕ, 2 ≤ j → j ≤ m → 0 < S.sTilt P N1 k j := fun j hj hjm ↦ (hS3.1 j hj hjm).1
  have hLpos : 0 < logGain P N1 k m := (hS5.1 m (by omega) le_rfl).1
  obtain ⟨hφp, hφm, hϑ0, hϑ1, hΩlo, hΩhi, -, -⟩ := hB.1 t ht
  have hB2 := hB.2 t ht
  have hΩ : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 → 0 ≤ S.Omega i t ∧ S.Omega i t ≤ 2 * W.CW * S.sigma i := by
    intro i hi him
    obtain ⟨h₁, h₂, -⟩ := hB2.1 i hi him
    exact ⟨(mul_nonneg (mul_nonneg (by norm_num) hcW.le) (hσpos i (by omega)).le).trans h₁, h₂⟩
  have hσm1 := (hσpos (m - 1) le_rfl).le
  have hΩtop : |S.Omega (m - 1) t| ≤ (1 / 2 + 2 * W.CWall) * S.sigma (m - 1) := by
    rw [abs_le]
    have h1 : 2 * ε * S.sigma (m - 1) ≤ 1 / 2 * S.sigma (m - 1) := by
      nlinarith only [hε4, hσm1]
    have h2 : 0 ≤ 2 * W.CWall * S.sigma (m - 1) := by positivity
    constructor
    · linarith only [hΩlo, h1, h2]
    · linarith only [hΩhi, hσm1]
  have hθ : ∀ i j' : ℕ, 1 ≤ i → i < j' → j' ≤ m → i ≤ m - 2 →
      0 ≤ S.thetaPair i j' t ∧ S.thetaPair i j' t ≤ 5 / 2 * W.Cvth * S.sTilt P N1 k (i + 1) := by
    intro i j' hi hij hjm him
    obtain ⟨h₁, h₂⟩ := hat i j' hi hij hjm (by omega)
    have hs := (hspos (i + 1) (by omega) (by omega)).le
    have hcs : 0 ≤ W.Cvth * S.sTilt P N1 k (i + 1) := mul_nonneg hCv hs
    refine ⟨(mul_nonneg (mul_nonneg (by norm_num) hcv.le) hs).trans h₁, h₂.trans ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left hε4 hcs, hcs]
  have hϑ : 0 ≤ S.vartheta m t ∧ S.vartheta m t ≤ 2 * W.Cvth * S.sTilt P N1 k m := ⟨hϑ0, hϑ1⟩
  have hw : ∀ i : ℕ, 0 ≤ S.ramp P N1 k i t ∧ S.ramp P N1 k i t ≤ 1 :=
    fun i ↦ ramp_mem S P heta N1 k i t
  have hsum : ∑ i ∈ Finset.Icc 1 (m - 2), S.sigma i * S.sTilt P N1 k (i + 1) ≤
      2 * frakS P N1 k S m := by
    refine sum_sigma_sTilt_le S P N1 εs k m hm (fun i hi ↦ hσpos i (by omega))
      (fun l hl hlm ↦ logGain_mono W P εs N1 k m hS5 l (m - 1) (by omega) hlm
        (by omega))
      (hS5.1 (m - 1) (by omega) (by omega)).1.le ?_ hεs2
    intro hm3
    have h := (hS1.2.2.2.2.1 (m - 3) (by omega)).1
    have heq : m - 3 + 1 = m - 2 := by omega
    rwa [heq] at h
  have hfrak : 0 ≤ frakS P N1 k S m := by
    unfold frakS
    split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (hspos (m - 1) (by omega) (by omega)).le (hσpos (m - 2) (by omega)).le
  have hE2 : |S.E2 m t| ≤ L.kE23 * frakS P N1 k S m :=
    E2_le S P N1 k m t W.CW W.Cvth L.kE23 hCW hCv dE23 hΩ
      (fun i hi him ↦ hθ i m hi (by omega) le_rfl him) (fun i hi ↦ (hσpos i (by omega)).le)
      hsum hfrak
  have hE3 : |S.E3 P N1 k m t| ≤ L.kE23 * frakS P N1 k S m :=
    E3_le S P N1 k m t W.CW W.Cvth L.kE23 hCW hCv dE23 hw hΩ
      (fun i hi him ↦ hθ i (m - 1) hi (by omega) (by omega) him)
      (fun i hi ↦ (hσpos i (by omega)).le) hsum hfrak
  have hE1 : |S.E1 m t| ≤ L.kE1 * S.sTilt P N1 k m * frakS P N1 k S m :=
    E1_le S P N1 k m t W.CW W.Cvth L.kE1 hCW dE1 hΩ
      (fun i hi him ↦ hθ i m hi (by omega) le_rfl him)
      (fun i hi him ↦ hθ i (m - 1) hi (by omega) (by omega) him) hϑ
      (fun i hi ↦ (hσpos i (by omega)).le) hsum hfrak (hspos m hm le_rfl).le
  have hSig0 : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → 0 ≤ S.SigmaK P N1 k j t := fun j _ hjm ↦
    SigmaK_nonneg S P heta N1 k j t (fun i hi hij ↦ (hΩ i hi (by omega)).1)
  have hSigSum : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      |S.SigmaK P N1 k j t| ≤
        L.kSigmaSum * ∑ i ∈ Finset.Ico 1 j, S.sigma i * S.sTilt P N1 k (i + 1) ^ 2 :=
    fun j _ hjm ↦ SigmaK_abs_le S P N1 k m j t W.CW W.CWall W.Cvth L.kSigmaSum
      hCW hCWall dSig hjm hw hΩ hΩtop hθ hϑ (fun i hi ↦ (hσpos i hi).le)
  have hSigEps : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      |S.SigmaK P N1 k j t| ≤ L.kSigmaEps * εs * S.Gam P N1 k m / logGain P N1 k m := by
    intro j hj hjm
    have h14 : logGain P N1 k m * ∑ i ∈ Finset.Ico 1 j, S.sigma i * S.sTilt P N1 k (i + 1) ^ 2 ≤
        εs * S.Gam P N1 k m := hS14.2.2.2.2.2 j hj hjm
    have hX0 : 0 ≤ ∑ i ∈ Finset.Ico 1 j, S.sigma i * S.sTilt P N1 k (i + 1) ^ 2 :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hσpos i (by grind)).le (sq_nonneg _)
    have hX : ∑ i ∈ Finset.Ico 1 j, S.sigma i * S.sTilt P N1 k (i + 1) ^ 2 ≤
        εs * S.Gam P N1 k m / logGain P N1 k m := by
      rw [le_div_iff₀ hLpos, mul_comm]
      exact h14
    have hq : 0 ≤ εs * S.Gam P N1 k m / logGain P N1 k m := hX0.trans hX
    calc |S.SigmaK P N1 k j t|
        ≤ L.kSigmaSum * ∑ i ∈ Finset.Ico 1 j, S.sigma i * S.sTilt P N1 k (i + 1) ^ 2 :=
          hSigSum j hj hjm
      _ ≤ L.kSigmaSum * (εs * S.Gam P N1 k m / logGain P N1 k m) :=
          mul_le_mul_of_nonneg_left hX hkSig
      _ ≤ L.kSigmaEps * (εs * S.Gam P N1 k m / logGain P N1 k m) :=
          mul_le_mul_of_nonneg_right dEps hq
      _ = L.kSigmaEps * εs * S.Gam P N1 k m / logGain P N1 k m := by ring
  have hfb : S.phi (m - 1) t = 0 →
      S.feedback P N1 k (m - 1) t = -S.SigmaK P N1 k (m - 1) t ∧
      -(L.kSigmaEps * εs * S.Gam P N1 k m / logGain P N1 k m) ≤ S.feedback P N1 k (m - 1) t ∧
      S.feedback P N1 k (m - 1) t ≤ 0 := by
    intro h0
    obtain ⟨heq, hle⟩ := (kfree W L P ε εs N1 k S m t' hcW heta hphi hm hH
      hB t ht).2 h0
    refine ⟨heq, ?_, hle⟩
    rw [heq, neg_le_neg_iff]
    exact (le_abs_self _).trans (hSigEps (m - 1) (by omega) (by omega))
  have hOld : |∑ i ∈ Finset.range (m - 1), S.Aamp P N1 i t * Real.sin (S.thetaPair i m t)| ≤
      L.kOldGrad * εs * S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m := by
    have hbase : P.A0 ≤ εs * (S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m) := hS14.2.2.2.1 m hm le_rfl
    have hA : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 →
        0 ≤ S.Aamp P N1 i t ∧ S.Aamp P N1 i t ≤ 3 / 2 * S.sigma i ^ 2 := by
      intro i hi him
      obtain ⟨-, -, hrel⟩ := hB2.1 i hi him
      simp only [Window.Mem, Window.relTol] at hrel
      have hσ2 : 0 < S.sigma i ^ 2 := pow_pos (hσpos i (by omega)) 2
      obtain ⟨hlo, hhi⟩ := hrel
      rw [le_div_iff₀ hσ2] at hlo
      rw [div_le_iff₀ hσ2] at hhi
      constructor
      · nlinarith only [hlo, hε4, hσ2.le]
      · nlinarith only [hhi, hε4, hσ2.le]
    have htail : ∑ i ∈ Finset.Icc 1 (m - 2), S.sigma i ^ 2 * S.sTilt P N1 k (i + 1) ≤
        εs * (S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m) := by
      rcases Nat.lt_or_ge m 3 with hm3 | hm3
      · have hemp : Finset.Icc 1 (m - 2) = ∅ := by grind
        rw [hemp, Finset.sum_empty]
        exact mul_nonneg hεs.le (mul_nonneg (sq_nonneg _) (hspos m hm le_rfl).le)
      · have hiii := hS14.2.2.1 (m - 2) (by omega) (by omega)
        have hm21 : m - 2 + 1 = m - 1 := by omega
        rw [hm21] at hiii
        have hii := hS14.2.1 (m - 1) (by omega) (by omega)
        have hm11 : m - 1 - 1 = m - 2 := by omega
        have hm1p : m - 1 + 1 = m := by omega
        rw [hm11, hm1p] at hii
        have hsep := (hS1.1 (m - 1) (by omega) (by omega)).2
        rw [hm11] at hsep
        exact gradTail_le S P N1 εs k m hεs2
          hiii hii hsep (hσpos (m - 2) (by omega)).le hσm1 (hspos m hm le_rfl).le
    exact oldGrad_le S P N1 εs k m t W.Cvth L.kOldGrad hCv dOld hm hA0 hbase hA
      (fun i hi him ↦ hθ i m hi (by omega) le_rfl him) htail
  have hF : |S.Fblend P N1 k m t| ≤
      L.kF * (S.sTilt P N1 k m * frakS P N1 k S m + frakS P N1 k S m * |S.phi (m - 1) t|) := by
    obtain ⟨-, -, hvarpi_eq, -, -, hCs, hCphi⟩ := hS3.1 m hm le_rfl
    have hsm := (hspos m hm le_rfl).le
    have hvarpi0 : 0 ≤ S.varpi P N1 k m := by cas
    have h1 : 2 * (W.Cphi + W.Cvth) * S.varpi P N1 k m ≤ 2 * (εs * P.sStar) := by
      nlinarith only [hCphi, mul_nonneg hCv hvarpi0]
    have h2 : εs * P.sStar ≤ 1 / 16 := by cega
    have hφp' : |S.phi (m - 1) t| ≤ 1 / 2 := by linarith only [hφp, h1, h2]
    have hφm' : |S.phi m t| ≤ 1 / 2 := by linarith only [hφm, h1, h2, hCs]
    have hsumφ : S.phi m t = S.phi (m - 1) t + S.vartheta m t := by
      have hm0 : m ≠ 0 := by omega
      have hm10 : m - 1 ≠ 0 := by omega
      simp only [SkeletonReadout.vartheta, SkeletonReadout.tilt,
          ite_eq_right hm0, ite_eq_right hm10]
      ring
    exact F_le S P N1 k m t W.Cvth L.kE1 L.kE23 L.kF (S.sTilt P N1 k m)
      (frakS P N1 k S m) hCv hkE1 hkE23 dF hsm hfrak (heta _) hE1 hE2 hE3 hφp' hφm' hsumφ hϑ
  exact ⟨hE2, hE3, hE1, hSig0, fun j hj hjm ↦ ⟨hSigSum j hj hjm, hSigEps j hj hjm⟩, hfb, hOld, hF⟩

end AffineCore.Skeleton.StageAux.OldStrainErrorsCore
