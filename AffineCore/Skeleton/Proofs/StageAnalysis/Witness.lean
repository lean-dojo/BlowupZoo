/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Proofs.TimeRegularity.PairAngleSizes
import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.FamilyAtLam
import AffineCore.Skeleton.Framework.StageAux.ClosureGlue
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
public import CAS.CEGA
import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainCoeffs
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The core vorticity at landing

We prove `WitnessClosed`: at every stage in standing, given the stage index and family facts, the
closure, the root, the steer masses and the landing values, the witness facts hold. The feedback of
the landed layer equals `-Σ_m` and is small, and twice the feedback plus the ramped vorticities is
at least `(1/3 - kWitness εs) σ_{m-1}`.
-/

public section

namespace AffineCore.StageAnalysis
open Set
namespace WitnessClosed

/-- For a flat layer (`ζ_0 = 0`, `φ = 0`) the feedback equals `-Σ_m`. -/
private theorem feedback_eq_neg_SigmaK (S : SkeletonReadout) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (hz0 : (S.zeta m t) 0 = 0) (hz1 : (S.zeta m t) 1 ≠ 0) (hφ : S.phi m t = 0) :
    S.feedback P N1 k m t = -S.SigmaK P N1 k m t := by
  unfold SkeletonReadout.feedback SkeletonReadout.SigmaK
  rw [neg_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have hθ : S.thetaPair i m t = -S.phi i t := by
    unfold SkeletonReadout.thetaPair SkeletonReadout.tilt
    rw [ite_eq_right (by omega : m ≠ 0), ite_eq_right (by omega : i ≠ 0), hφ]; ring
  have he : S.ehat i t = Mat2.unitAt (S.phi i t) := by
    unfold SkeletonReadout.ehat; rw [ite_eq_right (by omega)]
  rw [hθ, he, BoussinesqBlowup.inner_coord, (Mat2.perp_coord _).1, (Mat2.perp_coord _).2,
    (Mat2.unitAt_coord _).1, (Mat2.unitAt_coord _).2, hz0, Real.sin_neg]
  field_simp
  ring

/-- If nonnegative gradient scales are each at most `r ≤ 1/2` times the next, then
`∑_{1 ≤ j ≤ n} σ_j ≤ (1 + 2r) σ_n`. -/
private theorem geom_sum {σ : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hσ0 : ∀ j : ℕ, 0 ≤ σ j) :
    ∀ n : ℕ, (∀ j : ℕ, 1 ≤ j → j < n → σ j ≤ r * σ (j + 1)) →
      (∑ j ∈ Finset.Icc 1 n, σ j) ≤ (1 + 2 * r) * σ n := by
  intro n
  induction n with
  | zero => intro _; simp; nlinarith [hσ0 0]
  | succ n ih =>
      intro hsep
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp; nlinarith [hσ0 1]
      rw [Finset.sum_Icc_succ_top (by omega), ]
      have h1 := ih (fun j hj hjn ↦ hsep j hj (by omega))
      have h2 := hsep n hn (Nat.lt_succ_self n)
      nlinarith [hσ0 (n + 1), hσ0 n]


/-- A covector with zero first component and norm at least `c > 0` has nonzero second component. -/
private theorem coord_one_ne_zero {v : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hc : 0 < c)
    (hv : c ≤ ‖v‖) (h0 : v 0 = 0) : v 1 ≠ 0 := by
  intro h
  have hzero : v = 0 := by
    ext i; fin_cases i
    · simpa using h0
    · simpa using h
  rw [hzero, norm_zero] at hv
  linarith only [hc, hv]

/-- The older vorticities at `t` sum in absolute value to at most
`(1 + 2ε)(1 + v̄ + ε + kLand εs) σ_n` when each lies in its band
`[(1/3 - kLand εs) σ_j, (1 + v̄ + kLand εs + kIncr s_{j+1}) σ_j]` with `kIncr s_{j+1} ≤ ε`, and the
gradient scales are separated by `εs ≤ min (1/2) ε`. -/
private theorem sum_abs_Omega_le (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} {t ε εs vbar kLand kIncr : ℝ} (hεs : 0 ≤ εs) (hε2 : εs ≤ 1 / 2) (hεsε : εs ≤ ε)
    (hfloor : 0 < 1 / 3 - kLand * εs) (hcoef : 0 ≤ 1 + vbar + ε + kLand * εs)
    (hσnn : ∀ j : ℕ, 0 ≤ S.sigma j) (hσpos : ∀ j : ℕ, 1 ≤ j → j ≤ n → 0 < S.sigma j)
    (hsep : ∀ j : ℕ, 1 ≤ j → j < n → S.sigma j ≤ εs * S.sigma (j + 1))
    (hΩ : ∀ j : ℕ, 1 ≤ j → j ≤ n → (1 / 3 - kLand * εs) * S.sigma j ≤ S.Omega j t ∧
      S.Omega j t ≤ (1 + vbar + kLand * εs + kIncr * S.sTilt P N1 k (j + 1)) * S.sigma j)
    (hinc : ∀ j : ℕ, 1 ≤ j → j ≤ n → kIncr * S.sTilt P N1 k (j + 1) ≤ ε) :
    ∑ j ∈ Finset.Icc 1 n, |S.Omega j t| ≤
      (1 + 2 * ε) * (1 + vbar + ε + kLand * εs) * S.sigma n := by
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      |S.Omega j t| ≤ (1 + vbar + ε + kLand * εs) * S.sigma j := by
    intro j hj
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
    obtain ⟨hlo, hhi⟩ := hΩ j hj1 hjn
    have hσj := hσpos j hj1 hjn
    have h0 : 0 ≤ S.Omega j t := by
      have := mul_pos hfloor hσj; linarith only [this, hlo]
    rw [abs_of_nonneg h0]
    have h4 := mul_le_mul_of_nonneg_right (hinc j hj1 hjn) hσj.le
    have e : (1 + vbar + kLand * εs + kIncr * S.sTilt P N1 k (j + 1)) * S.sigma j =
        (1 + vbar + kLand * εs) * S.sigma j + kIncr * S.sTilt P N1 k (j + 1) * S.sigma j := by
      ring
    rw [e] at hhi
    linarith only [hhi, h4]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hgeom := geom_sum (σ := S.sigma) hεs hε2 hσnn n hsep
  have h2 : (1 + 2 * εs) * S.sigma n ≤ (1 + 2 * ε) * S.sigma n :=
    mul_le_mul_of_nonneg_right (by linarith) (hσnn n)
  calc ∑ j ∈ Finset.Icc 1 n, |S.Omega j t|
      ≤ (1 + vbar + ε + kLand * εs) * ∑ j ∈ Finset.Icc 1 n, S.sigma j := hsum
    _ ≤ (1 + vbar + ε + kLand * εs) * ((1 + 2 * ε) * S.sigma n) :=
      mul_le_mul_of_nonneg_left (hgeom.trans h2) hcoef
    _ = (1 + 2 * ε) * (1 + vbar + ε + kLand * εs) * S.sigma n := by ring

/-- The older vorticities at `t` are at most `CW σ_i` when the layers up to `n` lie below
`(1 + v̄ + kLand εs + kIncr s_{i+1}) σ_i`, the layer `n + 1` below `(1 + v̄ + kLand εs) σ_{n+1}`,
the tilts are at most `εs` and `1 + v̄ + kLand εs + kIncr εs ≤ CW`. -/
private theorem Omega_le_CW (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} {t vbar kLand kIncr CW εs : ℝ} (hkI : 0 ≤ kIncr) (hεs : 0 ≤ εs)
    (hCW : 1 + vbar + kLand * εs + kIncr * εs ≤ CW) (hσnn : ∀ j : ℕ, 0 ≤ S.sigma j)
    (hsε : ∀ j : ℕ, 2 ≤ j → j ≤ n + 2 → S.sTilt P N1 k j ≤ εs)
    (hold : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      S.Omega j t ≤ (1 + vbar + kLand * εs + kIncr * S.sTilt P N1 k (j + 1)) * S.sigma j)
    (htop : S.Omega (n + 1) t ≤ (1 + vbar + kLand * εs) * S.sigma (n + 1)) :
    ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → S.Omega i t ≤ CW * S.sigma i := by
  intro i hi1 hi2
  rcases Nat.lt_or_ge i (n + 1) with hlt | hge
  · have hinc : kIncr * S.sTilt P N1 k (i + 1) ≤ kIncr * εs :=
      mul_le_mul_of_nonneg_left (hsε (i + 1) (by omega) (by omega)) hkI
    exact (hold i hi1 (by omega)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hCW, hinc]) (hσnn i))
  · obtain rfl : i = n + 1 := by omega
    have hK : 0 ≤ kIncr * εs := mul_nonneg hkI hεs
    exact htop.trans (mul_le_mul_of_nonneg_right (by linarith only [hCW, hK]) (hσnn _))

/-- The strain sum `Σ_{n+2}` at `t` is at most `K ∑ σ_i s_{i+1}²` when the older vorticities lie in
`[0, CW σ_i]`, the relative tilts in `[0, 2 Cϑ s_j]`, the tilts after `s_{i+1}` sum to at most
`εs s_{i+1}` with `εs ≤ 1/2`, and `16 Cϑ² (CW + CWall + 1) ≤ K`. -/
private theorem SigmaK_le_sum (S : SkeletonReadout) {P : DesignParams} (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ} {t Cvth CW CWall K εs : ℝ}
    (hK : 16 * Cvth ^ 2 * (CW + CWall + 1) ≤ K) (hCW : 0 ≤ CW) (hCWall : 0 ≤ CWall)
    (hCv : 0 ≤ Cvth) (hε2 : εs ≤ 1 / 2) (hσnn : ∀ j : ℕ, 0 ≤ S.sigma j)
    (hΩnn : ∀ i ∈ Finset.Ico 1 (n + 2), 0 ≤ S.Omega i t)
    (hΩCW : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → S.Omega i t ≤ CW * S.sigma i)
    (hϑ : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 →
      0 ≤ S.vartheta j t ∧ S.vartheta j t ≤ 2 * Cvth * S.sTilt P N1 k j)
    (hs0 : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → 0 ≤ S.sTilt P N1 k (i + 1))
    (htail : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 →
      ∑ j ∈ Finset.Ioc (i + 1) (n + 2), S.sTilt P N1 k j ≤ εs * S.sTilt P N1 k (i + 1)) :
    S.SigmaK P N1 k (n + 2) t ≤
      K * ∑ i ∈ Finset.Ico 1 (n + 2), S.sigma i * S.sTilt P N1 k (i + 1) ^ 2 := by
  have hθ : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 →
      |S.thetaPair i (n + 2) t| ≤ 3 * Cvth * S.sTilt P N1 k (i + 1) := by
    intro i hi1 hi2
    rw [TimeRegularity.SizesZ7Closed.thetaPair_eq_sum S i (n + 2) (by omega) t]
    have hnn : ∀ j ∈ Finset.Ioc i (n + 2), 0 ≤ S.vartheta j t := fun j hj ↦
      (hϑ j (by have := (Finset.mem_Ioc.1 hj).1; omega) (Finset.mem_Ioc.1 hj).2).1
    rw [abs_of_nonneg (Finset.sum_nonneg hnn)]
    have hle : ∑ j ∈ Finset.Ioc i (n + 2), S.vartheta j t ≤
        ∑ j ∈ Finset.Ioc i (n + 2), 2 * Cvth * S.sTilt P N1 k j :=
      Finset.sum_le_sum (fun j hj ↦
        (hϑ j (by have := (Finset.mem_Ioc.1 hj).1; omega) (Finset.mem_Ioc.1 hj).2).2)
    rw [← Finset.mul_sum] at hle
    have hsplit : ∑ j ∈ Finset.Ioc i (n + 2), S.sTilt P N1 k j =
        S.sTilt P N1 k (i + 1) + ∑ j ∈ Finset.Ioc (i + 1) (n + 2), S.sTilt P N1 k j := by
      have : Finset.Ioc i (n + 2) = insert (i + 1) (Finset.Ioc (i + 1) (n + 2)) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]
    have htl := htail i hi1 hi2
    rw [hsplit] at hle
    have hC2 : 0 ≤ 2 * Cvth := by linarith
    have h1 : 2 * Cvth * (S.sTilt P N1 k (i + 1) +
        ∑ j ∈ Finset.Ioc (i + 1) (n + 2), S.sTilt P N1 k j) ≤
        2 * Cvth * (S.sTilt P N1 k (i + 1) + εs * S.sTilt P N1 k (i + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith only [htl]) hC2
    have hCs : 0 ≤ Cvth * S.sTilt P N1 k (i + 1) := mul_nonneg hCv (hs0 i hi1 hi2)
    have h2 : 2 * εs * (Cvth * S.sTilt P N1 k (i + 1)) ≤ 1 * (Cvth * S.sTilt P N1 k (i + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε2]) hCs
    linarith only [hle, h1, h2]
  have hKSS : 9 * Cvth ^ 2 * CW ≤ K := by
    have e : 16 * Cvth ^ 2 * (CW + CWall + 1) =
        9 * Cvth ^ 2 * CW + (7 * (Cvth ^ 2 * CW) + 16 * (Cvth ^ 2 * CWall) + 16 * Cvth ^ 2) := by
      ring
    have h3 := mul_nonneg (sq_nonneg Cvth) hCW
    have h4 := mul_nonneg (sq_nonneg Cvth) hCWall
    have h5 := sq_nonneg Cvth
    rw [e] at hK
    linarith only [hK, h3, h4, h5]
  unfold SkeletonReadout.SigmaK
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i hi ↦ ?_)
  obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
  obtain ⟨_, hr1⟩ := OldStrainCoeffsStatement.ramp_mem hP S N1 k i t
  have hΩ0 := hΩnn i hi
  have hΩ1 := hΩCW i hi1 (by omega)
  have hsin : Real.sin (S.thetaPair i (n + 2) t) ^ 2 ≤
      (3 * Cvth * S.sTilt P N1 k (i + 1)) ^ 2 := by
    have h1 : Real.sin (S.thetaPair i (n + 2) t) ^ 2 ≤ S.thetaPair i (n + 2) t ^ 2 :=
      sq_le_sq.2 (Real.abs_sin_le_abs)
    have h2 : S.thetaPair i (n + 2) t ^ 2 ≤ (3 * Cvth * S.sTilt P N1 k (i + 1)) ^ 2 :=
      sq_le_sq.2 ((hθ i hi1 (by omega)).trans (le_abs_self _))
    exact h1.trans h2
  have hσi := hσnn i
  have hs2 : 0 ≤ S.sTilt P N1 k (i + 1) ^ 2 := sq_nonneg _
  calc S.ramp P N1 k i t * S.Omega i t * Real.sin (S.thetaPair i (n + 2) t) ^ 2
      ≤ 1 * (CW * S.sigma i) * (3 * Cvth * S.sTilt P N1 k (i + 1)) ^ 2 := by
        apply mul_le_mul (mul_le_mul hr1 hΩ1 hΩ0 zero_le_one) hsin (sq_nonneg _)
        exact mul_nonneg zero_le_one (mul_nonneg hCW hσi)
    _ = (9 * Cvth ^ 2 * CW) * (S.sigma i * S.sTilt P N1 k (i + 1) ^ 2) := by ring
    _ ≤ K * (S.sigma i * S.sTilt P N1 k (i + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right hKSS (mul_nonneg hσi hs2)

/-- If the gradient scales are nonnegative and separated by `εs ≤ 1/2` and the tilts lie in
`[0, εs]`, then `∑_{1 ≤ i ≤ n + 1} σ_i s_{i+1}² ≤ 2 εs² σ_{n+1}`. -/
private theorem sum_sigma_sq_le (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} {εs : ℝ} (hεs : 0 ≤ εs) (hε2 : εs ≤ 1 / 2) (hσnn : ∀ j : ℕ, 0 ≤ S.sigma j)
    (hsep : ∀ j : ℕ, 1 ≤ j → j < n + 1 → S.sigma j ≤ εs * S.sigma (j + 1))
    (hs : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 →
      0 ≤ S.sTilt P N1 k (i + 1) ∧ S.sTilt P N1 k (i + 1) ≤ εs) :
    ∑ i ∈ Finset.Ico 1 (n + 2), S.sigma i * S.sTilt P N1 k (i + 1) ^ 2 ≤
      2 * εs ^ 2 * S.sigma (n + 1) := by
  have hterm : ∀ i ∈ Finset.Ico 1 (n + 2),
      S.sigma i * S.sTilt P N1 k (i + 1) ^ 2 ≤ εs ^ 2 * S.sigma i := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    obtain ⟨hs0, hs1⟩ := hs i hi1 (by omega)
    have hsq : S.sTilt P N1 k (i + 1) ^ 2 ≤ εs ^ 2 := pow_le_pow_left₀ hs0 hs1 2
    have := mul_le_mul_of_nonneg_left hsq (hσnn i)
    linarith only [this]
  have h1 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at h1
  have hIcc : Finset.Ico 1 (n + 2) = Finset.Icc 1 (n + 1) := by rfl
  have hgeom := geom_sum (σ := S.sigma) hεs hε2 hσnn (n + 1) hsep
  rw [← hIcc] at hgeom
  have h2 : εs ^ 2 * ∑ i ∈ Finset.Ico 1 (n + 2), S.sigma i ≤
      εs ^ 2 * ((1 + 2 * εs) * S.sigma (n + 1)) :=
    mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)
  have h3 : εs ^ 2 * ((1 + 2 * εs) * S.sigma (n + 1)) ≤ 2 * εs ^ 2 * S.sigma (n + 1) := by
    have := mul_le_mul_of_nonneg_left (show (1 + 2 * εs) ≤ 2 by linarith only [hε2])
      (mul_nonneg (sq_nonneg εs) (hσnn (n + 1)))
    linarith only [this]
  linarith only [h1, h2, h3]

/-- If `0 ≤ kSS ≤ kSE`, `kSS ≤ kW`, `0 ≤ σ` and `0 < εs ≤ 1/4`, then `kSS (2 εs² σ)` is at most
`kW εs σ` and at most `(1/2) kSE εs σ`. -/
private theorem sigma_sq_arith {kSS kSE kW εs σ : ℝ} (hkSS : 0 ≤ kSS) (hSE : kSS ≤ kSE)
    (hW : kSS ≤ kW) (hσ : 0 ≤ σ) (hεs : 0 < εs) (hεs4 : εs ≤ 1 / 4) :
    kSS * (2 * εs ^ 2 * σ) ≤ kW * εs * σ ∧ kSS * (2 * εs ^ 2 * σ) ≤ 1 / 2 * (kSE * εs * σ) := by
  have h3 : 4 * εs ^ 2 ≤ εs := by
    nlinarith [mul_nonneg hεs.le (by linarith : (0 : ℝ) ≤ 1 / 4 - εs)]
  have hc : 0 ≤ 2 * εs ^ 2 * σ := mul_nonneg (by positivity) hσ
  constructor
  · have h4 := mul_le_mul_of_nonneg_right (show 2 * εs ^ 2 ≤ εs by linarith only [h3, hεs]) hσ
    have h5 := mul_le_mul hW h4 hc (hkSS.trans hW)
    linarith only [h5]
  · have h6 := mul_le_mul_of_nonneg_right h3 hσ
    have h7 := mul_le_mul hSE h6 (mul_nonneg (by positivity) hσ) (hkSS.trans hSE)
    linarith only [h7]

/-- Lemma 4.15 at the landing of stage `n + 2`: if the selected steer system satisfies the model
hypotheses at the model error `(1 + kRed + kChi1 + kW0 + kV0) εs`, the newest layer has landed with
zero vorticity and `Γ > 0`, then the layer below has landed vorticity at least
`(1/3 - (kWitness - kSigmaEps) εs) σ_{n+1}`. -/
private theorem Omega_par_landing_ge (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (hL : L.Valid) (hεs : 0 < εs) (hml : ModelLinks W L P εs)
    (hAt : FamilyAtLam W P N1 k (n + 2))
    (htBI : (Protocol.readout W P N1 k).tB (n + 2) ∈
      Icc ((Protocol.readout W P N1 k).tIn (n + 2)) ((Protocol.readout W P N1 k).tB (n + 2)))
    (hΓS : 0 < (Protocol.readout W P N1 k).Gam P N1 k (n + 2))
    (hσ : 0 < (Protocol.readout W P N1 k).sigma (n + 2 - 1))
    (ha1 : (Protocol.readout W P N1 k).Omega (n + 2) ((Protocol.readout W P N1 k).tB (n + 2)) = 0)
    (hMH : (steerSystemOf P N1 k (Protocol.familyReadout W P N1 k (n + 2)
        ((Protocol.readout W P N1 k).lam (n + 2))) (n + 2) ((Protocol.readout W P N1 k).lam (n + 2))
        ((Protocol.readout W P N1 k).tB (n + 2))).ModelHyp ⟨P.eta, P.eta2⟩ P.cLam
        ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs)) :
    (1 / 3 - (L.kWitness - L.kSigmaEps) * εs) * (Protocol.readout W P N1 k).sigma (n + 2 - 1) ≤
      (Protocol.readout W P N1 k).Omega (n + 2 - 1) ((Protocol.readout W P N1 k).tB (n + 2)) := by
  set S : SkeletonReadout := Protocol.readout W P N1 k
  set R : SkeletonReadout := Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2)) with hRdef
  obtain ⟨KW, δW, hKW, -, hitemW, -, hdomW, -, hδW⟩ := hml.landingW
  have htBeq : R.tB (n + 2) = R.tOne (n + 2) +
      (1 + (SkeletonReadout.Lam P N1 k (n + 2))⁻¹) / R.Gam P N1 k (n + 2) := by
    change S.tB (n + 2) = S.tOne (n + 2) +
      (1 + (SkeletonReadout.Lam P N1 k (n + 2))⁻¹) / S.Gam P N1 k (n + 2)
    have h := Skeleton.ReadoutDict.tb_sub_t1 W P N1 k (n + 1)
    rw [← Skeleton.ReadoutDict.readout_tB_succ_eq, ← Skeleton.ReadoutDict.readout_tOne_succ_eq,
      ← Skeleton.ReadoutDict.readout_Gam_succ, ← Skeleton.ReadoutDict.readout_Lam_succ,
      one_div] at h
    linarith
  have hΓR : 0 < R.Gam P N1 k (n + 2) := hΓS
  have hσR : 0 < R.sigma (n + 2 - 1) := hσ
  have hend : R.Gam P N1 k (n + 2) * (R.tB (n + 2) - R.tOne (n + 2)) =
      1 + (SkeletonReadout.Lam P N1 k (n + 2))⁻¹ := by
    rw [htBeq]; field_simp; ring
  have hslopeR : R.slope (n + 2) (R.tB (n + 2)) = 0 := by
    have e := Skeleton.StageAux.FamilyAtLam.atLam_Omega_eq hAt htBI (show 1 ≤ n + 2 by omega)
      le_rfl
    rw [← hRdef] at e
    change R.Omega (n + 2) (S.tB (n + 2)) / R.Theta (n + 2) (S.tB (n + 2)) = 0
    rw [e, ha1, zero_div]
  have hδ : 0 < (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs :=
    mul_pos (by linarith only [hL.kRed_pos, hL.kChi1_pos, hL.kW0_pos, hL.kV0_pos]) hεs
  have hWlo := (Skeleton.StageAux.SteerClosedFacts.landing_W_window (S := R) hΓR hitemW hδ hδW
    hMH hend hslopeR hσR).1
  have e := Skeleton.StageAux.FamilyAtLam.atLam_Omega_eq hAt htBI
    (show 1 ≤ n + 2 - 1 by omega) (by omega)
  rw [← hRdef] at e
  rw [← e]
  have hKε :
      KW * ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) ≤ (L.kWitness - L.kSigmaEps) * εs := by
    have := mul_le_mul_of_nonneg_right hdomW hεs.le
    nlinarith only [this]
  have h5 := mul_le_mul_of_nonneg_right hKε hσ.le
  have hWlo' :
      (1 / 3 - KW * ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs)) * S.sigma (n + 2 - 1) ≤
      R.Omega (n + 2 - 1) (S.tB (n + 2)) := hWlo
  have e2 : (1 / 3 - KW * ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs)) * S.sigma (n + 2 - 1) =
      1 / 3 * S.sigma (n + 2 - 1) -
        KW * ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) * S.sigma (n + 2 - 1) := by ring
  have e3 : (1 / 3 - (L.kWitness - L.kSigmaEps) * εs) * S.sigma (n + 2 - 1) =
      1 / 3 * S.sigma (n + 2 - 1) - (L.kWitness - L.kSigmaEps) * εs * S.sigma (n + 2 - 1) := by
    ring
  rw [e3]; rw [e2] at hWlo'
  linarith only [h5, hWlo']

end WitnessClosed

open StageAnalysis.WitnessClosed Skeleton.StageAux Skeleton.StageAux.FamilyAtLam in
/-- Under the standing hypotheses the witness facts hold at every stage without default. -/
theorem WitnessClosed.proof : WitnessClosed := by
  intro W L P ε εs N1 k hW hL hDom hP hPW hε hεr hεs hsmall hml _ hsched m hm hnd _ _ hH hidx
    hidxb hGeb hGh hBbox hS h413 h414 h414m h414s hcl hroot hmass hland
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  set S : SkeletonReadout := Protocol.readout W P N1 k
  obtain ⟨⟨ha1, ha2, ha3⟩, ⟨hb1, hb2, _⟩, ⟨_, _⟩, ⟨_, _, hd3⟩, ⟨_, _, -⟩⟩ := hland
  have hlam : S.lam (n + 2) ∈ Icc 0 (S.lamMax P N1 k (n + 2)) := hroot.2.2.2.2.1.1
  have hAt : FamilyAtLam W P N1 k (n + 2) := hroot.2.2.2.2.2.2
  set R : SkeletonReadout := Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2)) with hRdef
  obtain ⟨hσkit, hΓS, ⟨hspos, hshalf⟩, _, hΛS, hordK⟩ :=
    ClosureGlue.stage_kit W L P ε εs N1 k n hsmall hsched hH
  have h1b : S.tOne (n + 2) ≤ S.tB (n + 2) := by linarith [hordK.2.2.1, hordK.2.2.2]
  have hordA : S.tIn (n + 2) ≤ S.tA (n + 2) ∧ S.tA (n + 2) ≤ S.tOne (n + 2) := ⟨hordK.1, hordK.2.1⟩
  have h1 : S.tIn (n + 2) ≤ S.tB (n + 2) := hordA.1.trans (hordA.2.trans h1b)
  have hs0 : 0 ≤ S.sTilt P N1 k (n + 2) := hspos.le
  have hnd' : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    simpa using hnd
  have htBI : S.tB (n + 2) ∈ Icc (S.tIn (n + 2)) (S.tB (n + 2)) := ⟨h1, le_rfl⟩
  obtain ⟨hbootR, _, hsteerR⟩ := hcl (S.lam (n + 2)) hlam
  have htIn_lt : S.tIn (n + 2) < S.tB (n + 2) := by
    linarith [hordK.1, hordK.2.1, hordK.2.2.1, hordK.2.2.2]
  have hHR : hypH W L P ε εs N1 k R (n + 2) :=
    HypHTransport.hypH_familyReadout_of_readout W L P ε εs N1 k (by omega) (S.lam (n + 2))
      (by have := hidx (S.tIn (n + 2)) ⟨le_rfl, htIn_lt⟩; simpa using this)
      (HypHTransport.one_le_tIn W L P ε εs N1 k hH) hH
  have hJ : BootBJ W S (n + 2) (S.tB (n + 2)) :=
    ClosureGlue.bootB_J_tB_family W L P ε εs N1 k n hW hP hsmall hsched hnd' hH hHR hcl hroot
      (hGh (S.lam (n + 2)) hlam)
  have hz1 : (S.zeta (n + 2) (S.tB (n + 2))) 1 ≠ 0 := by
    obtain ⟨⟨hχlo, -⟩, -⟩ := hsteerR (S.tB (n + 2)) ⟨h1b, le_rfl⟩
    rw [atLam_zeta_eq hAt htBI (by omega) le_rfl] at hχlo
    have h1z := hsmall.zetaLen_window.1; have h2z := hW.zetaLo_pos
    exact coord_one_ne_zero (by linarith only [h1z, h2z]) hχlo ha2
  have h13d := ((h413 (S.lam (n + 2)) hlam (S.tB (n + 2))).2.2.2 hm hJ hHR hbootR
    (S.tB (n + 2)) htBI).1
  have hΩold : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      (1 / 3 - L.kOmegaLand * εs) * S.sigma j ≤ S.Omega j (S.tB (n + 2)) ∧
        S.Omega j (S.tB (n + 2)) ≤
          (1 + W.vbar + L.kOmegaLand * εs + L.kOmegaIncr * S.sTilt P N1 k (j + 1)) * S.sigma j := by
    intro j hj hjn
    have h := h13d j hj (by omega)
    have e := atLam_Omega_eq hAt htBI hj (by omega : j ≤ n + 2)
    rw [← hRdef] at e
    rw [e] at h
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hw1a : S.feedback P N1 k (n + 2) (S.tB (n + 2)) = -S.SigmaK P N1 k (n + 2) (S.tB (n + 2)) :=
    feedback_eq_neg_SigmaK S P N1 k (by omega) ha2 hz1 ha3
  have hfloor : 0 < 1 / 3 - L.kOmegaLand * εs := by
    have h1 := hsmall.omega_window.1
    have h2 := hW.cW_pos
    have h3 : L.kOmegaLand * εs ≤ max L.kWitness (L.kOmegaLand + L.kOmegaIncr) * εs :=
      mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hL.kOmegaIncr_pos.le).trans
        (le_max_right _ _)) hεs.le
    linarith
  have hσpos : ∀ j : ℕ, j < n + 2 → 0 < S.sigma j := hH.1.sigma_pos
  have hσnn : ∀ j : ℕ, 0 ≤ S.sigma j := by
    intro j
    rcases Nat.lt_or_ge j (n + 2) with hj | hj
    · exact (hσpos j hj).le
    · change 0 ≤ (if j = 0 then P.sigma0 else
        Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) (j - 1))
      rw [ite_eq_right (by omega)]
      exact Real.sqrt_nonneg _
  have hΩnn : ∀ i ∈ Finset.Ico 1 (n + 2), 0 ≤ S.Omega i (S.tB (n + 2)) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rcases lt_or_ge i (n + 1) with hlt | hge
    · have := (hΩold i hi1 (by omega)).1
      have := mul_pos hfloor (hσpos i (by omega)); linarith
    · have hi' : i = n + 2 - 1 := by omega
      rw [hi']
      have := mul_pos hfloor (hσpos (n + 2 - 1) (by omega)); linarith [hb1]
  have hSKnn : 0 ≤ S.SigmaK P N1 k (n + 2) (S.tB (n + 2)) := by
    unfold SkeletonReadout.SigmaK
    refine Finset.sum_nonneg (fun i hi ↦ ?_)
    have h1 := (OldStrainCoeffsStatement.ramp_mem hP S N1 k i (S.tB (n + 2))).1
    have h2 := hΩnn i hi
    have h3 := sq_nonneg (Real.sin (S.thetaPair i (n + 2) (S.tB (n + 2))))
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hFle : S.feedback P N1 k (n + 2) (S.tB (n + 2)) ≤ 0 := by rw [hw1a]; linarith
  have hεsε : εs ≤ ε := by
    have h1 := hsmall.vartheta_eps
    have h2 := hDom.kVarthetaHi_dom
    have h3 := hL.kChi_pos; have h4 := hL.kChi1_pos
    have h5 : L.kVarthetaHi * εs ≤ max L.kVarthetaFloor (max L.kVarthetaLand L.kVarthetaHi) * εs :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hεs.le
    nlinarith
  have hF := SteerClosedFacts.facts_sched_of_closed (lam := S.lam (n + 2)) (t' := S.tB (n + 2))
    hW hP hsmall hsched hnd' hm hHR h1b le_rfl hlam.1 hlam.2
  have hsε : ∀ j : ℕ, 2 ≤ j → j ≤ n + 2 → S.sTilt P N1 k j ≤ εs :=
    fun j hj hjn ↦ hF.sTilt_le_epsS j hj (by omega)
  have hsep' : ∀ j : ℕ, 1 ≤ j → j < n + 1 → S.sigma j ≤ εs * S.sigma (j + 1) := by
    intro j hj hjn
    have h := (hH.1.clock_sep (j + 1) (by omega) (by omega)).1
    rw [Nat.add_sub_cancel] at h
    exact h
  have hw3 : ∑ j ∈ Finset.Icc 1 (n + 2 - 2), |S.Omega j (S.tB (n + 2))| ≤
      (1 + 2 * ε) * (1 + W.vbar + ε + L.kOmegaLand * εs) * S.sigma (n + 2 - 2) := by
    rw [show n + 2 - 2 = n by omega]
    refine sum_abs_Omega_le S P N1 k hεs.le hsmall.epss_le_half hεsε hfloor
      (by have := hW.vbar_gt; have := mul_pos hL.kOmegaLand_pos hεs; linarith) hσnn
      (fun j _ hj ↦ hσpos j (by omega)) (fun j hj hjn ↦ hsep' j hj (by omega)) hΩold
      (fun j hj hjn ↦ ?_)
    have := mul_le_mul_of_nonneg_left (hsε (j + 1) (by omega) (by omega)) hL.kOmegaIncr_pos.le
    linarith [hsmall.omegaIncr_eps]
  have hϑB : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 →
      0 ≤ S.vartheta j (S.tB (n + 2)) ∧
        S.vartheta j (S.tB (n + 2)) ≤ 2 * W.Cvth * S.sTilt P N1 k j := by
    intro j hj hjm
    rcases Nat.lt_or_ge j (n + 2) with hlt | hge
    · have h := (hbootR.2 (S.tB (n + 2)) htBI).2.1 j hj (by omega)
      have e := atLam_vartheta_eq hAt htBI (show j ≤ n + 2 by omega)
      rw [← hRdef] at e
      rw [e] at h
      have hs0 : 0 ≤ S.sTilt P N1 k j := by
        rcases Nat.lt_or_ge j 2 with hj1 | hj2
        · have hj' : j = 1 := by omega
          subst hj'
          change 0 ≤ stageTilt P 1 _ _ _
          unfold stageTilt; rw [ite_eq_left (by norm_num)]; exact hP.sStar_pos.le
        · exact (hF.sTilt_pos_all j hj2 (by omega)).le
      have hlo : 0 ≤ 1 / 2 * W.cvth * S.sTilt P N1 k j :=
        mul_nonneg (mul_nonneg (by norm_num) hW.cvth_pos.le) hs0
      exact ⟨hlo.trans h.1, h.2.1⟩
    · have hjm' : j = n + 2 := by omega
      subst hjm'
      obtain ⟨hp, hh, -⟩ := hd3 (S.tB (n + 2)) htBI
      refine ⟨hp.le, hh.trans (mul_le_mul_of_nonneg_right ?_ hspos.le)⟩
      have h1 := hsmall.vartheta_window.2; have h2 := hW.Cvth_gt; linarith only [h1, h2]
  have hclk : SchedClockLaw W P N1 S.sigma (n + 2 - 1) :=
    ⟨hH.1.sigma_zero, fun j hj hjm ↦
      ⟨hH.1.sigma_pos j (by omega), (hH.1.clock_all j hj (by omega)).1,
        (hH.1.clock_all j hj (by omega)).2⟩⟩
  obtain ⟨-, -, -, hS4, -⟩ := hsched (n + 2) hclk
  have hCWpos : 0 ≤ W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hSKle := SigmaK_le_sum S hP N1 k (t := S.tB (n + 2)) hDom.kSigmaSum_dom hCWpos
    (by linarith [hPW.CWall_gt, hP.cLam_pos]) (by linarith [hW.Cvth_gt]) hsmall.epss_le_half hσnn
    hΩnn (Omega_le_CW S P N1 k hL.kOmegaIncr_pos.le hεs.le
      (by linarith only [hsmall.omega_window.2]) hσnn hsε (fun j hj hjn ↦ (hΩold j hj hjn).2) hb2)
    hϑB (fun i _ _ ↦ (hF.sTilt_pos_all (i + 1) (by omega) (by omega)).le)
    (fun i _ _ ↦ hS4 (i + 1) (n + 2) (by omega) (by omega) le_rfl)
  have hSumSq := sum_sigma_sq_le S P N1 k hεs.le hsmall.epss_le_half hσnn hsep'
    (fun i _ _ ↦ ⟨(hF.sTilt_pos_all (i + 1) (by omega) (by omega)).le,
      hsε (i + 1) (by omega) (by omega)⟩)
  obtain ⟨KW, -, hKW, -, -, -, hdomW, -, -⟩ := hml.landingW
  have hD : 0 ≤ 1 + L.kRed + L.kChi1 + L.kW0 + L.kV0 := by
    linarith only [hL.kRed_pos, hL.kChi1_pos, hL.kW0_pos, hL.kV0_pos]
  have hKSW : L.kSigmaSum ≤ L.kWitness := by
    have := mul_nonneg hKW hD; linarith only [this, hdomW, hDom.kSigmaEps_dom]
  have hεs4 : εs ≤ 1 / 4 := hεsε.trans (le_min_iff.1 (le_min_iff.1 hεr).1).1
  have hσ := hσpos (n + 2 - 1) (by omega)
  have e21 : n + 2 - 1 = n + 1 := by omega
  obtain ⟨hK1, hK2⟩ := sigma_sq_arith hL.kSigmaSum_pos.le hDom.kSigmaEps_dom hKSW (hσnn (n + 1))
    hεs hεs4
  have hSK := hSKle.trans (mul_le_mul_of_nonneg_left hSumSq hL.kSigmaSum_pos.le)
  have hFlo :
      -(L.kWitness * εs * S.sigma (n + 2 - 1)) ≤ S.feedback P N1 k (n + 2) (S.tB (n + 2)) := by
    rw [hw1a, e21]
    linarith only [hSK, hK1]
  obtain ⟨hSctrl, hGctrl'⟩ := ClosureGlue.controls_of_head_family W L P ε εs N1 k n hW hP hsmall
    hsched hnd' hH hcl hroot
  have hBS' : ∀ t'' : ℝ, BlendBox W L P ε εs N1 k R (n + 2) t'' :=
    fun t'' ↦ hBbox (S.lam (n + 2)) hlam t''
  have hSS : ∀ t'' : ℝ, SteerPrescription W L P ε εs N1 k R (n + 2) (S.lam (n + 2)) t'' :=
    fun t'' ↦ hS (S.lam (n + 2)) t''
  have h13S : ∀ t'' : ℝ, OldStrain W L P ε εs N1 k R (n + 2) t'' :=
    fun t'' ↦ h413 (S.lam (n + 2)) hlam t''
  have hε4 : ε ≤ 1 / 4 := (le_min_iff.1 (le_min_iff.1 hεr).1).1
  have hhyp := ClosureGlue.steerReductionHyp_selected W L P ε εs N1 k (n + 2) (S.tB (n + 2)) hroot
    ⟨hsmall, hε4, hm, hHR, hcl, hBS', hSS, h13S, hJ, (fun t ht ↦ hSctrl t ht),
      ⟨hordA.1, hordA.2, h1b⟩,
      hs0, hσ, ⟨h1b, le_rfl⟩⟩
  have hΩpar := Omega_par_landing_ge W L P εs N1 k n hL hεs hml hAt htBI hΓS hσ ha1
    (h414m (S.lam (n + 2)) (S.tB (n + 2)) hhyp)
  have hramp1 := SteerSystemBridge.ramp_eq_one_of_hypH hH.1 hP.eta_one (t := S.tB (n + 2)) h1
  have hw2 : (1 / 3 - L.kWitness * εs) * S.sigma (n + 2 - 1) ≤
      2 * S.feedback P N1 k (n + 2) (S.tB (n + 2)) +
        ∑ j ∈ Finset.Icc 1 (n + 2), S.ramp P N1 k j (S.tB (n + 2)) * S.Omega j (S.tB (n + 2)) := by
    rw [← Finset.insert_right_Ico (by omega : 1 ≤ n + 2), Finset.sum_insert (by simp), ha1,
      mul_zero, zero_add]
    have hone : S.ramp P N1 k (n + 1) (S.tB (n + 2)) * S.Omega (n + 1) (S.tB (n + 2)) ≤
        ∑ j ∈ Finset.Ico 1 (n + 2), S.ramp P N1 k j (S.tB (n + 2)) * S.Omega j (S.tB (n + 2)) :=
      Finset.single_le_sum (f := fun j ↦ S.ramp P N1 k j (S.tB (n + 2)) * S.Omega j (S.tB (n + 2)))
        (fun i hi ↦ mul_nonneg (OldStrainCoeffsStatement.ramp_mem hP S N1 k i _).1
          (hΩnn i hi))
        (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    rw [hramp1 (n + 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩), one_mul] at hone
    rw [e21] at hΩpar ⊢
    rw [hw1a]
    linarith only [hone, hΩpar, hSK, hK2, hSKnn]
  exact ⟨⟨hw1a, hFlo, hFle, hSKnn, hSKle⟩, hw2, hw3⟩

end AffineCore.StageAnalysis
