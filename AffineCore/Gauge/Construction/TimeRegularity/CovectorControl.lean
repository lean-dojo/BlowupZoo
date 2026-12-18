/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Framework.Ladder.Planar

public import AffineCore.Gauge.Statement.TimeRegularity.Main
public import AffineCore.Gauge.Statement.TimeRegularity.Table
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Gauge.Framework.Ladder.PiControl
import AffineCore.Gauge.Framework.Ladder.Basic
import AffineCore.Gauge.Construction.TimeRegularity.TransferWindows
import AffineCore.Gauge.Construction.TimeRegularity.TransferRows

/-!
# Item 6 of Proposition 4.20: the covector of the newest layer

We prove `covectorControl_of_ladderBounds`, item 6 of the manuscript's Proposition 4.20 (the code's
`Pi6`). From the ladder rows of Proposition 4.11 (`LadderBounds`), Lemma 4.18(b), the Lemma S facts
and `Π`-control of the unit covector, it shows that on `[t_in m, T_*)` the covector length `‖ζ_m‖`
lies in `[ζ_lo, ζ_hi]`, that the derivatives of `‖ζ_m‖` and `‖ζ_m‖⁻¹` are bounded through clock sums
and the closed bound `unitTwo`, and that `ζ_m`, its rotation, `‖ζ_m‖²` and `‖ζ_m‖⁻²` are
`Π_m`-controlled.

The other lemmas are its steps: rewriting the ladder sum of the covector row as `Γ_m` times a
partial clock sum, bounding that by the full clock sum, and absorbing `Γ_m` into `unitTwo`. The
constants of the item are `covectorItemConst`. The assembly in `GaugeBoundsStatement.proof` uses
it.
-/

public section

noncomputable section
open Set Filter Topology
open scoped ContDiff
open AffineCore.StageAnalysis

namespace AffineCore.TimeRegularity

open SkeletonReadout Ladders

namespace TransferAux



/-- The ladder sum with weights `Γ_m / X_j · σ_{m-1} / σ_{j-1}` on the stages `j ≥ m` is `Γ_m` times
the partial clock sum `Σ_{j ≤ l} clockTerm σ X (m - 1) (k - 1) j`, for `k ≥ 1` and `X_j ≠ 0`. -/
private theorem ladderSum_eq_mul_sum_clockTerm {X sig Gam : ℕ → ℝ} {m l k : ℕ} (hm : 1 ≤ m)
    (hk : 1 ≤ k) (hX : ∀ j, 1 ≤ j → X j ≠ 0) :
    ladderSum X (fun j ↦ if m ≤ j then Gam m / X j * clockQuot sig (m - 1) j else 0) l k =
      Gam m * ∑ j ∈ Finset.range (l + 1), clockTerm sig X (m - 1) (k - 1) j := by
  unfold ladderSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  unfold clockTerm
  have e : m - 1 + 1 = m := by omega
  rw [e]
  by_cases hmj : m ≤ j
  · rw [ite_eq_left hmj, ite_eq_left hmj]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp [hX j (by omega)]
  · rw [ite_eq_right hmj, ite_eq_right hmj]; ring

/-- A partial clock sum of nonnegative terms is at most the full clock sum, when the latter
converges. -/
private theorem sum_range_clockTerm_le_clockSum {X sig : ℕ → ℝ} {i κ l : ℕ}
    (hX : ∀ j, 1 ≤ j → 0 ≤ X j) (hsig : ∀ j, 0 < sig j) (hsum : ClockSummable sig X i κ) :
    ∑ j ∈ Finset.range (l + 1), clockTerm sig X i κ j ≤ clockSum sig X i κ := by
  unfold clockSum
  refine hsum.sum_le_tsum (Finset.range (l + 1)) (fun j _ ↦ ?_)
  unfold clockTerm clockQuot
  split_ifs with h
  · exact mul_nonneg (div_nonneg (hsig _).le (hsig _).le) (pow_nonneg (hX j (by omega)) _)
  · exact le_rfl

/-- Derivative bound for a function laddered with the covector weights: on `[t₁, t₂]` its `k`-th
derivative is at most `C k Γ_m clockSum σ X (m - 1) (k - 1)`. -/
private theorem norm_iteratedDerivWithin_le_clockSum {C : ℕ → ℝ} {n l m k : ℕ} {t₁ t₂ : ℝ}
    {f : ℝ → ℝ} {Sz : ℝ} {X sig Gam : ℕ → ℝ} (hX : ∀ j, 1 ≤ j → 0 < X j) (hsig : ∀ j, 0 < sig j)
    (hGam : 0 ≤ Gam m) (hm : 1 ≤ m) (hC : 0 ≤ C k)
    (hlad : IsLaddered C n t₁ t₂ f Sz X
      (fun j ↦ if m ≤ j then Gam m / X j * clockQuot sig (m - 1) j else 0) l)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hsum : ClockSummable sig X (m - 1) (k - 1)) {t : ℝ}
    (ht : t ∈ Icc t₁ t₂) :
    ‖iteratedDerivWithin k f (Icc t₁ t₂) t‖ ≤ C k * (Gam m * clockSum sig X (m - 1) (k - 1)) := by
  have h := hlad.2.2 k hk hkn t ht
  rw [ladderSum_eq_mul_sum_clockTerm hm hk (fun j hj ↦ (hX j hj).ne')] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact mul_le_mul_of_nonneg_left
    (sum_range_clockTerm_le_clockSum (fun j hj ↦ (hX j hj).le) hsig hsum) hGam

/-- `Γ_m` times a clock bound of order `k - 1` stays within the closed bound of order `k`: if
`Γ_m ≤ Π_m` and `S ≤ unitTwo (k - 1)`, then `Γ_m S ≤ unitTwo k`. -/
private theorem mul_le_unitTwo_of_le_unitTwo_sub_one {cU cQ Gm Sk : ℝ} {Pi : ℕ → ℝ} {m k : ℕ}
    (hk : 1 ≤ k) (hcQ : 1 ≤ cQ) (hPi : 0 ≤ Pi m) (hGm : Gm ≤ Pi m) (hSk0 : 0 ≤ Sk)
    (hSk : Sk ≤ unitTwo cU cQ Pi m (k - 1)) :
    Gm * Sk ≤ unitTwo cU cQ Pi m k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hSk
  unfold unitTwo at hSk ⊢
  have h1 : Gm * Sk ≤ Pi m * ((cU + cQ ^ k') * Pi m ^ k') :=
    mul_le_mul hGm hSk hSk0 hPi
  have h2 : cU + cQ ^ k' ≤ cU + cQ ^ (k' + 1) := by
    have hp : 0 ≤ cQ ^ k' := pow_nonneg (zero_le_one.trans hcQ) _
    have : cQ ^ k' * 1 ≤ cQ ^ k' * cQ := mul_le_mul_of_nonneg_left hcQ hp
    rw [mul_one, ← pow_succ] at this
    linarith
  calc Gm * Sk ≤ Pi m * ((cU + cQ ^ k') * Pi m ^ k') := h1
    _ = (cU + cQ ^ k') * Pi m ^ (k' + 1) := by ring
    _ ≤ (cU + cQ ^ (k' + 1)) * Pi m ^ (k' + 1) :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hPi _)

/-- The constants of the covector length in item 6: `C j (c_unit + c_Q^j) (ζ_hi⁻¹ + ζ_lo) + 1`. -/
private def covectorLengthConst (W : StageWindows) (A : Letters) (C : ℕ → ℝ) (j : ℕ) : ℝ :=
  C j * (A.cUnit + A.cQ ^ j) * (W.zetaHi⁻¹ + W.zetaLo) + 1

/-- The constants `C'` of item 6: the ladder constants times `1 + cZetaDer⁻¹`, the length constants
`covectorLengthConst`, and the Leibniz convolutions of those with themselves and with the constants
`CPi3` of the unit covector. -/
def covectorItemConst (W : StageWindows) (A : Letters) (C CPi3 : ℕ → ℝ) (j : ℕ) : ℝ :=
  C j * (1 + A.cZetaDer⁻¹) + covectorLengthConst W A C j +
    convSeq (covectorLengthConst W A C) (covectorLengthConst W A C) j + convSeq
        (covectorLengthConst W A C) CPi3 j

/-- The Leibniz convolution of two nonnegative constant sequences is nonnegative. -/
theorem convSeq_nonneg {C C' : ℕ → ℝ} (hC : ∀ j, 0 ≤ C j) (hC' : ∀ j, 0 ≤ C' j) (k : ℕ) :
    0 ≤ convSeq C C' k := by
  unfold convSeq
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC j)) (hC' _)

/-- A clock sum with nonnegative rates and positive clocks is nonnegative. -/
private theorem clockSum_nonneg {X sig : ℕ → ℝ} {i κ : ℕ} (hX : ∀ j, 1 ≤ j → 0 ≤ X j)
    (hsig : ∀ j, 0 < sig j) : 0 ≤ clockSum sig X i κ := by
  unfold clockSum
  refine tsum_nonneg fun j ↦ ?_
  unfold clockTerm clockQuot
  split_ifs with h
  · exact mul_nonneg (div_nonneg (hsig _).le (hsig _).le) (pow_nonneg (hX j (by omega)) _)
  · exact le_rfl

/-- The core `C j (c_unit + c_Q^j)` of the covector length constant is at most
`covectorLengthConst W A C j * Sz`, whenever `Sz ≥ 0` and `(ζ_hi⁻¹ + ζ_lo) Sz ≥ 1`. -/
private theorem le_covectorLengthConst_mul {W : StageWindows} {A : Letters} {C : ℕ → ℝ} {j : ℕ}
    {Sz : ℝ} (hC0 : 0 ≤ C j) (hcU : 0 ≤ A.cUnit) (hcQ0 : 0 ≤ A.cQ)
    (hzHi : 0 < W.zetaHi) (hzLo : 0 < W.zetaLo) (hSz : 0 ≤ Sz)
    (h1 : 1 ≤ (W.zetaHi⁻¹ + W.zetaLo) * Sz) :
    C j * (A.cUnit + A.cQ ^ j) ≤ covectorLengthConst W A C j * Sz := by
  have h0 : 0 ≤ C j * (A.cUnit + A.cQ ^ j) := mul_nonneg hC0 (add_nonneg hcU (pow_nonneg hcQ0 _))
  have h0' : 0 ≤ C j * (A.cUnit + A.cQ ^ j) * (W.zetaHi⁻¹ + W.zetaLo) :=
    mul_nonneg h0 (add_nonneg (inv_nonneg.2 hzHi.le) hzLo.le)
  have hF : C j * (A.cUnit + A.cQ ^ j) * (W.zetaHi⁻¹ + W.zetaLo) ≤ covectorLengthConst W A C j := by
    unfold covectorLengthConst; linarith
  calc C j * (A.cUnit + A.cQ ^ j) = C j * (A.cUnit + A.cQ ^ j) * 1 := (mul_one _).symm
    _ ≤ C j * (A.cUnit + A.cQ ^ j) * ((W.zetaHi⁻¹ + W.zetaLo) * Sz) :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = C j * (A.cUnit + A.cQ ^ j) * (W.zetaHi⁻¹ + W.zetaLo) * Sz := by ring
    _ ≤ covectorLengthConst W A C j * Sz := mul_le_mul_of_nonneg_right hF hSz

/-- If `c (1 + z⁻¹) ≤ c'` with `c ≥ 0` and `z > 0`, then `c ≤ z c'`. -/
private theorem le_mul_of_mul_one_add_inv_le {c c' z : ℝ} (hc : 0 ≤ c) (hz : 0 < z)
    (h : c * (1 + z⁻¹) ≤ c') : c ≤ z * c' := by
  have h2 : z * (c * (1 + z⁻¹)) = c * z + c := by field_simp
  calc c ≤ c * z + c := le_add_of_nonneg_left (mul_nonneg hc hz.le)
    _ = z * (c * (1 + z⁻¹)) := h2.symm
    _ ≤ z * c' := mul_le_mul_of_nonneg_left h hz.le

/-- The two forms of the item 6 derivative bound from one ladder bound `a ≤ C_j (Γ S)`:
`a ≤ c_ζ C'_j Γ S` and `a ≤ C'_j U`, given `C_j ≤ c_ζ C'_j`, `C_j ≤ C'_j` and `0 ≤ Γ S ≤ U`. -/
private theorem covector_deriv_bounds {a Cj C'j cZ G cs U : ℝ} (h : a ≤ Cj * (G * cs))
    (hCz : Cj ≤ cZ * C'j) (hCle : Cj ≤ C'j) (h0 : 0 ≤ G * cs) (hU : G * cs ≤ U)
    (hC' : 0 ≤ C'j) : a ≤ cZ * C'j * G * cs ∧ a ≤ C'j * U := by
  refine ⟨?_, h.trans (mul_le_mul hCle hU h0 hC')⟩
  calc a ≤ Cj * (G * cs) := h
    _ ≤ cZ * C'j * (G * cs) := mul_le_mul_of_nonneg_right hCz h0
    _ = cZ * C'j * G * cs := by ring

/-- Item 6 of Proposition 4.20: under the rows of Proposition 4.11, Lemma 4.18(b), the Lemma S facts
and `Π_m`-control of `ê_m` and `perp ê_m`, every stage `m ≥ 1` satisfies `Pi6` with constants
dominating `covectorItemConst`: the covector length window, the clock and `unitTwo` bounds on the
derivatives of `‖ζ_m‖` and `‖ζ_m‖⁻¹`, and `Π_m`-control of `ζ_m`, `perp ζ_m`, `‖ζ_m‖²` and
`‖ζ_m‖⁻²`. -/
theorem covectorControl_of_ladderBounds (W : StageWindows) (A : Letters) (P : DesignParams)
    (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (C : ℕ → ℝ) (hC : MasterConstFamily C)
    (hI : LadderBounds W P B ε N1 k S C) (h18b : ∀ m, 1 ≤ m → ClockSums A P N1 k S m)
    (hS : ReadoutFacts W P ε N1 k S) (hW : W.Valid) (hA : A.Valid) (hcQ : 1 ≤ A.cQ)
    (hGamPi : ∀ m, 1 ≤ m → S.Gam P N1 k m ≤ gaugePi P N1 m)
    (CPi3 : ℕ → ℝ) (hCPi3 : IsConstSeq CPi3)
    (hPi3 : ∀ m, 1 ≤ m →
      IsPiControlled CPi3 (Q P m) (S.tIn m) S.Tstar (S.ehat m) 1 (gaugePi P N1 m) ∧
        IsPiControlled CPi3 (Q P m) (S.tIn m) S.Tstar (fun t ↦ Mat2.perp (S.ehat m t)) 1
          (gaugePi P N1 m))
    (C' : ℕ → ℝ) (hC' : ∀ j, covectorItemConst W A C CPi3 j ≤ C' j) :
    ∀ m, 1 ≤ m → Pi6 W A C' (Q P) (gaugePi P N1) S.tIn S.sigma (S.Gam P N1 k)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar S.zeta
      (fun j t ↦ Mat2.perp (S.zeta j t)) m := by
  intro m hm
  set X := rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)
  set g : ℝ → ℝ := fun t ↦ ‖S.zeta m t‖ with hg_def
  set Fz := covectorLengthConst W A C with hFz_def
  have hzLo : 0 < W.zetaLo := hW.zetaLo_pos
  have hzHi : 0 < W.zetaHi := by linarith [hW.zetaHi_gt]
  have hcU : 0 ≤ A.cUnit := hA.cUnit_pos.le
  have hcZ : 0 < A.cZetaDer := hA.cZetaDer_pos
  have hC1 : ∀ j, 1 ≤ C j := hC.1
  have hC0 : ∀ j, 0 ≤ C j := fun j ↦ zero_le_one.trans (hC1 j)
  have hC30 : ∀ j, 0 ≤ CPi3 j := fun j ↦ zero_le_one.trans (hCPi3 j)
  have hPi0 : 0 ≤ gaugePi P N1 m := (hS.Gam_pos hm).le.trans (hGamPi m hm)
  have hGam0 : 0 ≤ S.Gam P N1 k m := (hS.Gam_pos hm).le
  have hXpos : ∀ j, 1 ≤ j → 0 < X j := fun j hj ↦ mul_pos (hS.Lam_pos hj) (hS.Gam_pos hj)
  have hcQ0 : 0 ≤ A.cQ := zero_le_one.trans hcQ
  have hFzcore : ∀ j, 0 ≤ C j * (A.cUnit + A.cQ ^ j) * (W.zetaHi⁻¹ + W.zetaLo) := fun j ↦
    mul_nonneg (mul_nonneg (hC0 j) (add_nonneg hcU (pow_nonneg hcQ0 _)))
      (add_nonneg (inv_nonneg.2 hzHi.le) hzLo.le)
  have hFz0 : ∀ j, 0 ≤ Fz j := by
    intro j; simp only [hFz_def, covectorLengthConst]; linarith [hFzcore j]
  have hFz1 : 1 ≤ Fz 0 := by
    simp only [hFz_def, covectorLengthConst]; linarith [hFzcore 0]
  have hF6 : ∀ j, C j * (1 + A.cZetaDer⁻¹) + Fz j + convSeq Fz Fz j + convSeq Fz CPi3 j ≤ C' j :=
    fun j ↦ hC' j
  have hcv1 : ∀ j, 0 ≤ convSeq Fz Fz j := convSeq_nonneg hFz0 hFz0
  have hcv2 : ∀ j, 0 ≤ convSeq Fz CPi3 j := convSeq_nonneg hFz0 hC30
  have hCle : ∀ j, C j ≤ C' j := by
    intro j
    have : 0 ≤ C j * A.cZetaDer⁻¹ := mul_nonneg (hC0 j) (inv_nonneg.2 hcZ.le)
    nlinarith [hF6 j, hFz0 j, hcv1 j, hcv2 j]
  have hC'0 : ∀ j, 0 ≤ C' j := fun j ↦ (hC0 j).trans (hCle j)
  have hwinz : ∀ t ∈ S.Iwin m, W.zetaLo ≤ g t ∧ g t ≤ W.zetaHi := fun t ht ↦ hS.zeta_window hm ht
  have hgpos : ∀ t ∈ S.Iwin m, 0 < g t := fun t ht ↦ hzLo.trans_le (hwinz t ht).1
  have hζ : ContDiffOn ℝ ∞ (S.zeta m) (S.Iwin m) := transfer_zeta_smooth hS hm le_rfl
  have hgs : ContDiffOn ℝ ∞ g (S.Iwin m) := fun t ht ↦
    (hζ t ht).norm ℝ (by
      intro h0
      have := hgpos t ht
      simp only [hg_def, h0, norm_zero] at this
      exact lt_irrefl _ this)
  have hgis : ContDiffOn ℝ ∞ (fun t ↦ (g t)⁻¹) (S.Iwin m) :=
    fun t ht ↦ (hgs t ht).inv (hgpos t ht).ne'
  have hclock : ∀ j, 1 ≤ j → j ≤ Q P m →
      ClockSummable S.sigma X (m - 1) (j - 1) ∧
        clockSum S.sigma X (m - 1) (j - 1) ≤ unitTwo A.cUnit A.cQ (gaugePi P N1) m (j - 1) :=
    fun j hj hjQ ↦ (h18b m hm).1 (j - 1) (by omega) (m - 1) (by omega)
  have hS0 : ∀ j, 1 ≤ j → j ≤ Q P m → 0 ≤ clockSum S.sigma X (m - 1) (j - 1) :=
    fun _ _ _ ↦ clockSum_nonneg (fun i hi ↦ (hXpos i hi).le) hS.sigma_pos
  have hwin : ∀ (f : ℝ → ℝ) (Sz : ℝ), (∀ l, m ≤ l → 2 ≤ m →
      IsLaddered C (Q P m) (S.tIn l) (S.tB l) f Sz X
        (fun j ↦ if m ≤ j then S.Gam P N1 k m / X j * clockQuot S.sigma (m - 1) j else 0) l) →
      (m = 1 → ∀ t ∈ S.Iwin m, f t = 1) →
      ∀ l, m ≤ l → ∀ j, 1 ≤ j → j ≤ Q P m → ∀ t ∈ S.Wwin l,
        ‖iteratedDerivWithin j f (S.Wwin l) t‖ ≤
          C j * (S.Gam P N1 k m * clockSum S.sigma X (m - 1) (j - 1)) := by
    intro f Sz hrow hone l hml j hj hjQ t ht
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · obtain rfl : m = 1 := by omega
      have hsub : S.Wwin l ⊆ S.Iwin 1 := transfer_Wwin_subset_Iwin hS le_rfl hml
      have hz : iteratedDerivWithin j f (S.Wwin l) t = 0 :=
        LadderMem.iteratedDerivWithin_eq_zero_of_eqOn (1 : ℝ) (fun u hu ↦
          hone rfl u (hsub hu)) hj ht
      rw [hz, norm_zero]
      exact mul_nonneg (hC0 j) (mul_nonneg hGam0 (hS0 j hj hjQ))
    · exact norm_iteratedDerivWithin_le_clockSum hXpos (fun i ↦ hS.sigma_pos i) hGam0 hm (hC0 j)
        (hrow l hml h2) hj hjQ (hclock j hj hjQ).1 ht
  have hrow_g : ∀ l, m ≤ l → 2 ≤ m →
      IsLaddered C (Q P m) (S.tIn l) (S.tB l) g W.zetaHi X
        (fun j ↦ if m ≤ j then S.Gam P N1 k m / X j * clockQuot S.sigma (m - 1) j else 0) l :=
    fun l hml h2 ↦ (transfer_row_E2zeta hI (Q P m) (l := l) (by omega) m h2 hml).1
  have hrow_gi : ∀ l, m ≤ l → 2 ≤ m →
      IsLaddered C (Q P m) (S.tIn l) (S.tB l) (fun t ↦ (g t)⁻¹) W.zetaLo⁻¹ X
        (fun j ↦ if m ≤ j then S.Gam P N1 k m / X j * clockQuot S.sigma (m - 1) j else 0) l :=
    fun l hml h2 ↦ (transfer_row_E2zeta hI (Q P m) (l := l) (by omega) m h2 hml).2
  have hone_g : m = 1 → ∀ t ∈ S.Iwin m, g t = 1 := by
    intro hm1 t ht
    subst hm1
    exact hS.zeta_one_unit ht
  have hone_gi : m = 1 → ∀ t ∈ S.Iwin m, (g t)⁻¹ = 1 := fun hm1 t ht ↦ by
    rw [hone_g hm1 t ht, inv_one]
  have hwg := hwin g W.zetaHi hrow_g hone_g
  have hwgi := hwin (fun t ↦ (g t)⁻¹) W.zetaLo⁻¹ hrow_gi hone_gi
  have hder : ∀ j, 1 ≤ j → j ≤ Q P m → ∀ t ∈ S.Iwin m,
      ‖iteratedDerivWithin j g (S.Iwin m) t‖ ≤
          C j * (S.Gam P N1 k m * clockSum S.sigma X (m - 1) (j - 1)) ∧
        ‖iteratedDerivWithin j (fun t ↦ (g t)⁻¹) (S.Iwin m) t‖ ≤
          C j * (S.Gam P N1 k m * clockSum S.sigma X (m - 1) (j - 1)) := by
    intro j hj hjQ t ht
    obtain ⟨l, hml, htl⟩ := transfer_locate hS hm ht
    refine ⟨?_, ?_⟩
    · rw [← transfer_deriv_window hS hm hml hgs j htl]
      exact hwg l hml j hj hjQ t htl
    · rw [← transfer_deriv_window hS hm hml hgis j htl]
      exact hwgi l hml j hj hjQ t htl
  have hGS : ∀ j, 1 ≤ j → j ≤ Q P m →
      S.Gam P N1 k m * clockSum S.sigma X (m - 1) (j - 1) ≤
        unitTwo A.cUnit A.cQ (gaugePi P N1) m j :=
    fun j hj hjQ ↦ mul_le_unitTwo_of_le_unitTwo_sub_one hj hcQ hPi0 (hGamPi m hm) (hS0 j hj hjQ)
      (hclock j hj hjQ).2
  have hGS0 : ∀ j, 1 ≤ j → j ≤ Q P m → 0 ≤ S.Gam P N1 k m * clockSum S.sigma X (m - 1) (j - 1) :=
    fun j hj hjQ ↦ mul_nonneg hGam0 (hS0 j hj hjQ)
  have hcZne : A.cZetaDer ≠ 0 := hcZ.ne'
  have hCz : ∀ j, C j ≤ A.cZetaDer * C' j := fun j ↦
    le_mul_of_mul_one_add_inv_le (hC0 j) hcZ (by linarith [hF6 j, hFz0 j, hcv1 j, hcv2 j])
  have hcoreHi : ∀ j, C j * (A.cUnit + A.cQ ^ j) ≤ Fz j * W.zetaHi := fun j ↦
    le_covectorLengthConst_mul (hC0 j) hcU hcQ0 hzHi hzLo hzHi.le (by
      rw [add_mul, inv_mul_cancel₀ hzHi.ne']
      nlinarith [hzLo, hzHi])
  have hcoreLo : ∀ j, C j * (A.cUnit + A.cQ ^ j) ≤ Fz j * W.zetaLo⁻¹ := fun j ↦
    le_covectorLengthConst_mul (hC0 j) hcU hcQ0 hzHi hzLo (inv_nonneg.2 hzLo.le) (by
      rw [add_mul, mul_inv_cancel₀ hzLo.ne']
      nlinarith [inv_pos.2 hzLo, inv_pos.2 hzHi])
  have hMz : ∀ {Sz : ℝ}, (∀ j, C j * (A.cUnit + A.cQ ^ j) ≤ Fz j * Sz) →
      ∀ l : ℕ, m ≤ l → ∀ j : ℕ, 1 ≤ j → j ≤ Q P m →
        C j * (S.Gam P N1 k m * clockSum S.sigma X (m - 1) (j - 1)) ≤
          Fz j * gaugePi P N1 m ^ j * Sz := by
    intro Sz hcore l _ j hj hjQ
    calc C j * (S.Gam P N1 k m * clockSum S.sigma X (m - 1) (j - 1))
        ≤ C j * unitTwo A.cUnit A.cQ (gaugePi P N1) m j :=
          mul_le_mul_of_nonneg_left (hGS j hj hjQ) (hC0 j)
      _ = C j * (A.cUnit + A.cQ ^ j) * gaugePi P N1 m ^ j := by unfold unitTwo; ring
      _ ≤ Fz j * Sz * gaugePi P N1 m ^ j := mul_le_mul_of_nonneg_right (hcore j) (pow_nonneg hPi0 _)
      _ = Fz j * gaugePi P N1 m ^ j * Sz := by ring
  have hgPi : IsPiControlled Fz (Q P m) (S.tIn m) S.Tstar g W.zetaHi (gaugePi P N1 m) :=
    transfer_piControl hS hm hgs
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact (hwinz t ht).2)
      hwg (hMz hcoreHi) hFz1
  have hgiPi : IsPiControlled Fz (Q P m) (S.tIn m) S.Tstar (fun t ↦ (g t)⁻¹) W.zetaLo⁻¹
      (gaugePi P N1 m) :=
    transfer_piControl hS hm hgis
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
        exact inv_anti₀ hzLo (hwinz t ht).1)
      hwgi (hMz hcoreLo) hFz1
  have hcvFF : ∀ j, convSeq Fz Fz j ≤ C' j := by
    intro j
    have : 0 ≤ C j * (1 + A.cZetaDer⁻¹) := mul_nonneg (hC0 j) (by positivity)
    linarith [hF6 j, hFz0 j, hcv2 j]
  have hcvF3 : ∀ j, convSeq Fz CPi3 j ≤ C' j := by
    intro j
    have : 0 ≤ C j * (1 + A.cZetaDer⁻¹) := mul_nonneg (hC0 j) (by positivity)
    linarith [hF6 j, hFz0 j, hcv1 j]
  have hκ : IsPiControlled C' (Q P m) (S.tIn m) S.Tstar (fun t ↦ ‖S.zeta m t‖ ^ 2) (cZetaSq W)
      (gaugePi P N1 m) := by
    have h := (hgPi.piMul hgPi).piMono le_rfl (fun j _ ↦ hcvFF j) (fun j _ ↦ hC'0 j) hPi0
      (mul_nonneg hzHi.le hzHi.le)
      (show W.zetaHi * W.zetaHi ≤ cZetaSq W by unfold cZetaSq; exact le_of_eq (pow_two _).symm)
    exact h.piCongr fun t _ ↦ by linarith
  have hκi : IsPiControlled C' (Q P m) (S.tIn m) S.Tstar (fun t ↦
      (‖S.zeta m t‖ ^ 2)⁻¹) (cKappaInv W)
      (gaugePi P N1 m) := by
    have h := (hgiPi.piMul hgiPi).piMono le_rfl (fun j _ ↦ hcvFF j) (fun j _ ↦ hC'0 j) hPi0
      (mul_nonneg (inv_nonneg.2 hzLo.le) (inv_nonneg.2 hzLo.le))
      (show W.zetaLo⁻¹ * W.zetaLo⁻¹ ≤
        cKappaInv W by unfold cKappaInv; exact le_of_eq (pow_two _).symm)
    exact h.piCongr fun t _ ↦ by ring
  have hpolar : EqOn (S.zeta m) (fun t ↦ g t • S.ehat m t) (S.Iwin m) := by
    intro t ht
    change S.zeta m t = ‖S.zeta m t‖ • S.ehat m t
    rw [SkeletonReadout.ehat, ite_eq_right (by omega : m ≠ 0)]
    exact (hS.zeta_polar hm ht).1
  have hζPi : IsPiControlled C' (Q P m) (S.tIn m) S.Tstar (S.zeta m) W.zetaHi (gaugePi P N1 m) := by
    have h := (hgPi.piSmul (hPi3 m hm).1).piMono le_rfl (fun j _ ↦ hcvF3 j) (fun j _ ↦ hC'0 j) hPi0
      (mul_nonneg hzHi.le zero_le_one) (mul_one W.zetaHi).le
    exact h.piCongr hpolar
  have hperp : IsPiControlled C' (Q P m) (S.tIn m) S.Tstar (fun t ↦ Mat2.perp (S.zeta m t)) W.zetaHi
      (gaugePi P N1 m) :=
    (hζPi.piClm Mat2.rotGen AffineCore.Planar.norm_rotGen.le).piCongr fun t _ ↦
      (Mat2.rotGen_apply _).symm
  refine ⟨fun t ht ↦ hwinz t ht, fun j hj hjQ ↦ ⟨(hclock j hj hjQ).1, fun t ht ↦ ?_⟩,
      hζPi, hperp, hκ, hκi⟩
  obtain ⟨h1, h2⟩ := hder j hj hjQ t ht
  have b1 := covector_deriv_bounds h1 (hCz j) (hCle j) (hGS0 j hj hjQ) (hGS j hj hjQ) (hC'0 j)
  have b2 := covector_deriv_bounds h2 (hCz j) (hCle j) (hGS0 j hj hjQ) (hGS j hj hjQ) (hC'0 j)
  exact ⟨b1.1, b2.1, b1.2, b2.2⟩

end TransferAux

end AffineCore.TimeRegularity

end
