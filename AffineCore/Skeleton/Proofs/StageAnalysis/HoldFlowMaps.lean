/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Interface.Proofs.DeliveredFrameRelations
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Framework.ODE.Propagator
import AffineCore.Framework.ODE.Mat2Mathlib
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.GenSchedGlue
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
import AffineCore.Framework.ODE.Flow
import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.FamilyAtLam
import AffineCore.Skeleton.Framework.StageAux.OldStrainErrorsCore
import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainCoeffs
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldTimeline
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldStrainMass
import CAS.CEGA
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS1
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Step H (viii), the frame part

We prove `HoldFlowMapsStatement`. On the window of stage `m ≥ 2`, every flow map `M_j` with `j ≤ m`
has determinant one, its inverse `Minv_j` has the same norm, `‖M_1‖ = 1`, and `‖M_j‖ ≤ CK / s_j` for
`j ≥ 2`. The integral of the symmetric strain below layer `j ≥ 2` from `t_in(j)` times `sin s_j` is
at most `1/4 + kDsym εs + kD (1 + v̄ + ε + kOmegaLand εs) CT sin s_j`.

The helpers `d_*` prove the strain integral, part (d). The symmetric strain is at most half the
ramp-weighted sum of the vorticities below, the vorticity of the parent layer has the mass of
Step H (viii) and of (H), and the older vorticities are bounded by
`(1 + v̄ + ε + kOmegaLand εs) σ_i` over times of order `CT / σ`. The helpers `c_*` prove the frame
bounds, part (c), from the propagator bound of Lemma 4.4 and the strain integral, absorbing the
integral into `CK / s_j`.
-/

public section

noncomputable section
open Set MeasureTheory

namespace AffineCore

open BoussinesqBlowup Mat2

namespace StageAnalysis

namespace HoldFlowMapsStatement

open Protocol Skeleton Skeleton.StageAux

/-- Integrating a pointwise bound `g ≤ (1/2) Σ f_i` on `[a, t]`, with all functions integrable,
gives `∫ g ≤ (1/2) Σ ∫ f_i`. -/
private theorem d_integral_le_half_sum {ι : Type*} (s : Finset ι) {g : ℝ → ℝ}
    {f : ι → ℝ → ℝ} {a t : ℝ} (hat : a ≤ t) (hg : IntervalIntegrable g volume a t)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a t)
    (hle : ∀ u ∈ Icc a t, g u ≤ (1 / 2) * ∑ i ∈ s, f i u) :
    ∫ u in a..t, g u ≤ (1 / 2) * ∑ i ∈ s, ∫ u in a..t, f i u := by
  have hsum : IntervalIntegrable (fun u ↦ (1 / 2) * ∑ i ∈ s, f i u) volume a t := by
    have h := (IntervalIntegrable.sum s hf).const_mul (1 / 2)
    simpa only [Finset.sum_apply] using h
  have h := intervalIntegral.integral_mono_on hat hg hsum hle
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hf] at h
  exact h

/-- A separated sequence sums to at most twice its last term: if `σ_i ≥ 0` and `σ_{i-1} ≤ εs σ_i`
for `p < i ≤ q`, with `εs ≤ 1/2`, then `Σ_{p ≤ i ≤ q} σ_i ≤ 2 σ_q`. -/
private theorem d_clock_sum_le {sig : ℕ → ℝ} {εs : ℝ} (hεs : εs ≤ 1 / 2)
    {p q : ℕ} (hsig : ∀ i, i ≤ q → 0 ≤ sig i) (hpq : p ≤ q)
    (hsep : ∀ i, p + 1 ≤ i → i ≤ q → sig (i - 1) ≤ εs * sig i) :
    ∑ i ∈ Finset.Icc p q, sig i ≤ 2 * sig q := by
  induction q, hpq using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    linarith [hsig p le_rfl]
  | succ n hpn ih =>
    have ih' := ih (fun i hi ↦ hsig i (Nat.le_succ_of_le hi)) fun i hi hin ↦
        hsep i hi (Nat.le_succ_of_le hin)
    have hstep : sig n ≤ εs * sig (n + 1) := by grind
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn1 : 0 ≤ sig (n + 1) := hsig (n + 1) le_rfl
    nlinarith

/-- The inverse sum of a separated sequence is at most twice its first term: if `σ_i > 0` and
`σ_i ≤ εs σ_{i+1}` for `p ≤ i < q`, with `εs ≤ 1/2`, then `Σ_{p ≤ i ≤ q} 1/σ_i ≤ 2/σ_p`. -/
private theorem d_inv_clock_sum_le {sig : ℕ → ℝ} {εs : ℝ} (hεs : εs ≤ 1 / 2)
    {p q : ℕ} (hsig : ∀ i, i ≤ q → 0 < sig i) (hpq : p ≤ q)
    (hsep : ∀ i, p ≤ i → i + 1 ≤ q → sig i ≤ εs * sig (i + 1)) :
    ∑ i ∈ Finset.Icc p q, (sig i)⁻¹ ≤ 2 * (sig p)⁻¹ := by
  suffices h : ∑ i ∈ Finset.Icc p q, (sig i)⁻¹ ≤ 2 * (sig p)⁻¹ - (sig q)⁻¹ by
    linarith [inv_nonneg.mpr (hsig q le_rfl).le]
  induction q, hpq using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    linarith
  | succ n hpn ih =>
    have ih' := ih (fun i hi ↦ hsig i (Nat.le_succ_of_le hi)) fun i hi hin ↦
        hsep i hi (Nat.le_succ_of_le hin)
    have hstep : sig n ≤ εs * sig (n + 1) := hsep n hpn le_rfl
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn1 := hsig (n + 1) le_rfl
    have hn0 := hsig n (Nat.le_succ n)
    have hhalf : sig n ≤ sig (n + 1) / 2 := by nlinarith
    have hinv : 2 * (sig (n + 1))⁻¹ ≤ (sig n)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hn1 hn0]
      linarith
    linarith

/-- Time elapsed since the planting of stage `j + 1`. If each stage `n` from `j + 1` to `m` lasts at
most `C / σ_{n-2}`, the stages follow each other, and the scales are separated by the factor `εs`,
then `t_b(m) - t_in(j + 1) ≤ 2C / σ_{j-1}`. -/
private theorem d_elapsed_le {tIn tB sig : ℕ → ℝ} {C εs : ℝ} (hC : 0 ≤ C)
    (hεs : εs ≤ 1 / 2) {j m : ℕ} (hsig : ∀ i, i ≤ m - 2 → 0 < sig i) (hj : 1 ≤ j) (hjm : j + 1 ≤ m)
    (hlen : ∀ n, j + 1 ≤ n → n ≤ m → tB n - tIn n ≤ C / sig (n - 2))
    (hcons : ∀ n, j + 1 ≤ n → n + 1 ≤ m → tB n = tIn (n + 1))
    (hsep : ∀ i, j - 1 ≤ i → i + 1 ≤ m - 2 → sig i ≤ εs * sig (i + 1)) :
    tB m - tIn (j + 1) ≤ 2 * C / sig (j - 1) := by
  have htel : ∀ n, j + 1 ≤ n → n ≤ m →
      tB n - tIn (j + 1) ≤ C * ∑ i ∈ Finset.Icc (j - 1) (n - 2), (sig i)⁻¹ := by
    intro n hjn hnm
    induction n, hjn using Nat.le_induction with
    | base =>
      have h := hlen (j + 1) le_rfl hnm
      rw [show j + 1 - 2 = j - 1 by omega, Finset.Icc_self, Finset.sum_singleton, ← div_eq_mul_inv]
      exact h
    | succ n hjn ih =>
      have ih' := ih (by omega)
      have h := hlen (n + 1) (by omega) hnm
      have hc := hcons n hjn (by omega)
      rw [show n + 1 - 2 = n - 1 by omega] at h
      rw [show n + 1 - 2 = n - 2 + 1 by omega, Finset.sum_Icc_succ_top (by omega),
        show n - 2 + 1 = n - 1 by omega, mul_add, ← div_eq_mul_inv]
      linarith
  have h1 := htel m hjm le_rfl
  have h2 := d_inv_clock_sum_le hεs (p := j - 1)
      (q := m - 2) hsig (by omega)
    fun i hi hi' ↦ hsep i hi hi'
  have h3 : C * ∑ i ∈ Finset.Icc (j - 1) (m - 2), (sig i)⁻¹ ≤ C * (2 * (sig (j - 1))⁻¹) :=
    mul_le_mul_of_nonneg_left h2 hC
  rw [div_eq_mul_inv, mul_assoc] at *
  linarith

/-- An older layer `1 ≤ i ≤ m - 2` between its landing `t_b(i + 1)` and the planting of stage `m`.
Under (H), `Ω_i` lies in `[0, (1 + v̄ + ε + kOmegaLand εs) σ_i]` there and `|Ω_i|` is integrable. -/
private theorem d_old_after {W : StageWindows} {L : StageLetters}
    {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hH : hypH W L P ε εs N1 k S m)
    (hland : L.kOmegaLand * εs ≤ 1 / 6)
    {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m - 2) (hsig : 0 < S.sigma i) (hle : S.tB (i + 1) ≤ S.tIn m) :
    (∀ u ∈ Icc (S.tB (i + 1)) (S.tIn m),
        0 ≤ S.Omega i u ∧ |S.Omega i u| ≤ (1 + W.vbar + ε + L.kOmegaLand * εs) * S.sigma i) ∧
      IntervalIntegrable (fun u ↦ |S.Omega i u|) volume (S.tB (i + 1)) (S.tIn m) := by
  obtain ⟨hsh, hex⟩ := hH
  have hmono : MonotoneOn (S.Omega i) (Icc (S.tB (i + 1)) (S.tIn m)) := hsh.Omega_monotone i hi him
  have hanchor := hsh.Omega_anchor i hi him
  have hincr : S.Omega i (S.tIn m) - S.Omega i (S.tB (i + 1)) ≤ ε * S.sigma i :=
    hex.Omega_incr_eps i hi him
  have hlo0 : 0 ≤ (1 / 3 - L.kOmegaLand * εs) * S.sigma i :=
    mul_nonneg (by linarith) hsig.le
  have hpt : ∀ u ∈ Icc (S.tB (i + 1)) (S.tIn m),
      0 ≤ S.Omega i u ∧ |S.Omega i u| ≤ (1 + W.vbar + ε + L.kOmegaLand * εs) * S.sigma i := by
    intro u hu
    have hle : S.tB (i + 1) ≤ S.tIn m := hu.1.trans hu.2
    have h1 : S.Omega i (S.tB (i + 1)) ≤ S.Omega i u := hmono ⟨le_rfl, hle⟩ hu hu.1
    have h2 : S.Omega i u ≤ S.Omega i (S.tIn m) := hmono hu ⟨hle, le_rfl⟩ hu.2
    have h0 : 0 ≤ S.Omega i u := by
      have := hanchor.1
      change (1 / 3 - L.kOmegaLand * εs) * S.sigma i ≤ S.Omega i (S.tB (i + 1)) at this
      linarith
    refine ⟨h0, ?_⟩
    rw [abs_of_nonneg h0]
    have h3 := hanchor.2
    change S.Omega i (S.tB (i + 1)) ≤ (1 + W.vbar + L.kOmegaLand * εs) * S.sigma i at h3
    nlinarith
  refine ⟨hpt, ?_⟩
  have habs : MonotoneOn (fun u ↦ |S.Omega i u|) (Icc (S.tB (i + 1)) (S.tIn m)) := by
    intro u hu v hv huv
    change |S.Omega i u| ≤ |S.Omega i v|
    rw [abs_of_nonneg (hpt u hu).1, abs_of_nonneg (hpt v hv).1]
    exact hmono hu hv huv
  have hmono' : MonotoneOn (fun u ↦ |S.Omega i u|) (uIcc (S.tB (i + 1)) (S.tIn m)) := by
    rwa [uIcc_of_le hle]
  exact hmono'.intervalIntegrable

/-- Under (H) and Step H (iv), every time `t` of stage `m` satisfies `t - t_b(j) ≤ CT / σ_{j-1}` for
every layer `j` with `j + 1 ≤ m`. -/
private theorem d_time_after {W : StageWindows} {L : StageLetters}
    {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hH : hypH W L P ε εs N1 k S m)
    (hiv : HoldTimeline W L P εs N1 k S m) (hCS : 0 ≤ W.CS) (hεs : εs ≤ 1 / 2)
    (hsig : ∀ i, i < m → 0 < S.sigma i) {j : ℕ} (hj : 1 ≤ j) (hjm : j + 1 ≤ m) {t : ℝ}
    (ht : t ∈ Icc (S.tIn m) (S.tB m)) : t - S.tB j ≤ W.CT / S.sigma (j - 1) := by
  obtain ⟨hsh, -⟩ := hH
  have hcons_j : S.tB j = S.tIn (j + 1) := (hsh.times j hj (by omega)).2.2.2
  have hel := d_elapsed_le (tIn := S.tIn) (tB := S.tB) (sig := S.sigma)
    (C := W.CS) (εs := εs) hCS hεs (fun i hi ↦ hsig i (by omega)) hj hjm
    (fun n hjn hnm ↦ by
      rcases Nat.lt_or_ge n m with hlt | hge
      · exact hsh.stage_len n (by omega) hlt
      · have : n = m := le_antisymm hnm hge
        subst this
        exact hiv.2.2.2.2.2.2.2)
    (fun n hjn hnm ↦ (hsh.times n (by omega) (by omega)).2.2.2)
    (fun i _ hi' ↦ by
      have h := (hsh.clock_sep (i + 1) (by omega) (by omega)).1
      rwa [Nat.add_sub_cancel] at h)
  rw [hcons_j]
  unfold StageWindows.CT
  linarith [ht.2]

/-- Under (H) and Step H (iv), every time `t` of stage `m` satisfies `t - t_in(j) ≤ CT / σ_{j-2}`
for every `2 ≤ j ≤ m`. -/
private theorem d_time_since {W : StageWindows} {L : StageLetters}
    {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hH : hypH W L P ε εs N1 k S m)
    (hiv : HoldTimeline W L P εs N1 k S m) (hCS : 0 ≤ W.CS) (hεs : εs ≤ 1 / 2)
    (hsig : ∀ i, i < m → 0 < S.sigma i) {j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m) {t : ℝ}
    (ht : t ∈ Icc (S.tIn m) (S.tB m)) : t - S.tIn j ≤ W.CT / S.sigma (j - 2) := by
  have hcons : S.tB (j - 1) = S.tIn j := by
    have := (hH.1.times (j - 1) (by omega) (by omega)).2.2.2
    rwa [show j - 1 + 1 = j by omega] at this
  have h := d_time_after hH hiv hCS hεs hsig (j := j - 1)
      (by omega) (by omega) ht
  rw [hcons, show j - 1 - 1 = j - 2 by omega] at h
  exact h

/-- An older layer `1 ≤ i ≤ m - 2` during stage `m`, up to a time `t'` where the bootstrap and Lemma
4.13 hold: `Ω_i` lies in `[0, (1 + v̄ + ε + kOmegaLand εs) σ_i]`. -/
private theorem d_old_current {W : StageWindows} {L : StageLetters}
    {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hm : 2 ≤ m)
    (hH : hypH W L P ε εs N1 k S m) {t' : ℝ} (h13 : OldStrain W L P ε εs N1 k S m t')
    (hbootJ : BootBJ W S m t') (hboot : BootB W P ε N1 k S m t')
    (hland : L.kOmegaLand * εs ≤ 1 / 6) (hincr : ∀ i, 2 ≤ i → i ≤ m - 1 →
      L.kOmegaIncr * S.sTilt P N1 k i ≤ ε)
    {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m - 2) (hsig : 0 < S.sigma i) :
    ∀ u ∈ Icc (S.tIn m) t',
      0 ≤ S.Omega i u ∧ |S.Omega i u| ≤ (1 + W.vbar + ε + L.kOmegaLand * εs) * S.sigma i := by
  intro u hu
  obtain ⟨-, -, -, h13d⟩ := h13
  have h := (h13d hm hbootJ hH hboot u hu).1 i hi him
  obtain ⟨-, -, -, -, hlo, hhi⟩ := h
  have h0 : 0 ≤ S.Omega i u := by nlinarith
  refine ⟨h0, ?_⟩
  rw [abs_of_nonneg h0]
  have hs := hincr (i + 1) (by omega) (by omega)
  nlinarith

/-- Strain integral when the parent mass is known on the whole interval. With ramps in `[0, 1]`, the
symmetric strain below layer `j` is at most half the sum of `|Ω_i|`. If `∫ |Ω_{j-1}| ≤ Mpar` on
`[a, t]`, the older `|Ω_i|` are at most `β σ_i`, `t - a ≤ CT / σ_{j-2}` and the older scales sum to
at most `2 σ_{j-2}`, then the strain integral over `[a, t]` is at most `Mpar/2 + β CT`. -/
private theorem d_cum_mass_top (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ} (hj : 2 ≤ j) {a t β CT Mpar : ℝ} (hat : a ≤ t)
    (hβ : 0 ≤ β) (hCT : 0 ≤ CT) (hsig : ∀ i, i + 1 ≤ j → 0 < S.sigma i)
    (hramp : ∀ i, 1 ≤ i → i < j → ∀ u ∈ Icc a t, 0 ≤ S.ramp P N1 k i u ∧ S.ramp P N1 k i u ≤ 1)
    (hDint : IntervalIntegrable
      (fun u ↦ ‖(2 : ℝ)⁻¹ • (S.Dbelow P N1 k j u + transpose (S.Dbelow P N1 k j u))‖) volume a t)
    (hΩint : ∀ i, 1 ≤ i → i < j → IntervalIntegrable (fun u ↦ |S.Omega i u|) volume a t)
    (hpar_mass : ∫ u in a..t, |S.Omega (j - 1) u| ≤ Mpar)
    (hold_bound : ∀ i, 1 ≤ i → i + 2 ≤ j → ∀ u ∈ Icc a t, |S.Omega i u| ≤ β * S.sigma i)
    (hold_time : t - a ≤ CT / S.sigma (j - 2))
    (hold_clocks : ∑ i ∈ Finset.Ico 1 (j - 1), S.sigma i ≤ 2 * S.sigma (j - 2)) :
    ∫ u in a..t, ‖(2 : ℝ)⁻¹ • (S.Dbelow P N1 k j u + transpose (S.Dbelow P N1 k j u))‖ ≤
      Mpar / 2 + β * CT := by
  have hdom : ∀ u ∈ Icc a t,
      ‖(2 : ℝ)⁻¹ • (S.Dbelow P N1 k j u + transpose (S.Dbelow P N1 k j u))‖ ≤
        (1 / 2) * ∑ i ∈ Finset.Ico 1 j, |S.Omega i u| := by
    intro u hu
    refine (StageAnalysis.HoldStrainMassStatement.sym_bound S P N1 k j u fun i hi hij ↦
        (hramp i hi hij u hu).1).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by norm_num)
    obtain ⟨hi1, hij⟩ := Finset.mem_Ico.mp hi
    exact (mul_le_of_le_one_left (abs_nonneg _) (hramp i hi1 hij u hu).2)
  have hstep1 := d_integral_le_half_sum (Finset.Ico 1 j) hat hDint
    (fun i hi ↦ hΩint i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2) hdom
  have hsplit : Finset.Ico 1 j = insert (j - 1) (Finset.Ico 1 (j - 1)) := by grind
  have hnotin : j - 1 ∉ Finset.Ico 1 (j - 1) := by simp
  rw [hsplit, Finset.sum_insert hnotin] at hstep1
  have hold : ∑ i ∈ Finset.Ico 1 (j - 1), ∫ u in a..t, |S.Omega i u| ≤ 2 * (β * CT) := by
    have hterm : ∀ i ∈ Finset.Ico 1 (j - 1),
        ∫ u in a..t, |S.Omega i u| ≤ β * CT * (S.sigma i / S.sigma (j - 2)) := by
      intro i hi
      obtain ⟨hi1, hij⟩ := Finset.mem_Ico.mp hi
      have h1 := StageAnalysis.HoldStrainMassStatement.integral_le_const_mul hat
          (hΩint i hi1 (by omega))
        (hold_bound i hi1 (by omega))
      have hσ := hsig (j - 2) (by omega)
      have h2 : β * S.sigma i * (t - a) ≤ β * S.sigma i * (CT / S.sigma (j - 2)) :=
        mul_le_mul_of_nonneg_left hold_time (mul_nonneg hβ (hsig i (by omega)).le)
      calc ∫ u in a..t, |S.Omega i u| ≤ β * S.sigma i * (CT / S.sigma (j - 2)) := h1.trans h2
        _ = β * CT * (S.sigma i / S.sigma (j - 2)) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_div]
    have hσ := hsig (j - 2) (by omega)
    have hratio : (∑ i ∈ Finset.Ico 1 (j - 1), S.sigma i) / S.sigma (j - 2) ≤ 2 := by
      rw [div_le_iff₀ hσ]
      linarith
    calc β * CT * ((∑ i ∈ Finset.Ico 1 (j - 1), S.sigma i) / S.sigma (j - 2))
        ≤ β * CT * 2 := mul_le_mul_of_nonneg_left hratio (mul_nonneg hβ hCT)
      _ = 2 * (β * CT) := by ring
  linarith

/-- Strain integral when the parent mass is known only up to `b`. If `∫ |Ω_{j-1}| ≤ Mpar` on
`[a, b]` and `|Ω_{j-1}| ≤ β σ_{j-1}` on `[b, t]` with `t - b ≤ CT / σ_{j-1}`, and the older layers
are as in `d_cum_mass_top`, then the strain integral over `[a, t]` is at most
`Mpar/2 + (3/2) β CT`. -/
private theorem d_cum_mass_core (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ} (hj : 2 ≤ j) {a b t β CT Mpar : ℝ} (hab : a ≤ b) (hbt : b ≤ t)
    (hβ : 0 ≤ β) (hCT : 0 ≤ CT) (hsig : ∀ i, i + 1 ≤ j → 0 < S.sigma i)
    (hramp : ∀ i, 1 ≤ i → i < j → ∀ u ∈ Icc a t, 0 ≤ S.ramp P N1 k i u ∧ S.ramp P N1 k i u ≤ 1)
    (hDint : IntervalIntegrable
      (fun u ↦ ‖(2 : ℝ)⁻¹ • (S.Dbelow P N1 k j u + transpose (S.Dbelow P N1 k j u))‖) volume a t)
    (hΩint : ∀ i, 1 ≤ i → i < j → IntervalIntegrable (fun u ↦ |S.Omega i u|) volume a t)
    (hpar_mass : ∫ u in a..b, |S.Omega (j - 1) u| ≤ Mpar)
    (hpar_after : ∀ u ∈ Icc b t, |S.Omega (j - 1) u| ≤ β * S.sigma (j - 1))
    (hpar_time : t - b ≤ CT / S.sigma (j - 1))
    (hold_bound : ∀ i, 1 ≤ i → i + 2 ≤ j → ∀ u ∈ Icc a t, |S.Omega i u| ≤ β * S.sigma i)
    (hold_time : t - a ≤ CT / S.sigma (j - 2))
    (hold_clocks : ∑ i ∈ Finset.Ico 1 (j - 1), S.sigma i ≤ 2 * S.sigma (j - 2)) :
    ∫ u in a..t, ‖(2 : ℝ)⁻¹ • (S.Dbelow P N1 k j u + transpose (S.Dbelow P N1 k j u))‖ ≤
      Mpar / 2 + 3 / 2 * β * CT := by
  have hat : a ≤ t := hab.trans hbt
  have hparI : IntervalIntegrable (fun u ↦ |S.Omega (j - 1) u|) volume a t :=
    hΩint (j - 1) (by omega) (by omega)
  have hpar : ∫ u in a..t, |S.Omega (j - 1) u| ≤ Mpar + β * CT := by
    have hI1 : IntervalIntegrable (fun u ↦ |S.Omega (j - 1) u|) volume a b :=
      hparI.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hat]; exact Icc_subset_Icc_right hbt)
    have hI2 : IntervalIntegrable (fun u ↦ |S.Omega (j - 1) u|) volume b t :=
      hparI.mono_set (by rw [uIcc_of_le hbt, uIcc_of_le hat]; exact Icc_subset_Icc_left hab)
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
    have h2 := StageAnalysis.HoldStrainMassStatement.integral_le_const_mul
        hbt hI2 hpar_after
    have h3 : β * S.sigma (j - 1) * (t - b) ≤ β * CT := by
      have hσ := hsig (j - 1) (by omega)
      have := mul_le_mul_of_nonneg_left hpar_time (mul_nonneg hβ hσ.le)
      calc β * S.sigma (j - 1) * (t - b) ≤ β * S.sigma (j - 1) * (CT / S.sigma (j - 1)) := this
        _ = β * CT := by field_simp
    linarith
  have := d_cum_mass_top S P N1 k hj hat hβ hCT hsig hramp hDint hΩint hpar
    hold_bound hold_time hold_clocks
  linarith

/-- Under (H) at stage `m`, every earlier stage `j < m` satisfies `t_in(j) ≤ t_b(j) ≤ t_in(m)`. -/
private theorem d_tB_le_tIn {W : StageWindows} {L : StageLetters}
    {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hH : hypH W L P ε εs N1 k S m)
    {j : ℕ} (hj : 1 ≤ j) (hjm : j + 1 ≤ m) : S.tIn j ≤ S.tB j ∧ S.tB j ≤ S.tIn m := by
  have key : ∀ d : ℕ, ∀ j : ℕ, 1 ≤ j → j + 1 + d = m → S.tB j ≤ S.tIn m := by
    intro d
    induction d with
    | zero =>
      intro j hj h
      have := (hH.1.times j hj (by omega)).2.2.2
      rw [this, show j + 1 = m by omega]
    | succ d ih =>
      intro j hj h
      have ht := hH.1.times (j + 1) (by omega) (by omega)
      have h1 := (hH.1.times j hj (by omega)).2.2.2
      have h2 := ih (j + 1) (by omega) (by omega)
      rw [h1]
      linarith [ht.1, ht.2.1, ht.2.2.1]
  have ht := hH.1.times j hj (by omega)
  exact ⟨by linarith [ht.1, ht.2.1, ht.2.2.1], key (m - j - 1) j hj (by omega)⟩

/-- Under (H) at stage `m`, the planting times are nondecreasing: `t_in(a) ≤ t_in(b)` for
`1 ≤ a ≤ b ≤ m`. -/
private theorem d_tIn_mono {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hH : hypH W L P ε εs N1 k S m)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbm : b ≤ m) : S.tIn a ≤ S.tIn b :=
  AffineCore.Skeleton.StageAux.CloseCarry.tIn_le_tIn hH.1 a b ha hab hbm

/-- For an older layer `i ≤ m - 2` whose vorticity is continuous on stage `m`, `|Ω_i|` is integrable
on `[a, t]` for every `a` between `t_b(i + 1)` and `t_in(m)` and every time `t` of stage `m`. -/
private theorem d_old_integrable {W : StageWindows} {L : StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (hH : hypH W L P ε εs N1 k S m) (hland : L.kOmegaLand * εs ≤ 1 / 6)
    {i : ℕ} (hi : 1 ≤ i) (him : i + 2 ≤ m) (hsig : 0 < S.sigma i)
    (hcont : ContinuousOn (S.Omega i) (Icc (S.tIn m) (S.tB m)))
    {a t : ℝ} (ha : S.tB (i + 1) ≤ a) (hat : a ≤ S.tIn m) (ht : t ∈ Icc (S.tIn m) (S.tB m)) :
    IntervalIntegrable (fun u ↦ |S.Omega i u|) volume a t := by
  have h1 := (d_old_after hH hland hi (by omega) hsig (ha.trans hat)).2
  have h1' : IntervalIntegrable (fun u ↦ |S.Omega i u|) volume a (S.tIn m) :=
    h1.mono_set (by
      rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]
      exact Icc_subset_Icc_left ha)
  have h2 : IntervalIntegrable (fun u ↦ |S.Omega i u|) volume (S.tIn m) t :=
    ((continuous_abs.comp_continuousOn hcont).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  exact h1'.trans h2

/-- The member of the kick family at the landing root `λ_m` solves the stage field of stage `m` on
`[t_in, t_b]` inside the open set of the stage. -/
private theorem d_solves (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (hP : P.Admissible) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) (n : ℕ)
    (hnd : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)))
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1 + 1))
    (hroot : Root W L P εs N1 k (n + 1 + 1)) :
    ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.readout W P N1 k).lam (n + 1 + 1)))
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.readout W P N1 k).lam (n + 1 + 1))) := by
  obtain ⟨hΓ, hΛ, -, -, -, hN1, -⟩ :=
    StageAnalysis.HoldTimelineStatement.rates_pos W L P ε εs N1 k (Protocol.readout W P N1 k) hsmall
      hsched (n + 1 + 1) (by omega) hH
  have H := StageAnalysis.HoldTimelineStatement.regularInputs W P N1 k hP hN1 n hΓ hΛ.le
  have hl : (Protocol.readout W P N1 k).lam (n + 1 + 1) ∈
      Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1 + 1)) := hroot.2.2.2.2.1.1
  rw [ReadoutDict.readout_lamMax_succ] at hl
  exact RunGlue.solvesOn_family H hnd hl

/-- Every vorticity `Ω_i` with `1 ≤ i ≤ m` of the protocol of record is continuous on stage `m`. -/
private theorem d_cont_Omega (W : StageWindows) (L : StageLetters)
    (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (hP : P.Admissible) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) (n : ℕ)
    (hnd : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)))
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1 + 1))
    (hroot : Root W L P εs N1 k (n + 1 + 1)) {i : ℕ} (hi : 1 ≤ i) (him : i ≤ n + 1 + 1) :
    ContinuousOn ((Protocol.readout W P N1 k).Omega i)
      (Icc ((Protocol.readout W P N1 k).tIn (n + 1 + 1))
        ((Protocol.readout W P N1 k).tB (n + 1 + 1))) := by
  have hsol := d_solves W L P ε εs N1 k hP hsmall hsched n hnd hH hroot
  have hfal : FamilyAtLam W P N1 k (n + 1 + 1) := hroot.2.2.2.2.2.2
  have h := (ReadoutAlong.familyReadout_continuousOn_Omega W P N1 k _ hsol ⟨i - 1, by omega⟩).1
  have hidx : (⟨i - 1, by omega⟩ : Fin (n + 1 + 1)).val + 1 = i := by grind
  rw [hidx, ← Bridge.readout_tIn_succ, ← Bridge.readout_tB_succ] at h
  exact h.congr fun t ht ↦ (FamilyAtLam.atLam_Omega_eq hfal ht hi him).symm

/-- During stage `m`, every older layer `1 ≤ i ≤ m - 2` of the protocol of record has
`0 ≤ Ω_i ≤ (1 + v̄ + ε + kOmegaLand εs) σ_i`. The bound is read along the member at the root, which
agrees with the record on the stage. -/
private theorem d_cur_bound (W : StageWindows) (L : StageLetters)
    (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (hL : L.Valid) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) (n : ℕ)
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1 + 1))
    (h413 : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1 + 1)) →
      ∀ t' : ℝ, OldStrain W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1 + 1) lam)
        (n + 1 + 1) t')
    (hcl : Closure W L P ε εs N1 k (n + 1 + 1)) (hroot : Root W L P εs N1 k (n + 1 + 1))
    (hiv : HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) (n + 1 + 1))
    {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) {u : ℝ}
    (hu : u ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1 + 1))
      ((Protocol.readout W P N1 k).tB (n + 1 + 1))) :
    0 ≤ (Protocol.readout W P N1 k).Omega i u ∧
      |(Protocol.readout W P N1 k).Omega i u| ≤
        (1 + W.vbar + ε + L.kOmegaLand * εs) * (Protocol.readout W P N1 k).sigma i := by
  have hfal : FamilyAtLam W P N1 k (n + 1 + 1) := hroot.2.2.2.2.2.2
  have hlam : (Protocol.readout W P N1 k).lam (n + 1 + 1) ∈
      Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1 + 1)) := hroot.2.2.2.2.1.1
  obtain ⟨ht1, ht2, ht3, -, -, -, -, hlen⟩ := hiv
  have hbootR := (hcl _ hlam).1
  have hHR := HypHTransport.hypH_familyReadout_of_readout_of_lt W L P ε εs N1 k
    ((Protocol.readout W P N1 k).lam (n + 1 + 1)) (ht1.trans (ht2.trans ht3)) hH
  have hJR : BootBJ W (Protocol.familyReadout W P N1 k (n + 1 + 1)
      ((Protocol.readout W P N1 k).lam (n + 1 + 1))) (n + 1 +
        1) ((Protocol.readout W P N1 k).tB (n + 1 + 1)) := by
    rw [StageAnalysis.HoldTimelineStatement.bootB_J_family]
    exact ⟨(ht1.trans (ht2.trans ht3)).le, le_rfl, by linarith⟩
  obtain ⟨-, -, hS3, -⟩ := hsched (n + 1 + 1)
    (OldStrainErrorsCore.clockLaw W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1 + 1) hH)
  have hincr : ∀ i, 2 ≤ i → i ≤ n + 1 + 1 - 1 →
      L.kOmegaIncr * (Protocol.readout W P N1 k).sTilt P N1 k i ≤ ε := by
    intro i hi him
    have hs : (Protocol.readout W P N1 k).sTilt P N1 k i ≤ εs := (hS3.1 i hi (by omega)).2.1
    have h0 : 0 ≤ L.kOmegaIncr := hL.kOmegaIncr_pos.le
    nlinarith [hsmall.omegaIncr_eps]
  have h := d_old_current (by omega) hHR (h413 _ hlam _) hJR hbootR
    hsmall.omLand_small hincr hi (by omega) (hH.1.sigma_pos i (by omega)) u hu
  rw [FamilyAtLam.atLam_Omega_eq hfal hu hi (by omega)] at h
  exact h

/-- Under (H) at stage `m`, `Σ_{1 ≤ i < j-1} σ_i ≤ 2 σ_{j-2}` for every `2 ≤ j ≤ m`. -/
private theorem d_clocks {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hH : hypH W L P ε εs N1 k S m)
    (hεs : εs ≤ 1 / 2) {j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m) :
    ∑ i ∈ Finset.Ico 1 (j - 1), S.sigma i ≤ 2 * S.sigma (j - 2) := by
  have hpos := hH.1.sigma_pos
  rcases Nat.lt_or_ge j 3 with hj2 | hj3
  · have hj2' : j = 2 := by omega
    subst hj2'
    change ∑ i ∈ Finset.Ico 1 1, S.sigma i ≤ 2 * S.sigma 0
    rw [Finset.Ico_self, Finset.sum_empty]
    linarith [hpos 0 (by omega)]
  · have hIco : Finset.Ico 1 (j - 1) = Finset.Icc 1 (j - 2) := by rfl
    rw [hIco]
    refine d_clock_sum_le hεs (fun i hi ↦ (hpos i (by omega)).le)
      (by omega) fun i hi hiq ↦ ?_
    have h := (hH.1.clock_sep i (by omega) (by omega)).1
    change S.sigma (i - 1) ≤ εs * S.sigma i at h
    exact h

/-- From the mass part of Step H (viii), the vorticity of the parent layer `m - 1` is integrable on
`[t_in(m), t]` for every time `t` of stage `m`, with
`∫ |Ω_{m-1}| ≤ (1/2 + 2 kDsym εs) / sin s_m`. -/
private theorem d_par_mass_top {L : StageLetters} {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hmass : HoldStrainMass L P εs N1 k S m)
    (htimes : S.tIn m ≤ S.tOne m ∧ S.tOne m ≤ S.tB m) {t : ℝ} (ht : t ∈ Icc (S.tIn m) (S.tB m))
    (hsin : 0 < Real.sin (S.sTilt P N1 k m)) :
    IntervalIntegrable (fun u ↦ |S.Omega (m - 1) u|) volume (S.tIn m) t ∧
      ∫ u in (S.tIn m)..t, |S.Omega (m - 1) u| ≤
        (1 / 2 + 2 * (L.kDsym * εs)) / Real.sin (S.sTilt P N1 k m) := by
  obtain ⟨-, hint, hsteer, hpre⟩ := hmass
  have hTB : S.tIn m ≤ S.tB m := htimes.1.trans htimes.2
  have hsub : uIcc (S.tIn m) t ⊆ uIcc (S.tIn m) (S.tB m) := by
    rw [uIcc_of_le ht.1, uIcc_of_le hTB]
    exact Icc_subset_Icc le_rfl ht.2
  have hint_t : IntervalIntegrable (fun u ↦ |S.Omega (m - 1) u|) volume (S.tIn m) t :=
    hint.mono_set hsub
  refine ⟨hint_t, ?_⟩
  have hmono : ∫ u in (S.tIn m)..t, |S.Omega (m - 1) u| ≤
      ∫ u in (S.tIn m)..(S.tB m), |S.Omega (m - 1) u| :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall fun u ↦ abs_nonneg _) hint
  have h1 : IntervalIntegrable (fun u ↦ |S.Omega (m - 1) u|) volume (S.tIn m) (S.tOne m) :=
    hint.mono_set (by
      rw [uIcc_of_le htimes.1, uIcc_of_le hTB]
      exact Icc_subset_Icc le_rfl htimes.2)
  have h2 : IntervalIntegrable (fun u ↦ |S.Omega (m - 1) u|) volume (S.tOne m) (S.tB m) :=
    hint.mono_set (by
      rw [uIcc_of_le htimes.2, uIcc_of_le hTB]
      exact Icc_subset_Icc htimes.1 le_rfl)
  have hsplit : ∫ u in (S.tIn m)..(S.tB m), |S.Omega (m - 1) u| =
      (∫ u in (S.tIn m)..(S.tOne m), |S.Omega (m - 1) u|) +
        ∫ u in (S.tOne m)..(S.tB m), |S.Omega (m - 1) u| :=
    (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  rw [le_div_iff₀ hsin]
  calc (∫ u in (S.tIn m)..t, |S.Omega (m - 1) u|) * Real.sin (S.sTilt P N1 k m)
      ≤ (∫ u in (S.tIn m)..(S.tB m), |S.Omega (m - 1) u|) * Real.sin (S.sTilt P N1 k m) :=
        mul_le_mul_of_nonneg_right hmono hsin.le
    _ = (∫ u in (S.tIn m)..(S.tOne m), |S.Omega (m - 1) u|) * Real.sin (S.sTilt P N1 k m) +
        (∫ u in (S.tOne m)..(S.tB m), |S.Omega (m - 1) u|) * Real.sin (S.sTilt P N1 k m) := by
        nlinarith
    _ ≤ L.kDsym * εs + (1 / 2 + L.kDsym * εs) := add_le_add hpre hsteer
    _ = 1 / 2 + 2 * (L.kDsym * εs) := by ring

/-- The last arithmetic of part (d): from `I ≤ Mh/2 + c β CT`, `Mh ≤ (1/2 + 2Kεs)/s` and `c ≤ kD`,
`I s ≤ 1/4 + K εs + kD β CT s`. -/
private theorem d_final {I s Mh K kD εs β CT c : ℝ} (hs : 0 < s)
    (hI : I ≤ Mh / 2 + c * (β * CT)) (hM : Mh ≤ (1 / 2 + 2 * (K * εs)) / s)
    (hc : c ≤ kD) (hβ : 0 ≤ β) (hCT : 0 ≤ CT) :
    I * s ≤ 1 / 4 + K * εs + kD * β * CT * s := by
  have hMs : Mh * s ≤ 1 / 2 + 2 * (K * εs) := by rwa [le_div_iff₀ hs] at hM
  have hβCT : 0 ≤ β * CT * s := mul_nonneg (mul_nonneg hβ hCT) hs.le
  have h1 : I * s ≤ (Mh / 2 + c * (β * CT)) * s := mul_le_mul_of_nonneg_right hI hs.le
  have h2 : c * (β * CT) * s ≤ kD * (β * CT) * s := by nlinarith
  nlinarith

/-- For an earlier stage `2 ≤ j < m`, the shear mass clause of (H) gives that `|Ω_{j-1}|` is
integrable on `[t_in(j), t_b(j)]` with `∫ |Ω_{j-1}| sin s_j ≤ 1/2 + 2 kDsym εs`. -/
private theorem d_par_mass_past {W : StageWindows} {L : StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (hH : hypH W L P ε εs N1 k S m) {j : ℕ} (hj : 2 ≤ j) (hjm : j + 1 ≤ m) :
    IntervalIntegrable (fun u ↦ |S.Omega (j - 1) u|) volume (S.tIn j) (S.tB j) ∧
      (∫ u in (S.tIn j)..(S.tB j), |S.Omega (j - 1) u|) * Real.sin (S.sTilt P N1 k j) ≤
        1 / 2 + 2 * (L.kDsym * εs) := by
  obtain ⟨hI, h1, h2⟩ := hH.1.shear_mass j hj (by omega)
  change (∫ u in (S.tOne j)..(S.tB j), |S.Omega (j - 1) u|) * Real.sin (S.sTilt P N1 k j) ≤
    1 / 2 + L.kDsym * εs at h1
  change (∫ u in (S.tIn j)..(S.tOne j), |S.Omega (j - 1) u|) * Real.sin (S.sTilt P N1 k j) ≤
    L.kDsym * εs at h2
  have ht := hH.1.times j (by omega) (by omega)
  have hI1 : IntervalIntegrable (fun u ↦ |S.Omega (j - 1) u|) volume (S.tIn j) (S.tOne j) :=
    hI.mono_set (by
      rw [uIcc_of_le (by linarith [ht.1, ht.2.1]),
          uIcc_of_le (by linarith [ht.1, ht.2.1, ht.2.2.1])]
      exact Icc_subset_Icc_right ht.2.2.1.le)
  have hI2 : IntervalIntegrable (fun u ↦ |S.Omega (j - 1) u|) volume (S.tOne j) (S.tB j) :=
    hI.mono_set (by
      rw [uIcc_of_le ht.2.2.1.le, uIcc_of_le (by linarith [ht.1, ht.2.1, ht.2.2.1])]
      exact Icc_subset_Icc_left (by linarith [ht.1, ht.2.1]))
  refine ⟨hI, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, add_mul]
  linarith

/-- Part (d) for a layer `2 ≤ j < m`: at every time `t` of stage `m`, the integral of the symmetric
strain below layer `j` from `t_in(j)` to `t`, times `sin s_j`, is at most
`1/4 + kDsym εs + kD (1 + v̄ + ε + kOmegaLand εs) CT sin s_j`. -/
private theorem d_layer_past (W : StageWindows) (L : StageLetters)
    (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P)
    (hP : P.Admissible) (hε : 0 < ε) (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) (n : ℕ)
    (hnd : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)))
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1 + 1))
    (h413 : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1 + 1)) →
      ∀ t' : ℝ, OldStrain W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1 + 1) lam)
        (n + 1 + 1) t')
    (hcl : Closure W L P ε εs N1 k (n + 1 + 1)) (hroot : Root W L P εs N1 k (n + 1 + 1))
    (hiv : HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) (n + 1 + 1))
    {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n + 1)
    (hDint : IntervalIntegrable
      (fun u ↦ ‖(2 : ℝ)⁻¹ • ((Protocol.readout W P N1 k).Dbelow P N1 k j u +
        transpose ((Protocol.readout W P N1 k).Dbelow P N1 k j u))‖) volume
      ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 1 + 1)))
    {t : ℝ} (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1 + 1))
      ((Protocol.readout W P N1 k).tB (n + 1 + 1))) :
    (∫ u in ((Protocol.readout W P N1 k).tIn j)..t,
        ‖(2 : ℝ)⁻¹ • ((Protocol.readout W P N1 k).Dbelow P N1 k j u +
          transpose ((Protocol.readout W P N1 k).Dbelow P N1 k j u))‖) *
        Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k j) ≤
      1 / 4 + L.kDsym * εs +
        L.kD * (1 + W.vbar + ε + L.kOmegaLand * εs) * W.CT *
          Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k j) := by
  set S : SkeletonReadout := Protocol.readout W P N1 k
  set β : ℝ := 1 + W.vbar + ε + L.kOmegaLand * εs with hβ
  have hβ0 : 0 ≤ β := by
    have := hW.vbar_gt; have := hL.kOmegaLand_pos; rw [hβ]; positivity
  have hCT : 0 ≤ W.CT := by unfold StageWindows.CT; linarith [hW.CS_gt]
  have hCS : 0 ≤ W.CS := by linarith [hW.CS_gt]
  have hsigm : ∀ i, i < n + 1 + 1 → 0 < S.sigma i := hH.1.sigma_pos
  obtain ⟨-, -, hS3, -⟩ :=
    hsched (n + 1 + 1) (OldStrainErrorsCore.clockLaw W L P ε εs N1 k S (n + 1 + 1) hH)
  have hs : 0 < S.sTilt P N1 k j ∧ S.sTilt P N1 k j ≤ εs :=
    ⟨(hS3.1 j hj2 (by omega)).1, (hS3.1 j hj2 (by omega)).2.1⟩
  have hsin : 0 < Real.sin (S.sTilt P N1 k j) :=
    Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, hsmall.epss_le_half, Real.pi_gt_three])
  obtain ⟨hjab, hjb⟩ := d_tB_le_tIn hH (j := j) (by omega) (by omega)
  have hbt : S.tB j ≤ t := hjb.trans ht.1
  obtain ⟨hparI, hparM⟩ := d_par_mass_past (P := P) (N1 := N1)
      (k := k) hH hj2 (by omega)
  have hpar_mass : ∫ u in (S.tIn j)..(S.tB j), |S.Omega (j - 1) u| ≤
      (1 / 2 + 2 * (L.kDsym * εs)) / Real.sin (S.sTilt P N1 k j) := by
    rw [le_div_iff₀ hsin]; exact hparM
  have hbj : S.tB (j - 1 + 1) ≤ S.tB j := by rw [show j - 1 + 1 = j by omega]
  have hpar_after : ∀ u ∈ Icc (S.tB j) t, |S.Omega (j - 1) u| ≤ β * S.sigma (j - 1) := by
    intro u hu
    rcases le_or_gt (S.tIn (n + 1 + 1)) u with hum | hum
    · exact (d_cur_bound W L P ε εs N1 k hL hsmall hsched n hH
          h413 hcl hroot hiv
        (i := j - 1) (by omega) (by omega) ⟨hum, hu.2.trans ht.2⟩).2
    · have h := (d_old_after hH hsmall.omLand_small (i := j - 1) (by omega)
        (by omega) (hsigm (j - 1) (by omega)) (hbj.trans hjb)).1 u ⟨hbj.trans hu.1, hum.le⟩
      exact h.2
  have hpar_time : t - S.tB j ≤ W.CT / S.sigma (j - 1) :=
    d_time_after hH hiv hCS hsmall.epss_le_half hsigm
      (by omega) (by omega) ht
  have hΩint : ∀ i, 1 ≤ i → i < j →
      IntervalIntegrable (fun u ↦ |S.Omega i u|) volume (S.tIn j) t := by
    intro i hi hij
    have hcont := d_cont_Omega W L P ε εs N1 k hP hsmall
        hsched n hnd hH hroot
      (i := i) hi (by omega)
    rcases Nat.lt_or_ge (i + 1) j with hlt | hge
    · have hbi : S.tB (i + 1) ≤ S.tIn j := by
        have e := (hH.1.times (i + 1) (by omega) (by omega)).2.2.2
        rw [e]
        exact d_tIn_mono hH (a := i + 1 + 1) (by omega)
            (by omega) (by omega)
      exact d_old_integrable hH hsmall.omLand_small hi (by omega)
        (hsigm i (by omega)) hcont hbi (hjab.trans hjb) ht
    · have hij' : i = j - 1 := by omega
      subst hij'
      have h1 : IntervalIntegrable (fun u ↦ |S.Omega (j - 1) u|) volume (S.tIn j) (S.tB j) := hparI
      have h2 := d_old_integrable hH hsmall.omLand_small
          (i := j - 1) (by omega)
        (by omega) (hsigm (j - 1) (by omega)) hcont hbj hjb ht
      exact h1.trans h2
  have hold_bound : ∀ i, 1 ≤ i → i + 2 ≤ j → ∀ u ∈ Icc (S.tIn j) t, |S.Omega i u| ≤
      β * S.sigma i := by
    intro i hi hij u hu
    rcases le_or_gt (S.tIn (n + 1 + 1)) u with hum | hum
    · exact (d_cur_bound W L P ε εs N1 k hL hsmall hsched n hH
          h413 hcl hroot hiv
        (i := i) hi (by omega) ⟨hum, hu.2.trans ht.2⟩).2
    · have hbi : S.tB (i + 1) ≤ S.tIn j := by
        have e := (hH.1.times (i + 1) (by omega) (by omega)).2.2.2
        rw [e]
        exact d_tIn_mono hH (a := i + 1 + 1) (by omega)
            (by omega) (by omega)
      exact ((d_old_after hH hsmall.omLand_small (i := i) hi (by omega)
        (hsigm i (by omega)) (hbi.trans (hjab.trans hjb))).1 u ⟨hbi.trans hu.1, hum.le⟩).2
  have hold_time : t - S.tIn j ≤ W.CT / S.sigma (j - 2) :=
    d_time_since hH hiv hCS hsmall.epss_le_half hsigm hj2 (by omega) ht
  have hold_clocks := d_clocks hH hsmall.epss_le_half hj2
      (by omega : j ≤ n + 1 + 1)
  have hramp : ∀ i, 1 ≤ i → i < j → ∀ u ∈ Icc (S.tIn j) t,
      0 ≤ S.ramp P N1 k i u ∧ S.ramp P N1 k i u ≤ 1 :=
    fun i _ _ u _ ↦ StageAnalysis.OldStrainCoeffsStatement.ramp_mem hP S N1 k i u
  have hDint' : IntervalIntegrable
      (fun u ↦ ‖(2 : ℝ)⁻¹ • (S.Dbelow P N1 k j u + transpose (S.Dbelow P N1 k j u))‖)
        volume (S.tIn j) t :=
    hDint.mono_set (by
      rw [uIcc_of_le (hjab.trans hbt), uIcc_of_le (hjab.trans (hjb.trans (ht.1.trans ht.2)))]
      exact Icc_subset_Icc_right ht.2)
  have hcore := d_cum_mass_core S P N1 k hj2 hjab hbt hβ0 hCT
    (fun i hi ↦ hsigm i (by omega)) hramp hDint' hΩint hpar_mass hpar_after hpar_time hold_bound
    hold_time hold_clocks
  have hs1 : Real.sin (S.sTilt P N1 k j) ≤ 1 := Real.sin_le_one _
  have hkD : 3 / 2 ≤ L.kD := by linarith [hDom.kD_dom]
  exact d_final hsin (c := 3 / 2) (by linarith [hcore]) le_rfl hkD hβ0 hCT

/-- Part (d) for the newest layer `j = m`, the bound of `d_layer_past` with the parent mass taken
from the mass part of Step H (viii). -/
private theorem d_layer_top (W : StageWindows) (L : StageLetters)
    (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P)
    (hP : P.Admissible) (hε : 0 < ε) (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) (n : ℕ)
    (hnd : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)))
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1 + 1))
    (h413 : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1 + 1)) →
      ∀ t' : ℝ, OldStrain W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1 + 1) lam)
        (n + 1 + 1) t')
    (hcl : Closure W L P ε εs N1 k (n + 1 + 1)) (hroot : Root W L P εs N1 k (n + 1 + 1))
    (hiv : HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) (n + 1 + 1))
    (hmass : HoldStrainMass L P εs N1 k (Protocol.readout W P N1 k) (n + 1 + 1))
    (hDint : IntervalIntegrable
      (fun u ↦ ‖(2 : ℝ)⁻¹ • ((Protocol.readout W P N1 k).Dbelow P N1 k (n + 1 + 1) u +
        transpose ((Protocol.readout W P N1 k).Dbelow P N1 k (n + 1 + 1) u))‖) volume
      ((Protocol.readout W P N1 k).tIn (n + 1 + 1)) ((Protocol.readout W P N1 k).tB (n + 1 + 1)))
    {t : ℝ} (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1 + 1))
      ((Protocol.readout W P N1 k).tB (n + 1 + 1))) :
    (∫ u in ((Protocol.readout W P N1 k).tIn (n + 1 + 1))..t,
        ‖(2 : ℝ)⁻¹ • ((Protocol.readout W P N1 k).Dbelow P N1 k (n + 1 + 1) u +
          transpose ((Protocol.readout W P N1 k).Dbelow P N1 k (n + 1 + 1) u))‖) *
        Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k (n + 1 + 1)) ≤
      1 / 4 + L.kDsym * εs +
        L.kD * (1 + W.vbar + ε + L.kOmegaLand * εs) * W.CT *
          Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k (n + 1 + 1)) := by
  set S : SkeletonReadout := Protocol.readout W P N1 k
  set β : ℝ := 1 + W.vbar + ε + L.kOmegaLand * εs with hβ
  have hβ0 : 0 ≤ β := by
    have := hW.vbar_gt; have := hL.kOmegaLand_pos; rw [hβ]; positivity
  have hCT : 0 ≤ W.CT := by unfold StageWindows.CT; linarith [hW.CS_gt]
  have hCS : 0 ≤ W.CS := by linarith [hW.CS_gt]
  have hsigm : ∀ i, i < n + 1 + 1 → 0 < S.sigma i := hH.1.sigma_pos
  obtain ⟨-, -, hS3, -⟩ :=
    hsched (n + 1 + 1) (OldStrainErrorsCore.clockLaw W L P ε εs N1 k S (n + 1 + 1) hH)
  have hs : 0 < S.sTilt P N1 k (n + 1 + 1) ∧ S.sTilt P N1 k (n + 1 + 1) ≤ εs :=
    ⟨(hS3.1 (n + 1 + 1) (by omega) le_rfl).1, (hS3.1 (n + 1 + 1) (by omega) le_rfl).2.1⟩
  have hsin : 0 < Real.sin (S.sTilt P N1 k (n + 1 + 1)) :=
    Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, hsmall.epss_le_half, Real.pi_gt_three])
  obtain ⟨ht1, ht2, ht3, -⟩ := id hiv
  obtain ⟨_, hpar_mass⟩ := d_par_mass_top hmass
    ⟨(ht1.trans ht2).le, ht3.le⟩ ht hsin
  have hΩint : ∀ i, 1 ≤ i → i < n + 1 + 1 →
      IntervalIntegrable (fun u ↦ |S.Omega i u|) volume (S.tIn (n + 1 + 1)) t := by
    intro i hi him
    have hcont := d_cont_Omega W L P ε εs N1 k hP hsmall
        hsched n hnd hH hroot
      (i := i) hi (by omega)
    exact ((continuous_abs.comp_continuousOn hcont).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hold_bound : ∀ i, 1 ≤ i → i + 2 ≤ n + 1 + 1 → ∀ u ∈ Icc (S.tIn (n + 1 + 1)) t,
      |S.Omega i u| ≤ β * S.sigma i := fun i hi hij u hu ↦
    (d_cur_bound W L P ε εs N1 k hL hsmall hsched n hH h413 hcl hroot hiv
      (i := i) hi (by omega) ⟨hu.1, hu.2.trans ht.2⟩).2
  have hold_time : t - S.tIn (n + 1 + 1) ≤ W.CT / S.sigma (n + 1 + 1 - 2) :=
    d_time_since hH hiv hCS hsmall.epss_le_half hsigm (by omega) le_rfl ht
  have hold_clocks := d_clocks hH hsmall.epss_le_half (j := n + 1 + 1)
      (by omega) le_rfl
  have hramp : ∀ i, 1 ≤ i → i < n + 1 + 1 → ∀ u ∈ Icc (S.tIn (n + 1 + 1)) t,
      0 ≤ S.ramp P N1 k i u ∧ S.ramp P N1 k i u ≤ 1 :=
    fun i _ _ u _ ↦ StageAnalysis.OldStrainCoeffsStatement.ramp_mem hP S N1 k i u
  have hDint' : IntervalIntegrable
      (fun u ↦ ‖(2 : ℝ)⁻¹ • (S.Dbelow P N1 k (n + 1 + 1) u +
        transpose (S.Dbelow P N1 k (n + 1 + 1) u))‖)
      volume (S.tIn (n + 1 + 1)) t :=
    hDint.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
      exact Icc_subset_Icc_right ht.2)
  have hcore := d_cum_mass_top S P N1 k (j := n + 1 + 1)
      (by omega) ht.1 hβ0 hCT
    (fun i hi ↦ hsigm i (by omega)) hramp hDint' hΩint hpar_mass hold_bound hold_time hold_clocks
  have hs1 : Real.sin (S.sTilt P N1 k (n + 1 + 1)) ≤ 1 := Real.sin_le_one _
  have hkD : 1 ≤ L.kD := by linarith [hDom.kD_dom]
  exact d_final hsin (c := 1) (by linarith [hcore]) le_rfl hkD hβ0 hCT

/-- Part (d) for every layer `2 ≤ j ≤ m`: the symmetric strain below layer `j` is integrable on
`[t_in(j), t_b(m)]` and its integral up to any time of stage `m`, times `sin s_j`, satisfies the
bound of Step H (viii). -/
private theorem d_main (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P)
    (hP : P.Admissible) (hε : 0 < ε) (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) (n : ℕ)
    (hnd : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)))
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1 + 1))
    (h413 : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1 + 1)) →
      ∀ t' : ℝ, OldStrain W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1 + 1) lam)
        (n + 1 + 1) t')
    (hcl : Closure W L P ε εs N1 k (n + 1 + 1)) (hroot : Root W L P εs N1 k (n + 1 + 1))
    (hiv : HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) (n + 1 + 1))
    (hframe : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 + 1 →
      IsStrainFlow ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 1 + 1))
        ((Protocol.readout W P N1 k).Dbelow P N1 k j) ((Protocol.readout W P N1 k).M j))
    (hmass : HoldStrainMass L P εs N1 k (Protocol.readout W P N1 k) (n + 1 + 1)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n + 1 + 1 →
      IntervalIntegrable
          (fun u ↦ ‖(2 : ℝ)⁻¹ • ((Protocol.readout W P N1 k).Dbelow P N1 k j u +
            Mat2.transpose ((Protocol.readout W P N1 k).Dbelow P N1 k j u))‖)
          volume ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 1 + 1)) ∧
        ∀ t ∈ (Protocol.readout W P N1 k).Wwin (n + 1 + 1),
          (∫ u in ((Protocol.readout W P N1 k).tIn j)..t,
              ‖(2 : ℝ)⁻¹ • ((Protocol.readout W P N1 k).Dbelow P N1 k j u +
                Mat2.transpose ((Protocol.readout W P N1 k).Dbelow P N1 k j u))‖) *
              Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k j) ≤
            1 / 4 + L.kDsym * εs +
              L.kD * (1 + W.vbar + ε + L.kOmegaLand * εs) * W.CT *
                Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k j) := by
  intro j hj2 hjm
  obtain ⟨hab, hDcont, -⟩ := hframe j (by omega) hjm
  have hsum : ContinuousOn
      (fun u ↦ (Protocol.readout W P N1 k).Dbelow P N1 k j u +
        Mat2.transpose ((Protocol.readout W P N1 k).Dbelow P N1 k j u))
      (Icc ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 1 + 1))) :=
    hDcont.add (continuous_transpose.comp_continuousOn hDcont)
  have hcont : ContinuousOn
      (fun u ↦ ‖(2 : ℝ)⁻¹ • ((Protocol.readout W P N1 k).Dbelow P N1 k j u +
        Mat2.transpose ((Protocol.readout W P N1 k).Dbelow P N1 k j u))‖)
      (Icc ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 1 + 1))) :=
    (hsum.const_smul (2 : ℝ)⁻¹).norm
  have hDint : IntervalIntegrable
      (fun u ↦ ‖(2 : ℝ)⁻¹ • ((Protocol.readout W P N1 k).Dbelow P N1 k j u +
        Mat2.transpose ((Protocol.readout W P N1 k).Dbelow P N1 k j u))‖) volume
      ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 1 + 1)) :=
    hcont.intervalIntegrable_of_Icc hab
  refine ⟨hDint, fun t ht ↦ ?_⟩
  have ht' : t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1 + 1))
      ((Protocol.readout W P N1 k).tB (n + 1 + 1)) := ht
  rcases Nat.lt_or_ge j (n + 1 + 1) with hlt | hge
  · exact d_layer_past W L P ε εs N1 k hW hL hDom hP hε hεs hsmall
        hsched n hnd hH
      h413 hcl hroot hiv hj2 (by omega) hDint ht'
  · have hj : j = n + 1 + 1 := le_antisymm hjm hge
    subst hj
    exact d_layer_top W L P ε εs N1 k hW hL hDom hP hε hεs hsmall
        hsched n hnd hH
      h413 hcl hroot hiv hmass hDint ht'

/-- The propagator bound for layer `j`. Under the frame hypotheses of Lemma 4.4 and the length
window of `ζ_j`, at every time `t` the flow map `M_j` has determinant one, its inverse is `Minv_j`
with the same norm, and `‖M_j‖ ≤ ζhi (1 + 2 ζlo⁻² ∫ ‖sym D‖) + ζlo⁻¹`. -/
private theorem c_prop (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (hW : W.Valid) (hsmall : SmallEnough W L P ε εs) {j : ℕ}
    (hj : 1 ≤ j) {T : ℝ}
    (hframe : IsStrainFlow ((Protocol.readout W P N1 k).tIn j) T
      ((Protocol.readout W P N1 k).Dbelow P N1 k j) ((Protocol.readout W P N1 k).M j))
    (hzeta : ∀ s ∈ Icc ((Protocol.readout W P N1 k).tIn j) T,
      1 - L.kZetaLen * εs ≤ ‖(Protocol.readout W P N1 k).zeta j s‖ ∧
        ‖(Protocol.readout W P N1 k).zeta j s‖ ≤ 3 / 2 + L.kZetaLen * εs)
    {t : ℝ} (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn j) T) :
    Mat2.det ((Protocol.readout W P N1 k).M j t) = 1 ∧
      ((Protocol.readout W P N1 k).M j t).comp ((Protocol.readout W P N1 k).Minv j t) =
        ContinuousLinearMap.id ℝ R2 ∧
      ((Protocol.readout W P N1 k).Minv j t).comp ((Protocol.readout W P N1 k).M j t) =
        ContinuousLinearMap.id ℝ R2 ∧
      ‖(Protocol.readout W P N1 k).M j t‖ = ‖(Protocol.readout W P N1 k).Minv j t‖ ∧
      ‖(Protocol.readout W P N1 k).M j t‖ ≤
        W.zetaHi * (1 + 2 * (W.zetaLo ^ 2)⁻¹ *
          ∫ s in ((Protocol.readout W P N1 k).tIn j)..t,
            ‖Mat2.sym ((Protocol.readout W P N1 k).Dbelow P N1 k j s)‖) + W.zetaLo⁻¹ := by
  set R := Protocol.readout W P N1 k
  obtain ⟨-, hDc, -, hMc, hMd, hM0⟩ := hframe
  have hsub : Icc (R.tIn j) t ⊆ Icc (R.tIn j) T := Icc_subset_Icc le_rfl ht.2
  have hp : ‖R.p j‖ = 1 := Skeleton.ReadoutDict.norm_readout_p W P N1 k hj
  obtain ⟨hwlo, hwhi⟩ := hsmall.zetaLen_window
  have hζ : ∀ s ∈ Icc (R.tIn j) t, W.zetaLo ≤ ‖Mat2.cotrans (R.M j s) (R.p j)‖ ∧
      ‖Mat2.cotrans (R.M j s) (R.p j)‖ ≤ W.zetaHi := by
    intro s hs
    obtain ⟨h1, h2⟩ := hzeta s (hsub hs)
    exact ⟨hwlo.trans h1, h2.trans hwhi⟩
  have h := AffineCore.ODE.triangular_propagator_of_hasDerivAt hW.zetaLo_pos (hDc.mono hsub)
    (fun s _ ↦ Interface.DeliveredFrameRelationsStatement.s2_tr_Dbelow P N1 k R j s) (hMc.mono hsub)
    (fun s hs ↦ hMd s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩) hM0 hp hζ t ⟨ht.1, le_rfl⟩
  obtain ⟨hdet, hnorm, -, hbd⟩ := h
  have hd0 : Mat2.det (R.M j t) ≠ 0 := by rw [hdet]; exact one_ne_zero
  refine ⟨hdet, ?_, ?_, ?_, hbd⟩
  · exact Mat2.comp_transpose_cotrans (R.M j t) hd0
  · exact Mat2.transpose_cotrans_comp (R.M j t) hd0
  · exact hnorm

/-- The first flow map has norm one. The strain below layer one is `ψ̇` times the rotation
generator, so `M_1` preserves lengths. -/
private theorem c_base_norm (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {T : ℝ}
    (hframe : IsStrainFlow ((Protocol.readout W P N1 k).tIn 1) T
      ((Protocol.readout W P N1 k).Dbelow P N1 k 1) ((Protocol.readout W P N1 k).M 1))
    {t : ℝ} (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn 1) T) :
    ‖(Protocol.readout W P N1 k).M 1 t‖ = 1 := by
  set R := Protocol.readout W P N1 k
  obtain ⟨-, hDc, -, hMc, hMd, hM0⟩ := hframe
  have hD : ∀ s, R.Dbelow P N1 k 1 s = R.psidot s • Mat2.rotGen := by
    intro s
    simp [SkeletonReadout.Dbelow]
  have hMw := AffineCore.ODE.hasDerivWithinAt_frame hDc hMc hMd
  have hcons : ∀ w : R2, ∀ s ∈ Icc (R.tIn 1) T, ‖R.M 1 s w‖ ^ 2 = ‖w‖ ^ 2 := by
    intro w s hs
    set f : ℝ → ℝ := fun u ↦ ‖R.M 1 u w‖ ^ 2 with hf
    have hg : ∀ u ∈ Icc (R.tIn 1) T,
        HasDerivWithinAt (fun u ↦ R.M 1 u w) ((R.Dbelow P N1 k 1 u).comp (R.M 1 u) w)
          (Icc (R.tIn 1) T) u := by
      intro u hu
      have := (hMw u hu).clm_apply (hasDerivWithinAt_const u (Icc (R.tIn 1) T) w)
      simpa using this
    have hf0 : ∀ u ∈ Icc (R.tIn 1) T, HasDerivWithinAt f 0 (Icc (R.tIn 1) T) u := by
      intro u hu
      have h1 := (hg u hu).inner ℝ (hg u hu)
      have hzero : inner ℝ (R.M 1 u w) ((R.Dbelow P N1 k 1 u).comp (R.M 1 u) w) +
          inner ℝ ((R.Dbelow P N1 k 1 u).comp (R.M 1 u) w) (R.M 1 u w) = 0 := by
        have key : ∀ (c : ℝ) (v : R2),
            inner ℝ v ((c • Mat2.rotGen) v) + inner ℝ ((c • Mat2.rotGen) v) v = 0 := by
          intro c v
          rw [show (c • Mat2.rotGen) v = c • Mat2.rotGen v from rfl, Mat2.rotGen_apply,
            inner_smul_right, inner_smul_left, Mat2.inner_self_perp, Mat2.inner_perp_self]
          ring
        rw [hD u]
        exact key _ _
      have hf' : f = fun u ↦ inner ℝ (R.M 1 u w) (R.M 1 u w) := by cas
      rw [hf', ← hzero]
      exact h1
    have hfc : ContinuousOn f (Icc (R.tIn 1) T) := fun u hu ↦ (hf0 u hu).continuousWithinAt
    have hconst := constant_of_has_deriv_right_zero hfc (fun u hu ↦
      (hf0 u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Set.ordConnected_Icc.mem_nhdsGE (Ico_subset_Icc_self hu)
          (right_mem_Icc.2 (hu.1.trans hu.2.le)) hu.2)) s hs
    simp only [hf] at hconst
    rw [hconst, hM0]
    simp
  have hiso : ∀ w : R2, ‖R.M 1 t w‖ = ‖w‖ := by
    intro w
    have := hcons w t ht
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  refine ContinuousLinearMap.opNorm_eq_of_bounds zero_le_one (fun w ↦ by rw [hiso, one_mul]) ?_
  intro N _ hb
  have h1 := hb (Mat2.unitAt 0)
  rw [hiso, Stage1Basics.norm_unitAt, mul_one] at h1
  exact h1

/-- Absorption of the strain integral. If `M ≤ ζhi (1 + 2 ζlo⁻² I) + ζlo⁻¹`,
`I sin s ≤ A + B sin s`, `0 < s ≤ e ≤ 1` and
`(ζhi + ζlo⁻¹ + 2 ζhi ζlo⁻² B) e + 2 ζhi ζlo⁻² A (1 + e) ≤ CK`, then `M ≤ CK / s`. -/
private theorem c_absorb {M I A B s e zlo zhi CK : ℝ} (hzlo : 0 < zlo)
    (hzhi : 0 ≤ zhi) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < s) (hse : s ≤ e)
    (he : e ≤ 1) (hM : M ≤ zhi * (1 + 2 * (zlo ^ 2)⁻¹ * I) + zlo⁻¹)
    (hI : I * Real.sin s ≤ A + B * Real.sin s)
    (habs : (zhi + zlo⁻¹ + 2 * zhi * (zlo ^ 2)⁻¹ * B) * e +
      2 * zhi * (zlo ^ 2)⁻¹ * A * (1 + e) ≤ CK) :
    M ≤ CK / s := by
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_le_one hs (hse.trans he)
  have hssin : s ≤ (1 + e) * Real.sin s :=
    Skeleton.StageAux.ScheduleItemsS1.schedB1_le_sin_mul _ _ hs hse he
  have hz2 : 0 ≤ 2 * zhi * (zlo ^ 2)⁻¹ := by positivity
  have hIs : I * s ≤ A * (1 + e) + B * s := by nlinarith
  rw [le_div_iff₀ hs]
  calc M * s ≤ (zhi * (1 + 2 * (zlo ^ 2)⁻¹ * I) + zlo⁻¹) * s :=
        mul_le_mul_of_nonneg_right hM hs.le
    _ = zhi * s + 2 * zhi * (zlo ^ 2)⁻¹ * (I * s) + zlo⁻¹ * s := by ring
    _ ≤ zhi * e + 2 * zhi * (zlo ^ 2)⁻¹ * (A * (1 + e) + B * s) + zlo⁻¹ * e := by
        have h1 : zhi * s ≤ zhi * e := mul_le_mul_of_nonneg_left hse hzhi
        have h2 : zlo⁻¹ * s ≤ zlo⁻¹ * e := mul_le_mul_of_nonneg_left hse (inv_pos.2 hzlo).le
        have h3 := mul_le_mul_of_nonneg_left hIs hz2
        linarith
    _ ≤ zhi * e + 2 * zhi * (zlo ^ 2)⁻¹ * (A * (1 + e) + B * e) + zlo⁻¹ * e := by
        have h1 : B * s ≤ B * e := mul_le_mul_of_nonneg_left hse hB
        nlinarith
    _ = (zhi + zlo⁻¹ + 2 * zhi * (zlo ^ 2)⁻¹ * B) * e + 2 * zhi * (zlo ^ 2)⁻¹ * A * (1 + e) := by
        linarith
    _ ≤ CK := habs

/-- Under (H) at stage `m`, the schedule facts give `0 < s_j ≤ εs` for every `2 ≤ j ≤ m`. -/
private theorem c_sched (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) {m : ℕ}
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m) {j : ℕ} (hj : 2 ≤ j)
    (hjm : j ≤ m) :
    0 < (Protocol.readout W P N1 k).sTilt P N1 k j ∧
      (Protocol.readout W P N1 k).sTilt P N1 k j ≤ εs := by
  have hS3 := hsched.S3 (GenSchedGlue.clockLaw_of_hypH W L P εs N1 k hH.1)
  rw [GenSchedGlue.sTilt_eq_tiltAlong]
  exact ⟨hS3.s_pos hj hjm, hS3.s_le hj hjm⟩

/-- Part (c) for every layer `j ≤ m` on the stage window: determinant one, two-sided inverse
`Minv_j` of the same norm, `‖M_1‖ = 1`, and `‖M_j‖, ‖Minv_j‖ ≤ CK / s_j` for `j ≥ 2`, given part
(d). -/
private theorem c_main (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (hW : W.Valid) (hL : L.Valid)
    (hε : 0 < ε)
    (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) (n : ℕ)
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1 + 1))
    (hframe : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 + 1 →
      IsStrainFlow ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 1 + 1))
        ((Protocol.readout W P N1 k).Dbelow P N1 k j) ((Protocol.readout W P N1 k).M j))
    (hzeta : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 + 1 →
      ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 1 + 1)),
        1 - L.kZetaLen * εs ≤ ‖(Protocol.readout W P N1 k).zeta j t‖ ∧
          ‖(Protocol.readout W P N1 k).zeta j t‖ ≤ 3 / 2 + L.kZetaLen * εs)
    (hd : ∀ j : ℕ, 2 ≤ j → j ≤ n + 1 + 1 →
      IntervalIntegrable
          (fun u ↦ ‖(2 : ℝ)⁻¹ • ((Protocol.readout W P N1 k).Dbelow P N1 k j u +
            Mat2.transpose ((Protocol.readout W P N1 k).Dbelow P N1 k j u))‖)
          volume ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 1 + 1)) ∧
        ∀ t ∈ (Protocol.readout W P N1 k).Wwin (n + 1 + 1),
          (∫ u in ((Protocol.readout W P N1 k).tIn j)..t,
              ‖(2 : ℝ)⁻¹ • ((Protocol.readout W P N1 k).Dbelow P N1 k j u +
                Mat2.transpose ((Protocol.readout W P N1 k).Dbelow P N1 k j u))‖) *
              Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k j) ≤
            1 / 4 + L.kDsym * εs +
              L.kD * (1 + W.vbar + ε + L.kOmegaLand * εs) * W.CT *
                Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k j)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 + 1 → ∀ t ∈ (Protocol.readout W P N1 k).Wwin (n + 1 + 1),
      Mat2.det ((Protocol.readout W P N1 k).M j t) = 1 ∧
        ((Protocol.readout W P N1 k).M j t).comp ((Protocol.readout W P N1 k).Minv j t) =
          ContinuousLinearMap.id ℝ R2 ∧
        ((Protocol.readout W P N1 k).Minv j t).comp ((Protocol.readout W P N1 k).M j t) =
          ContinuousLinearMap.id ℝ R2 ∧
        ‖(Protocol.readout W P N1 k).M j t‖ = ‖(Protocol.readout W P N1 k).Minv j t‖ ∧
        (j = 1 → ‖(Protocol.readout W P N1 k).M j t‖ = 1) ∧
        ‖(Protocol.readout W P N1 k).M j t‖ ≤
          (if j ≤ 1 then 1 else W.CK / (Protocol.readout W P N1 k).sTilt P N1 k j) ∧
        ‖(Protocol.readout W P N1 k).Minv j t‖ ≤
          (if j ≤ 1 then 1 else W.CK / (Protocol.readout W P N1 k).sTilt P N1 k j) := by
  set R := Protocol.readout W P N1 k
  intro j hj hjm t ht
  have htIn : R.tIn j ≤ R.tIn (n + 1 + 1) := CloseCarry.tIn_le_tIn hH.1 j (n + 1 + 1) hj hjm le_rfl
  have ht' : t ∈ Icc (R.tIn j) (R.tB (n + 1 + 1)) := ⟨htIn.trans ht.1, ht.2⟩
  obtain ⟨hdet, hc1, hc2, hnorm, hbd⟩ :=
    c_prop W L P ε εs N1 k hW hsmall hj (hframe j hj hjm)
      (hzeta j hj hjm) ht'
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · have hj1' : j = 1 := by omega
    subst hj1'
    have h1 : ‖R.M 1 t‖ = 1 := c_base_norm W P N1 k (hframe 1 hj hjm) ht'
    refine ⟨hdet, hc1, hc2, hnorm, fun _ ↦ h1, ?_, ?_⟩
    · rw [ite_eq_left le_rfl, h1]
    · rw [ite_eq_left le_rfl, ← hnorm, h1]
  · obtain ⟨hspos, hsle⟩ := c_sched W L P ε εs N1 k hsched hH hj2 hjm
    have he1 : εs ≤ 1 := by linarith [hsmall.epss_le_half]
    obtain ⟨-, hdm⟩ := hd j hj2 hjm
    have hI : (∫ u in (R.tIn j)..t, ‖Mat2.sym (R.Dbelow P N1 k j u)‖) *
        Real.sin (R.sTilt P N1 k j) ≤
        1 / 4 + L.kDsym * εs +
          L.kD * (1 + W.vbar + ε + L.kOmegaLand * εs) * W.CT * Real.sin (R.sTilt P N1 k j) :=
      hdm t ht
    have hzhi : 0 ≤ W.zetaHi := by
      have := hsmall.zetaLen_window.2
      nlinarith [mul_pos hL.kZetaLen_pos hεs]
    have hA : 0 ≤ 1 / 4 + L.kDsym * εs := by nlinarith [mul_pos hL.kDsym_pos hεs]
    have hCT : 0 ≤ W.CT := by unfold StageWindows.CT; linarith [hW.CS_gt]
    have hβ : 0 ≤ 1 + W.vbar + ε + L.kOmegaLand * εs := by
      nlinarith [hW.vbar_gt, mul_pos hL.kOmegaLand_pos hεs]
    have hB : 0 ≤ L.kD * (1 + W.vbar + ε + L.kOmegaLand * εs) * W.CT :=
      mul_nonneg (mul_nonneg hL.kD_pos.le hβ) hCT
    have habs : (W.zetaHi + W.zetaLo⁻¹ + 2 * W.zetaHi * (W.zetaLo ^ 2)⁻¹ *
        (L.kD * (1 + W.vbar + ε + L.kOmegaLand * εs) * W.CT)) * εs +
        2 * W.zetaHi * (W.zetaLo ^ 2)⁻¹ * (1 / 4 + L.kDsym * εs) * (1 + εs) ≤ W.CK := by
      have h := hsmall.frame_absorb
      refine le_trans (le_of_eq ?_) h
      ring
    have hMle : ‖R.M j t‖ ≤ W.CK / R.sTilt P N1 k j :=
      c_absorb hW.zetaLo_pos hzhi hA hB hspos hsle he1 hbd hI habs
    refine ⟨hdet, hc1, hc2, hnorm, fun h ↦ absurd h (by omega), ?_, ?_⟩
    · rw [ite_eq_right (by omega)]; exact hMle
    · rw [ite_eq_right (by omega), ← hnorm]; exact hMle

end HoldFlowMapsStatement

open StageAnalysis.HoldFlowMapsStatement Skeleton Skeleton.StageAux in
/-- The frame part of Step H (viii) holds at every later stage under its hypotheses: part (d) from
`d_main`, then part (c) from `c_main`. -/
theorem HoldFlowMapsStatement.proof : HoldFlowMapsStatement := by
  intro W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall _ hsched m hm hnd hHbelow hndBelow hH
    hidx0 hidx1 hGeb hGhit hBbox hS h413 h414 hmodel hsigns hcl hroot hsm hland hwit hclock hiii hiv
    hndAll hidxAll hframe hzeta hmass
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 + 1 := ⟨m - 2, by omega⟩
  have hd := d_main W L P ε εs N1 k hW hL hDom hP hε hεs hsmall
      hsched n hnd hH
    h413 hcl hroot hiv hframe hmass
  exact ⟨c_main W L P ε εs N1 k hW hL hε hεs hsmall hsched n hH
    hframe hzeta hd, hd⟩

end StageAnalysis

end AffineCore
