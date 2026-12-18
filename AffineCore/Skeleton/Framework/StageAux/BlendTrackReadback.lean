/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.ElementaryBounds
import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Skeleton.Framework.StageAux.TopPairSign

import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Statement.StageAnalysis.Steps
import AffineCore.Design.Statement.Windows
import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.BoxesGenericWF
import AffineCore.Skeleton.Framework.StageAux.RecoverBLeaves
import AffineCore.Skeleton.Framework.StageAux.RecoverBPampBoxes
import AffineCore.Skeleton.Framework.StageAux.BlendRates
import AffineCore.Skeleton.Framework.StageAux.BlendCaps
import AffineCore.Skeleton.Framework.StageAux.SteerAcoefState
import AffineCore.Skeleton.Framework.StageAux.SlopeSurrogate
import AffineCore.Skeleton.Framework.StageAux.SteerCharts
import AffineCore.Skeleton.Framework.StageAux.ChartBudgetsOfStanding
import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge
public import AffineCore.Skeleton.Framework.StageAux.BlendTrackLetters
import AffineCore.Skeleton.Framework.StageAux.RecoverGParent
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The tracking clause of step B from the recovered boxes

We prove the tracking clause `BlendTrack` of step B on every member of the landing family
(`blendTrack_of_recovered`). Along the blend the slope of the newest layer stays within a relative
window of the growing-mode slope `sqrt(b/a)` (`track_window_of_band`), which gives the top-pair
bound `|Omega| ≤ K Pamp` (`abs_Omega_le_of_band`). The rates of `a` and `b` come from `RateSharp`,
the window of `sqrt(a b)` from `Letters`.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace AffineCore.Skeleton.StageAux.BlendTrackReadback

/-- Along a solution on `[a, b]` with the growth readings `SlopeReadings` at tolerance `μ < 1`,
nonzero `Theta`, `b ≥ 0` and a starting slope within `1 ± μ` of `ustar`, the ratio of the slope to
`sqrt(b/a)` stays within the relative window of size `μ' ≥ μ`. -/
private theorem track_window_of_band {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {uc : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P uc) U a b x) (i : Fin m)
    {μ μ' aLo aHi usLo usHi : ℝ} {ell : ℝ → ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (husLo : 0 < usLo)
    (G : HitsGrowth.SlopeReadings eta P x i a b μ aLo aHi usLo usHi ell) (haLo : 0 < aLo)
    (hΘ : ∀ t ∈ Icc a b, (x t).Theta i ≠ 0)
    (hbc : ∀ t ∈ Ioo a b, 0 ≤ Readings.bcoef P (x t) i)
    (h0 : Readings.slope (x a) i / Readings.ustar eta P a (x a) i ∈ Icc (1 - μ) (1 + μ))
    (hμ' : μ ≤ μ') :
    ∀ t ∈ Icc a b,
      (Window.relTol μ').Mem
        (Readings.slope (x t) i /
          Real.sqrt (Readings.bcoef P (x t) i / Readings.acoef eta P t (x t) i)) := by
  intro t ht
  have hband := SlopeSurrogate.band_of_stepG hx i hμ0 hμ1 husLo G haLo hΘ hbc h0 t ht
  have hpos : 0 < Readings.ustar eta P t (x t) i := husLo.trans_le (G.ustar_lo t ht)
  change 1 - μ' ≤ Readings.slope (x t) i / Readings.ustar eta P t (x t) i ∧
    Readings.slope (x t) i / Readings.ustar eta P t (x t) i ≤ 1 + μ'
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith) hpos.le).trans hband.1
  · exact hband.2.trans (mul_le_mul_of_nonneg_right (by linarith) hpos.le)

/-- Under the same readings, with `Theta` and `Omega` negative at the start and `(1 + μ) usHi ≤ K`,
the vorticity amplitude stays below `K Pamp`. -/
private theorem abs_Omega_le_of_band {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {uc : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P uc) U a b x) (i : Fin m)
    {μ aLo aHi usLo usHi K : ℝ} {ell : ℝ → ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (husLo : 0 < usLo)
    (G : HitsGrowth.SlopeReadings eta P x i a b μ aLo aHi usLo usHi ell) (haLo : 0 < aLo)
    (hbc : ∀ t ∈ Ioo a b, 0 ≤ Readings.bcoef P (x t) i)
    (hΘ0 : (x a).Theta i < 0) (hΩ0 : (x a).Omega i < 0)
    (h0 : Readings.slope (x a) i / Readings.ustar eta P a (x a) i ∈ Icc (1 - μ) (1 + μ))
    (hK : (1 + μ) * usHi ≤ K) :
    ∀ t ∈ Icc a b, |(x t).Omega i| ≤ K * Readings.Pamp (x t) i := by
  have hac : ∀ t ∈ Ioo a b, 0 < Readings.acoef eta P t (x t) i :=
    fun t ht ↦ haLo.trans_le (G.acoef_lo t ht)
  have hsg := TopPairSign.pair_neg_of_solvesOn hx i hac hbc hΘ0 hΩ0
  have hΘ : ∀ t ∈ Icc a b, (x t).Theta i ≠ 0 := fun t ht ↦ (hsg t ht).1.ne
  intro t ht
  obtain ⟨hΘt, hΩt, hPt, -⟩ := hsg t ht
  have hband := SlopeSurrogate.band_of_stepG hx i hμ0 hμ1 husLo G haLo hΘ hbc h0 t ht
  have hus : Readings.ustar eta P t (x t) i ≤ usHi := G.ustar_hi t ht
  have hΩeq : |(x t).Omega i| = Readings.slope (x t) i * Readings.Pamp (x t) i := by
    unfold Readings.slope Readings.Pamp
    rw [abs_of_neg hΩt]
    field_simp [hΘt.ne]
  rw [hΩeq]
  have hu : Readings.slope (x t) i ≤ K :=
    hband.2.trans ((mul_le_mul_of_nonneg_left hus (by linarith)).trans hK)
  exact mul_le_mul_of_nonneg_right hu hPt.le

/-- Chain rule for a `C^1` reading `A(t, x)` on an open set along a differentiable curve `x`. -/
private theorem hasDerivWithinAt_reading_along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ × E → ℝ} {O : Set (ℝ × E)} (hO : IsOpen O) (hA : ContDiffOn ℝ 1 A O)
    {x : ℝ → E} {x' : E} {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x x' s t)
    (hmem : (t, x t) ∈ O) :
    HasDerivWithinAt (fun r ↦ A (r, x r)) ((fderiv ℝ A (t, x t)) ((1 : ℝ), x')) s t := by
  have hdiff : DifferentiableAt ℝ A (t, x t) :=
    hA.differentiableOn_one.differentiableAt (hO.mem_nhds hmem)
  have hγ : HasDerivWithinAt (fun r ↦ (r, x r)) ((1 : ℝ), x') s t :=
    (hasDerivWithinAt_id t s).prodMk hx
  exact hdiff.hasFDerivAt.comp_hasDerivWithinAt t hγ

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric
  AffineCore.Skeleton.StageAux.BlendRates

/-- Along a solution of the pre-steer field on `[ta, t1]`, `acoef` and `bcoef` of the newest layer
have derivatives `gA`, `gB` within `[ta, t1]`, and for `j ≥ 2` the sharp rates on `(ta, t1)` give
`|gA| ≤ kLogCoef frakS acoef` and `|gB| ≤ kLogCoef frakS bcoef` on all of `[ta, t1]`. -/
private theorem coef_derivs_along (d : Leaves.LeafData) (hst : Leaves.GenStanding d) {ta t1 : ℝ}
    {x : ℝ → StageState (d.j + 1)} (hta_lt : ta < t1)
    (hx : ODE.SolvesOn ((setupAt d.pd d.j).preField d.pd.pr d.pd.th) ((setupAt d.pd d.j).U d.pd.th)
      ta t1 x)
    (hNall : ∀ kk : Fin (d.j + 1), 0 < (setupAt d.pd d.j).P.Nlay kk)
    (hRate' : 2 ≤ d.j → (∀ s ∈ Ioo ta t1, ∃ a' : ℝ,
        HasDerivAt (fun r ↦ Readings.acoef d.pd.pr.eta (setupAt d.pd d.j).P r (x r) (Fin.last d.j))
          a' s ∧
        |a'| ≤ d.L.kLogCoef * frakSAt d.pd d.j *
          Readings.acoef d.pd.pr.eta (setupAt d.pd d.j).P s (x s) (Fin.last d.j)) ∧
      (∀ s ∈ Ioo ta t1, ∃ b' : ℝ,
        HasDerivAt (fun r ↦ Readings.bcoef (setupAt d.pd d.j).P (x r) (Fin.last d.j)) b' s ∧
        |b'| ≤ d.L.kLogCoef * frakSAt d.pd d.j *
          Readings.bcoef (setupAt d.pd d.j).P (x s) (Fin.last d.j))) :
    ∃ gA gB : ℝ → ℝ,
      (∀ s ∈ Icc ta t1, HasDerivWithinAt
        (fun r ↦ Readings.acoef d.pd.pr.eta (setupAt d.pd d.j).P r (x r) (Fin.last d.j))
        (gA s) (Icc ta t1) s) ∧
      (∀ s ∈ Icc ta t1, HasDerivWithinAt
        (fun r ↦ Readings.bcoef (setupAt d.pd d.j).P (x r) (Fin.last d.j)) (gB s) (Icc ta t1) s) ∧
      (2 ≤ d.j → ∀ s ∈ Icc ta t1, |gA s| ≤ d.L.kLogCoef * frakSAt d.pd d.j *
        Readings.acoef d.pd.pr.eta (setupAt d.pd d.j).P s (x s) (Fin.last d.j)) ∧
      (2 ≤ d.j → ∀ s ∈ Icc ta t1, |gB s| ≤ d.L.kLogCoef * frakSAt d.pd d.j *
        Readings.bcoef (setupAt d.pd d.j).P (x s) (Fin.last d.j)) := by
  have hP : d.P.Admissible := hst.hP
  set pd := d.pd
  have hO : IsOpen (Regularity.W (setupAt pd d.j).P pd.th) :=
    isOpen_univ.prod (Regularity.isOpen_Uopen hst.thNonneg)
  have hNne : ∀ i, (setupAt pd d.j).P.Nlay i ≠ 0 := fun i ↦ (hNall i).ne'
  have hηC : ContDiff ℝ ∞ pd.pr.eta := hP.eta_smooth
  have hη2C : ContDiff ℝ ∞ pd.pr.eta2 := hP.eta2_smooth
  have hAcd : ContDiffOn ℝ 1 (fun p : ℝ × StageState (d.j + 1) ↦
      Readings.acoef pd.pr.eta (setupAt pd d.j).P p.1 p.2 (Fin.last d.j)) (Regularity.W
        (setupAt pd d.j).P pd.th) :=
    (Regularity.contDiffOn_acoef hst.thNonneg hηC hNne (Fin.last d.j)).of_le
      (by exact_mod_cast le_top)
  have hBcd : ContDiffOn ℝ 1 (fun p : ℝ × StageState (d.j + 1) ↦
      Readings.bcoef (setupAt pd d.j).P p.2 (Fin.last d.j)) (Regularity.W
        (setupAt pd d.j).P pd.th) :=
    (Regularity.contDiffOn_bcoef hst.thNonneg (Fin.last d.j)).of_le (by exact_mod_cast le_top)
  have hFcd : ContDiffOn ℝ ∞ (fun p : ℝ × StageState (d.j + 1) ↦
      (setupAt pd d.j).preField pd.pr pd.th p.1 p.2)
      (Regularity.W (setupAt pd d.j).P pd.th) := by
    unfold Protocol.StageSetup.preField
    exact Regularity.contDiffOn_field _ _ hst.thNonneg hηC hη2C hNne
  have hγmem : ∀ s ∈ Icc ta t1, (s, x s) ∈ Regularity.W (setupAt pd d.j).P pd.th :=
    fun s hs ↦ Regularity.mem_W.2 (hx.mem s hs)
  have hFc : ContinuousOn (fun p : ℝ × StageState (d.j + 1) ↦
      (setupAt pd d.j).preField pd.pr pd.th p.1 p.2)
      (Icc ta t1 ×ˢ (setupAt pd d.j).U pd.th) :=
    hFcd.continuousOn.mono (Set.prod_mono (subset_univ _) le_rfl)
  have hxw : ∀ s ∈ Icc ta t1, HasDerivWithinAt x ((setupAt pd d.j).preField pd.pr pd.th s (x s))
      (Icc ta t1) s :=
    hx.hasDerivWithinAt_Icc hFc
  have hγc : ContinuousOn (fun s ↦ (s, x s)) (Icc ta t1) := continuousOn_id.prodMk hx.cont
  have hγmaps : MapsTo (fun s ↦ (s, x s)) (Icc ta t1)
      (Regularity.W (setupAt pd d.j).P pd.th) := hγmem
  have hvF := hFc.comp hγc (fun s hs ↦ Set.mk_mem_prod hs (hx.mem s hs))
  have hvc := (continuousOn_const (c := (1 : ℝ))).prodMk hvF
  set fA : ℝ → ℝ := fun s ↦
      Readings.acoef pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j) with hfA
  set fB : ℝ → ℝ := fun s ↦ Readings.bcoef (setupAt pd d.j).P (x s) (Fin.last d.j) with hfB
  set gA : ℝ → ℝ := fun s ↦ (fderiv ℝ (fun p : ℝ × StageState (d.j + 1) ↦
      Readings.acoef pd.pr.eta (setupAt pd d.j).P p.1 p.2 (Fin.last d.j)) (s, x s))
        ((1 : ℝ), (setupAt pd d.j).preField pd.pr pd.th s (x s))
  set gB : ℝ → ℝ := fun s ↦ (fderiv ℝ (fun p : ℝ × StageState (d.j + 1) ↦
      Readings.bcoef (setupAt pd d.j).P p.2 (Fin.last d.j)) (s, x s))
        ((1 : ℝ), (setupAt pd d.j).preField pd.pr pd.th s (x s))
  have hdA : ∀ s ∈ Icc ta t1, HasDerivWithinAt fA (gA s) (Icc ta t1) s :=
    fun s hs ↦ hasDerivWithinAt_reading_along hO hAcd (hxw s hs) (hγmem s hs)
  have hdB : ∀ s ∈ Icc ta t1, HasDerivWithinAt fB (gB s) (Icc ta t1) s :=
    fun s hs ↦ hasDerivWithinAt_reading_along hO hBcd (hxw s hs) (hγmem s hs)
  have hgAc : ContinuousOn gA (Icc ta t1) := by
    have h := ((hAcd.continuousOn_fderiv_of_isOpen hO le_rfl).comp hγc hγmaps).clm_apply hvc
    exact h.congr (fun s _ ↦ rfl)
  have hgBc : ContinuousOn gB (Icc ta t1) := by
    have h := ((hBcd.continuousOn_fderiv_of_isOpen hO le_rfl).comp hγc hγmaps).clm_apply hvc
    exact h.congr (fun s _ ↦ rfl)
  have hfAc : ContinuousOn fA (Icc ta t1) := fun s hs ↦ (hdA s hs).continuousWithinAt
  have hfBc : ContinuousOn fB (Icc ta t1) := fun s hs ↦ (hdB s hs).continuousWithinAt
  have hrateA : 2 ≤ d.j → ∀ s ∈ Icc ta t1, |gA s| ≤ d.L.kLogCoef * frakSAt pd d.j * fA s := by
    intro hj2
    refine ODE.le_on_Icc_of_Ioo hta_lt (continuous_abs.comp_continuousOn hgAc)
        (continuousOn_const.mul hfAc) ?_
    intro s hs
    show |gA s| ≤ _ * fA s
    obtain ⟨a', ha', hb'⟩ := (hRate' hj2).1 s hs
    have h1 : HasDerivAt fA (gA s) s :=
      (hdA s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    rw [h1.unique ha']
    exact hb'
  have hrateB : 2 ≤ d.j → ∀ s ∈ Icc ta t1, |gB s| ≤ d.L.kLogCoef * frakSAt pd d.j * fB s := by
    intro hj2
    refine ODE.le_on_Icc_of_Ioo hta_lt (continuous_abs.comp_continuousOn hgBc)
        (continuousOn_const.mul hfBc) ?_
    intro s hs
    show |gB s| ≤ _ * fB s
    obtain ⟨b', hb', hbb'⟩ := (hRate' hj2).2 s hs
    have h1 : HasDerivAt fB (gB s) s :=
      (hdB s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    rw [h1.unique hb']
    exact hbb'
  exact ⟨gA, gB, hdA, hdB, hrateA, hrateB⟩

/-- On a window where the family of kick `l` equals `x`, the family readout of the newest layer
agrees with the readings of `x`: `Theta`, `Omega`, `bcoef` and (with positive vertical components of
the covectors) `acoef`. -/
private theorem familyReadout_eq_along (d : Leaves.LeafData) {l ta t1 : ℝ}
    {x : ℝ → StageState (d.j + 1)}
    (hfx : ∀ s ∈ Icc ta t1, (setupAt d.pd d.j).family d.pd.pr d.pd.th l s = x s)
    (hwin : ∀ s ∈ Icc ta t1, Readout.tIn d.pd d.j ≤ s ∧ s ≤ Readout.tB d.pd d.j)
    (hcharts : ∀ t ∈ Icc ta t1, ∀ k : Fin (d.j + 1),
      0 < Readings.zeta (setupAt d.pd d.j).P (x t) k 1) :
    ∀ s ∈ Icc ta t1,
      (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Theta (d.j + 1) s =
          (x s).Theta (Fin.last d.j) ∧
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Omega (d.j + 1) s =
          (x s).Omega (Fin.last d.j) ∧
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).bcoef d.P d.N1 (d.j + 1) s =
          Readings.bcoef (setupAt d.pd d.j).P (x s) (Fin.last d.j) ∧
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).acoef d.P d.N1 d.k (d.j + 1) s =
          Readings.acoef d.pd.pr.eta (setupAt d.pd d.j).P s (x s) (Fin.last d.j) := by
  intro s hs
  set pd := d.pd
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k l (hwin s hs) (Fin.last d.j)
    simp only [Fin.val_last] at h
    rw [h]
    change ((setupAt pd d.j).family pd.pr pd.th l s).Theta (Fin.last d.j) = _
    rw [hfx s hs]
  · have h := Bridge.familyReadout_Omega_eq d.W d.P d.N1 d.k l (hwin s hs) (Fin.last d.j)
    simp only [Fin.val_last] at h
    rw [h]
    change ((setupAt pd d.j).family pd.pr pd.th l s).Omega (Fin.last d.j) = _
    rw [hfx s hs]
  · have h := ReadoutAlong.familyReadout_bcoef_eq d.W d.P d.N1 d.k l (hwin s hs) (Fin.last d.j)
    simp only [Fin.val_last] at h
    rw [h]
    change Readings.bcoef (setupAt pd d.j).P ((setupAt pd d.j).family pd.pr pd.th l s)
        (Fin.last d.j) =
      Readings.bcoef (setupAt pd d.j).P (x s) (Fin.last d.j)
    rw [hfx s hs]
  · have hch : ∀ i' : Fin (d.j + 1), i'.val + 1 < (Fin.last d.j).val + 1 →
        0 < (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).zeta (i'.val + 1) s 1 := by
      intro i' _
      rw [Bridge.familyReadout_zeta_eq d.W d.P d.N1 d.k l (hwin s hs) i',
        (Bridge.stage_times_eq (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).2.2.2.2.2.2]
      change 0 < Readings.zeta (setupAt pd d.j).P ((setupAt pd d.j).family pd.pr pd.th l s) i' 1
      rw [hfx s hs]
      exact hcharts s hs i'
    have h := ReadoutAlong.familyReadout_acoef_eq d.W d.P d.N1 d.k l (hwin s hs) (Fin.last d.j) hch
    simp only [Fin.val_last] at h
    rw [h]
    change Readings.acoef pd.pr.eta (setupAt pd d.j).P s ((setupAt pd d.j).family pd.pr pd.th l s)
        (Fin.last d.j) =
      Readings.acoef pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j)
    rw [hfx s hs]

/-- The tracking clause `BlendTrack` for the kick `l` from facts along the pre-steer `x` on
`[ta, t1]`: the family equals `x` up to `t1`, the coefficients are positive with the sharp rates
(`j ≥ 2`) or constant (`j = 1`), `sqrt(a b)` is within `kGamma εs` of `Γ`, the slope tracks
`sqrt(b / a)`, the top pair is negative with `|Omega| ≤ K Pamp`, and the gain holds. -/
private theorem blendTrack_of_preSteer (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    {ta t1 l : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hta_def : ta = (setupAt d.pd d.j).ta d.pd.pr d.pd.th)
    (ht1_def : t1 = (setupAt d.pd d.j).t1 d.pd.pr d.pd.th)
    (hx : ODE.SolvesOn ((setupAt d.pd d.j).preField d.pd.pr d.pd.th) ((setupAt d.pd d.j).U d.pd.th)
      ta t1 x)
    (hta_lt : ta < t1) (hbs : blendStart d.pd d.j = x ta)
    (hfam : EqOn ((setupAt d.pd d.j).family d.pd.pr d.pd.th l) x
      (Icc (setupAt d.pd d.j).tin t1))
    (hta : (setupAt d.pd d.j).tin ≤ ta) (ht1 : t1 ≤ Readout.tB d.pd d.j)
    (hS2 : d.j = 1 → ∀ t ∈ Icc ta t1,
      (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).acoef d.P d.N1 d.k (d.j + 1) t =
          (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).acoef d.P d.N1 d.k (d.j + 1) ta ∧
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).bcoef d.P d.N1 (d.j + 1) t =
          (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).bcoef d.P d.N1 (d.j + 1) ta)
    (hGain : Real.log (Readings.Pamp (x t1) (Fin.last d.j) /
        Readings.Pamp (blendStart d.pd d.j) (Fin.last d.j)) ∈
      Icc (1 - d.L.kBlendGain * d.epsS) (1 + d.L.kBlendGain * d.epsS))
    (hRate' : 2 ≤ d.j → (∀ s ∈ Ioo ta t1, ∃ a' : ℝ,
        HasDerivAt (fun r ↦ Readings.acoef d.pd.pr.eta (setupAt d.pd d.j).P r (x r) (Fin.last d.j))
          a' s ∧
        |a'| ≤ d.L.kLogCoef * frakSAt d.pd d.j *
          Readings.acoef d.pd.pr.eta (setupAt d.pd d.j).P s (x s) (Fin.last d.j)) ∧
      (∀ s ∈ Ioo ta t1, ∃ b' : ℝ,
        HasDerivAt (fun r ↦ Readings.bcoef (setupAt d.pd d.j).P (x r) (Fin.last d.j)) b' s ∧
        |b'| ≤ d.L.kLogCoef * frakSAt d.pd d.j *
          Readings.bcoef (setupAt d.pd d.j).P (x s) (Fin.last d.j)))
    (hcharts : ∀ t ∈ Icc ta t1, ∀ k : Fin (d.j + 1),
      0 < Readings.zeta (setupAt d.pd d.j).P (x t) k 1)
    (hNall : ∀ kk : Fin (d.j + 1), 0 < (setupAt d.pd d.j).P.Nlay kk)
    (hΘ : ∀ t ∈ Icc ta t1, (x t).Theta (Fin.last d.j) < 0)
    (hΩ : ∀ t ∈ Icc ta t1, (x t).Omega (Fin.last d.j) < 0)
    (Capos : ∀ s ∈ Icc ta t1,
      0 < Readings.acoef d.pd.pr.eta (setupAt d.pd d.j).P s (x s) (Fin.last d.j))
    (Cbpos : ∀ s ∈ Icc ta t1, 0 < Readings.bcoef (setupAt d.pd d.j).P (x s) (Fin.last d.j))
    (Cgam : ∀ s ∈ Icc ta t1,
      (1 - d.L.kGamma * d.epsS) * (setupAt d.pd d.j).inp.Gam ≤
        Real.sqrt (Readings.acoef d.pd.pr.eta (setupAt d.pd d.j).P s (x s) (Fin.last d.j) *
          Readings.bcoef (setupAt d.pd d.j).P (x s) (Fin.last d.j)) ∧
      Real.sqrt (Readings.acoef d.pd.pr.eta (setupAt d.pd d.j).P s (x s) (Fin.last d.j) *
          Readings.bcoef (setupAt d.pd d.j).P (x s) (Fin.last d.j)) ≤
        (1 + d.L.kGamma * d.epsS) * (setupAt d.pd d.j).inp.Gam)
    (Ctrack : ∀ t ∈ Icc ta t1, (Window.relTol (d.L.kTrack * d.epsS)).Mem
      (Readings.slope (x t) (Fin.last d.j) / Real.sqrt (Readings.bcoef (setupAt d.pd d.j).P (x t)
        (Fin.last d.j) / Readings.acoef d.pd.pr.eta (setupAt d.pd d.j).P t (x t) (Fin.last d.j))))
    (Comega : ∀ t ∈ Icc ta t1, |(x t).Omega (Fin.last d.j)| ≤
      (1 + d.L.kTopPair * d.epsS) * (setupAt d.pd d.j).inp.Nlay / sigAt d.pd (d.j - 1) *
        Readings.Pamp (x t) (Fin.last d.j))
    (t' : ℝ) :
    AffineCore.StageAnalysis.BlendTrack d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t' := by
  intro hm _ _ _ _ ht1' _
  have hj : 1 ≤ d.j := hst.one_le
  set pd := d.pd
  have eA' : (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).tA (d.j + 1) = ta := by
    rw [hta_def]; exact Bridge.readout_tA_succ d.W d.P d.N1 d.k d.j
  have e1' : (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).tOne (d.j + 1) = t1 := by
    rw [ht1_def]; exact Bridge.readout_tOne_succ d.W d.P d.N1 d.k d.j
  have ht'1 : t' ≤ t1 := by rw [← e1']; exact ht1'
  have hta01 : ta ∈ Icc ta t1 := ⟨le_rfl, hta_lt.le⟩
  obtain ⟨gA, gB, hdA, hdB, hrateA, hrateB⟩ := coef_derivs_along d hst hta_lt hx hNall hRate'
  have hfx : ∀ s ∈ Icc ta t1, (setupAt pd d.j).family pd.pr pd.th l s = x s :=
    fun s hs ↦ hfam ⟨hta.trans hs.1, hs.2⟩
  have hwin : ∀ s ∈ Icc ta t1, Readout.tIn pd d.j ≤ s ∧ s ≤ Readout.tB pd d.j :=
    fun s hs ↦ ⟨by rw [(Bridge.stage_times_eq pd d.j).1]; exact hta.trans hs.1, hs.2.trans ht1⟩
  have hF := familyReadout_eq_along d hfx hwin hcharts
  have eΘ := fun s (hs : s ∈ Icc ta t1) ↦ (hF s hs).1
  have eΩ := fun s (hs : s ∈ Icc ta t1) ↦ (hF s hs).2.1
  have eb := fun s (hs : s ∈ Icc ta t1) ↦ (hF s hs).2.2.1
  have ea := fun s (hs : s ∈ Icc ta t1) ↦ (hF s hs).2.2.2
  have eN : N d.P d.N1 (d.j + 1) = (setupAt pd d.j).inp.Nlay :=
    (ReadoutDict.inputs_Nlay d.W d.P d.N1 d.k d.j).symm
  have eσ : (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).sigma (d.j + 1 - 1) =
      sigAt pd (d.j - 1) := by
    obtain ⟨j', hj'⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by omega⟩
    rw [hj', show j' + 1 + 1 - 1 = j' + 1 from rfl, show j' + 1 - 1 = j' from rfl]
    exact Bridge.readout_sigma_succ d.W d.P d.N1 d.k j'
  have eGam : (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Gam d.P d.N1 d.k (d.j + 1) =
      (setupAt pd d.j).inp.Gam := ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j
  have eS : StageAnalysis.frakS d.P d.N1 d.k
      (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) =
      frakSAt pd d.j := by
    unfold StageAnalysis.frakS frakSAt
    by_cases h2 : d.j + 1 ≤ 2
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      obtain ⟨j', hj'⟩ : ∃ j', d.j = j' + 2 := ⟨d.j - 2, by omega⟩
      have e1 : (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).sTilt d.P d.N1 d.k
          (d.j + 1 - 1) =
          tiltScaleAt pd (d.j - 1) := by
        rw [show d.j + 1 - 1 = (j' + 1) + 1 by omega, show d.j - 1 = j' + 1 by omega]
        exact ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k (j' + 1)
      have e2 : (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).sigma (d.j + 1 - 2) =
          sigAt pd (d.j - 2) := by
        rw [show d.j + 1 - 2 = j' + 1 by omega, show d.j - 2 = j' by omega]
        exact Bridge.readout_sigma_succ d.W d.P d.N1 d.k j'
      rw [e1, e2]
  have hfrak0 : 0 ≤ frakSAt pd d.j := by
    unfold frakSAt
    split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (hst.boxFacts.scales.tilt (d.j - 1) (by omega)).le
        (hst.boxFacts.scales.sig (d.j - 2) (by omega)).le
  rw [eA']
  refine ⟨fun t ht ↦ ?_, fun _ ↦ ?_⟩
  · have ht1I : t ∈ Icc ta t1 := ⟨ht.1, ht.2.trans ht'1⟩
    have hΘt := hΘ t ht1I
    have hΩt := hΩ t ht1I
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ea t ht1I]; exact Capos t ht1I
    · rw [eb t ht1I]; exact Cbpos t ht1I
    · rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
      · have hj1' : d.j = 1 := by omega
        refine ⟨0, 0, ?_, ?_, ?_, ?_⟩
        · exact (hasDerivWithinAt_const t _ _).congr_of_mem
            (fun s hs ↦ (hS2 hj1' s ⟨hs.1, hs.2.trans ht'1⟩).1) ht
        · exact (hasDerivWithinAt_const t _ _).congr_of_mem
            (fun s hs ↦ (hS2 hj1' s ⟨hs.1, hs.2.trans ht'1⟩).2) ht
        · rw [zero_div, abs_zero, eS]; exact mul_nonneg hst.hL.kLogCoef_pos.le hfrak0
        · rw [zero_div, abs_zero, eS]; exact mul_nonneg hst.hL.kLogCoef_pos.le hfrak0
      · refine ⟨gA t, gB t, ?_, ?_, ?_, ?_⟩
        · exact ((hdA t ht1I).mono (Icc_subset_Icc_right ht'1)).congr_of_mem
            (fun s hs ↦ ea s ⟨hs.1, hs.2.trans ht'1⟩) ht
        · exact ((hdB t ht1I).mono (Icc_subset_Icc_right ht'1)).congr_of_mem
            (fun s hs ↦ eb s ⟨hs.1, hs.2.trans ht'1⟩) ht
        · rw [ea t ht1I, eS, abs_div, abs_of_pos (Capos t ht1I), div_le_iff₀ (Capos t ht1I)]
          exact hrateA hj2 t ht1I
        · rw [eb t ht1I, eS, abs_div, abs_of_pos (Cbpos t ht1I), div_le_iff₀ (Cbpos t ht1I)]
          exact hrateB hj2 t ht1I
    · rw [ea t ht1I, eb t ht1I, eGam]
      change (1 - d.L.kGamma * d.epsS) * (setupAt pd d.j).inp.Gam ≤ _ ∧
        _ ≤ (1 + d.L.kGamma * d.epsS) * (setupAt pd d.j).inp.Gam
      exact Cgam t ht1I
    · change 1 - d.L.kTrack * d.epsS ≤ _ ∧ _ ≤ 1 + d.L.kTrack * d.epsS
      unfold SkeletonReadout.slope
      rw [ea t ht1I, eb t ht1I, eΘ t ht1I, eΩ t ht1I]
      exact Ctrack t ht1I
    · rw [eΘ t ht1I]; exact hΘt
    · rw [eΩ t ht1I]; exact hΩt
    · unfold SkeletonReadout.Pamp
      rw [eΩ t ht1I, eΘ t ht1I, eσ, eN]
      have h := Comega t ht1I
      unfold Readings.Pamp at h
      calc |(x t).Omega (Fin.last d.j)|
          ≤ (1 + d.L.kTopPair * d.epsS) * (setupAt pd d.j).inp.Nlay / sigAt pd (d.j - 1) *
              -(x t).Theta (Fin.last d.j) := h
        _ = (1 + d.L.kTopPair * d.epsS) * (setupAt pd d.j).inp.Nlay * -(x t).Theta (Fin.last d.j) /
              sigAt pd (d.j - 1) := by ring
  · change 1 - d.L.kBlendGain * d.epsS ≤ _ ∧ _ ≤ 1 + d.L.kBlendGain * d.epsS
    unfold SkeletonReadout.Pamp
    rw [e1', eΘ t1 ⟨hta_lt.le, le_rfl⟩, eΘ ta hta01, ← hbs]
    exact hGain

/-- The blend readings in standing: if the pre-steer solves the pre-steer field on `[ta, t1]` from
the blend start and stays in the recovered blend boxes, the blend start is in the recovered growth
boxes and the track letters hold, then along the pre-steer the windows `BlendWindows` and the slope
readings `SlopeReadings` of the newest layer hold, the covectors keep positive vertical components,
every layer count is positive and the floor `acoefLoBlend` is positive. -/
private theorem blendReadings_of_recovered (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    (hsol : ODE.SolvesOn ((setupAt d.pd d.j).preField d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).U d.pd.th)
      ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th))
    (hpre0 : (setupAt d.pd d.j).preSteer d.pd.pr d.pd.th ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) =
      blendStart d.pd d.j)
    (hpre : ∀ t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
      (blendBoxes d.cB d.pd d.j).InRecovered ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th t))
    (hGs : (BoxesGrowth.growthBoxes d.cG.box (setupAt d.pd d.j).P
        (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j)).InRecovered (blendStart d.pd d.j))
    (hta : (setupAt d.pd d.j).tin ≤ (setupAt d.pd d.j).ta d.pd.pr d.pd.th)
    (hTL : Leaves.TrackLetters d.P d.cG d.cB d.L d.epsS d.pd d.j) :
    BlendReadings.BlendWindows d.cG d.cB d.pd d.j
        (RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th)
        ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th) ∧
      HitsGrowth.SlopeReadings d.pd.pr.eta (setupAt d.pd d.j).P
        ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th) (Fin.last d.j)
        ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th)
        (d.L.kLogCoef * d.epsS) (RecoverBPampBoxes.acoefLoBlend d.cG d.cB d.pd d.j)
        (RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j)
        (BlendReadings.usLoBlend d.cG d.cB d.pd d.j
          (RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j))
        (BlendReadings.usHiBlend d.cG d.cB d.pd d.j)
        (BlendReadings.ellB d.pd d.j ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th)) ∧
      (∀ t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
        ∀ k : Fin (d.j + 1), 0 < Readings.zeta (setupAt d.pd d.j).P
          ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th t) k 1) ∧
      (∀ kk : Fin (d.j + 1), 0 < (setupAt d.pd d.j).P.Nlay kk) ∧
      0 < RecoverBPampBoxes.acoefLoBlend d.cG d.cB d.pd d.j := by
  have hj : 1 ≤ d.j := hst.one_le
  have hP : d.P.Admissible := hst.hP
  set pd := d.pd
  set ta : ℝ := (setupAt pd d.j).ta pd.pr pd.th with hta_def
  set t1 : ℝ := (setupAt pd d.j).t1 pd.pr pd.th with ht1_def
  set x : ℝ → StageState (d.j + 1) := (setupAt pd d.j).preSteer pd.pr pd.th
  have hthz : 0 ≤ pd.th.z2Lo := hst.thNonneg.z2
  have hthl : 0 ≤ pd.th.lenLo := hst.thNonneg.len
  have hthd : 0 ≤ pd.th.detLo := hst.thNonneg.det
  have hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1 :=
    fun τ ↦ RecoverGParentCore.eta_mem_unit hP τ
  have hsig : ∀ kk : Fin (d.j + 1), kk.val + 1 ≤ d.j → 0 < sigAt pd kk := fun kk hkk ↦
    hst.boxFacts.scales.sig kk.val hkk
  set mu : ℝ := d.L.kLogCoef * d.epsS
  have hmu0 : 0 < mu := hst.hitsGap.mu_pos
  obtain ⟨hL_aOld, hL_phiLo, hL_phiHi, hL_bLo, -, -, -, hL_budget⟩ := hTL
  have hGam : 0 < (setupAt pd d.j).inp.Gam := by
    have h : 0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos
    rw [ReadoutDict.readout_Gam_succ] at h
    exact h
  have ht1_eq : t1 = ta + 1 / (setupAt pd d.j).inp.Gam := by rfl
  have hta_lt : ta < t1 := by rw [ht1_eq]; linarith [one_div_pos.2 hGam]
  have hta01 : ta ∈ Icc ta t1 := ⟨le_rfl, hta_lt.le⟩
  have hx : ODE.SolvesOn ((setupAt pd d.j).preField pd.pr pd.th) ((setupAt pd d.j).U pd.th)
      ta t1 x := hsol
  have hbs : blendStart pd d.j = x ta := hpre0.symm
  have hwf := BoxesGenericWF.blendBoxes_wellFormed d.cB pd d.j hj hst.thNonneg hst.boxFacts.insideB
    hst.boxFacts.strictB hst.boxFacts.scales
  have hA : ∀ s ∈ Icc ta t1, (blendBoxes d.cB pd d.j).InAssumed (x s) := by
    intro s hs i
    have hR := hpre s hs
    exact ⟨(hwf.lo_strict i).le.trans (hR.2 i).1, (hR.2 i).2.trans (hwf.hi_strict i).le⟩
  have hNP : (setupAt pd d.j).P.Nlay (Fin.last d.j) = (setupAt pd d.j).inp.Nlay := by
    have h1 := ReadoutDict.stageOut_P_Nlay_eq' d.W d.P d.N1 d.k d.j d.j (by omega)
    rw [(Bridge.stage_times_eq (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).2.2.2.2.2.2,
      ← ReadoutDict.inputs_Nlay d.W d.P d.N1 d.k d.j] at h1
    exact h1
  have hNinp : 0 < (setupAt pd d.j).inp.Nlay := by rw [← hNP]; exact hst.growthFacts.nlay_pos
  have hs0' : 0 ≤ tiltScaleAt pd d.j := (hst.boxFacts.scales.tilt d.j le_rfl).le
  have hnum : 0 < (1 - d.cB.carried.aPrevTolA) * sigAt pd (d.j - 1) ^ 2 *
      Real.sin ((d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * tiltScaleAt pd d.j) -
      |(setupAt pd d.j).P.A0| - RecoverBPampBoxes.oldMassB d.cB pd d.j := hst.initBS.rb_num_pos
  have hL : BlendReadings.TrackLetters d.cG d.cB pd d.j :=
    { aPrev_le_one := hst.initBS.rb_aPrevTolA_le_one
      chiHi_pos := hst.hitsGap.chiHiR_pos
      chiLo_pos := hst.initBS.s_chiLo_pos
      ang_lo := hst.initBS.rb_angle_nonneg
      ang_hi := hst.initBS.rb_angle_le
      num_nonneg := hnum.le
      aLo_pos := by
        unfold RecoverBPampBoxes.acoefLoBlend
        exact div_pos hnum (mul_pos hNinp (mul_pos hst.hitsGap.chiHiR_pos (Real.exp_pos _)))
      phiLo_nonneg := hL_phiLo.le
      phiHi_le := hL_phiHi.le
      Nlay_pos := hNinp
      Nlay_eq := hNP
      scale_nonneg := hs0' }
  have hUta : blendStart pd d.j ∈ StageField.Uopen pd.th (setupAt pd d.j).P := by
    rw [hbs]; exact hx.mem ta hta01
  have hcb : SteerCharts.BlendChartBudgetA d.cB pd d.j :=
    ChartBudgetsOfStanding.blendChartBudgetA_of_standing _ hst
  have hWp : ∀ s ∈ Icc ta t1, |(x s).Omega (prevIdx d.j)| ≤ d.cB.omPrevR * sigAt pd (d.j - 1) := by
    intro s hs
    have h3 := SteerCharts.bound_of_inRecovered_blend (hpre s hs) (spec_OmegaPrevB_mem d.cB pd d.j)
    simp only [specOmegaPrevB] at h3
    exact abs_le.2 ⟨by linarith [h3.1], h3.2⟩
  have hΦP : ∀ s ∈ Icc ta t1, |tiltIdx (setupAt pd d.j).P (x s) (prevIdx d.j)| ≤
      d.cB.phiPrevR * tiltScaleAt pd d.j := fun s hs ↦
    abs_le.2 (SteerCharts.bound_of_inRecovered_blend (hpre s hs) (spec_phiPrevB_mem d.cB pd d.j))
  have hta_mem : (setupAt pd d.j).tin ≤ ta := hta
  have hw : ∀ s ∈ Icc ta t1, Readings.ramp pd.pr.eta (setupAt pd d.j).P s (prevIdx d.j) = 1 :=
    fun s hs ↦ RecoverGParent.ramp_prev_eq_one_of d hst (hta_mem.trans hs.1)
  have hxF : ODE.SolvesOn ((setupAt pd d.j).preField pd.pr pd.th)
      ((setupAt pd d.j).U pd.th) ta t1 x := hx
  rw [RecoverBLeaves.preField_eq_fieldWith] at hxF
  have hch0 : ∀ kk : Fin (d.j + 1), 0 < Readings.zeta (setupAt pd d.j).P (x ta) kk 1 := by
    intro kk
    rw [← hbs]
    exact HitsFromBoxes.zeta2_pos_of_confining
        ((BoxesGrowth.inRecovered_iff d.cG.box (setupAt pd d.j).P
      (BoxesGrowth.Frozen.ofStage d.cG.cap pd d.j) _).1 hGs).1 kk
  have hcharts := SteerCharts.charts_persist_blend_assumed hcb hthl hthd hxF hA hch0
  have hNall : ∀ kk : Fin (d.j + 1), 0 < (setupAt pd d.j).P.Nlay kk := by
    intro kk
    rw [show (setupAt pd d.j).P.Nlay kk = N d.P d.N1 (kk.val + 1) from
      ReadoutAlong.stageSetup_P_Nlay d.W d.P d.N1 d.k d.j kk]
    exact AffineCore.Construction.Cascade.OrderChoice.N_pos d.P
        (zero_lt_one.trans hst.hN1) _ (by omega)
  set aHi := RecoverBPampBoxes.acoefHiBlend d.cG d.cB pd d.j
  have hacHi : ∀ s ∈ Icc ta t1,
      Readings.acoef pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j) ≤ aHi :=
    fun s hs ↦ RecoverBPampBoxes.acoef_top_le_blend d.cG d.cB pd d.j hj s (x s) hthz
      hthl (hx.mem s hs)
      hη hL.Nlay_pos hL.Nlay_eq hL.chiLo_pos hL.ang_lo hL.ang_hi hsig hGs (hA s hs)
  have hWin := BlendReadings.blendWindows_of_assumed hP d.W d.N1 d.k d.cG d.cB d.j hj hL hx
      hbs.symm hGs hA hw hsig
    hΦP hacHi
  have haLo : 0 < RecoverBPampBoxes.acoefLoBlend d.cG d.cB pd d.j := hL.aLo_pos
  have haHi0 : 0 < aHi := haLo.trans_le ((hWin.acoef_lo ta hta01).trans (hWin.acoef_hi ta hta01))
  have husLo : 0 < BlendReadings.usLoBlend d.cG d.cB pd d.j aHi := by
    unfold BlendReadings.usLoBlend; exact Real.sqrt_pos.2 (div_pos hL_bLo haHi0)
  have hra := BlendAcoefRate.acoef_logRate_blend_sharp hP d.cG d.cB d.j hj hthl hthz hthd hL
    hst.initBS.b1_aPrevTolA_lt_one hL_aOld hsig hcb.vthOldLo_nonneg hcb.scale_nonneg hxF hA hcharts
    (fun s hs ↦ hw s (Ioo_subset_Icc_self hs)) hUta hGs hNall hWp
  set s0 := Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB pd d.j) with hs0def
  have hphiHi2 : BlendReadings.phiTopHiBlend d.cG d.cB pd d.j ≤ Real.pi / 2 := hL_phiHi.le
  have hwin0 := BlendReadings.tiltTop_window_blend d.cG d.cB pd d.j hj (x ta) hGs
      (hA ta hta01) (hΦP ta hta01)
  have hphiLo_lt : BlendReadings.phiTopLoBlend d.cG d.cB pd d.j < Real.pi := by linarith
  have hs0 : 0 < s0 := by rw [hs0def]; exact Real.sin_pos_of_pos_of_lt_pi hL_phiLo hphiLo_lt
  have hsin : ∀ s ∈ Ioo ta t1, s0 ≤
      Real.sin (BoxesGrowth.tiltChart (setupAt pd d.j).P (x s) (Fin.last d.j)) := by
    intro s hs
    obtain ⟨hlo, hhi⟩ := BlendReadings.tiltTop_window_blend d.cG d.cB pd d.j hj (x s) hGs
      (hA s (Ioo_subset_Icc_self hs)) (hΦP s (Ioo_subset_Icc_self hs))
    rw [hs0def]
    change Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB pd d.j) ≤
      Real.sin (tiltIdx (setupAt pd d.j).P (x s) (Fin.last d.j))
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hL_phiLo])
        (hhi.trans hphiHi2) hlo
  have hcT : 0 < Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB pd d.j) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hL.phiLo_nonneg, hwin0.1, hwin0.2], hL_phiHi⟩
  have hΦPlt : d.cB.phiPrevA * tiltScaleAt pd d.j < Real.pi / 2 := by
    have h := hcb.tilt_lt (prevIdx d.j) le_rfl
    have h0 : BlendRates.oldTiltSumB d.cB pd d.j (prevIdx d.j) = 0 := by
      unfold BlendRates.oldTiltSumB
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
    rw [h0, add_zero] at h; exact h
  have hΦRlt : d.cB.phiPrevR * tiltScaleAt pd d.j < Real.pi / 2 := by
    have hRA : d.cB.phiPrevR < d.cB.phiPrevA := hst.boxFacts.strictB.phiPrev
    have := mul_le_mul_of_nonneg_right hRA.le hs0'
    linarith
  have hΦR0 : 0 ≤ d.cB.phiPrevR * tiltScaleAt pd d.j := (abs_nonneg _).trans (hΦP ta hta01)
  have hcP : 0 < Real.cos (d.cB.phiPrevR * tiltScaleAt pd d.j) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΦRlt⟩
  have hΔ : ∀ s ∈ Ioo ta t1,
      |Readings.feedbackIdx pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j) -
        Readings.feedbackIdx pd.pr.eta (setupAt pd d.j).P s (x s) (prevIdx d.j)| ≤
        BlendReadings.feedbackDiffCap d.cG d.cB pd d.j := by
    intro s hs
    have hsI := Ioo_subset_Icc_self hs
    exact BlendReadings.abs_feedbackDiff_le_cap d.cG d.cB pd d.j hj s (x s) (hcharts s hsI)
      (fun kk ↦ by unfold Readings.ramp; exact RecoverGParentCore.eta_mem_unit hP _) (hA s hsI) hGs
      hcb.vthOldLo_nonneg hcb.scale_nonneg hsig (hWp s hsI) (hΦP s hsI) hcT
        hL.phiLo_nonneg hphiHi2 hcP
      (by linarith [hΦRlt, Real.pi_pos])
  have hNtop : 0 < (setupAt pd d.j).P.Nlay (Fin.last d.j) := hNall _
  have G := BlendReadings.blendReadings_of_windows hP d.W d.N1 d.k d.cG d.cB d.j hj hWin hx
      haLo hL_bLo hNtop
    hra hs0 hsin hΔ hmu0.le hL_budget
  exact ⟨hWin, G, hcharts, hNall, haLo⟩

/-- In standing, at a blend start in the recovered growth and blend boxes with the amplitude on
target, `Theta` and `Omega` of the newest layer are negative. -/
private theorem theta_omega_neg_at_blendStart (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    (hGs : (BoxesGrowth.growthBoxes d.cG.box (setupAt d.pd d.j).P
        (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j)).InRecovered (blendStart d.pd d.j))
    (hhit : Readings.Pamp (blendStart d.pd d.j) (Fin.last d.j) = (setupAt d.pd d.j).inp.target)
    (hR : (blendBoxes d.cB d.pd d.j).InRecovered (blendStart d.pd d.j))
    (hL_seed : seedAmpAt d.pd d.j ≤ d.cB.pTopLoA * (setupAt d.pd d.j).inp.target) :
    (blendStart d.pd d.j).Theta (Fin.last d.j) < 0 ∧
      (blendStart d.pd d.j).Omega (Fin.last d.j) < 0 := by
  have hwf := BoxesGenericWF.blendBoxes_wellFormed d.cB d.pd d.j hst.one_le hst.thNonneg
    hst.boxFacts.insideB hst.boxFacts.strictB hst.boxFacts.scales
  have hA : (blendBoxes d.cB d.pd d.j).InAssumed (blendStart d.pd d.j) := fun i ↦
    ⟨(hwf.lo_strict i).le.trans (hR.2 i).1, (hR.2 i).2.trans (hwf.hi_strict i).le⟩
  have htarget : 0 < (setupAt d.pd d.j).inp.target := hst.initBS.b_target_pos
  have hPfloor : seedAmpAt d.pd d.j ≤ Readings.Pamp (blendStart d.pd d.j) (Fin.last d.j) := by
    have hb := bound_of_inAssumed_blend hA (spec_PampTopB_mem d.cB d.pd d.j)
    simp only [specPampTopB] at hb
    exact hL_seed.trans ((le_div_iff₀ htarget).1 hb.1)
  have hΘ0 : (blendStart d.pd d.j).Theta (Fin.last d.j) < 0 := by
    have : 0 < Readings.Pamp (blendStart d.pd d.j) (Fin.last d.j) := by rw [hhit]; exact htarget
    unfold Readings.Pamp at this; linarith
  have hslope0 : 0 < Readings.slope (blendStart d.pd d.j) (Fin.last d.j) :=
    RecoverBPampBoxes.slope_blendStart_pos d.cG d.pd d.j hst.hitsGap.rLoR_pos
      hst.boxFacts.scales.ustar_pos hst.boxFacts.scales.seedAmp_pos hhit (hPfloor.trans_eq hhit) hGs
  unfold Readings.slope at hslope0
  exact ⟨hΘ0, ((div_pos_iff.1 hslope0).resolve_left fun h ↦ lt_asymm hΘ0 h.2).1⟩

/-- The tracking clause `BlendTrack` of step B for every kick in `[0, lamMax]` and every `t'`, in
standing, when the pre-steer solves the pre-steer field from the blend start in the recovered blend
boxes, the blend start is in the recovered growth boxes on target with the slope near `ustar`, the
family equals the pre-steer up to `t1`, and the track letters, `Letters` and `RateSharp` hold. -/
theorem blendTrack_of_recovered (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    (hsol : ODE.SolvesOn ((setupAt d.pd d.j).preField d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).U d.pd.th)
      ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th))
    (hpre0 : (setupAt d.pd d.j).preSteer d.pd.pr d.pd.th ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) =
      blendStart d.pd d.j)
    (hpre : ∀ t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
      (blendBoxes d.cB d.pd d.j).InRecovered ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th t))
    (hGs : (BoxesGrowth.growthBoxes d.cG.box (setupAt d.pd d.j).P
        (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j)).InRecovered (blendStart d.pd d.j))
    (hhit : Readings.Pamp (blendStart d.pd d.j) (Fin.last d.j) = (setupAt d.pd d.j).inp.target)
    (hSB : Readings.slope (blendStart d.pd d.j) (Fin.last d.j) /
        Readings.ustar d.pd.pr.eta (setupAt d.pd d.j).P ((setupAt d.pd d.j).ta d.pd.pr d.pd.th)
          (blendStart d.pd d.j) (Fin.last d.j) ∈
      Icc (1 - d.L.kLogCoef * d.epsS) (1 + d.L.kLogCoef * d.epsS))
    (hfam : ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
      EqOn ((setupAt d.pd d.j).family d.pd.pr d.pd.th l)
        ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th)
        (Icc (setupAt d.pd d.j).tin ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th)))
    (hta : (setupAt d.pd d.j).tin ≤ (setupAt d.pd d.j).ta d.pd.pr d.pd.th)
    (ht1 : (setupAt d.pd d.j).t1 d.pd.pr d.pd.th ≤ Readout.tB d.pd d.j)
    (hS2 : d.j = 1 → ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
      ∀ t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).acoef d.P d.N1 d.k (d.j + 1) t =
            (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).acoef d.P d.N1 d.k (d.j + 1)
              ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ∧
          (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).bcoef d.P d.N1 (d.j + 1) t =
            (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).bcoef d.P d.N1 (d.j + 1)
              ((setupAt d.pd d.j).ta d.pd.pr d.pd.th))
    (hGain : Real.log (Readings.Pamp ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th
          ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th)) (Fin.last d.j) /
        Readings.Pamp (blendStart d.pd d.j) (Fin.last d.j)) ∈
      Icc (1 - d.L.kBlendGain * d.epsS) (1 + d.L.kBlendGain * d.epsS))
    (hTL : Leaves.TrackLetters d.P d.cG d.cB d.L d.epsS d.pd d.j)
    (hXL : Letters d) (hRate : RateSharp d) :
    ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      AffineCore.StageAnalysis.BlendTrack d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t' := by
  intro l hl t'
  have hRate' := hRate hsol hpre0 hpre hGs hhit hSB hTL hXL
  obtain ⟨hWin, G, hcharts, hNall, haLo⟩ :=
    blendReadings_of_recovered d hst hsol hpre0 hpre hGs hta hTL
  have hj : 1 ≤ d.j := hst.one_le
  have hεs : 0 < d.epsS := hst.hεs
  set pd := d.pd
  set ta : ℝ := (setupAt pd d.j).ta pd.pr pd.th with hta_def
  set t1 : ℝ := (setupAt pd d.j).t1 pd.pr pd.th with ht1_def
  set x : ℝ → StageState (d.j + 1) := (setupAt pd d.j).preSteer pd.pr pd.th
  set mu : ℝ := d.L.kLogCoef * d.epsS
  have hmu0 : 0 < mu := hst.hitsGap.mu_pos
  have hmu1 : mu < 1 := hst.hitsGap.mu_lt_one
  obtain ⟨-, -, -, hL_bLo, hL_seed, -, -, -⟩ := hTL
  have hGam : 0 < (setupAt pd d.j).inp.Gam := by
    have h : 0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos
    rw [ReadoutDict.readout_Gam_succ] at h
    exact h
  have ht1_eq : t1 = ta + 1 / (setupAt pd d.j).inp.Gam := by rfl
  have hta_lt : ta < t1 := by rw [ht1_eq]; linarith [one_div_pos.2 hGam]
  have hta01 : ta ∈ Icc ta t1 := ⟨le_rfl, hta_lt.le⟩
  have hx : ODE.SolvesOn ((setupAt pd d.j).preField pd.pr pd.th) ((setupAt pd d.j).U pd.th)
      ta t1 x := hsol
  have hbs : blendStart pd d.j = x ta := hpre0.symm
  have hxF : ODE.SolvesOn ((setupAt pd d.j).preField pd.pr pd.th)
      ((setupAt pd d.j).U pd.th) ta t1 x := hx
  rw [RecoverBLeaves.preField_eq_fieldWith] at hxF
  set aHi := RecoverBPampBoxes.acoefHiBlend d.cG d.cB pd d.j
  have haHi0 : 0 < aHi := haLo.trans_le ((hWin.acoef_lo ta hta01).trans (hWin.acoef_hi ta hta01))
  have husLo : 0 < BlendReadings.usLoBlend d.cG d.cB pd d.j aHi := by
    unfold BlendReadings.usLoBlend; exact Real.sqrt_pos.2 (div_pos hL_bLo haHi0)
  have hbc : ∀ s ∈ Ioo ta t1, 0 ≤ Readings.bcoef (setupAt pd d.j).P (x s) (Fin.last d.j) :=
    fun s hs ↦ (hL_bLo.le).trans (hWin.bcoef_lo s (Ioo_subset_Icc_self hs))
  obtain ⟨hΘ0, hΩ0⟩ := theta_omega_neg_at_blendStart d hst hGs hhit
    (by rw [hbs]; exact hpre ta hta01) hL_seed
  rw [hbs] at hΘ0 hΩ0
  have h0 : Readings.slope (x ta) (Fin.last d.j) /
      Readings.ustar pd.pr.eta (setupAt pd d.j).P ta (x ta) (Fin.last d.j) ∈
        Icc (1 - mu) (1 + mu) := by
    grind
  have hac : ∀ s ∈ Ioo ta t1, 0 <
      Readings.acoef pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j) :=
    fun s hs ↦ haLo.trans_le (G.acoef_lo s hs)
  have hsg := TopPairSign.pair_neg_of_solvesOn hxF (Fin.last d.j) hac hbc hΘ0 hΩ0
  have hΘne : ∀ s ∈ Icc ta t1, (x s).Theta (Fin.last d.j) ≠ 0 := fun s hs ↦ (hsg s hs).1.ne
  have hmuT : mu ≤ d.L.kTrack * d.epsS :=
    mul_le_mul_of_nonneg_right hst.hDom.kLogCoef_le_kTrack hεs.le
  have Ctrack := track_window_of_band hxF (Fin.last d.j) hmu0 hmu1 husLo G haLo hΘne hbc h0 hmuT
  have Comega := abs_Omega_le_of_band hxF (Fin.last d.j) hmu0 hmu1 husLo G haLo hbc hΘ0
      hΩ0 h0 hXL.topPair
  have Capos : ∀ s ∈ Icc ta t1, 0 <
      Readings.acoef pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j) :=
    fun s hs ↦ haLo.trans_le (hWin.acoef_lo s hs)
  have Cbpos : ∀ s ∈ Icc ta t1, 0 < Readings.bcoef (setupAt pd d.j).P (x s) (Fin.last d.j) :=
    fun s hs ↦ hL_bLo.trans_le (hWin.bcoef_lo s hs)
  have Cgam : ∀ s ∈ Icc ta t1,
      (1 - d.L.kGamma * d.epsS) * (setupAt pd d.j).inp.Gam ≤
        Real.sqrt (Readings.acoef pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j) *
          Readings.bcoef (setupAt pd d.j).P (x s) (Fin.last d.j)) ∧
      Real.sqrt (Readings.acoef pd.pr.eta (setupAt pd d.j).P s (x s) (Fin.last d.j) *
          Readings.bcoef (setupAt pd d.j).P (x s) (Fin.last d.j)) ≤
        (1 + d.L.kGamma * d.epsS) * (setupAt pd d.j).inp.Gam := by
    intro s hs
    constructor
    · refine hXL.gam_lo.trans (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul (hWin.acoef_lo s hs) (hWin.bcoef_lo s hs) hL_bLo.le (Capos s hs).le
    · refine (Real.sqrt_le_sqrt ?_).trans hXL.gam_hi
      exact mul_le_mul (hWin.acoef_hi s hs) (hWin.bcoef_hi s hs) (Cbpos s hs).le haHi0.le
  exact blendTrack_of_preSteer d hst rfl rfl hx hta_lt hbs (hfam l hl) hta ht1
    (fun h ↦ hS2 h l hl) hGain hRate' hcharts hNall (fun t ht ↦ (hsg t ht).1)
    (fun t ht ↦ (hsg t ht).2.1) Capos Cbpos Cgam Ctrack Comega t'

end AffineCore.Skeleton.StageAux.BlendTrackReadback

end
