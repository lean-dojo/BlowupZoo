/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit

public import BoussinesqBlowup.Layer.Regularity.RecipeReg
import BoussinesqBlowup.Analysis.Family
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Tactic.Basify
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
import Mathlib.Topology.Sheaves.Init

/-!
# Regularity of the temperature error passed on by a piece

The hypotheses on the first `j` pieces are bundled in `LevelsPkg`, `LevelsBand`, `LevelsSize` and
`LevelsDiff`, with the monotonicity and harmonic-sum lemmas `reg_aux_*` used throughout. For each
term of `FtTh` (the quadratic, Taylor, frozen-wave and transport errors) and for their sum there
are four lemmas: `_pkg` keeps the packaging with the transported seed support, `_band` bounds the
number of harmonics by `2 Lmax`, `_size` bounds the term in `C^n` by pieces bounded in
`C^{n + 2M + 1}`, and `_lip` makes it Lipschitz in the data and the pieces. The quadratic vorticity
error `FtOm_quad` gets its packaging, band and size lemmas here as well.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open Layer

/-- The pieces `Z 0, ..., Z j` are packaged on `I` with supports `K`, temperature and vorticity. -/
structure LevelsPkg (I : Set ℝ) (K : ℝ → Set R2) (Z : ℕ → Pres2) (j : ℕ) : Prop where
  /-- The temperature parts are packaged. -/
  th : ∀ i : ℕ, i ≤ j → PresPkg I K (Z i).th
  /-- The vorticity parts are packaged. -/
  om : ∀ i : ℕ, i ≤ j → PresPkg I K (Z i).om

/-- The pieces `Z 0, ..., Z j` have at most `Lmax` harmonics, temperature and vorticity. -/
structure LevelsBand (Lmax : ℕ) (Z : ℕ → Pres2) (j : ℕ) : Prop where
  /-- The temperature parts have top index at most `Lmax`. -/
  th : ∀ i : ℕ, i ≤ j → (Z i).th.L ≤ Lmax
  /-- The vorticity parts have top index at most `Lmax`. -/
  om : ∀ i : ℕ, i ≤ j → (Z i).om.L ≤ Lmax

/-- The pieces `Z 0, ..., Z j` have size at most `β` in `C^n` on `I`. -/
structure LevelsSize (I : Set ℝ) (n : ℕ) (β : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Prop where
  /-- The temperature parts have size at most `β`. -/
  th : ∀ i : ℕ, i ≤ j → PresSize I n β (Z i).th
  /-- The vorticity parts have size at most `β`. -/
  om : ∀ i : ℕ, i ≤ j → PresSize I n β (Z i).om

/-- The pieces of two families differ by at most `βd` in `C^n` on `I`, up to index `j`. -/
structure LevelsDiff (I : Set ℝ) (n : ℕ) (βd : ℝ) (Z₁ Z₂ : ℕ → Pres2) (j : ℕ) : Prop where
  /-- The temperature parts differ by at most `βd`. -/
  th : ∀ i : ℕ, i ≤ j → PresDiff I n βd (Z₁ i).th (Z₂ i).th
  /-- The vorticity parts differ by at most `βd`. -/
  om : ∀ i : ℕ, i ≤ j → PresDiff I n βd (Z₁ i).om (Z₂ i).om

/-- A size bound `β` gives any larger size bound. -/
theorem reg_aux_presSize_le {I : Set ℝ} {n : ℕ} {β β' : ℝ} {P : Analysis.Pres}
    (h : PresSize I n β P)
    (hle : β ≤ β') : PresSize I n β' P :=
  fun l q s hs ↦ (h l q s hs).trans (ENNReal.ofReal_le_ofReal hle)

/-- A difference bound `β` gives any larger difference bound. -/
theorem reg_aux_presDiff_le {I : Set ℝ} {n : ℕ} {β β' : ℝ} {P Q : Analysis.Pres}
    (h : PresDiff I n β P Q)
    (hle : β ≤ β') : PresDiff I n β' P Q :=
  ⟨h.1, fun l q s hs ↦ (h.2 l q s hs).trans (ENNReal.ofReal_le_ofReal hle)⟩

/-- A size bound in `C^{n'}` is a size bound in `C^n` for `n ≤ n'`. -/
theorem reg_aux_presSize_order {I : Set ℝ} {n n' : ℕ} (hn : n ≤ n') {β : ℝ} {P : Analysis.Pres}
    (h : PresSize I n' β P) : PresSize I n β P := by
  intro l q s hs
  have := h l q s hs
  rw [← Analysis.cnormOn_univ] at this ⊢
  exact (cnormOn_mono_order hn _).trans this

/-- `LevelsSize` in `C^{n'}` gives `LevelsSize` in `C^n` for `n ≤ n'`. -/
theorem reg_aux_levelsSize_order {I : Set ℝ} {n n' : ℕ} (hn : n ≤ n') {β : ℝ}
    {Z : ℕ → Pres2} {j : ℕ}
    (h : LevelsSize I n' β Z j) : LevelsSize I n β Z j :=
  ⟨fun i hi ↦ reg_aux_presSize_order hn (h.th i hi), fun i hi ↦
    reg_aux_presSize_order hn (h.om i hi)⟩

/-- `LevelsPkg` on `[B₁.tIn, τ]` is `LevelsPkg` on `[B₂.tIn, τ]` when the two start times are equal.
-/
theorem reg_aux_levelsPkg_era {p : LayerParams} {Pr : Profiles} {B₁ B₂ : Background}
    {D₂ : KinData p.M} {τ : ℝ}
    (htIn : B₁.tIn = B₂.tIn) {Z : ℕ → Pres2} {j : ℕ}
    (h : LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) Z j) :
    LevelsPkg (Icc B₂.tIn τ) (Raw.seedSupp Pr p B₂ D₂) Z j := by grind

/-- `PresPkg` on `[B₂.tIn, τ]` is `PresPkg` on `[B₁.tIn, τ]` when the two start times are equal. -/
theorem reg_aux_presPkg_era {B₁ B₂ : Background} {τ : ℝ} (htIn : B₁.tIn = B₂.tIn) {K : ℝ → Set R2}
    {P : Analysis.Pres} (h : PresPkg (Icc B₂.tIn τ) K P) : PresPkg (Icc B₁.tIn τ) K P := by grind

/-- Two families with `LevelsDiff` have the same top indices, so `LevelsBand` passes from one to the
other. -/
theorem reg_aux_levelsBand_of_diff {I : Set ℝ} {n : ℕ} {βd : ℝ} {Lmax : ℕ}
    {Z₁ Z₂ : ℕ → Pres2} {j : ℕ}
    (hB : LevelsBand Lmax Z₁ j) (hD : LevelsDiff I n βd Z₁ Z₂ j) : LevelsBand Lmax Z₂ j :=
  ⟨fun i hi ↦ (hD.th i hi).1 ▸ hB.th i hi, fun i hi ↦ (hD.om i hi).1 ▸ hB.om i hi⟩

/-- A size bound from bounds on each harmonic: if harmonic `l ≤ Lb` is bounded by `C l` and the top
index is at most `Lb`, the presentation has size `∑ C l`. -/
theorem reg_aux_presSize_of_bands {I : Set ℝ} {K : ℝ → Set R2} {n Lb : ℕ} {P : Analysis.Pres}
    (hP : PresPkg I K P)
    (hL : P.L ≤ Lb) (C : ℕ → ℝ) (hC0 : ∀ l, 0 ≤ C l)
    (hb : ∀ l : ℕ, l ≤ Lb → ∀ (q : Fin 2), ∀ s ∈ I, Analysis.cnorm n (P.g l q s) ≤
      ENNReal.ofReal (C l)) :
    PresSize I n (∑ l ∈ Finset.range (Lb + 1), C l) P := by
  intro l q s hs
  by_cases hl : l ≤ Lb
  · exact (hb l hl q s hs).trans (ENNReal.ofReal_le_ofReal
      (Finset.single_le_sum (fun l _ ↦ hC0 l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))))
  · push Not at hl
    have e : P.g l q s = fun _ ↦ 0 := funext (hP.clean l (lt_of_le_of_lt hL hl) q s hs)
    rw [e]
    exact (reg_zero I K n (∑ l ∈ Finset.range (Lb + 1), C l)).2.1 0 0 s hs

/-- A difference bound from bounds on each harmonic, summed over `l ≤ Lb`. -/
theorem reg_aux_presDiff_of_bands {I : Set ℝ} {K₁ K₂ : ℝ → Set R2} {n Lb : ℕ}
    {P₁ P₂ : Analysis.Pres}
    (h₁ : PresPkg I K₁ P₁) (h₂ : PresPkg I K₂ P₂) (hL : P₁.L = P₂.L) (hLb : P₁.L ≤ Lb) (C : ℕ → ℝ)
    (hC0 : ∀ l, 0 ≤ C l)
    (hb : ∀ l : ℕ, l ≤ Lb → ∀ (q : Fin 2), ∀ s ∈ I,
      Analysis.cnorm n (fun x ↦ P₁.g l q s x - P₂.g l q s x) ≤ ENNReal.ofReal (C l)) :
    PresDiff I n (∑ l ∈ Finset.range (Lb + 1), C l) P₁ P₂ := by
  refine ⟨hL, fun l q s hs ↦ ?_⟩
  by_cases hl : l ≤ Lb
  · exact (hb l hl q s hs).trans (ENNReal.ofReal_le_ofReal
      (Finset.single_le_sum (fun l _ ↦ hC0 l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))))
  · push Not at hl
    have e1 : P₁.g l q s = fun _ ↦ 0 := funext (h₁.clean l (lt_of_le_of_lt hLb hl) q s hs)
    have e2 : P₂.g l q s = fun _ ↦ 0 := funext (h₂.clean l (lt_of_le_of_lt (hL ▸ hLb) hl) q s hs)
    simp only [e1, e2, sub_zero]
    exact (reg_zero I K₁ n (∑ l ∈ Finset.range (Lb + 1), C l)).2.1 0 0 s hs

/-- `LevelsPkg` up to `j` packages each of the pieces `Z 1, ..., Z m` for `m ≤ j`. -/
theorem reg_aux_sumTo_hyp {I : Set ℝ} {K : ℝ → Set R2} {Z : ℕ → Pres2} {j m : ℕ}
    (hZ : LevelsPkg I K Z j)
    (hm : m ≤ j) : ∀ i : ℕ, i < m → PresPkg I K (Z (i + 1)).th ∧ PresPkg I K (Z (i + 1)).om :=
  fun i hi ↦ ⟨hZ.th (i + 1) (lt_of_lt_of_le hi hm), hZ.om (i + 1) (lt_of_lt_of_le hi hm)⟩

/-- `LevelsSize` up to `j` bounds each of the pieces `Z 1, ..., Z m` for `m ≤ j`. -/
theorem reg_aux_sumTo_hypS {I : Set ℝ} {n : ℕ} {β : ℝ} {Z : ℕ → Pres2} {j m : ℕ}
    (hZ : LevelsSize I n β Z j)
    (hm : m ≤ j) : ∀ i : ℕ, i < m → PresSize I n β (Z (i + 1)).th ∧ PresSize I n β (Z (i + 1)).om :=
  fun i hi ↦ ⟨hZ.th (i + 1) (lt_of_lt_of_le hi hm), hZ.om (i + 1) (lt_of_lt_of_le hi hm)⟩

/-- `LevelsDiff` up to `j` bounds the differences of the pieces `Z 1, ..., Z m` for `m ≤ j`. -/
theorem reg_aux_sumTo_hypD {I : Set ℝ} {n : ℕ} {βd : ℝ} {Z₁ Z₂ : ℕ → Pres2} {j m : ℕ}
    (hZ : LevelsDiff I n βd Z₁ Z₂ j) (hm : m ≤ j) : ∀ i : ℕ, i < m →
      PresDiff I n βd (Z₁ (i + 1)).th (Z₂ (i + 1)).th ∧
      PresDiff I n βd (Z₁ (i + 1)).om (Z₂ (i + 1)).om :=
  fun i hi ↦ ⟨hZ.th (i + 1) (lt_of_lt_of_le hi hm), hZ.om (i + 1) (lt_of_lt_of_le hi hm)⟩

/-- Partial sums of pieces with at most `Lmax` harmonics have at most `Lmax` harmonics. -/
theorem reg_band_aux_sumTo {Lmax : ℕ} {Z : ℕ → Pres2} {j : ℕ} (hZ : LevelsBand Lmax Z j) :
    ∀ m : ℕ, m ≤ j → (Def46.sumTo Z m).th.L ≤ Lmax ∧ (Def46.sumTo Z m).om.L ≤ Lmax := by
  intro m
  induction m with
  | zero => intro _; simp [Def46.sumTo, Pres2.sum, Pres2.zero, Analysis.Pres.zero]
  | succ m ih =>
    intro hm
    have ih' := ih (Nat.le_of_succ_le hm)
    simp only [Def46.sumTo, Pres2.sum, Pres2.add, Analysis.Pres.add] at ih' ⊢
    exact ⟨max_le ih'.1 (hZ.th (m + 1) hm), max_le ih'.2 (hZ.om (m + 1) hm)⟩

/-- A difference bound in `C^{n'}` is a difference bound in `C^n` for `n ≤ n'`. -/
theorem reg_aux_presDiff_order {I : Set ℝ} {n n' : ℕ} (hn : n ≤ n') {β : ℝ} {P Q : Analysis.Pres}
    (h : PresDiff I n' β P Q) : PresDiff I n β P Q := by
  refine ⟨h.1, fun l q s hs ↦ ?_⟩
  have := h.2 l q s hs
  rw [← Analysis.cnormOn_univ] at this ⊢
  exact (cnormOn_mono_order hn _).trans this

/-- The transport temperature error `FtTh_transport` of packaged pieces is packaged with the
transported seed support. -/
theorem reg_FtTh_transport_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) {Z : ℕ → Pres2} {j : ℕ}
    (hZ : LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.FtTh_transport (M := p.M) B Z j) := by
  exact reg_add_pkg (reg_smulFun_pkg (reg_bgScalars_fam h 0).2.1
      (reg_presGradCoeff_pkg (hZ.th j le_rfl) 0))
    (reg_smulFun_pkg (reg_bgScalars_fam h 1).2.1 (reg_presGradCoeff_pkg (hZ.th j le_rfl) 1))

/-- The transport temperature error `FtTh_transport` has at most `2 Lmax` harmonics when the pieces
have at most `Lmax`. -/
theorem reg_FtTh_transport_band {p : LayerParams} (B : Background) {Lmax : ℕ}
    {Z : ℕ → Pres2} {j : ℕ} (hZ : LevelsBand Lmax Z j) :
    (Raw.Def46.FtTh_transport (M := p.M) B Z j).L ≤ 2 * Lmax := by
  have h3 := hZ.th j le_rfl
  simp only [Raw.Def46.FtTh_transport, Analysis.Pres.add, Analysis.Pres.smulFun, presGradCoeff]
  omega

/-- The transport temperature error `FtTh_transport` is bounded in `C^n` by a constant `C` when the
pieces are packaged, have at most `Lmax` harmonics and size `β` in `C^{n + 2M + 1}`, uniformly over
data with `RegData` on intervals of length at most `T`. -/
theorem reg_FtTh_transport_size (Pr : Profiles) (p : LayerParams) (κ T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (Z : ℕ → Pres2),
      LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j → LevelsBand Lmax Z j →
      LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      PresSize (Icc B.tIn τ) n C (Raw.Def46.FtTh_transport (M := p.M) B Z j) := by
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B D τ _ h Z _ _ _ ↦ absurd h.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgScalars_size Pr p κ T R γ c r₀ n
  refine ⟨Cs * Cb * β + Cs * Cb * β, by positivity, fun B D τ hT h Z hZ _ hS ↦ ?_⟩
  have le1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
  have hK := seedSupp_subset h
  have hP : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (presGradCoeff m (Z j).th) :=
    fun m ↦ reg_presGradCoeff_pkg (hZ.th j le_rfl) m
  have sP : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n β (presGradCoeff m (Z j).th) :=
    fun m ↦ reg_presGradCoeff_size (reg_aux_presSize_order le1 (hS.th j le_rfl)) m
  have sm : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (Cs * Cb * β)
      (Analysis.Pres.smulFun (fun t x ↦ B.PMU p.M t x m - B.PMU 1 t x m)
        (presGradCoeff m (Z j).th)) :=
    fun m ↦ hCs (Icc B.tIn τ) (Raw.seedSupp Pr p B D) _ _ Cb β hCb0 hβ hK
      (reg_bgScalars_fam h m).2.1
      (fun t ht ↦ (hCb B D τ hT h m t ht).2.1) (hP m) (sP m)
  exact reg_add_size (by positivity) (by positivity)
      (reg_smulFun_pkg (reg_bgScalars_fam h 0).2.1 (hP 0))
    (reg_smulFun_pkg (reg_bgScalars_fam h 1).2.1 (hP 1)) (sm 0) (sm 1)

/-- The transport temperature error `FtTh_transport` is Lipschitz. For `δ`-close data with `RegData`
and pieces of size `β` in `C^{n + 2M + 1}` that differ by `βd` in `C^{n + 2M + 1}`, the transport
temperature error differs by at most `L (βd + δ)` in `C^n`. -/
theorem reg_FtTh_transport_lip (Pr : Profiles) (p : LayerParams) (κ T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Pres2) (βd : ℝ), 0 ≤ βd →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) Z₁ j →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) Z₂ j → LevelsBand Lmax Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₂ j →
      LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.FtTh_transport (M := p.M) B₁ Z₁ j)
        (Raw.Def46.FtTh_transport (M := p.M) B₂ Z₂ j) := by
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B₁ B₂ D₁ D₂ τ _ _ _ g₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ absurd g₁.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_lip n (γ * p.ell) r₀ hρr
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgScalars_size Pr p κ T R γ c r₀ n
  obtain ⟨Cbl, hCbl0, hCbl⟩ := reg_bgScalars_lip Pr p κ T R γ c r₀ n
  refine ⟨2 * Cs * (Cb + Cbl * β), by positivity,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ _ hS₁ hS₂ hD ↦ ?_⟩
  have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hT
  have le1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
  have hK₁ := seedSupp_subset g₁
  have hK₂ : ∀ t ∈ Icc B₁.tIn τ, Raw.seedSupp Pr p B₂ D₂ t ⊆ closedBall (0 : R2) (γ * p.ell) :=
    fun t ht ↦ seedSupp_subset g₂ t (htIn ▸ ht)
  have hP₁ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁)
      (presGradCoeff m (Z₁ j).th) :=
    fun m ↦ reg_presGradCoeff_pkg (hZ₁.th j le_rfl) m
  have hP₂ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂)
      (presGradCoeff m (Z₂ j).th) :=
    fun m ↦ reg_presGradCoeff_pkg (hZ₂.th j le_rfl) m
  have sP₁ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n β (presGradCoeff m (Z₁ j).th) :=
    fun m ↦ reg_presGradCoeff_size (reg_aux_presSize_order le1 (hS₁.th j le_rfl)) m
  have sP₂ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n β (presGradCoeff m (Z₂ j).th) :=
    fun m ↦ reg_presGradCoeff_size (reg_aux_presSize_order le1 (hS₂.th j le_rfl)) m
  have eP : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n βd (presGradCoeff m (Z₁ j).th)
      (presGradCoeff m (Z₂ j).th) :=
    fun m ↦ reg_presGradCoeff_lip (hZ₁.th j le_rfl) (hZ₂.th j le_rfl)
      (reg_aux_presDiff_order le1 (hD.th j le_rfl)) m
  have fam₂ : ∀ m : Fin 2, SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦
      B₂.PMU p.M t x m - B₂.PMU 1 t x m) :=
    fun m ↦ by rw [htIn]; exact (reg_bgScalars_fam g₂ m).2.1
  have sm : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n (Cs * (Cb * βd + Cbl * δ * β))
      (Analysis.Pres.smulFun (fun t x ↦ B₁.PMU p.M t x m - B₁.PMU 1 t x m)
        (presGradCoeff m (Z₁ j).th))
      (Analysis.Pres.smulFun (fun t x ↦ B₂.PMU p.M t x m - B₂.PMU 1 t x m)
        (presGradCoeff m (Z₂ j).th)) :=
    fun m ↦ hCs (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (Raw.seedSupp Pr p B₂ D₂) _ _ _ _
      Cb (Cbl * δ) β βd
      hCb0 (mul_nonneg hCbl0 hδ) hβ hβd hK₁ hK₂ (reg_bgScalars_fam g₁ m).2.1 (fam₂ m)
      (fun t ht ↦ (hCb B₁ D₁ τ hT g₁ m t ht).2.1) (fun t ht ↦
        (hCb B₂ D₂ τ hT₂ g₂ m t (htIn ▸ ht)).2.1)
      (fun t ht ↦ (hCbl B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl m t ht).2.1) (hP₁ m) (hP₂ m)
        (sP₁ m) (sP₂ m) (eP m)
  have hnn : 0 ≤ Cs * (Cb * βd + Cbl * δ * β) := by positivity
  have tot := reg_add_lip hnn hnn (reg_smulFun_pkg (reg_bgScalars_fam g₁ 0).2.1 (hP₁ 0))
    (reg_smulFun_pkg (reg_bgScalars_fam g₁ 1).2.1 (hP₁ 1)) (reg_smulFun_pkg (fam₂ 0) (hP₂ 0))
    (reg_smulFun_pkg (fam₂ 1) (hP₂ 1)) (sm 0) (sm 1)
  refine reg_aux_presDiff_le tot ?_
  have h1 : Cb * βd ≤ Cb * (βd + δ) := by nlinarith
  have h2 : Cbl * δ * β ≤ Cbl * β * (βd + δ) := by nlinarith [mul_nonneg hCbl0 hβ]
  nlinarith [h1, h2, hCs0]

/-- `reg_aux_presSize_of_bands` with harmonic bounds of the product form `Cf l * b`. -/
theorem reg_FtOm_quad_size_aux_bands {I : Set ℝ} {K : ℝ → Set R2} {n Lb : ℕ} {P : Analysis.Pres}
    (hP : PresPkg I K P) (hL : P.L ≤ Lb) (Cf : ℕ → ℝ) (hC0 : ∀ l, 0 ≤ Cf l) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ l : ℕ, l ≤ Lb → ∀ (q : Fin 2), ∀ s ∈ I, Analysis.cnorm n (P.g l q s) ≤
      ENNReal.ofReal (Cf l * b)) :
    PresSize I n ((∑ l ∈ Finset.range (Lb + 1), Cf l) * b) P := by
  rw [Finset.sum_mul]
  exact reg_aux_presSize_of_bands hP hL (fun l ↦ Cf l * b) (fun l ↦ mul_nonneg (hC0 l) hb0) hb

end Evolution
end BoussinesqBlowup
