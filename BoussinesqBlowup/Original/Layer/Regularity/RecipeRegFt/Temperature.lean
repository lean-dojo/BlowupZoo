/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit

public import BoussinesqBlowup.Original.Layer.Regularity.RecipeReg
import BoussinesqBlowup.Original.Analysis.Family
import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegOps.Velocities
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

/-- The quadratic temperature error `FtTh_quad` of packaged pieces is packaged with the transported
seed support. -/
private theorem reg_FtTh_quad_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) {Z : ℕ → Pres2} {j : ℕ}
    (hZ : LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.FtTh_quad D N Z j) := by
  have hs := reg_sumTo_pkg Z j (reg_aux_sumTo_hyp hZ le_rfl)
  have hs' := reg_sumTo_pkg Z (j - 1) (reg_aux_sumTo_hyp hZ (Nat.sub_le j 1))
  have hU : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (uMpres p.M D.X N (Z j).om m) :=
    fun m ↦ reg_uMpres_pkg h N (Z j).om (hZ.om j le_rfl) m
  have hV : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (presGrad D.X N m (Def46.sumTo Z j).th) :=
    fun m ↦ reg_presGrad_pkg h N m _ hs.1
  have hU' : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (uMpres p.M D.X N (Def46.sumTo Z (j - 1)).om m) := fun m ↦ reg_uMpres_pkg h N _ hs'.2 m
  have hV' : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (presGrad D.X N m (Z j).th) :=
    fun m ↦ reg_presGrad_pkg h N m _ (hZ.th j le_rfl)
  exact reg_Ppos_pkg (reg_add_pkg (reg_dot_pkg hU hV) (reg_dot_pkg hU' hV'))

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

/-- The quadratic temperature error `FtTh_quad` has at most `2 Lmax` harmonics when the pieces have
at most `Lmax`. -/
private theorem reg_FtTh_quad_band {p : LayerParams} (D : KinData p.M) (N : ℝ) {Lmax : ℕ}
    {Z : ℕ → Pres2} {j : ℕ} (hZ : LevelsBand Lmax Z j) :
    (Raw.Def46.FtTh_quad D N Z j).L ≤ 2 * Lmax := by
  have h1 := reg_band_aux_sumTo hZ j le_rfl
  have h2 := reg_band_aux_sumTo hZ (j - 1) (Nat.sub_le j 1)
  have h3 := hZ.th j le_rfl
  have h4 := hZ.om j le_rfl
  simp only [Raw.Def46.FtTh_quad, Raw.Def46.quadTh, Analysis.Pres.Ppos, Analysis.Pres.add,
      Analysis.Pres.dot, Analysis.Pres.mul,
    uMpres, presGrad]
  omega

/-- A difference bound in `C^{n'}` is a difference bound in `C^n` for `n ≤ n'`. -/
theorem reg_aux_presDiff_order {I : Set ℝ} {n n' : ℕ} (hn : n ≤ n') {β : ℝ} {P Q : Analysis.Pres}
    (h : PresDiff I n' β P Q) : PresDiff I n β P Q := by
  refine ⟨h.1, fun l q s hs ↦ ?_⟩
  have := h.2 l q s hs
  rw [← Analysis.cnormOn_univ] at this ⊢
  exact (cnormOn_mono_order hn _).trans this

/-- The quadratic temperature error `FtTh_quad` is bounded in `C^n` by a constant `C` when the
pieces are packaged, have at most `Lmax` harmonics and size `β` in `C^{n + 2M + 1}`, uniformly over
data with `RegData` on intervals of length at most `T`. -/
private theorem reg_FtTh_quad_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (Z : ℕ → Pres2),
      LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j → LevelsBand Lmax Z j →
      LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      PresSize (Icc B.tIn τ) n C (Raw.Def46.FtTh_quad D N Z j) := by
  have hu := fun l : ℕ ↦ reg_uMpres_size Pr p κ N T R γ c r₀ l n
  choose Cu hCu0 hCu using hu
  have hg := fun l : ℕ ↦ reg_presGrad_size Pr p κ N T R γ c r₀ l n
  choose Cg hCg0 hCg using hg
  obtain ⟨Cd, hCd0, hCd⟩ := reg_dot_size n Lmax
  have hβin : 0 ≤ (((j : ℝ) + 1) * β) := by positivity
  have hSU0 : 0 ≤ ∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hCu0 l) hβin
  have hSG0 : 0 ≤ ∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hCg0 l) hβin
  refine ⟨Cd * (∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
      (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) +
      Cd * (∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
        (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)),
    by positivity, fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have le1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
  have hsp := reg_sumTo_pkg Z j (reg_aux_sumTo_hyp hZ le_rfl)
  have hsp' := reg_sumTo_pkg Z (j - 1) (reg_aux_sumTo_hyp hZ (Nat.sub_le j 1))
  have hbs := reg_band_aux_sumTo hB j le_rfl
  have hbs' := reg_band_aux_sumTo hB (j - 1) (Nat.sub_le j 1)
  have wβ : β ≤ (((j : ℝ) + 1) * β) :=
    le_mul_of_one_le_left hβ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have wj : (j : ℝ) * β ≤ (((j : ℝ) + 1) * β) := mul_le_mul_of_nonneg_right (by linarith) hβ
  have wj' : ((j - 1 : ℕ) : ℝ) * β ≤ (((j : ℝ) + 1) * β) :=
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le j 1)).trans (by linarith)) hβ
  have szZom : PresSize (Icc B.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z j).om :=
    reg_aux_presSize_le (hS.om j le_rfl) wβ
  have szZth : PresSize (Icc B.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z j).th :=
    reg_aux_presSize_le (hS.th j le_rfl) wβ
  have szS := reg_sumTo_size hβ Z j (reg_aux_sumTo_hyp hZ le_rfl) (reg_aux_sumTo_hypS hS le_rfl)
  have szS' := reg_sumTo_size hβ Z (j - 1) (reg_aux_sumTo_hyp hZ (Nat.sub_le j 1))
      (reg_aux_sumTo_hypS hS (Nat.sub_le j 1))
  have szSth : PresSize (Icc B.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β)
      (Def46.sumTo Z j).th := reg_aux_presSize_le szS.1 wj
  have szS'om : PresSize (Icc B.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β)
      (Def46.sumTo Z (j - 1)).om :=
    reg_aux_presSize_le szS'.2 wj'
  have hU : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (uMpres p.M D.X N (Z j).om m) :=
    fun m ↦ reg_uMpres_pkg h N (Z j).om (hZ.om j le_rfl) m
  have hV : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (presGrad D.X N m (Def46.sumTo Z j).th) :=
    fun m ↦ reg_presGrad_pkg h N m _ hsp.1
  have hU' : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (uMpres p.M D.X N (Def46.sumTo Z (j - 1)).om m) := fun m ↦ reg_uMpres_pkg h N _ hsp'.2 m
  have hV' : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (presGrad D.X N m (Z j).th) :=
    fun m ↦ reg_presGrad_pkg h N m _ (hZ.th j le_rfl)
  have sU : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cu l * (((j : ℝ) + 1) * β))
      (uMpres p.M D.X N (Z j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU m) (hB.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβin)
      (fun l _ q s hs ↦ hCu l B D τ hT h (Z j).om (((j : ℝ) + 1) * β) hβin (hZ.om j le_rfl)
        (eo ▸ szZom) m q s hs)
  have sU' : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cu l * (((j : ℝ) + 1) * β))
      (uMpres p.M D.X N (Def46.sumTo Z (j - 1)).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU' m) hbs'.2 _ (fun l ↦ mul_nonneg (hCu0 l) hβin)
      (fun l _ q s hs ↦ hCu l B D τ hT h _ (((j : ℝ) + 1) * β) hβin hsp'.2 (eo ▸ szS'om) m q s hs)
  have sV : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cg l * (((j : ℝ) + 1) * β))
      (presGrad D.X N m (Def46.sumTo Z j).th) := fun m ↦
    reg_aux_presSize_of_bands (hV m) hbs.1 _ (fun l ↦ mul_nonneg (hCg0 l) hβin)
      (fun l _ q s hs ↦ hCg l B D τ hT h m _ (((j : ℝ) + 1) * β) hβin hsp.1
        (reg_aux_presSize_order le1 szSth) q s hs)
  have sV' : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cg l * (((j : ℝ) + 1) * β))
      (presGrad D.X N m (Z j).th) := fun m ↦
    reg_aux_presSize_of_bands (hV' m) (hB.th j le_rfl) _ (fun l ↦ mul_nonneg (hCg0 l) hβin)
      (fun l _ q s hs ↦ hCg l B D τ hT h m _ (((j : ℝ) + 1) * β) hβin (hZ.th j le_rfl)
        (reg_aux_presSize_order le1 szZth) q s hs)
  have d1 := hCd (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (fun m ↦ uMpres p.M D.X N (Z j).om m)
    (fun m ↦ presGrad D.X N m (Def46.sumTo Z j).th) _ _ hSU0 hSG0 (fun m ↦ ⟨hB.om j le_rfl, hbs.1⟩)
    (fun m ↦ ⟨hU m, hV m⟩) (fun m ↦ ⟨sU m, sV m⟩)
  have d2 := hCd (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (fun m ↦
      uMpres p.M D.X N (Def46.sumTo Z (j - 1)).om m)
    (fun m ↦ presGrad D.X N m (Z j).th) _ _ hSU0 hSG0 (fun m ↦ ⟨hbs'.2, hB.th j le_rfl⟩)
    (fun m ↦ ⟨hU' m, hV' m⟩) (fun m ↦ ⟨sU' m, sV' m⟩)
  exact reg_Ppos_size (reg_add_size (by positivity) (by positivity) (reg_dot_pkg hU hV)
      (reg_dot_pkg hU' hV') d1 d2)

/-- The quadratic temperature error `FtTh_quad` is Lipschitz. For `δ`-close data with `RegData` and
pieces of size `β` in `C^{n + 2M + 1}` that differ by `βd` in `C^{n + 2M + 1}`, the quadratic
temperature error differs by at most `L (βd + δ)` in `C^n`. -/
private theorem reg_FtTh_quad_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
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
      PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.FtTh_quad D₁ N Z₁ j)
        (Raw.Def46.FtTh_quad D₂ N Z₂ j) := by
  have hu := fun l : ℕ ↦ reg_uMpres_size Pr p κ N T R γ c r₀ l n
  choose Cu hCu0 hCu using hu
  have hg := fun l : ℕ ↦ reg_presGrad_size Pr p κ N T R γ c r₀ l n
  choose Cg hCg0 hCg using hg
  have hul := fun l : ℕ ↦ reg_uMpres_lip Pr p κ N T R γ c r₀ l n
  choose Lu hLu0 hLu using hul
  have hgl := fun l : ℕ ↦ reg_presGrad_lip Pr p κ N T R γ c r₀ l n
  choose Lg hLg0 hLg using hgl
  obtain ⟨Cd, hCd0, hCd⟩ := reg_dot_lip n Lmax
  have hβin : 0 ≤ (((j : ℝ) + 1) * β) := by positivity
  have hSU0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hCu0 l) hβin
  have hSG0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hCg0 l) hβin
  have hSLu0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Lu l) := Finset.sum_nonneg fun l _ ↦ hLu0 l
  have hSLg0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Lg l) := Finset.sum_nonneg fun l _ ↦ hLg0 l
  refine ⟨2 * Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
      (∑ l ∈ Finset.range (Lmax + 1), Lg l) +
      (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
      (∑ l ∈ Finset.range (Lmax + 1), Lu l)) * (((j : ℝ) + 1) * (1 + β)), by positivity,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hT
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have le1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
  have hβdin : 0 ≤ (((j : ℝ) + 1) * βd) := by positivity
  have hX0 : 0 ≤ ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ) := by positivity
  have hZ₂' := reg_aux_levelsPkg_era htIn hZ₂
  have hB₂ : LevelsBand Lmax Z₂ j := reg_aux_levelsBand_of_diff hB hD
  have hS₂' : LevelsSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) β Z₂ j := by rw [← htIn]; exact hS₂
  have wβ : β ≤ (((j : ℝ) + 1) * β) :=
    le_mul_of_one_le_left hβ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have wj : (j : ℝ) * β ≤ (((j : ℝ) + 1) * β) := mul_le_mul_of_nonneg_right (by linarith) hβ
  have wj' : ((j - 1 : ℕ) : ℝ) * β ≤ (((j : ℝ) + 1) * β) :=
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le j 1)).trans (by linarith)) hβ
  have wβd : βd ≤ (((j : ℝ) + 1) * βd) :=
    le_mul_of_one_le_left hβd (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have wjd : (j : ℝ) * βd ≤ (((j : ℝ) + 1) * βd) := mul_le_mul_of_nonneg_right (by linarith) hβd
  have wjd' : ((j - 1 : ℕ) : ℝ) * βd ≤ (((j : ℝ) + 1) * βd) :=
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le j 1)).trans (by linarith)) hβd
  have hsp₁ := reg_sumTo_pkg Z₁ j (reg_aux_sumTo_hyp hZ₁ le_rfl)
  have hsp₁' := reg_sumTo_pkg Z₁ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))
  have hsp₂ := reg_sumTo_pkg Z₂ j (reg_aux_sumTo_hyp hZ₂ le_rfl)
  have hsp₂' := reg_sumTo_pkg Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1))
  have hsq₂ := reg_sumTo_pkg Z₂ j (reg_aux_sumTo_hyp hZ₂' le_rfl)
  have hsq₂' := reg_sumTo_pkg Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₂' (Nat.sub_le j 1))
  have hbs := reg_band_aux_sumTo hB j le_rfl
  have hbs' := reg_band_aux_sumTo hB (j - 1) (Nat.sub_le j 1)
  have hbt := reg_band_aux_sumTo hB₂ j le_rfl
  have hbt' := reg_band_aux_sumTo hB₂ (j - 1) (Nat.sub_le j 1)
  have hU₁ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁)
      (uMpres p.M D₁.X N (Z₁ j).om m) :=
    fun m ↦ reg_uMpres_pkg g₁ N (Z₁ j).om (hZ₁.om j le_rfl) m
  have hV₁ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁)
      (presGrad D₁.X N m (Def46.sumTo Z₁ j).th) := fun m ↦ reg_presGrad_pkg g₁ N m _ hsp₁.1
  have hU₁' : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁)
      (uMpres p.M D₁.X N (Def46.sumTo Z₁ (j - 1)).om m) := fun m ↦ reg_uMpres_pkg g₁ N _ hsp₁'.2 m
  have hV₁' : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁)
      (presGrad D₁.X N m (Z₁ j).th) :=
    fun m ↦ reg_presGrad_pkg g₁ N m _ (hZ₁.th j le_rfl)
  have hU₂ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂)
      (uMpres p.M D₂.X N (Z₂ j).om m) :=
    fun m ↦ reg_aux_presPkg_era htIn (reg_uMpres_pkg g₂ N (Z₂ j).om (hZ₂'.om j le_rfl) m)
  have hV₂ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂)
      (presGrad D₂.X N m (Def46.sumTo Z₂ j).th) :=
        fun m ↦ reg_aux_presPkg_era htIn (reg_presGrad_pkg g₂ N m _ hsq₂.1)
  have hU₂' : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂)
      (uMpres p.M D₂.X N (Def46.sumTo Z₂ (j - 1)).om m) :=
    fun m ↦ reg_aux_presPkg_era htIn (reg_uMpres_pkg g₂ N _ hsq₂'.2 m)
  have hV₂' : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂)
      (presGrad D₂.X N m (Z₂ j).th) :=
    fun m ↦ reg_aux_presPkg_era htIn (reg_presGrad_pkg g₂ N m _ (hZ₂'.th j le_rfl))
  have szS₁ := reg_sumTo_size hβ Z₁ j (reg_aux_sumTo_hyp hZ₁ le_rfl) (reg_aux_sumTo_hypS hS₁ le_rfl)
  have szS₁' := reg_sumTo_size hβ Z₁ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))
    (reg_aux_sumTo_hypS hS₁ (Nat.sub_le j 1))
  have szS₂ := reg_sumTo_size hβ Z₂ j (reg_aux_sumTo_hyp hZ₂ le_rfl) (reg_aux_sumTo_hypS hS₂ le_rfl)
  have szS₂' := reg_sumTo_size hβ Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1))
    (reg_aux_sumTo_hypS hS₂ (Nat.sub_le j 1))
  have szT₂ := reg_sumTo_size hβ Z₂ j (reg_aux_sumTo_hyp hZ₂' le_rfl)
      (reg_aux_sumTo_hypS hS₂' le_rfl)
  have szT₂' := reg_sumTo_size hβ Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₂' (Nat.sub_le j 1))
    (reg_aux_sumTo_hypS hS₂' (Nat.sub_le j 1))
  have a₁ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z₁ j).om :=
    reg_aux_presSize_le (hS₁.om j le_rfl) wβ
  have a₂ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z₂ j).om :=
    reg_aux_presSize_le (hS₂.om j le_rfl) wβ
  have a₂' : PresSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z₂ j).om :=
    reg_aux_presSize_le (hS₂'.om j le_rfl) wβ
  have b₁ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Def46.sumTo Z₁ j).th :=
    reg_aux_presSize_le szS₁.1 wj
  have b₂ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Def46.sumTo Z₂ j).th :=
    reg_aux_presSize_le szS₂.1 wj
  have b₂' : PresSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β)
      (Def46.sumTo Z₂ j).th := reg_aux_presSize_le szT₂.1 wj
  have c₁ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β)
      (Def46.sumTo Z₁ (j - 1)).om :=
    reg_aux_presSize_le szS₁'.2 wj'
  have c₂ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β)
      (Def46.sumTo Z₂ (j - 1)).om :=
    reg_aux_presSize_le szS₂'.2 wj'
  have c₂' : PresSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β)
      (Def46.sumTo Z₂ (j - 1)).om :=
    reg_aux_presSize_le szT₂'.2 wj'
  have d₁ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z₁ j).th :=
    reg_aux_presSize_le (hS₁.th j le_rfl) wβ
  have d₂ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z₂ j).th :=
    reg_aux_presSize_le (hS₂.th j le_rfl) wβ
  have d₂' : PresSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z₂ j).th :=
    reg_aux_presSize_le (hS₂'.th j le_rfl) wβ
  have dfS := reg_sumTo_lip hβd Z₁ Z₂ j (reg_aux_sumTo_hyp hZ₁ le_rfl)
      (reg_aux_sumTo_hyp hZ₂ le_rfl)
    (reg_aux_sumTo_hypD hD le_rfl)
  have dfS' := reg_sumTo_lip hβd Z₁ Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))
    (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1)) (reg_aux_sumTo_hypD hD (Nat.sub_le j 1))
  have da : PresDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * βd) (Z₁ j).om (Z₂ j).om :=
    reg_aux_presDiff_le (hD.om j le_rfl) wβd
  have db : PresDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * βd) (Def46.sumTo Z₁ j).th
      (Def46.sumTo Z₂ j).th :=
    reg_aux_presDiff_le dfS.1 wjd
  have dc : PresDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * βd)
      (Def46.sumTo Z₁ (j - 1)).om
      (Def46.sumTo Z₂ (j - 1)).om := reg_aux_presDiff_le dfS'.2 wjd'
  have dd : PresDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * βd) (Z₁ j).th (Z₂ j).th :=
    reg_aux_presDiff_le (hD.th j le_rfl) wβd
  have sU₁ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cu l * (((j : ℝ) + 1) * β)) (uMpres p.M D₁.X N (Z₁ j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU₁ m) (hB.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβin)
      (fun l _ q s hs ↦ hCu l B₁ D₁ τ hT g₁ (Z₁ j).om (((j : ℝ) + 1) * β) hβin
        (hZ₁.om j le_rfl) (eo ▸ a₁) m q s hs)
  have sU₂ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cu l * (((j : ℝ) + 1) * β)) (uMpres p.M D₂.X N (Z₂ j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU₂ m) (hB₂.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβin)
      (fun l _ q s hs ↦ hCu l B₂ D₂ τ hT₂ g₂ (Z₂ j).om (((j : ℝ) + 1) * β) hβin (hZ₂'.om j le_rfl)
        (eo ▸ a₂') m q s (htIn ▸ hs))
  have sU₁' : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cu l * (((j : ℝ) + 1) * β)) (uMpres p.M D₁.X N (Def46.sumTo Z₁ (j - 1)).om m) :=
    fun m ↦ reg_aux_presSize_of_bands (hU₁' m) hbs'.2 _ (fun l ↦ mul_nonneg (hCu0 l) hβin)
      (fun l _ q s hs ↦ hCu l B₁ D₁ τ hT g₁ _ (((j : ℝ) + 1) * β) hβin hsp₁'.2 (eo ▸ c₁) m q s hs)
  have sU₂' : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cu l * (((j : ℝ) + 1) * β)) (uMpres p.M D₂.X N (Def46.sumTo Z₂ (j - 1)).om m) :=
    fun m ↦ reg_aux_presSize_of_bands (hU₂' m) hbt'.2 _ (fun l ↦ mul_nonneg (hCu0 l) hβin)
      (fun l _ q s hs ↦ hCu l B₂ D₂ τ hT₂ g₂ _ (((j : ℝ) + 1) * β) hβin hsq₂'.2
        (eo ▸ c₂') m q s (htIn ▸ hs))
  have sV₁ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cg l * (((j : ℝ) + 1) * β)) (presGrad D₁.X N m (Def46.sumTo Z₁ j).th) := fun m ↦
    reg_aux_presSize_of_bands (hV₁ m) hbs.1 _ (fun l ↦ mul_nonneg (hCg0 l) hβin)
      (fun l _ q s hs ↦ hCg l B₁ D₁ τ hT g₁ m _ (((j : ℝ) + 1) * β) hβin hsp₁.1
        (reg_aux_presSize_order le1 b₁) q s hs)
  have sV₂ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cg l * (((j : ℝ) + 1) * β)) (presGrad D₂.X N m (Def46.sumTo Z₂ j).th) := fun m ↦
    reg_aux_presSize_of_bands (hV₂ m) hbt.1 _ (fun l ↦ mul_nonneg (hCg0 l) hβin)
      (fun l _ q s hs ↦ hCg l B₂ D₂ τ hT₂ g₂ m _ (((j : ℝ) + 1) * β) hβin hsq₂.1
        (reg_aux_presSize_order le1 b₂') q s (htIn ▸ hs))
  have sV₁' : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cg l * (((j : ℝ) + 1) * β)) (presGrad D₁.X N m (Z₁ j).th) := fun m ↦
    reg_aux_presSize_of_bands (hV₁' m) (hB.th j le_rfl) _ (fun l ↦ mul_nonneg (hCg0 l) hβin)
      (fun l _ q s hs ↦ hCg l B₁ D₁ τ hT g₁ m _ (((j : ℝ) + 1) * β) hβin (hZ₁.th j le_rfl)
        (reg_aux_presSize_order le1 d₁) q s hs)
  have sV₂' : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cg l * (((j : ℝ) + 1) * β)) (presGrad D₂.X N m (Z₂ j).th) := fun m ↦
    reg_aux_presSize_of_bands (hV₂' m) (hB₂.th j le_rfl) _ (fun l ↦ mul_nonneg (hCg0 l) hβin)
      (fun l _ q s hs ↦ hCg l B₂ D₂ τ hT₂ g₂ m _ (((j : ℝ) + 1) * β) hβin (hZ₂'.th j le_rfl)
        (reg_aux_presSize_order le1 d₂')
        q s (htIn ▸ hs))
  have eU : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n ((∑ l ∈ Finset.range (Lmax + 1), Lu l) *
      ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ)) (uMpres p.M D₁.X N (Z₁ j).om m)
      (uMpres p.M D₂.X N (Z₂ j).om m) := fun m ↦
    reg_aux_presDiff_le (reg_aux_presDiff_of_bands (hU₁ m) (hU₂ m) (hD.om j le_rfl).1
      (hB.om j le_rfl) _
      (fun l ↦ mul_nonneg (hLu0 l) hX0)
      (fun l _ q s hs ↦ hLu l B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl (Z₁ j).om (Z₂ j).om
        (((j : ℝ) + 1) * β) (((j : ℝ) + 1) * βd) hβin hβdin
        (hZ₁.om j le_rfl) (hZ₂.om j le_rfl) (eo ▸ a₁) (eo ▸ a₂) (eo ▸ da) m q s hs))
          (Finset.sum_mul _ _ _).ge
  have eU' : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n ((∑ l ∈ Finset.range (Lmax + 1), Lu l) *
      ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ))
      (uMpres p.M D₁.X N (Def46.sumTo Z₁ (j - 1)).om m)
      (uMpres p.M D₂.X N (Def46.sumTo Z₂ (j - 1)).om m) := fun m ↦
    reg_aux_presDiff_le (reg_aux_presDiff_of_bands (hU₁' m) (hU₂' m) dfS'.2.1 hbs'.2 _
      (fun l ↦ mul_nonneg (hLu0 l) hX0)
      (fun l _ q s hs ↦ hLu l B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl _ _ (((j : ℝ) + 1) * β)
        (((j : ℝ) + 1) * βd) hβin hβdin
        hsp₁'.2 hsp₂'.2 (eo ▸ c₁) (eo ▸ c₂) (eo ▸ dc) m q s hs)) (Finset.sum_mul _ _ _).ge
  have eV : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n ((∑ l ∈ Finset.range (Lmax + 1), Lg l) *
      ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ)) (presGrad D₁.X N m (Def46.sumTo Z₁ j).th)
      (presGrad D₂.X N m (Def46.sumTo Z₂ j).th) := fun m ↦
    reg_aux_presDiff_le (reg_aux_presDiff_of_bands (hV₁ m) (hV₂ m) dfS.1.1 hbs.1 _
      (fun l ↦ mul_nonneg (hLg0 l) hX0)
      (fun l _ q s hs ↦ hLg l B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl m _ _ (((j : ℝ) + 1) * β)
        (((j : ℝ) + 1) * βd) hβin hβdin
        hsp₁.1 hsp₂.1 (reg_aux_presSize_order le1 b₁) (reg_aux_presSize_order le1 b₂)
        (reg_aux_presDiff_order le1 db) q s hs)) (Finset.sum_mul _ _ _).ge
  have eV' : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n ((∑ l ∈ Finset.range (Lmax + 1), Lg l) *
      ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ)) (presGrad D₁.X N m (Z₁ j).th)
      (presGrad D₂.X N m (Z₂ j).th) := fun m ↦
    reg_aux_presDiff_le (reg_aux_presDiff_of_bands (hV₁' m) (hV₂' m) (hD.th j le_rfl).1
      (hB.th j le_rfl) _
      (fun l ↦ mul_nonneg (hLg0 l) hX0)
      (fun l _ q s hs ↦ hLg l B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl m _ _ (((j : ℝ) + 1) * β)
        (((j : ℝ) + 1) * βd) hβin hβdin
        (hZ₁.th j le_rfl) (hZ₂.th j le_rfl) (reg_aux_presSize_order le1 d₁)
          (reg_aux_presSize_order le1 d₂)
        (reg_aux_presDiff_order le1 dd) q s hs)) (Finset.sum_mul _ _ _).ge
  have hSLuX : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Lu l) *
      ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ) := mul_nonneg hSLu0 hX0
  have hSLgX : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Lg l) *
      ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ) := mul_nonneg hSLg0 hX0
  have t1 := hCd (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (Raw.seedSupp Pr p B₂ D₂)
    (fun m ↦ uMpres p.M D₁.X N (Z₁ j).om m) (fun m ↦ presGrad D₁.X N m (Def46.sumTo Z₁ j).th)
    (fun m ↦ uMpres p.M D₂.X N (Z₂ j).om m) (fun m ↦ presGrad D₂.X N m (Def46.sumTo Z₂ j).th)
    _ _ _ _ hSU0 hSG0 hSLuX hSLgX (fun m ↦ ⟨hB.om j le_rfl, hbs.1⟩)
    (fun m ↦ ⟨hU₁ m, hV₁ m, hU₂ m, hV₂ m⟩) (fun m ↦ ⟨sU₁ m, sU₂ m, sV₁ m, sV₂ m⟩)
        (fun m ↦ ⟨eU m, eV m⟩)
  have t2 := hCd (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (Raw.seedSupp Pr p B₂ D₂)
    (fun m ↦ uMpres p.M D₁.X N (Def46.sumTo Z₁ (j - 1)).om m) (fun m ↦ presGrad D₁.X N m (Z₁ j).th)
    (fun m ↦ uMpres p.M D₂.X N (Def46.sumTo Z₂ (j - 1)).om m) (fun m ↦ presGrad D₂.X N m (Z₂ j).th)
    _ _ _ _ hSU0 hSG0 hSLuX hSLgX (fun m ↦ ⟨hbs'.2, hB.th j le_rfl⟩)
    (fun m ↦ ⟨hU₁' m, hV₁' m, hU₂' m, hV₂' m⟩) (fun m ↦ ⟨sU₁' m, sU₂' m, sV₁' m, sV₂' m⟩)
        (fun m ↦ ⟨eU' m, eV' m⟩)
  have hnn1 : 0 ≤ Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
      ((∑ l ∈ Finset.range (Lmax + 1), Lg l) * ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ)) +
      (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
      ((∑ l ∈ Finset.range (Lmax + 1), Lu l) *
        ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ))) := by positivity
  have tot := reg_Ppos_lip (reg_add_lip hnn1 hnn1 (reg_dot_pkg hU₁ hV₁) (reg_dot_pkg hU₁' hV₁')
    (reg_dot_pkg hU₂ hV₂) (reg_dot_pkg hU₂' hV₂') t1 t2)
  refine reg_aux_presDiff_le tot ?_
  have hX : ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ) ≤
      ((j : ℝ) + 1) * (1 + β) * (βd + δ) := by
    have : 0 ≤ ((j : ℝ) + 1) * (δ + β * βd) := by positivity
    linarith
  have hK : 0 ≤ 2 * Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
      (∑ l ∈ Finset.range (Lmax + 1), Lg l) +
      (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
      (∑ l ∈ Finset.range (Lmax + 1), Lu l)) := by positivity
  calc Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
        ((∑ l ∈ Finset.range (Lmax + 1), Lg l) * ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ)) +
        (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
        ((∑ l ∈ Finset.range (Lmax + 1), Lu l) *
          ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ))) +
        Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
          ((∑ l ∈ Finset.range (Lmax + 1), Lg l) *
            ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ)) +
          (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
          ((∑ l ∈ Finset.range (Lmax + 1), Lu l) *
            ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ)))
      = 2 * Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
        (∑ l ∈ Finset.range (Lmax + 1), Lg l) +
        (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
        (∑ l ∈ Finset.range (Lmax + 1), Lu l)) *
        ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ) := by ring
    _ ≤ 2 * Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
        (∑ l ∈ Finset.range (Lmax + 1), Lg l) +
        (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
        (∑ l ∈ Finset.range (Lmax + 1), Lu l)) * (((j : ℝ) + 1) * (1 + β) * (βd + δ)) :=
        mul_le_mul_of_nonneg_left hX hK
    _ = 2 * Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
        (∑ l ∈ Finset.range (Lmax + 1), Lg l) +
        (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
        (∑ l ∈ Finset.range (Lmax + 1), Lu l)) * (((j : ℝ) + 1) * (1 + β)) * (βd + δ) := by ring

/-- The Taylor temperature error `FtTh_taylor` of packaged pieces is packaged with the transported
seed support. -/
private theorem reg_FtTh_taylor_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) {Z : ℕ → Pres2} {j : ℕ}
    (hZ : LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.FtTh_taylor B D N Z j) := by
  have hU : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (uMpres p.M D.X N (Z j).om m) :=
    fun m ↦ reg_uMpres_pkg h N (Z j).om (hZ.om j le_rfl) m
  exact reg_add_pkg (reg_smulFun_pkg (reg_bgScalars_fam h 0).1 (hU 0))
      (reg_smulFun_pkg (reg_bgScalars_fam h 1).1 (hU 1))

/-- The Taylor temperature error `FtTh_taylor` has at most `2 Lmax` harmonics when the pieces have
at most `Lmax`. -/
private theorem reg_FtTh_taylor_band {p : LayerParams} (B : Background) (D : KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Pres2} {j : ℕ} (hZ : LevelsBand Lmax Z j) :
    (Raw.Def46.FtTh_taylor B D N Z j).L ≤ 2 * Lmax := by
  have h4 := hZ.om j le_rfl
  simp only [Raw.Def46.FtTh_taylor, Analysis.Pres.add, Analysis.Pres.smulFun, uMpres]
  omega

/-- The Taylor temperature error `FtTh_taylor` is bounded in `C^n` by a constant `C` when the pieces
are packaged, have at most `Lmax` harmonics and size `β` in `C^{n + 2M + 1}`, uniformly over data
with `RegData` on intervals of length at most `T`. -/
private theorem reg_FtTh_taylor_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (Z : ℕ → Pres2),
      LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j → LevelsBand Lmax Z j →
      LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      PresSize (Icc B.tIn τ) n C (Raw.Def46.FtTh_taylor B D N Z j) := by
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B D τ _ h Z _ _ _ ↦ absurd h.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgScalars_size Pr p κ T R γ c r₀ n
  have hu := fun l : ℕ ↦ reg_uMpres_size Pr p κ N T R γ c r₀ l n
  choose Cu hCu0 hCu using hu
  have hSU0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hCu0 l) hβ
  refine ⟨Cs * Cb * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) +
      Cs * Cb * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β), by positivity,
      fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have hK := seedSupp_subset h
  have hU : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (uMpres p.M D.X N (Z j).om m) :=
    fun m ↦ reg_uMpres_pkg h N (Z j).om (hZ.om j le_rfl) m
  have sU : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)
      (uMpres p.M D.X N (Z j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU m) (hB.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβ)
      (fun l _ q s hs ↦ hCu l B D τ hT h (Z j).om β hβ (hZ.om j le_rfl)
        (eo ▸ hS.om j le_rfl) m q s hs)
  have sm : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n
      (Cs * Cb * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β))
      (Analysis.Pres.smulFun (fun t x ↦ pd m (B.PMTh p.M t) x - pd m (B.PMTh 1 t) x)
        (uMpres p.M D.X N (Z j).om m)) :=
    fun m ↦ hCs (Icc B.tIn τ) (Raw.seedSupp Pr p B D) _ _ Cb
      (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) hCb0 hSU0 hK (reg_bgScalars_fam h m).1
      (fun t ht ↦ (hCb B D τ hT h m t ht).1) (hU m) (sU m)
  exact reg_add_size (by positivity) (by positivity)
      (reg_smulFun_pkg (reg_bgScalars_fam h 0).1 (hU 0))
    (reg_smulFun_pkg (reg_bgScalars_fam h 1).1 (hU 1)) (sm 0) (sm 1)

/-- The Taylor temperature error `FtTh_taylor` is Lipschitz. For `δ`-close data with `RegData` and
pieces of size `β` in `C^{n + 2M + 1}` that differ by `βd` in `C^{n + 2M + 1}`, the Taylor
temperature error differs by at most `L (βd + δ)` in `C^n`. -/
private theorem reg_FtTh_taylor_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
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
      PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.FtTh_taylor B₁ D₁ N Z₁ j)
        (Raw.Def46.FtTh_taylor B₂ D₂ N Z₂ j) := by
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B₁ B₂ D₁ D₂ τ _ _ _ g₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ absurd g₁.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_lip n (γ * p.ell) r₀ hρr
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgScalars_size Pr p κ T R γ c r₀ n
  obtain ⟨Cbl, hCbl0, hCbl⟩ := reg_bgScalars_lip Pr p κ T R γ c r₀ n
  have hu := fun l : ℕ ↦ reg_uMpres_size Pr p κ N T R γ c r₀ l n
  choose Cu hCu0 hCu using hu
  have hul := fun l : ℕ ↦ reg_uMpres_lip Pr p κ N T R γ c r₀ l n
  choose Lu hLu0 hLu using hul
  have hSU0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hCu0 l) hβ
  have hSLu0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Lu l) := Finset.sum_nonneg fun l _ ↦ hLu0 l
  refine ⟨2 * Cs * (Cb * (∑ l ∈ Finset.range (Lmax + 1), Lu l) * (1 + β) +
      Cbl * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)), by positivity,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hT
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have hX0 : 0 ≤ (βd + β * δ) := by positivity
  have hZ₂' := reg_aux_levelsPkg_era htIn hZ₂
  have hB₂ : LevelsBand Lmax Z₂ j := reg_aux_levelsBand_of_diff hB hD
  have hS₂' : LevelsSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) β Z₂ j := by rw [← htIn]; exact hS₂
  have hK₁ := seedSupp_subset g₁
  have hK₂ : ∀ t ∈ Icc B₁.tIn τ, Raw.seedSupp Pr p B₂ D₂ t ⊆ closedBall (0 : R2) (γ * p.ell) :=
    fun t ht ↦ seedSupp_subset g₂ t (htIn ▸ ht)
  have hU₁ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁)
      (uMpres p.M D₁.X N (Z₁ j).om m) :=
    fun m ↦ reg_uMpres_pkg g₁ N (Z₁ j).om (hZ₁.om j le_rfl) m
  have hU₂ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂)
      (uMpres p.M D₂.X N (Z₂ j).om m) :=
    fun m ↦ reg_aux_presPkg_era htIn (reg_uMpres_pkg g₂ N (Z₂ j).om (hZ₂'.om j le_rfl) m)
  have sU₁ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)
      (uMpres p.M D₁.X N (Z₁ j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU₁ m) (hB.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβ)
      (fun l _ q s hs ↦ hCu l B₁ D₁ τ hT g₁ (Z₁ j).om β hβ (hZ₁.om j le_rfl)
        (eo ▸ hS₁.om j le_rfl) m q s hs)
  have sU₂ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)
      (uMpres p.M D₂.X N (Z₂ j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU₂ m) (hB₂.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβ)
      (fun l _ q s hs ↦ hCu l B₂ D₂ τ hT₂ g₂ (Z₂ j).om β hβ (hZ₂'.om j le_rfl)
        (eo ▸ hS₂'.om j le_rfl) m q s
        (htIn ▸ hs))
  have eU : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n
      ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) (uMpres p.M D₁.X N (Z₁ j).om m)
      (uMpres p.M D₂.X N (Z₂ j).om m) := fun m ↦
    reg_aux_presDiff_le (reg_aux_presDiff_of_bands (hU₁ m) (hU₂ m) (hD.om j le_rfl).1
      (hB.om j le_rfl) _
      (fun l ↦ mul_nonneg (hLu0 l) hX0)
      (fun l _ q s hs ↦ hLu l B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl (Z₁ j).om
        (Z₂ j).om β βd hβ hβd
        (hZ₁.om j le_rfl) (hZ₂.om j le_rfl) (eo ▸ hS₁.om j le_rfl) (eo ▸ hS₂.om j le_rfl)
          (eo ▸ hD.om j le_rfl)
        m q s hs)) (Finset.sum_mul _ _ _).ge
  have fam₂ : ∀ m : Fin 2, SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦
      pd m (B₂.PMTh p.M t) x - pd m (B₂.PMTh 1 t) x) :=
    fun m ↦ by rw [htIn]; exact (reg_bgScalars_fam g₂ m).1
  have sm : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n
      (Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) +
        Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)))
      (Analysis.Pres.smulFun (fun t x ↦ pd m (B₁.PMTh p.M t) x - pd m (B₁.PMTh 1 t) x)
        (uMpres p.M D₁.X N (Z₁ j).om m))
      (Analysis.Pres.smulFun (fun t x ↦ pd m (B₂.PMTh p.M t) x - pd m (B₂.PMTh 1 t) x)
        (uMpres p.M D₂.X N (Z₂ j).om m)) :=
    fun m ↦ hCs (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (Raw.seedSupp Pr p B₂ D₂) _ _ _ _ Cb
      (Cbl * δ) (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)
      ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) hCb0 (mul_nonneg hCbl0 hδ) hSU0
        (mul_nonneg hSLu0 hX0) hK₁ hK₂ (reg_bgScalars_fam g₁ m).1
      (fam₂ m) (fun t ht ↦ (hCb B₁ D₁ τ hT g₁ m t ht).1) (fun t ht ↦
        (hCb B₂ D₂ τ hT₂ g₂ m t (htIn ▸ ht)).1)
      (fun t ht ↦ (hCbl B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl m t ht).1) (hU₁ m) (hU₂ m)
        (sU₁ m) (sU₂ m) (eU m)
  have hnn : 0 ≤ Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) +
      Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)) := by positivity
  have tot := reg_add_lip hnn hnn (reg_smulFun_pkg (reg_bgScalars_fam g₁ 0).1 (hU₁ 0))
    (reg_smulFun_pkg (reg_bgScalars_fam g₁ 1).1 (hU₁ 1)) (reg_smulFun_pkg (fam₂ 0) (hU₂ 0))
    (reg_smulFun_pkg (fam₂ 1) (hU₂ 1)) (sm 0) (sm 1)
  refine reg_aux_presDiff_le tot ?_
  have hX : (βd + β * δ) ≤ (1 + β) * (βd + δ) := by nlinarith [mul_nonneg hβ hβd]
  have h1 : Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) ≤
      Cb * (∑ l ∈ Finset.range (Lmax + 1), Lu l) * (1 + β) * (βd + δ) := by
    have := mul_le_mul_of_nonneg_left hX (mul_nonneg hCb0 hSLu0)
    calc Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) =
          Cb * (∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ) := by ring
      _ ≤ Cb * (∑ l ∈ Finset.range (Lmax + 1), Lu l) * ((1 + β) * (βd + δ)) := this
      _ = Cb * (∑ l ∈ Finset.range (Lmax + 1), Lu l) * (1 + β) * (βd + δ) := by ring
  have h2 : Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) ≤
      Cbl * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) * (βd + δ) := by
    have : δ ≤ βd + δ := by linarith
    nlinarith [mul_nonneg hCbl0 hSU0]
  nlinarith [h1, h2, hCs0]

/-- The frozen-wave temperature error `FtTh_frozen` of packaged pieces is packaged with the
transported seed support. -/
private theorem reg_FtTh_frozen_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) {Z : ℕ → Pres2} {j : ℕ}
    (hZ : LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.FtTh_frozen B D N Z j) := by
  have hU : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (uMpres p.M D.X N (Z j).om m) :=
    fun m ↦ reg_uMpres_pkg h N (Z j).om (hZ.om j le_rfl) m
  have hF : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (uFrPres (D.xi N) (Z j).om m) :=
    fun m ↦ reg_uFrPres_pkg h N (Z j).om (hZ.om j le_rfl) m
  have hG : ∀ m : Fin 2, SmoothFam (Icc B.tIn τ) univ (fun t (_ : R2) ↦ B.G t m) :=
    fun m ↦ smoothFam_const univ (reg_bgScalars_fam h m).2.2.2
  exact reg_add_pkg (reg_smulFun_pkg (hG 0) (reg_add_pkg (hU 0) (reg_neg_pkg (hF 0))))
    (reg_smulFun_pkg (hG 1) (reg_add_pkg (hU 1) (reg_neg_pkg (hF 1))))

/-- The frozen-wave temperature error `FtTh_frozen` has at most `2 Lmax` harmonics when the pieces
have at most `Lmax`. -/
private theorem reg_FtTh_frozen_band {p : LayerParams} (B : Background) (D : KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Pres2} {j : ℕ} (hZ : LevelsBand Lmax Z j) :
    (Raw.Def46.FtTh_frozen B D N Z j).L ≤ 2 * Lmax := by
  have h4 := hZ.om j le_rfl
  simp only [Raw.Def46.FtTh_frozen, Analysis.Pres.add, Analysis.Pres.smulFun,
      Analysis.Pres.neg, uMpres, uFrPres]
  omega

/-- The frozen-wave temperature error `FtTh_frozen` is bounded in `C^n` by a constant `C` when the
pieces are packaged, have at most `Lmax` harmonics and size `β` in `C^{n + 2M + 1}`, uniformly over
data with `RegData` on intervals of length at most `T`. -/
private theorem reg_FtTh_frozen_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (Z : ℕ → Pres2),
      LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j → LevelsBand Lmax Z j →
      LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      PresSize (Icc B.tIn τ) n C (Raw.Def46.FtTh_frozen B D N Z j) := by
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B D τ _ h Z _ _ _ ↦ absurd h.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgScalars_size Pr p κ T R γ c r₀ n
  obtain ⟨Cf, hCf0, hCf⟩ := reg_uFrPres_size Pr p κ N T R γ c r₀ n
  have hu := fun l : ℕ ↦ reg_uMpres_size Pr p κ N T R γ c r₀ l n
  choose Cu hCu0 hCu using hu
  have hSU0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hCu0 l) hβ
  refine ⟨Cs * Cb * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * β) + Cf * β) +
      Cs * Cb * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * β) + Cf * β), by positivity,
    fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have le0 : n ≤ n + (2 * p.M + 1) := by omega
  have hK := seedSupp_subset h
  have hU : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (uMpres p.M D.X N (Z j).om m) :=
    fun m ↦ reg_uMpres_pkg h N (Z j).om (hZ.om j le_rfl) m
  have hF : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (uFrPres (D.xi N) (Z j).om m) :=
    fun m ↦ reg_uFrPres_pkg h N (Z j).om (hZ.om j le_rfl) m
  have hG : ∀ m : Fin 2, SmoothFam (Icc B.tIn τ) univ (fun t (_ : R2) ↦ B.G t m) :=
    fun m ↦ smoothFam_const univ (reg_bgScalars_fam h m).2.2.2
  have sU : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)
      (uMpres p.M D.X N (Z j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU m) (hB.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβ)
      (fun l _ q s hs ↦ hCu l B D τ hT h (Z j).om β hβ (hZ.om j le_rfl)
        (eo ▸ hS.om j le_rfl) m q s hs)
  have sF : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (Cf * β) (uFrPres (D.xi N) (Z j).om m) :=
    fun m l q s hs ↦
    hCf B D τ hT h (Z j).om β hβ (hZ.om j le_rfl)
      (reg_aux_presSize_order le0 (hS.om j le_rfl)) l m q s hs
  have sI : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n
      ((∑ l ∈ Finset.range (Lmax + 1), Cu l * β) + Cf * β)
      (Analysis.Pres.add (uMpres p.M D.X N (Z j).om m)
        (Analysis.Pres.neg (uFrPres (D.xi N) (Z j).om m))) :=
    fun m ↦ reg_add_size hSU0 (by positivity) (hU m) (reg_neg_pkg (hF m)) (sU m)
      (reg_neg_size (sF m))
  have hGb : ∀ m : Fin 2, ∀ t ∈ Icc B.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ B.G t m) t) ≤
      ENNReal.ofReal Cb := fun m t ht ↦
    (cnormOn_const_le _ n (B.G t m)).trans (ENNReal.ofReal_le_ofReal (hCb B D τ hT h m t ht).2.2.2)
  have sm : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n
      (Cs * Cb * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * β) + Cf * β))
      (Analysis.Pres.smulFun (fun t (_ : R2) ↦ B.G t m)
        (Analysis.Pres.add (uMpres p.M D.X N (Z j).om m)
          (Analysis.Pres.neg (uFrPres (D.xi N) (Z j).om m)))) :=
    fun m ↦ hCs (Icc B.tIn τ) (Raw.seedSupp Pr p B D) _ _ Cb
      ((∑ l ∈ Finset.range (Lmax + 1), Cu l * β) + Cf * β) hCb0 (by positivity) hK (hG m)
      (hGb m) (reg_add_pkg (hU m) (reg_neg_pkg (hF m))) (sI m)
  exact reg_add_size (by positivity) (by positivity)
      (reg_smulFun_pkg (hG 0) (reg_add_pkg (hU 0) (reg_neg_pkg (hF 0))))
    (reg_smulFun_pkg (hG 1) (reg_add_pkg (hU 1) (reg_neg_pkg (hF 1)))) (sm 0) (sm 1)

/-- The frozen-wave temperature error `FtTh_frozen` is Lipschitz. For `δ`-close data with `RegData`
and pieces of size `β` in `C^{n + 2M + 1}` that differ by `βd` in `C^{n + 2M + 1}`, the frozen-wave
temperature error differs by at most `L (βd + δ)` in `C^n`. -/
private theorem reg_FtTh_frozen_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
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
      PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.FtTh_frozen B₁ D₁ N Z₁ j)
        (Raw.Def46.FtTh_frozen B₂ D₂ N Z₂ j) := by
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B₁ B₂ D₁ D₂ τ _ _ _ g₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ absurd g₁.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_lip n (γ * p.ell) r₀ hρr
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgScalars_size Pr p κ T R γ c r₀ n
  obtain ⟨Cbl, hCbl0, hCbl⟩ := reg_bgScalars_lip Pr p κ T R γ c r₀ n
  obtain ⟨Cf, hCf0, hCf⟩ := reg_uFrPres_size Pr p κ N T R γ c r₀ n
  obtain ⟨Lf, hLf0, hLf⟩ := reg_uFrPres_lip Pr p κ N T R γ c r₀ n
  have hu := fun l : ℕ ↦ reg_uMpres_size Pr p κ N T R γ c r₀ l n
  choose Cu hCu0 hCu using hu
  have hul := fun l : ℕ ↦ reg_uMpres_lip Pr p κ N T R γ c r₀ l n
  choose Lu hLu0 hLu using hul
  have hSU0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hCu0 l) hβ
  have hSLu0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Lu l) := Finset.sum_nonneg fun l _ ↦ hLu0 l
  refine ⟨2 * Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) + Lf) * (1 + β) +
      Cbl * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * β) + Cf * β)), by positivity,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hT
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have le0 : n ≤ n + (2 * p.M + 1) := by omega
  have hX0 : 0 ≤ (βd + β * δ) := by positivity
  have hZ₂' := reg_aux_levelsPkg_era htIn hZ₂
  have hB₂ : LevelsBand Lmax Z₂ j := reg_aux_levelsBand_of_diff hB hD
  have hS₂' : LevelsSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) β Z₂ j := by rw [← htIn]; exact hS₂
  have hK₁ := seedSupp_subset g₁
  have hK₂ : ∀ t ∈ Icc B₁.tIn τ, Raw.seedSupp Pr p B₂ D₂ t ⊆ closedBall (0 : R2) (γ * p.ell) :=
    fun t ht ↦ seedSupp_subset g₂ t (htIn ▸ ht)
  have hU₁ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁)
      (uMpres p.M D₁.X N (Z₁ j).om m) :=
    fun m ↦ reg_uMpres_pkg g₁ N (Z₁ j).om (hZ₁.om j le_rfl) m
  have hU₂ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂)
      (uMpres p.M D₂.X N (Z₂ j).om m) :=
    fun m ↦ reg_aux_presPkg_era htIn (reg_uMpres_pkg g₂ N (Z₂ j).om (hZ₂'.om j le_rfl) m)
  have hF₁ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁)
      (uFrPres (D₁.xi N) (Z₁ j).om m) :=
    fun m ↦ reg_uFrPres_pkg g₁ N (Z₁ j).om (hZ₁.om j le_rfl) m
  have hF₂ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂)
      (uFrPres (D₂.xi N) (Z₂ j).om m) :=
    fun m ↦ reg_aux_presPkg_era htIn (reg_uFrPres_pkg g₂ N (Z₂ j).om (hZ₂'.om j le_rfl) m)
  have hG₁ : ∀ m : Fin 2, SmoothFam (Icc B₁.tIn τ) univ (fun t (_ : R2) ↦ B₁.G t m) :=
    fun m ↦ smoothFam_const univ (reg_bgScalars_fam g₁ m).2.2.2
  have hG₂ : ∀ m : Fin 2, SmoothFam (Icc B₁.tIn τ) univ (fun t (_ : R2) ↦ B₂.G t m) :=
    fun m ↦ by rw [htIn]; exact smoothFam_const univ (reg_bgScalars_fam g₂ m).2.2.2
  have sU₁ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)
      (uMpres p.M D₁.X N (Z₁ j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU₁ m) (hB.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβ)
      (fun l _ q s hs ↦ hCu l B₁ D₁ τ hT g₁ (Z₁ j).om β hβ (hZ₁.om j le_rfl)
        (eo ▸ hS₁.om j le_rfl) m q s hs)
  have sU₂ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)
      (uMpres p.M D₂.X N (Z₂ j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU₂ m) (hB₂.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβ)
      (fun l _ q s hs ↦ hCu l B₂ D₂ τ hT₂ g₂ (Z₂ j).om β hβ (hZ₂'.om j le_rfl)
        (eo ▸ hS₂'.om j le_rfl) m q s
        (htIn ▸ hs))
  have sF₁ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (Cf * β) (uFrPres (D₁.xi N) (Z₁ j).om m) :=
    fun m l q s hs ↦
    hCf B₁ D₁ τ hT g₁ (Z₁ j).om β hβ (hZ₁.om j le_rfl)
      (reg_aux_presSize_order le0 (hS₁.om j le_rfl)) l m q s hs
  have sF₂ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (Cf * β) (uFrPres (D₂.xi N) (Z₂ j).om m) :=
    fun m l q s hs ↦
    hCf B₂ D₂ τ hT₂ g₂ (Z₂ j).om β hβ (hZ₂'.om j le_rfl)
      (reg_aux_presSize_order le0 (hS₂'.om j le_rfl)) l m q s
      (htIn ▸ hs)
  have eU : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n
      ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) (uMpres p.M D₁.X N (Z₁ j).om m)
      (uMpres p.M D₂.X N (Z₂ j).om m) := fun m ↦
    reg_aux_presDiff_le (reg_aux_presDiff_of_bands (hU₁ m) (hU₂ m) (hD.om j le_rfl).1
      (hB.om j le_rfl) _
      (fun l ↦ mul_nonneg (hLu0 l) hX0)
      (fun l _ q s hs ↦ hLu l B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl (Z₁ j).om
        (Z₂ j).om β βd hβ hβd
        (hZ₁.om j le_rfl) (hZ₂.om j le_rfl) (eo ▸ hS₁.om j le_rfl) (eo ▸ hS₂.om j le_rfl)
          (eo ▸ hD.om j le_rfl)
        m q s hs)) (Finset.sum_mul _ _ _).ge
  have eF : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n (Lf * (βd + β * δ))
      (uFrPres (D₁.xi N) (Z₁ j).om m)
      (uFrPres (D₂.xi N) (Z₂ j).om m) := fun m ↦
    ⟨(hD.om j le_rfl).1, fun l q s hs ↦
      hLf B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl (Z₁ j).om (Z₂ j).om β βd hβ hβd
      (hZ₁.om j le_rfl) (hZ₂.om j le_rfl) (reg_aux_presSize_order le0 (hS₁.om j le_rfl))
      (reg_aux_presSize_order le0 (hS₂.om j le_rfl))
        (reg_aux_presDiff_order le0 (hD.om j le_rfl)) l m q s hs⟩
  have eI : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n ((∑ l ∈ Finset.range (Lmax + 1), Lu l) *
      (βd + β * δ) + Lf * (βd + β * δ))
      (Analysis.Pres.add (uMpres p.M D₁.X N (Z₁ j).om m)
        (Analysis.Pres.neg (uFrPres (D₁.xi N) (Z₁ j).om m)))
      (Analysis.Pres.add (uMpres p.M D₂.X N (Z₂ j).om m)
        (Analysis.Pres.neg (uFrPres (D₂.xi N) (Z₂ j).om m))) :=
    fun m ↦ reg_add_lip (mul_nonneg hSLu0 hX0) (mul_nonneg hLf0 hX0) (hU₁ m)
      (reg_neg_pkg (hF₁ m)) (hU₂ m)
      (reg_neg_pkg (hF₂ m)) (eU m) (reg_neg_lip (eF m))
  have sI₁ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n
      ((∑ l ∈ Finset.range (Lmax + 1), Cu l * β) + Cf * β)
      (Analysis.Pres.add (uMpres p.M D₁.X N (Z₁ j).om m)
        (Analysis.Pres.neg (uFrPres (D₁.xi N) (Z₁ j).om m))) :=
    fun m ↦ reg_add_size hSU0 (by positivity) (hU₁ m) (reg_neg_pkg (hF₁ m)) (sU₁ m)
      (reg_neg_size (sF₁ m))
  have sI₂ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n
      ((∑ l ∈ Finset.range (Lmax + 1), Cu l * β) + Cf * β)
      (Analysis.Pres.add (uMpres p.M D₂.X N (Z₂ j).om m)
        (Analysis.Pres.neg (uFrPres (D₂.xi N) (Z₂ j).om m))) :=
    fun m ↦ reg_add_size hSU0 (by positivity) (hU₂ m) (reg_neg_pkg (hF₂ m)) (sU₂ m)
      (reg_neg_size (sF₂ m))
  have hGb₁ : ∀ m : Fin 2, ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ B₁.G t m) t) ≤
      ENNReal.ofReal Cb := fun m t ht ↦
    (cnormOn_const_le _ n (B₁.G t m)).trans
      (ENNReal.ofReal_le_ofReal (hCb B₁ D₁ τ hT g₁ m t ht).2.2.2)
  have hGb₂ : ∀ m : Fin 2, ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ B₂.G t m) t) ≤
      ENNReal.ofReal Cb := fun m t ht ↦
    (cnormOn_const_le _ n (B₂.G t m)).trans
      (ENNReal.ofReal_le_ofReal (hCb B₂ D₂ τ hT₂ g₂ m t (htIn ▸ ht)).2.2.2)
  have hGd : ∀ m : Fin 2, ∀ t ∈ Icc B₁.tIn τ, Analysis.cnormOn (ball (0 : R2) r₀) n
      (fun x ↦ (fun t (_ : R2) ↦ B₁.G t m) t x - (fun t (_ : R2) ↦ B₂.G t m) t x) ≤
        ENNReal.ofReal (Cbl * δ) :=
    fun m t ht ↦ (cnormOn_const_le _ n (B₁.G t m - B₂.G t m)).trans
      (ENNReal.ofReal_le_ofReal (hCbl B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl m t ht).2.2.2)
  have sm : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n
      (Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ) + Lf * (βd + β * δ)) +
        Cbl * δ * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * β) + Cf * β)))
      (Analysis.Pres.smulFun (fun t (_ : R2) ↦ B₁.G t m)
        (Analysis.Pres.add (uMpres p.M D₁.X N (Z₁ j).om m)
          (Analysis.Pres.neg (uFrPres (D₁.xi N) (Z₁ j).om m))))
      (Analysis.Pres.smulFun (fun t (_ : R2) ↦ B₂.G t m)
        (Analysis.Pres.add (uMpres p.M D₂.X N (Z₂ j).om m)
          (Analysis.Pres.neg (uFrPres (D₂.xi N) (Z₂ j).om m)))) :=
    fun m ↦ hCs (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (Raw.seedSupp Pr p B₂ D₂) _ _
      _ _ Cb (Cbl * δ)
      ((∑ l ∈ Finset.range (Lmax + 1), Cu l * β) + Cf * β) ((∑ l ∈ Finset.range (Lmax + 1), Lu l) *
        (βd + β * δ) + Lf * (βd + β * δ)) hCb0 (mul_nonneg hCbl0 hδ) (by positivity) (by positivity)
      hK₁ hK₂ (hG₁ m) (hG₂ m) (hGb₁ m) (hGb₂ m) (hGd m)
      (reg_add_pkg (hU₁ m) (reg_neg_pkg (hF₁ m))) (reg_add_pkg (hU₂ m) (reg_neg_pkg (hF₂ m)))
        (sI₁ m) (sI₂ m) (eI m)
  have hnn :
      0 ≤ Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ) + Lf * (βd + β * δ)) +
        Cbl * δ * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * β) + Cf * β)) := by positivity
  have tot := reg_add_lip hnn hnn
    (reg_smulFun_pkg (hG₁ 0) (reg_add_pkg (hU₁ 0) (reg_neg_pkg (hF₁ 0))))
    (reg_smulFun_pkg (hG₁ 1) (reg_add_pkg (hU₁ 1) (reg_neg_pkg (hF₁ 1))))
    (reg_smulFun_pkg (hG₂ 0) (reg_add_pkg (hU₂ 0) (reg_neg_pkg (hF₂ 0))))
    (reg_smulFun_pkg (hG₂ 1) (reg_add_pkg (hU₂ 1) (reg_neg_pkg (hF₂ 1)))) (sm 0) (sm 1)
  refine reg_aux_presDiff_le tot ?_
  have hX : (βd + β * δ) ≤ (1 + β) * (βd + δ) := by nlinarith [mul_nonneg hβ hβd]
  have h1 : Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ) + Lf * (βd + β * δ)) ≤
      Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) + Lf) * (1 + β) * (βd + δ) := by
    have := mul_le_mul_of_nonneg_left hX (mul_nonneg hCb0 (add_nonneg hSLu0 hLf0))
    calc Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ) + Lf * (βd + β * δ)) =
          Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) + Lf) * (βd + β * δ) := by ring
      _ ≤ Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) + Lf) * ((1 + β) * (βd + δ)) := this
      _ = Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) + Lf) * (1 + β) * (βd + δ) := by ring
  have h2 : Cbl * δ * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * β) + Cf * β) ≤
      Cbl * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * β) + Cf * β) * (βd + δ) := by
    have : δ ≤ βd + δ := by linarith
    have h0 : 0 ≤ Cbl * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * β) + Cf * β) := by positivity
    nlinarith
  nlinarith [h1, h2, hCs0]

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

/-- The temperature error `FtTh` passed on by piece `j` of packaged pieces is packaged with the
transported seed support. -/
theorem reg_FtTh_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background} {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) {Z : ℕ → Pres2} {j : ℕ}
    (hZ : LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.FtTh B D N Z j) := by
  exact reg_add_pkg (reg_add_pkg
      (reg_add_pkg (reg_FtTh_quad_pkg h N hZ) (reg_FtTh_taylor_pkg h N hZ))
    (reg_FtTh_frozen_pkg h N hZ)) (reg_FtTh_transport_pkg h hZ)

/-- The temperature error `FtTh` passed on by piece `j` has at most `2 Lmax` harmonics when the
pieces have at most `Lmax`. -/
theorem reg_FtTh_band {p : LayerParams} (B : Background) (D : KinData p.M) (N : ℝ) {Lmax : ℕ}
    {Z : ℕ → Pres2} {j : ℕ} (hZ : LevelsBand Lmax Z j) :
    (Raw.Def46.FtTh B D N Z j).L ≤ 2 * Lmax := by
  have h1 := reg_FtTh_quad_band D N hZ
  have h2 := reg_FtTh_taylor_band B D N hZ
  have h3 := reg_FtTh_frozen_band B D N hZ
  have h4 := reg_FtTh_transport_band (p := p) B hZ
  simp only [Raw.Def46.FtTh, Analysis.Pres.add] at *
  omega

/-- The temperature error `FtTh` passed on by piece `j` is bounded in `C^n` by a constant `C` when
the pieces are packaged, have at most `Lmax` harmonics and size `β` in `C^{n + 2M + 1}`, uniformly
over data with `RegData` on intervals of length at most `T`. -/
theorem reg_FtTh_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (Z : ℕ → Pres2),
      LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j → LevelsBand Lmax Z j →
      LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      PresSize (Icc B.tIn τ) n C (Raw.Def46.FtTh B D N Z j) := by
  obtain ⟨C₁, hC₁, h₁⟩ := reg_FtTh_quad_size Pr p κ N T R γ c r₀ Lmax j n β hβ
  obtain ⟨C₂, hC₂, h₂⟩ := reg_FtTh_taylor_size Pr p κ N T R γ c r₀ Lmax j n β hβ
  obtain ⟨C₃, hC₃, h₃⟩ := reg_FtTh_frozen_size Pr p κ N T R γ c r₀ Lmax j n β hβ
  obtain ⟨C₄, hC₄, h₄⟩ := reg_FtTh_transport_size Pr p κ T R γ c r₀ Lmax j n β hβ
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  have q := reg_FtTh_quad_pkg h N hZ
  have ta := reg_FtTh_taylor_pkg h N hZ
  have fr := reg_FtTh_frozen_pkg h N hZ
  have tr := reg_FtTh_transport_pkg h hZ
  exact reg_add_size (by positivity) hC₄ (reg_add_pkg (reg_add_pkg q ta) fr) tr
    (reg_add_size (by positivity) hC₃ (reg_add_pkg q ta) fr
      (reg_add_size hC₁ hC₂ q ta (h₁ B D τ hT h Z hZ hB hS) (h₂ B D τ hT h Z hZ hB hS))
        (h₃ B D τ hT h Z hZ hB hS))
    (h₄ B D τ hT h Z hZ hB hS)

/-- The temperature error `FtTh` passed on by piece `j` is Lipschitz. For `δ`-close data with
`RegData` and pieces of size `β` in `C^{n + 2M + 1}` that differ by `βd` in `C^{n + 2M + 1}`, the
temperature error differs by at most `L (βd + δ)` in `C^n`. -/
theorem reg_FtTh_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (Lmax j n : ℕ) (β : ℝ)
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
      PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.FtTh B₁ D₁ N Z₁ j)
        (Raw.Def46.FtTh B₂ D₂ N Z₂ j) := by
  obtain ⟨L₁, hL₁, h₁⟩ := reg_FtTh_quad_lip Pr p κ N T R γ c r₀ Lmax j n β hβ
  obtain ⟨L₂, hL₂, h₂⟩ := reg_FtTh_taylor_lip Pr p κ N T R γ c r₀ Lmax j n β hβ
  obtain ⟨L₃, hL₃, h₃⟩ := reg_FtTh_frozen_lip Pr p κ N T R γ c r₀ Lmax j n β hβ
  obtain ⟨L₄, hL₄, h₄⟩ := reg_FtTh_transport_lip Pr p κ T R γ c r₀ Lmax j n β hβ
  refine ⟨L₁ + L₂ + L₃ + L₄, by positivity,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hZ₂' := reg_aux_levelsPkg_era htIn hZ₂
  have q₁ := reg_FtTh_quad_pkg g₁ N hZ₁
  have ta₁ := reg_FtTh_taylor_pkg g₁ N hZ₁
  have fr₁ := reg_FtTh_frozen_pkg g₁ N hZ₁
  have tr₁ := reg_FtTh_transport_pkg g₁ hZ₁
  have q₂ := reg_aux_presPkg_era htIn (reg_FtTh_quad_pkg g₂ N hZ₂')
  have ta₂ := reg_aux_presPkg_era htIn (reg_FtTh_taylor_pkg g₂ N hZ₂')
  have fr₂ := reg_aux_presPkg_era htIn (reg_FtTh_frozen_pkg g₂ N hZ₂')
  have tr₂ := reg_aux_presPkg_era htIn (reg_FtTh_transport_pkg g₂ hZ₂')
  have d₁ := h₁ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have d₂ := h₂ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have d₃ := h₃ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have d₄ := h₄ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have hnn : 0 ≤ βd + δ := add_nonneg hβd hδ
  have e₁ := mul_nonneg hL₁ hnn
  have e₂ := mul_nonneg hL₂ hnn
  have e₃ := mul_nonneg hL₃ hnn
  have e₄ := mul_nonneg hL₄ hnn
  have hs := reg_add_lip (add_nonneg (add_nonneg e₁ e₂) e₃) e₄
      (reg_add_pkg (reg_add_pkg q₁ ta₁) fr₁) tr₁
    (reg_add_pkg (reg_add_pkg q₂ ta₂) fr₂) tr₂
    (reg_add_lip (add_nonneg e₁ e₂) e₃ (reg_add_pkg q₁ ta₁) fr₁ (reg_add_pkg q₂ ta₂) fr₂
      (reg_add_lip e₁ e₂ q₁ ta₁ q₂ ta₂ d₁ d₂) d₃) d₄
  exact reg_aux_presDiff_le hs (le_of_eq (by ring))

/-- The quadratic vorticity error `FtOm_quad` of packaged pieces is packaged with the transported
seed support. -/
theorem reg_FtOm_quad_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) {Z : ℕ → Pres2} {j : ℕ}
    (hZ : LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.FtOm_quad D N Z j) := by
  have hS : ∀ m : ℕ, m ≤ j → PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Def46.sumTo Z m).th ∧
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Def46.sumTo Z m).om :=
    fun m hm ↦ reg_sumTo_pkg Z m (fun i hi ↦ ⟨hZ.th (i + 1) (by omega), hZ.om (i + 1) (by omega)⟩)
  have hom : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Z j).om := hZ.om j le_rfl
  exact reg_Ppos_pkg (reg_add_pkg
    (reg_dot_pkg (fun m ↦ reg_uMpres_pkg h N _ hom m)
      (fun m ↦ reg_presGrad_pkg h N m _ (reg_omToTrig_pkg (hS j le_rfl).2)))
    (reg_dot_pkg (fun m ↦ reg_uMpres_pkg h N _ (hS (j - 1) (Nat.sub_le j 1)).2 m)
      (fun m ↦ reg_presGrad_pkg h N m _ (reg_omToTrig_pkg hom))))

/-- The quadratic vorticity error `FtOm_quad` has at most `2 Lmax` harmonics when the pieces have at
most `Lmax`. -/
theorem reg_FtOm_quad_band {p : LayerParams} (D : KinData p.M) (N : ℝ) {Lmax : ℕ}
    {Z : ℕ → Pres2} {j : ℕ} (hZ : LevelsBand Lmax Z j) :
    (Raw.Def46.FtOm_quad D N Z j).L ≤ 2 * Lmax := by
  obtain ⟨_, hSj⟩ := reg_band_aux_sumTo hZ j le_rfl
  obtain ⟨_, hSj1⟩ := reg_band_aux_sumTo hZ (j - 1) (Nat.sub_le j 1)
  have hj := hZ.om j le_rfl
  change max (max ((Z j).om.L + (Def46.sumTo Z j).om.L) ((Z j).om.L + (Def46.sumTo Z j).om.L))
      (max ((Def46.sumTo Z (j - 1)).om.L + (Z j).om.L)
        ((Def46.sumTo Z (j - 1)).om.L + (Z j).om.L)) ≤ 2 * Lmax
  omega

/-- `reg_aux_presSize_of_bands` with harmonic bounds of the product form `Cf l * b`. -/
theorem reg_FtOm_quad_size_aux_bands {I : Set ℝ} {K : ℝ → Set R2} {n Lb : ℕ} {P : Analysis.Pres}
    (hP : PresPkg I K P) (hL : P.L ≤ Lb) (Cf : ℕ → ℝ) (hC0 : ∀ l, 0 ≤ Cf l) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ l : ℕ, l ≤ Lb → ∀ (q : Fin 2), ∀ s ∈ I, Analysis.cnorm n (P.g l q s) ≤
      ENNReal.ofReal (Cf l * b)) :
    PresSize I n ((∑ l ∈ Finset.range (Lb + 1), Cf l) * b) P := by
  rw [Finset.sum_mul]
  exact reg_aux_presSize_of_bands hP hL (fun l ↦ Cf l * b) (fun l ↦ mul_nonneg (hC0 l) hb0) hb

/-- The quadratic vorticity error `FtOm_quad` is bounded in `C^n` by a constant `C` when the pieces
are packaged, have at most `Lmax` harmonics and size `β` in `C^{n + 2M + 1}`, uniformly over data
with `RegData` on intervals of length at most `T`. -/
theorem reg_FtOm_quad_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (Z : ℕ → Pres2),
      LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j → LevelsBand Lmax Z j →
      LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      PresSize (Icc B.tIn τ) n C (Raw.Def46.FtOm_quad D N Z j) := by
  have hU := fun l : ℕ ↦ reg_uMpres_size Pr p κ N T R γ c r₀ l n
  choose Cf hCf0 hCf using hU
  have hG := fun l : ℕ ↦ reg_presGrad_size Pr p κ N T R γ c r₀ l n
  choose Cg hCg0 hCg using hG
  obtain ⟨Cd, hCd0, hCd⟩ := reg_dot_size n Lmax
  set Cu : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Cf l
  set Cgs : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Cg l
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg (fun l _ ↦ hCf0 l)
  have hCgs0 : 0 ≤ Cgs := Finset.sum_nonneg (fun l _ ↦ hCg0 l)
  set βI : ℝ := ((j : ℝ) + 1) * β
  have hβI0 : 0 ≤ βI := by positivity
  have hββI : β ≤ βI := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have hjβI : ((j - 1 : ℕ) : ℝ) * β ≤ βI := by
    apply mul_le_mul_of_nonneg_right _ hβ
    have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
    linarith
  have hjβI' : (j : ℝ) * β ≤ βI := by linarith
  refine ⟨Cd * (Cu * βI) * (Cgs * βI) + Cd * (Cu * βI) * (Cgs * βI), by positivity, ?_⟩
  intro B D τ hτ h Z hZ hZb hZs
  set I := Icc B.tIn τ
  set K := Raw.seedSupp Pr p B D
  have hn1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
  have hom_pkg : PresPkg I K (Z j).om := hZ.om j le_rfl
  have hom_L : (Z j).om.L ≤ Lmax := hZb.om j le_rfl
  have hom_size : PresSize I (n + 2 * p.M + 1) βI (Z j).om := by
    have h1 := reg_aux_presSize_le (hZs.om j le_rfl) hββI
    rwa [← Nat.add_assoc] at h1
  have hS_pkg : ∀ m : ℕ, m ≤ j → PresPkg I K (Def46.sumTo Z m).th ∧
      PresPkg I K (Def46.sumTo Z m).om :=
    fun m hm ↦ reg_sumTo_pkg Z m (reg_aux_sumTo_hyp hZ hm)
  have hS_size : ∀ m : ℕ, m ≤ j → PresSize I (n + (2 * p.M + 1)) (m * β) (Def46.sumTo Z m).om :=
    fun m hm ↦ (reg_sumTo_size hβ Z m (reg_aux_sumTo_hyp hZ hm) (reg_aux_sumTo_hypS hZs hm)).2
  have hSj1_pkg : PresPkg I K (Def46.sumTo Z (j - 1)).om := (hS_pkg (j - 1) (Nat.sub_le j 1)).2
  have hSj1_L : (Def46.sumTo Z (j - 1)).om.L ≤ Lmax :=
    (reg_band_aux_sumTo hZb (j - 1) (Nat.sub_le j 1)).2
  have hSj1_size : PresSize I (n + 2 * p.M + 1) βI (Def46.sumTo Z (j - 1)).om := by
    have h1 := reg_aux_presSize_le (hS_size (j - 1) (Nat.sub_le j 1)) hjβI
    rwa [← Nat.add_assoc] at h1
  have hSj_pkg : PresPkg I K (omToTrig (Def46.sumTo Z j).om) := reg_omToTrig_pkg (hS_pkg j le_rfl).2
  have hSj_L : (omToTrig (Def46.sumTo Z j).om).L ≤ Lmax := (reg_band_aux_sumTo hZb j le_rfl).2
  have hSj_size : PresSize I (n + 1) βI (omToTrig (Def46.sumTo Z j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hS_size j le_rfl) hjβI'))
  have homT_pkg : PresPkg I K (omToTrig (Z j).om) := reg_omToTrig_pkg hom_pkg
  have homT_L : (omToTrig (Z j).om).L ≤ Lmax := hom_L
  have homT_size : PresSize I (n + 1) βI (omToTrig (Z j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hZs.om j le_rfl) hββI))
  have hUsize : ∀ (P : Analysis.Pres), PresPkg I K P → P.L ≤ Lmax →
      PresSize I (n + 2 * p.M + 1) βI P →
      ∀ m : Fin 2, PresSize I n (Cu * βI) (uMpres p.M D.X N P m) := by
    intro P hP hPL hPs m
    exact reg_FtOm_quad_size_aux_bands (reg_uMpres_pkg h N P hP m) hPL Cf hCf0 βI hβI0
      (fun l _ q s hs ↦ hCf l B D τ hτ h P βI hβI0 hP hPs m q s hs)
  have hVsize : ∀ (P : Analysis.Pres), PresPkg I K P → P.L ≤ Lmax → PresSize I (n + 1) βI P →
      ∀ m : Fin 2, PresSize I n (Cgs * βI) (presGrad D.X N m P) := by
    intro P hP hPL hPs m
    exact reg_FtOm_quad_size_aux_bands (reg_presGrad_pkg h N m P hP) hPL Cg hCg0 βI hβI0
      (fun l _ q s hs ↦ hCg l B D τ hτ h m P βI hβI0 hP hPs q s hs)
  have hdot1 : PresSize I n (Cd * (Cu * βI) * (Cgs * βI))
      (Analysis.Pres.dot (fun m ↦ uMpres p.M D.X N (Z j).om m)
        (fun m ↦ presGrad D.X N m (omToTrig (Def46.sumTo Z j).om))) :=
    hCd I K _ _ (Cu * βI) (Cgs * βI) (by positivity) (by positivity)
      (fun m ↦ ⟨hom_L, hSj_L⟩)
      (fun m ↦ ⟨reg_uMpres_pkg h N _ hom_pkg m, reg_presGrad_pkg h N m _ hSj_pkg⟩)
      (fun m ↦ ⟨hUsize _ hom_pkg hom_L hom_size m, hVsize _ hSj_pkg hSj_L hSj_size m⟩)
  have hdot2 : PresSize I n (Cd * (Cu * βI) * (Cgs * βI))
      (Analysis.Pres.dot (fun m ↦ uMpres p.M D.X N (Def46.sumTo Z (j - 1)).om m)
        (fun m ↦ presGrad D.X N m (omToTrig (Z j).om))) :=
    hCd I K _ _ (Cu * βI) (Cgs * βI) (by positivity) (by positivity)
      (fun m ↦ ⟨hSj1_L, homT_L⟩)
      (fun m ↦ ⟨reg_uMpres_pkg h N _ hSj1_pkg m, reg_presGrad_pkg h N m _ homT_pkg⟩)
      (fun m ↦ ⟨hUsize _ hSj1_pkg hSj1_L hSj1_size m, hVsize _ homT_pkg homT_L homT_size m⟩)
  have hp1 : PresPkg I K (Analysis.Pres.dot (fun m ↦ uMpres p.M D.X N (Z j).om m)
      (fun m ↦ presGrad D.X N m (omToTrig (Def46.sumTo Z j).om))) :=
    reg_dot_pkg (fun m ↦ reg_uMpres_pkg h N _ hom_pkg m) (fun m ↦ reg_presGrad_pkg h N m _ hSj_pkg)
  have hp2 : PresPkg I K (Analysis.Pres.dot (fun m ↦ uMpres p.M D.X N (Def46.sumTo Z (j - 1)).om m)
      (fun m ↦ presGrad D.X N m (omToTrig (Z j).om))) :=
    reg_dot_pkg (fun m ↦ reg_uMpres_pkg h N _ hSj1_pkg m) (fun m ↦
      reg_presGrad_pkg h N m _ homT_pkg)
  exact reg_Ppos_size (reg_add_size (by positivity) (by positivity) hp1 hp2 hdot1 hdot2)

end Evolution
end BoussinesqBlowup
