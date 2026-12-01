/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.Original.Layer.Regularity.RecipeReg
import BoussinesqBlowup.Original.Analysis.Family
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Regularity of the packet operations

Every operation on packets that the recipe uses, from negation and sums to products and dot
products, keeps the smoothness package `PresPkg`, multiplies the size bounds `PresSize` by a
constant and bounds the difference `PresDiff` of the outputs by the sizes and differences of the
inputs (`reg_mul_pkg`, `reg_mul_size`, `reg_mul_lip` and their siblings).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open Layer PDE

/-- The presentation whose slot `s` coefficient is `∑_q requad q (PA_q) (PB_q) s`, that is
`PA sin + PB cos` rewritten in the sine form, harmonic by harmonic. -/
@[expose] def requadPres (PA PB : Analysis.Pres) : Analysis.Pres :=
  ⟨PA.L, fun l s t x ↦ ∑ q : Fin 2, requad q (PA.g l q t x) (PB.g l q t x) s⟩

/-- The zero presentation is packaged, has size `β` and is within `β` of itself, for every `β`. -/
theorem reg_zero (I : Set ℝ) (K : ℝ → Set R2) (n : ℕ) (β : ℝ) :
    PresPkg I K Analysis.Pres.zero ∧ PresSize I n β Analysis.Pres.zero ∧
    PresDiff I n β Analysis.Pres.zero Analysis.Pres.zero := by
  have hg : ∀ (l : ℕ) (q : Fin 2) (s : ℝ), Analysis.Pres.zero.g l q s = fun _ : R2 ↦ (0 : ℝ) :=
    fun _ _ _ ↦ rfl
  have hc : ∀ (l : ℕ) (q : Fin 2) (s : ℝ), Analysis.cnorm n (Analysis.Pres.zero.g l q s) ≤
      ENNReal.ofReal β := by
    intro l q s
    rw [hg, ← Analysis.cnormOn_univ]
    exact (cnormOn_const_le _ _ _).trans (by simp)
  refine ⟨⟨fun _ _ ↦ ?_, fun l q s _ ↦ ?_, fun l _ q s _ x ↦ rfl⟩, fun l q s _ ↦
      hc l q s, rfl, fun l q s _ ↦ ?_⟩
  · exact smoothFam_const univ continuousOn_const
  · rw [hg]; intro x hx; simp [tsupport] at hx
  · simp only [sub_self]; exact (hg l q s) ▸ hc l q s

/-- The negation of a continuous family of smooth functions is such a family. -/
private theorem reg_neg_pkg_aux {I : Set ℝ} {f : ℝ → R2 → ℝ} (hf : SmoothFam I univ f) :
    SmoothFam I univ (fun t x ↦ -f t x) := by
  refine ⟨fun p hp ↦ (hf.smooth p hp).neg, fun w ↦ ?_⟩
  refine ((hf.joint w).neg).congr fun q _ ↦ ?_
  have e : (fun x ↦ -f q.1 x) = fun x ↦ (-1 : ℝ) * f q.1 x := by funext x; ring
  change iteratedPartialDeriv w (fun x ↦ -f q.1 x) q.2 = -iteratedPartialDeriv w (f q.1) q.2
  rw [e, Analysis.iterPartial_const_mul]; simp

/-- Negation keeps `PresPkg`. -/
theorem reg_neg_pkg {I : Set ℝ} {K : ℝ → Set R2} {P : Analysis.Pres} (hP : PresPkg I K P) :
    PresPkg I K (Analysis.Pres.neg P) := by
  refine ⟨fun l q ↦ ?_, fun l q s hs ↦ ?_, fun l hl q s hs x ↦ ?_⟩
  · exact reg_neg_pkg_aux (hP.fam l q)
  · change tsupport (-(P.g l q s)) ⊆ K s
    rw [tsupport_neg]; exact hP.supp l q s hs
  · change -P.g l q s x = 0
    rw [hP.clean l hl q s hs x, neg_zero]

/-- Negation does not change the `C^n` norm. -/
theorem reg_neg_size_aux (n : ℕ) (f : R2 → ℝ) : Analysis.cnorm n (fun x ↦ -f x) =
    Analysis.cnorm n f := by
  have h : (fun x ↦ -f x) = fun x ↦ (-1 : ℝ) * f x := by funext x; ring
  rw [h]
  unfold Analysis.cnorm
  simp_rw [Analysis.iterPartial_const_mul (-1) f]
  simp

/-- Negation keeps `PresSize` with the same bound. -/
theorem reg_neg_size {I : Set ℝ} {n : ℕ} {β : ℝ} {P : Analysis.Pres} (hP : PresSize I n β P) :
    PresSize I n β (Analysis.Pres.neg P) := by
  intro l q s hs
  change Analysis.cnorm n (fun x ↦ -P.g l q s x) ≤ _
  rw [reg_neg_size_aux]; exact hP l q s hs

/-- Negation keeps `PresDiff` with the same bound. -/
theorem reg_neg_lip {I : Set ℝ} {n : ℕ} {βd : ℝ} {P₁ P₂ : Analysis.Pres}
    (h : PresDiff I n βd P₁ P₂) :
    PresDiff I n βd (Analysis.Pres.neg P₁) (Analysis.Pres.neg P₂) := by
  refine ⟨h.1, fun l q s hs ↦ ?_⟩
  have e : (fun x ↦ (Analysis.Pres.neg P₁).g l q s x - (Analysis.Pres.neg P₂).g l q s x)
      = fun x ↦ -(P₁.g l q s x - P₂.g l q s x) := by
    funext x; simp [Analysis.Pres.neg]; ring
  rw [e, reg_neg_size_aux]; exact h.2 l q s hs

/-- Keeping the oscillating harmonics (`Ppos`) keeps `PresPkg`. -/
theorem reg_Ppos_pkg {I : Set ℝ} {K : ℝ → Set R2} {P : Analysis.Pres} (hP : PresPkg I K P) :
    PresPkg I K (Analysis.Pres.Ppos P) := by
  refine ⟨fun l q ↦ ?_, fun l q s hs ↦ ?_, fun l hl q s hs x ↦ ?_⟩
  · by_cases hl : l = 0
    · have e : (Analysis.Pres.Ppos P).g l q = fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ) := by
        funext t x; simp [Analysis.Pres.Ppos, hl]
      rw [e]; exact smoothFam_const univ continuousOn_const
    · have e : (Analysis.Pres.Ppos P).g l q = P.g l q := by
        funext t x; simp [Analysis.Pres.Ppos, hl]
      rw [e]; exact hP.fam l q
  · by_cases hl : l = 0
    · have e : (Analysis.Pres.Ppos P).g l q s = fun (_ : R2) ↦ (0 : ℝ) := by
        funext x; simp [Analysis.Pres.Ppos, hl]
      rw [e]; intro x hx; simp [tsupport] at hx
    · have e : (Analysis.Pres.Ppos P).g l q s = P.g l q s := by
        funext x; simp [Analysis.Pres.Ppos, hl]
      rw [e]; exact hP.supp l q s hs
  · by_cases hl0 : l = 0
    · simp [Analysis.Pres.Ppos, hl0]
    · change (if l = 0 then 0 else P.g l q s x) = 0
      rw [ite_eq_right hl0]; exact hP.clean l hl q s hs x

/-- `Ppos` keeps `PresSize` with the same bound. -/
theorem reg_Ppos_size {I : Set ℝ} {n : ℕ} {β : ℝ} {P : Analysis.Pres} (hP : PresSize I n β P) :
    PresSize I n β (Analysis.Pres.Ppos P) := by
  intro l q s hs
  by_cases hl : l = 0
  · have e : (Analysis.Pres.Ppos P).g l q s = fun (_ : R2) ↦ (0 : ℝ) := by
      funext x; simp [Analysis.Pres.Ppos, hl]
    rw [e, ← Analysis.cnormOn_univ]
    exact (cnormOn_const_le _ _ _).trans (by simp)
  · have e : (Analysis.Pres.Ppos P).g l q s = P.g l q s := by
      funext x; simp [Analysis.Pres.Ppos, hl]
    rw [e]; exact hP l q s hs

/-- `Ppos` keeps `PresDiff` with the same bound. -/
theorem reg_Ppos_lip {I : Set ℝ} {n : ℕ} {βd : ℝ} {P₁ P₂ : Analysis.Pres}
    (h : PresDiff I n βd P₁ P₂) :
    PresDiff I n βd (Analysis.Pres.Ppos P₁) (Analysis.Pres.Ppos P₂) := by
  refine ⟨h.1, fun l q s hs ↦ ?_⟩
  by_cases hl : l = 0
  · have e : (fun x ↦ (Analysis.Pres.Ppos P₁).g l q s x - (Analysis.Pres.Ppos P₂).g l q s x)
        = fun (_ : R2) ↦ (0 : ℝ) := by
      funext x; simp [Analysis.Pres.Ppos, hl]
    rw [e, ← Analysis.cnormOn_univ]
    exact (cnormOn_const_le _ _ _).trans (by simp)
  · have e : (fun x ↦ (Analysis.Pres.Ppos P₁).g l q s x - (Analysis.Pres.Ppos P₂).g l q s x)
        = fun x ↦ P₁.g l q s x - P₂.g l q s x := by
      funext x; simp [Analysis.Pres.Ppos, hl]
    rw [e]; exact h.2 l q s hs

/-- `omToTrig` keeps `PresPkg`. -/
theorem reg_omToTrig_pkg {I : Set ℝ} {K : ℝ → Set R2} {P : Analysis.Pres} (hP : PresPkg I K P) :
    PresPkg I K (omToTrig P) := by
  refine ⟨fun l q ↦ ?_, fun l q s hs ↦ ?_, fun l hl q s hs x ↦ ?_⟩
  · by_cases hq : q = 0
    · have e : (omToTrig P).g l q = fun (t : ℝ) (x : R2) ↦ -P.g l 1 t x := by
        funext t x; simp [omToTrig, hq]
      rw [e]
      exact reg_neg_pkg_aux (hP.fam l 1)
    · have e : (omToTrig P).g l q = fun (t : ℝ) (x : R2) ↦ P.g l 0 t x := by
        funext t x; simp [omToTrig, hq]
      rw [e]
      exact hP.fam l 0
  · by_cases hq : q = 0
    · have e : (omToTrig P).g l q s = -(P.g l 1 s) := by
        funext x; simp [omToTrig, hq]
      rw [e, tsupport_neg]; exact hP.supp l 1 s hs
    · have e : (omToTrig P).g l q s = P.g l 0 s := by
        funext x; simp [omToTrig, hq]
      rw [e]; exact hP.supp l 0 s hs
  · by_cases hq : q = 0
    · simp [omToTrig, hq, hP.clean l hl 1 s hs x]
    · simp [omToTrig, hq, hP.clean l hl 0 s hs x]

/-- `omToTrig` keeps `PresSize` with the same bound. -/
theorem reg_omToTrig_size {I : Set ℝ} {n : ℕ} {β : ℝ} {P : Analysis.Pres} (hP : PresSize I n β P) :
    PresSize I n β (omToTrig P) := by
  intro l q s hs
  by_cases hq : q = 0
  · have e : (omToTrig P).g l q s = fun x ↦ -P.g l 1 s x := by
      funext x; simp [omToTrig, hq]
    rw [e, reg_neg_size_aux]; exact hP l 1 s hs
  · have e : (omToTrig P).g l q s = fun x ↦ P.g l 0 s x := by
      funext x; simp [omToTrig, hq]
    rw [e]; exact hP l 0 s hs

/-- `omToTrig` keeps `PresDiff` with the same bound. -/
theorem reg_omToTrig_lip {I : Set ℝ} {n : ℕ} {βd : ℝ} {P₁ P₂ : Analysis.Pres}
    (h : PresDiff I n βd P₁ P₂) :
    PresDiff I n βd (omToTrig P₁) (omToTrig P₂) := by
  refine ⟨h.1, fun l q s hs ↦ ?_⟩
  by_cases hq : q = 0
  · have e : (fun x ↦ (omToTrig P₁).g l q s x - (omToTrig P₂).g l q s x)
        = fun x ↦ -(P₁.g l 1 s x - P₂.g l 1 s x) := by
      funext x; simp [omToTrig, hq]; ring
    rw [e, reg_neg_size_aux]; exact h.2 l 1 s hs
  · have e : (fun x ↦ (omToTrig P₁).g l q s x - (omToTrig P₂).g l q s x)
        = fun x ↦ P₁.g l 0 s x - P₂.g l 0 s x := by
      funext x; simp [omToTrig, hq]
    rw [e]; exact h.2 l 0 s hs

/-- `trigToOm Q` is the negation of `omToTrig Q`. -/
private theorem trigToOm_eq_neg_omToTrig (Q : Analysis.Pres) :
    trigToOm Q = Analysis.Pres.neg (omToTrig Q) := by
  unfold trigToOm Analysis.Pres.neg omToTrig
  congr 1; funext l q t x; by_cases hq : q = 0 <;> simp [hq]

/-- `trigToOm` keeps `PresPkg`. -/
theorem reg_trigToOm_pkg {I : Set ℝ} {K : ℝ → Set R2} {P : Analysis.Pres} (hP : PresPkg I K P) :
    PresPkg I K (trigToOm P) := by
  rw [trigToOm_eq_neg_omToTrig]; exact reg_neg_pkg (reg_omToTrig_pkg hP)

/-- `trigToOm` keeps `PresSize` with the same bound. -/
theorem reg_trigToOm_size {I : Set ℝ} {n : ℕ} {β : ℝ} {P : Analysis.Pres} (hP : PresSize I n β P) :
    PresSize I n β (trigToOm P) := by
  rw [trigToOm_eq_neg_omToTrig]; exact reg_neg_size (reg_omToTrig_size hP)

/-- `trigToOm` keeps `PresDiff` with the same bound. -/
theorem reg_trigToOm_lip {I : Set ℝ} {n : ℕ} {βd : ℝ} {P₁ P₂ : Analysis.Pres}
    (h : PresDiff I n βd P₁ P₂) :
    PresDiff I n βd (trigToOm P₁) (trigToOm P₂) := by
  rw [trigToOm_eq_neg_omToTrig, trigToOm_eq_neg_omToTrig]; exact reg_neg_lip (reg_omToTrig_lip h)

/-- The coefficients `coef` of a packaged presentation are continuous families, supported in `K s`
and zero above the top index. -/
private theorem reg_add_pkg_aux {I : Set ℝ} {K : ℝ → Set R2} {P : Analysis.Pres}
    (hP : PresPkg I K P)
    (l : ℕ) (q : Fin 2) :
    SmoothFam I univ (P.coef l q) ∧ (∀ s ∈ I, tsupport (P.coef l q s) ⊆ K s) ∧
      (∀ s ∈ I, ∀ x, P.L < l → P.coef l q s x = 0) := by
  by_cases hl : l ≤ P.L
  · have e : P.coef l q = P.g l q := by funext t x; simp [Analysis.Pres.coef, hl]
    rw [e]
    exact ⟨hP.fam l q, hP.supp l q, fun s hs x hl' ↦ hP.clean l hl' q s hs x⟩
  · have e : P.coef l q = fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ) := by
      funext t x; simp [Analysis.Pres.coef, hl]
    rw [e]
    refine ⟨smoothFam_const univ continuousOn_const, fun s _ x hx ↦ ?_, fun _ _ _ _ ↦ rfl⟩
    simp [tsupport] at hx

/-- The sum of two packaged presentations is packaged. -/
theorem reg_add_pkg {I : Set ℝ} {K : ℝ → Set R2} {P Q : Analysis.Pres} (hP : PresPkg I K P)
    (hQ : PresPkg I K Q) :
    PresPkg I K (Analysis.Pres.add P Q) := by
  refine ⟨fun l q ↦ ?_, fun l q s hs ↦ ?_, fun l hl q s hs x ↦ ?_⟩
  · obtain ⟨h1, -, -⟩ := reg_add_pkg_aux hP l q
    obtain ⟨h2, -, -⟩ := reg_add_pkg_aux hQ l q
    change SmoothFam I univ (fun t x ↦ P.coef l q t x + Q.coef l q t x)
    exact smoothFam_add isOpen_univ h1 h2
  · obtain ⟨-, h1, -⟩ := reg_add_pkg_aux hP l q
    obtain ⟨-, h2, -⟩ := reg_add_pkg_aux hQ l q
    change tsupport (fun x ↦ P.coef l q s x + Q.coef l q s x) ⊆ K s
    exact (tsupport_add _ _).trans (union_subset (h1 s hs) (h2 s hs))
  · obtain ⟨-, -, h1⟩ := reg_add_pkg_aux hP l q
    obtain ⟨-, -, h2⟩ := reg_add_pkg_aux hQ l q
    have hl1 : P.L < l := lt_of_le_of_lt (le_max_left _ _) hl
    have hl2 : Q.L < l := lt_of_le_of_lt (le_max_right _ _) hl
    change P.coef l q s x + Q.coef l q s x = 0
    rw [h1 s hs x hl1, h2 s hs x hl2, add_zero]

/-- `PresSize` bounds the coefficients `coef`, not only the functions `g`. -/
private theorem reg_add_size_aux {I : Set ℝ} {n : ℕ} {β : ℝ} {P : Analysis.Pres}
    (hP : PresSize I n β P)
    (l : ℕ) (q : Fin 2)
    (s : ℝ) (hs : s ∈ I) : Analysis.cnorm n (P.coef l q s) ≤ ENNReal.ofReal β := by
  by_cases hl : l ≤ P.L
  · have e : P.coef l q s = P.g l q s := by funext x; simp [Analysis.Pres.coef, hl]
    rw [e]; exact hP l q s hs
  · have e : P.coef l q s = fun (_ : R2) ↦ (0 : ℝ) := by funext x; simp [Analysis.Pres.coef, hl]
    rw [e, ← Analysis.cnormOn_univ]
    exact (cnormOn_const_le _ _ _).trans (by simp)

/-- The sum of presentations of sizes `β` and `β'` has size `β + β'`. -/
theorem reg_add_size {I : Set ℝ} {K : ℝ → Set R2} {n : ℕ} {β β' : ℝ} {P Q : Analysis.Pres}
    (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (hP : PresPkg I K P) (hQ : PresPkg I K Q) (hPs : PresSize I n β P) (hQs : PresSize I n β' Q) :
    PresSize I n (β + β') (Analysis.Pres.add P Q) := by
  intro l q s hs
  obtain ⟨h1, -, -⟩ := reg_add_pkg_aux hP l q
  obtain ⟨h2, -, -⟩ := reg_add_pkg_aux hQ l q
  change Analysis.cnorm n (fun x ↦ P.coef l q s x + Q.coef l q s x) ≤ _
  rw [← Analysis.cnormOn_univ]
  refine cnormOn_add_le isOpen_univ (h1.smooth s hs) (h2.smooth s hs) hβ hβ' ?_ ?_
  · rw [Analysis.cnormOn_univ]; exact reg_add_size_aux hPs l q s hs
  · rw [Analysis.cnormOn_univ]; exact reg_add_size_aux hQs l q s hs

/-- `PresDiff` bounds the differences of the coefficients `coef`. -/
private theorem reg_add_lip_aux {I : Set ℝ} {n : ℕ} {βd : ℝ} {P₁ P₂ : Analysis.Pres}
    (h : PresDiff I n βd P₁ P₂) (l : ℕ)
    (q : Fin 2) (s : ℝ) (hs : s ∈ I) :
    Analysis.cnorm n (fun x ↦ P₁.coef l q s x - P₂.coef l q s x) ≤ ENNReal.ofReal βd := by
  have hL := h.1
  by_cases hl : l ≤ P₁.L
  · have hl2 : l ≤ P₂.L := hL ▸ hl
    have e : (fun x ↦ P₁.coef l q s x - P₂.coef l q s x) = fun x ↦ P₁.g l q s x - P₂.g l q s x := by
      funext x; simp [Analysis.Pres.coef, hl, hl2]
    rw [e]; exact h.2 l q s hs
  · have hl2 : ¬ l ≤ P₂.L := hL ▸ hl
    have e : (fun x ↦ P₁.coef l q s x - P₂.coef l q s x) = fun (_ : R2) ↦ (0 : ℝ) := by
      funext x; simp [Analysis.Pres.coef, hl, hl2]
    rw [e, ← Analysis.cnormOn_univ]
    exact (cnormOn_const_le _ _ _).trans (by simp)

/-- Sums of presentations that differ by `βd` and `βd'` differ by at most `βd + βd'`. -/
theorem reg_add_lip {I : Set ℝ} {K₁ K₂ : ℝ → Set R2} {n : ℕ} {βd βd' : ℝ}
    {P₁ P₂ Q₁ Q₂ : Analysis.Pres}
    (hβd : 0 ≤ βd) (hβd' : 0 ≤ βd')
    (hP₁ : PresPkg I K₁ P₁) (hQ₁ : PresPkg I K₁ Q₁) (hP₂ : PresPkg I K₂ P₂) (hQ₂ : PresPkg I K₂ Q₂)
    (hP : PresDiff I n βd P₁ P₂) (hQ : PresDiff I n βd' Q₁ Q₂) :
    PresDiff I n (βd + βd') (Analysis.Pres.add P₁ Q₁) (Analysis.Pres.add P₂ Q₂) := by
  refine ⟨?_, fun l q s hs ↦ ?_⟩
  · change max P₁.L Q₁.L = max P₂.L Q₂.L
    rw [hP.1, hQ.1]
  obtain ⟨a1, -, -⟩ := reg_add_pkg_aux hP₁ l q
  obtain ⟨b1, -, -⟩ := reg_add_pkg_aux hQ₁ l q
  obtain ⟨a2, -, -⟩ := reg_add_pkg_aux hP₂ l q
  obtain ⟨b2, -, -⟩ := reg_add_pkg_aux hQ₂ l q
  have e : (fun x ↦ (Analysis.Pres.add P₁ Q₁).g l q s x - (Analysis.Pres.add P₂ Q₂).g l q s x)
      = fun x ↦ (P₁.coef l q s x - P₂.coef l q s x) + (Q₁.coef l q s x - Q₂.coef l q s x) := by
    funext x; simp only [Analysis.Pres.add]; ring
  rw [e, ← Analysis.cnormOn_univ]
  refine cnormOn_add_le isOpen_univ ((a1.smooth s hs).sub (a2.smooth s hs))
    ((b1.smooth s hs).sub (b2.smooth s hs)) hβd hβd' ?_ ?_
  · rw [Analysis.cnormOn_univ]; exact reg_add_lip_aux hP l q s hs
  · rw [Analysis.cnormOn_univ]; exact reg_add_lip_aux hQ l q s hs

/-- The partial sum `sumTo Z m` of packaged pieces is packaged. -/
theorem reg_sumTo_pkg {I : Set ℝ} {K : ℝ → Set R2} (Z : ℕ → Pres2) (m : ℕ)
    (hZ : ∀ i : ℕ, i < m → PresPkg I K (Z (i + 1)).th ∧ PresPkg I K (Z (i + 1)).om) :
    PresPkg I K (Def46.sumTo Z m).th ∧ PresPkg I K (Def46.sumTo Z m).om := by
  induction m with
  | zero => exact ⟨(reg_zero I K 0 0).1, (reg_zero I K 0 0).1⟩
  | succ m ih =>
    have ih' := ih (fun i hi ↦ hZ i (Nat.lt_succ_of_lt hi))
    have hm := hZ m (lt_add_one m)
    exact ⟨reg_add_pkg ih'.1 hm.1, reg_add_pkg ih'.2 hm.2⟩

/-- The partial sum of `m` pieces of size `β` has size `m β`. -/
theorem reg_sumTo_size {I : Set ℝ} {K : ℝ → Set R2} {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (Z : ℕ → Pres2) (m : ℕ)
    (hZ : ∀ i : ℕ, i < m → PresPkg I K (Z (i + 1)).th ∧ PresPkg I K (Z (i + 1)).om)
    (hZs : ∀ i : ℕ, i < m → PresSize I n β (Z (i + 1)).th ∧ PresSize I n β (Z (i + 1)).om) :
    PresSize I n (m * β) (Def46.sumTo Z m).th ∧ PresSize I n (m * β) (Def46.sumTo Z m).om := by
  induction m with
  | zero => exact ⟨(reg_zero I K n _).2.1, (reg_zero I K n _).2.1⟩
  | succ m ih =>
    have hZ' : ∀ i : ℕ, i < m → PresPkg I K (Z (i + 1)).th ∧ PresPkg I K (Z (i + 1)).om :=
      fun i hi ↦ hZ i (Nat.lt_succ_of_lt hi)
    have ih' := ih hZ' (fun i hi ↦ hZs i (Nat.lt_succ_of_lt hi))
    have hm := hZ m (lt_add_one m)
    have hms := hZs m (lt_add_one m)
    have hpk := reg_sumTo_pkg Z m hZ'
    have hmβ : 0 ≤ (m : ℝ) * β := mul_nonneg (Nat.cast_nonneg m) hβ
    rw [show ((m + 1 : ℕ) : ℝ) * β = (m : ℝ) * β + β by push_cast; ring]
    exact ⟨reg_add_size hmβ hβ hpk.1 hm.1 ih'.1 hms.1, reg_add_size hmβ hβ hpk.2 hm.2 ih'.2 hms.2⟩

/-- Partial sums of `m` pieces that differ by `βd` differ by at most `m βd`. -/
theorem reg_sumTo_lip {I : Set ℝ} {K₁ K₂ : ℝ → Set R2} {n : ℕ} {βd : ℝ} (hβd : 0 ≤ βd)
    (Z₁ Z₂ : ℕ → Pres2) (m : ℕ)
    (hZ₁ : ∀ i : ℕ, i < m → PresPkg I K₁ (Z₁ (i + 1)).th ∧ PresPkg I K₁ (Z₁ (i + 1)).om)
    (hZ₂ : ∀ i : ℕ, i < m → PresPkg I K₂ (Z₂ (i + 1)).th ∧ PresPkg I K₂ (Z₂ (i + 1)).om)
    (hd : ∀ i : ℕ, i < m → PresDiff I n βd (Z₁ (i + 1)).th (Z₂ (i + 1)).th ∧
      PresDiff I n βd (Z₁ (i + 1)).om (Z₂ (i + 1)).om) :
    PresDiff I n (m * βd) (Def46.sumTo Z₁ m).th (Def46.sumTo Z₂ m).th ∧
      PresDiff I n (m * βd) (Def46.sumTo Z₁ m).om (Def46.sumTo Z₂ m).om := by
  induction m with
  | zero => exact ⟨(reg_zero I K₁ n _).2.2, (reg_zero I K₁ n _).2.2⟩
  | succ m ih =>
    have hZ₁' : ∀ i : ℕ, i < m → PresPkg I K₁ (Z₁ (i + 1)).th ∧ PresPkg I K₁ (Z₁ (i + 1)).om :=
      fun i hi ↦ hZ₁ i (Nat.lt_succ_of_lt hi)
    have hZ₂' : ∀ i : ℕ, i < m → PresPkg I K₂ (Z₂ (i + 1)).th ∧ PresPkg I K₂ (Z₂ (i + 1)).om :=
      fun i hi ↦ hZ₂ i (Nat.lt_succ_of_lt hi)
    have ih' := ih hZ₁' hZ₂' (fun i hi ↦ hd i (Nat.lt_succ_of_lt hi))
    have h1 := hZ₁ m (lt_add_one m)
    have h2 := hZ₂ m (lt_add_one m)
    have hdm := hd m (lt_add_one m)
    have p1 := reg_sumTo_pkg Z₁ m hZ₁'
    have p2 := reg_sumTo_pkg Z₂ m hZ₂'
    have hmβ : 0 ≤ (m : ℝ) * βd := mul_nonneg (Nat.cast_nonneg m) hβd
    rw [show ((m + 1 : ℕ) : ℝ) * βd = (m : ℝ) * βd + βd by push_cast; ring]
    exact ⟨reg_add_lip hmβ hβd p1.1 h1.1 p2.1 h2.1 ih'.1 hdm.1,
      reg_add_lip hmβ hβd p1.2 h1.2 p2.2 h2.2 ih'.2 hdm.2⟩

/-- Differentiating the coefficients keeps `PresPkg`. -/
theorem reg_presGradCoeff_pkg {I : Set ℝ} {K : ℝ → Set R2} {P : Analysis.Pres}
    (hP : PresPkg I K P) (i : Fin 2) :
    PresPkg I K (presGradCoeff i P) := by
  refine ⟨fun l q ↦ ?_, fun l q s hs ↦ ?_, fun l hl q s hs x ↦ ?_⟩
  · exact smoothFam_localOp_aux_pd isOpen_univ (hP.fam l q) i
  · exact (PDE.tsupport_partialDeriv_subset i).trans (hP.supp l q s hs)
  · have e : P.g l q s = fun _ ↦ (0 : ℝ) := funext (hP.clean l hl q s hs)
    change ∂[i] (P.g l q s) x = 0
    rw [e, Analysis.partialDeriv_const]

/-- Differentiating the coefficients turns a size bound in `C^{n+1}` into one in `C^n`. -/
theorem reg_presGradCoeff_size {I : Set ℝ} {n : ℕ} {β : ℝ} {P : Analysis.Pres}
    (hP : PresSize I (n + 1) β P) (i : Fin 2) :
    PresSize I n β (presGradCoeff i P) := by
  intro l q s hs
  change Analysis.cnorm n (∂[i] (P.g l q s)) ≤ _
  rw [← Analysis.cnormOn_univ]
  refine (cnormOn_partialDeriv_le n _ i).trans ?_
  rw [Analysis.cnormOn_univ]; exact hP l q s hs

/-- Differentiating the coefficients turns a difference bound in `C^{n+1}` into one in `C^n`. -/
theorem reg_presGradCoeff_lip {I : Set ℝ} {K₁ K₂ : ℝ → Set R2} {n : ℕ} {βd : ℝ}
    {P₁ P₂ : Analysis.Pres}
    (hP₁ : PresPkg I K₁ P₁) (hP₂ : PresPkg I K₂ P₂) (h : PresDiff I (n + 1) βd P₁ P₂) (i : Fin 2) :
    PresDiff I n βd (presGradCoeff i P₁) (presGradCoeff i P₂) := by
  refine ⟨h.1, fun l q s hs ↦ ?_⟩
  have d1 : Differentiable ℝ (P₁.g l q s) :=
    (contDiffOn_univ.1 ((hP₁.fam l q).smooth s hs)).differentiable (by simp)
  have d2 : Differentiable ℝ (P₂.g l q s) :=
    (contDiffOn_univ.1 ((hP₂.fam l q).smooth s hs)).differentiable (by simp)
  have e : (fun x ↦ (presGradCoeff i P₁).g l q s x - (presGradCoeff i P₂).g l q s x)
      = ∂[i] (fun x ↦ P₁.g l q s x - P₂.g l q s x) := by
    funext x
    change fderiv ℝ (P₁.g l q s) x (e i) - fderiv ℝ (P₂.g l q s) x (e i)
      = fderiv ℝ (fun x ↦ P₁.g l q s x - P₂.g l q s x) x (EuclideanSpace.single i (1 : ℝ))
    rw [fderiv_fun_sub (d1 x) (d2 x)]; rfl
  rw [e, ← Analysis.cnormOn_univ]
  refine (cnormOn_partialDeriv_le n _ i).trans ?_
  rw [Analysis.cnormOn_univ]; exact h.2 l q s hs

/-- The two slots of `requadPres PA PB` written out: `PA₀ - PB₁` and `PB₀ + PA₁`. -/
private theorem reg_requadPres_pkg_aux (PA PB : Analysis.Pres) (l : ℕ) (s : Fin 2) :
    (requadPres PA PB).g l s = if s = 0 then (fun t x ↦ PA.g l 0 t x - PB.g l 1 t x)
      else (fun t x ↦ PB.g l 0 t x + PA.g l 1 t x) := by
  funext t x
  by_cases hs : s = 0
  · subst hs
    simp only [requadPres, requad, Fin.sum_univ_two, ite_true, Fin.isValue, one_ne_zero, ite_false]
    ring
  · have hs1 : s = 1 := by omega
    subst hs1
    simp only [requadPres, requad, Fin.sum_univ_two, ite_true, Fin.isValue, one_ne_zero, ite_false]

/-- `requadPres` of two packaged presentations with the same top index is packaged. -/
theorem reg_requadPres_pkg {I : Set ℝ} {K : ℝ → Set R2} {PA PB : Analysis.Pres} (hL : PB.L = PA.L)
    (hA : PresPkg I K PA) (hB : PresPkg I K PB) : PresPkg I K (requadPres PA PB) := by
  refine ⟨fun l q ↦ ?_, fun l q s hs ↦ ?_, fun l hl q s hs x ↦ ?_⟩
  · rw [reg_requadPres_pkg_aux]
    by_cases hq : q = 0
    · simp only [hq, ite_true]; exact smoothFam_sub isOpen_univ (hA.fam l 0) (hB.fam l 1)
    · simp only [hq, ite_false]; exact smoothFam_add isOpen_univ (hB.fam l 0) (hA.fam l 1)
  · rw [reg_requadPres_pkg_aux]
    by_cases hq : q = 0
    · simp only [hq, ite_true]
      exact (tsupport_sub _ _).trans (union_subset (hA.supp l 0 s hs) (hB.supp l 1 s hs))
    · simp only [hq, ite_false]
      exact (tsupport_add _ _).trans (union_subset (hB.supp l 0 s hs) (hA.supp l 1 s hs))
  · have hlA : PA.L < l := hl
    have hlB : PB.L < l := hL ▸ hl
    rw [reg_requadPres_pkg_aux]
    by_cases hq : q = 0
    · simp only [hq, ite_true, hA.clean l hlA 0 s hs x, hB.clean l hlB 1 s hs x, sub_zero]
    · simp only [hq, ite_false, hA.clean l hlA 1 s hs x, hB.clean l hlB 0 s hs x, add_zero]

/-- `requadPres` of presentations of sizes `β` and `β'` has size `β + β'`. -/
theorem reg_requadPres_size {I : Set ℝ} {K : ℝ → Set R2} {n : ℕ} {β β' : ℝ}
    {PA PB : Analysis.Pres} (hβ : 0 ≤ β)
    (hβ' : 0 ≤ β') (hA : PresPkg I K PA) (hB : PresPkg I K PB) (hAs : PresSize I n β PA)
    (hBs : PresSize I n β' PB) :
    PresSize I n (β + β') (requadPres PA PB) := by
  intro l q s hs
  rw [reg_requadPres_pkg_aux, ← Analysis.cnormOn_univ]
  by_cases hq : q = 0
  · simp only [hq, ite_true]
    refine cnormOn_sub_le isOpen_univ ((hA.fam l 0).smooth s hs)
        ((hB.fam l 1).smooth s hs) hβ hβ' ?_ ?_
    · rw [Analysis.cnormOn_univ]; exact hAs l 0 s hs
    · rw [Analysis.cnormOn_univ]; exact hBs l 1 s hs
  · simp only [hq, ite_false]
    rw [add_comm β β']
    refine cnormOn_add_le isOpen_univ ((hB.fam l 0).smooth s hs)
        ((hA.fam l 1).smooth s hs) hβ' hβ ?_ ?_
    · rw [Analysis.cnormOn_univ]; exact hBs l 0 s hs
    · rw [Analysis.cnormOn_univ]; exact hAs l 1 s hs

/-- `requadPres` of presentations that differ by `βd` and `βd'` differ by at most `βd + βd'`. -/
theorem reg_requadPres_lip {I : Set ℝ} {K₁ K₂ : ℝ → Set R2} {n : ℕ} {βd βd' : ℝ}
    {PA₁ PB₁ PA₂ PB₂ : Analysis.Pres}
    (hβd : 0 ≤ βd) (hβd' : 0 ≤ βd')
    (hA₁ : PresPkg I K₁ PA₁) (hB₁ : PresPkg I K₁ PB₁) (hA₂ : PresPkg I K₂ PA₂)
    (hB₂ : PresPkg I K₂ PB₂)
    (hA : PresDiff I n βd PA₁ PA₂) (hB : PresDiff I n βd' PB₁ PB₂) :
    PresDiff I n (βd + βd') (requadPres PA₁ PB₁) (requadPres PA₂ PB₂) := by
  refine ⟨hA.1, fun l q s hs ↦ ?_⟩
  rw [reg_requadPres_pkg_aux, reg_requadPres_pkg_aux, ← Analysis.cnormOn_univ]
  by_cases hq : q = 0
  · simp only [hq, ite_true]
    have e : (fun x ↦ (PA₁.g l 0 s x - PB₁.g l 1 s x) - (PA₂.g l 0 s x - PB₂.g l 1 s x))
        = fun x ↦ (PA₁.g l 0 s x - PA₂.g l 0 s x) - (PB₁.g l 1 s x - PB₂.g l 1 s x) := by grind
    rw [e]
    refine cnormOn_sub_le isOpen_univ (((hA₁.fam l 0).smooth s hs).sub ((hA₂.fam l 0).smooth s hs))
      (((hB₁.fam l 1).smooth s hs).sub ((hB₂.fam l 1).smooth s hs)) hβd hβd' ?_ ?_
    · rw [Analysis.cnormOn_univ]; exact hA.2 l 0 s hs
    · rw [Analysis.cnormOn_univ]; exact hB.2 l 1 s hs
  · simp only [hq, ite_false]
    have e : (fun x ↦ (PB₁.g l 0 s x + PA₁.g l 1 s x) - (PB₂.g l 0 s x + PA₂.g l 1 s x))
        = fun x ↦ (PA₁.g l 1 s x - PA₂.g l 1 s x) + (PB₁.g l 0 s x - PB₂.g l 0 s x) := by grind
    rw [e]
    refine cnormOn_add_le isOpen_univ (((hA₁.fam l 1).smooth s hs).sub ((hA₂.fam l 1).smooth s hs))
      (((hB₁.fam l 0).smooth s hs).sub ((hB₂.fam l 0).smooth s hs)) hβd hβd' ?_ ?_
    · rw [Analysis.cnormOn_univ]; exact hA.2 l 1 s hs
    · rw [Analysis.cnormOn_univ]; exact hB.2 l 0 s hs

/-- Multiplying a packaged presentation by a continuous family of smooth functions keeps it
packaged. -/
theorem reg_smulFun_pkg {I : Set ℝ} {K : ℝ → Set R2} {a : ℝ → R2 → ℝ} {P : Analysis.Pres}
    (ha : SmoothFam I univ a)
    (hP : PresPkg I K P) : PresPkg I K (Analysis.Pres.smulFun a P) := by
  refine ⟨fun l q ↦ ?_, fun l q s hs ↦ ?_, fun l hl q s hs x ↦ ?_⟩
  · exact smoothFam_mul isOpen_univ ha (hP.fam l q)
  · exact tsupport_mul_subset_right.trans (hP.supp l q s hs)
  · change a s x * P.g l q s x = 0
    rw [hP.clean l hl q s hs x, mul_zero]

/-- A function supported in a set inside the closed ball of radius `ρ` vanishes outside that ball.
-/
private theorem reg_smulFun_size_aux {K : Set R2} {g : R2 → ℝ} {ρ : ℝ}
    (hK : K ⊆ closedBall (0 : R2) ρ)
    (hg : tsupport g ⊆ K) : ∀ x : R2, ρ < ‖x‖ → g x = 0 := by
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have h := hK (hg hmem)
  rw [mem_closedBall_zero_iff] at h
  linarith

/-- A `C^n` bound on the plane is a `C^n` bound on any ball. -/
private theorem reg_smulFun_size_aux2 {n : ℕ} {g : R2 → ℝ} {β : ℝ} (r : ℝ)
    (h : Analysis.cnorm n g ≤ ENNReal.ofReal β) :
    Analysis.cnormOn (ball (0 : R2) r) n g ≤ ENNReal.ofReal β :=
  ((Analysis.cnormOn_mono_set (subset_univ _) n g).trans (Analysis.cnormOn_univ n g).le).trans h

/-- Multiplying a packaged presentation of size `β`, supported in the ball of radius `ρ`, by a
family with `C^n` norm at most `α` on a larger ball gives size `C α β`. -/
theorem reg_smulFun_size (n : ℕ) (ρ r : ℝ) (hρr : ρ < r) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I : Set ℝ) (K : ℝ → Set R2) (a : ℝ → R2 → ℝ) (P : Analysis.Pres) (α β : ℝ), 0 ≤ α → 0 ≤ β →
      (∀ t ∈ I, K t ⊆ closedBall (0 : R2) ρ) → SmoothFam I univ a →
      (∀ t ∈ I, Analysis.cnormOn (ball (0 : R2) r) n (a t) ≤ ENNReal.ofReal α) →
      PresPkg I K P → PresSize I n β P →
      PresSize I n (C * α * β) (Analysis.Pres.smulFun a P) := by
  refine ⟨2 ^ n, by positivity, ?_⟩
  intro I K a P α β hα hβ hK ha haα hP hPs l q s hs
  have hvan : ∀ x : R2, ρ < ‖x‖ → (Analysis.Pres.smulFun a P).g l q s x = 0 := by
    intro x hx
    change a s x * P.g l q s x = 0
    rw [reg_smulFun_size_aux (hK s hs) (hP.supp l q s hs) x hx, mul_zero]
  rw [cnorm_eq_cnormOn_ball_of_vanish hρr hvan n]
  change Analysis.cnormOn (ball (0 : R2) r) n (fun x ↦ a s x * P.g l q s x) ≤
      ENNReal.ofReal (2 ^ n * α * β)
  exact cnormOn_mul_le isOpen_ball ((ha.smooth s hs).mono (subset_univ _))
    (((hP.fam l q).smooth s hs).mono (subset_univ _)) hα hβ (haα s hs)
      (reg_smulFun_size_aux2 r (hPs l q s hs))

/-- The difference bound for products with a multiplier: `C (α βd + αd β)`, where `αd` bounds the
difference of the multipliers on a ball and `βd` that of the presentations. -/
theorem reg_smulFun_lip (n : ℕ) (ρ r : ℝ) (hρr : ρ < r) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I : Set ℝ) (K₁ K₂ : ℝ → Set R2) (a₁ a₂ : ℝ → R2 → ℝ) (P₁ P₂ : Analysis.Pres) (α αd β βd : ℝ),
      0 ≤ α → 0 ≤ αd → 0 ≤ β → 0 ≤ βd →
      (∀ t ∈ I, K₁ t ⊆ closedBall (0 : R2) ρ) → (∀ t ∈ I, K₂ t ⊆ closedBall (0 : R2) ρ) →
      SmoothFam I univ a₁ → SmoothFam I univ a₂ →
      (∀ t ∈ I, Analysis.cnormOn (ball (0 : R2) r) n (a₁ t) ≤ ENNReal.ofReal α) →
      (∀ t ∈ I, Analysis.cnormOn (ball (0 : R2) r) n (a₂ t) ≤ ENNReal.ofReal α) →
      (∀ t ∈ I, Analysis.cnormOn (ball (0 : R2) r) n (fun x ↦ a₁ t x - a₂ t x) ≤
        ENNReal.ofReal αd) →
      PresPkg I K₁ P₁ → PresPkg I K₂ P₂ → PresSize I n β P₁ → PresSize I n β P₂ →
      PresDiff I n βd P₁ P₂ →
      PresDiff I n (C * (α * βd + αd * β)) (Analysis.Pres.smulFun a₁ P₁)
        (Analysis.Pres.smulFun a₂ P₂) := by
  refine ⟨2 ^ n, by positivity, ?_⟩
  intro I K₁ K₂ a₁ a₂ P₁ P₂ α αd β βd hα hαd hβ hβd hK₁ hK₂ ha₁ ha₂ ha₁α _ had hP₁ hP₂ _ hP₂s hd
  refine ⟨hd.1, fun l q s hs ↦ ?_⟩
  have v1 := reg_smulFun_size_aux (hK₁ s hs) (hP₁.supp l q s hs)
  have v2 := reg_smulFun_size_aux (hK₂ s hs) (hP₂.supp l q s hs)
  have e : (fun x ↦ (Analysis.Pres.smulFun a₁ P₁).g l q s x -
      (Analysis.Pres.smulFun a₂ P₂).g l q s x)
      = fun x ↦ a₁ s x * (P₁.g l q s x - P₂.g l q s x) + (a₁ s x - a₂ s x) * P₂.g l q s x := by
    funext x; simp only [Analysis.Pres.smulFun]; ring
  have hvan : ∀ x : R2, ρ < ‖x‖ →
      (fun x ↦ a₁ s x * (P₁.g l q s x - P₂.g l q s x) +
        (a₁ s x - a₂ s x) * P₂.g l q s x) x = 0 := by
    grind
  rw [e, cnorm_eq_cnormOn_ball_of_vanish hρr hvan n,
    show (2 : ℝ) ^ n * (α * βd + αd * β) = 2 ^ n * α * βd + 2 ^ n * αd * β by ring]
  have sa₁ : ContDiffOn ℝ ∞ (a₁ s) (ball (0 : R2) r) := (ha₁.smooth s hs).mono (subset_univ _)
  have sa₂ : ContDiffOn ℝ ∞ (a₂ s) (ball (0 : R2) r) := (ha₂.smooth s hs).mono (subset_univ _)
  have sg₁ : ContDiffOn ℝ ∞ (P₁.g l q s) (ball (0 : R2) r) :=
    ((hP₁.fam l q).smooth s hs).mono (subset_univ _)
  have sg₂ : ContDiffOn ℝ ∞ (P₂.g l q s) (ball (0 : R2) r) :=
    ((hP₂.fam l q).smooth s hs).mono (subset_univ _)
  refine cnormOn_add_le isOpen_ball (sa₁.mul (sg₁.sub sg₂)) ((sa₁.sub sa₂).mul sg₂) (by positivity)
    (by positivity) ?_ ?_
  · exact cnormOn_mul_le isOpen_ball sa₁ (sg₁.sub sg₂) hα hβd (ha₁α s hs)
      (reg_smulFun_size_aux2 r (hd.2 l q s hs))
  · exact cnormOn_mul_le isOpen_ball (sa₁.sub sa₂) sg₂ hαd hβ (had s hs)
      (reg_smulFun_size_aux2 r (hP₂s l q s hs))

/-- Multiplying both parts of a presentation by a continuous function of time keeps them packaged.
-/
theorem reg_smulTime_pkg {I : Set ℝ} {K : ℝ → Set R2} {w : ℝ → ℝ} {P : Pres2}
    (hw : ContinuousOn w I)
    (hth : PresPkg I K P.th) (hom : PresPkg I K P.om) :
    PresPkg I K (Pres2.smulTime w P).th ∧ PresPkg I K (Pres2.smulTime w P).om := by
  exact ⟨reg_smulFun_pkg (smoothFam_const univ hw) hth,
      reg_smulFun_pkg (smoothFam_const univ hw) hom⟩

/-- A case split on a fixed proposition between two continuous families of smooth functions is such
a family. -/
private theorem reg_mul_pkg_aux_ite {I : Set ℝ} {c : Prop} [Decidable c] {f g : ℝ → R2 → ℝ}
    (hf : SmoothFam I univ f)
    (hg : SmoothFam I univ g) : SmoothFam I univ (fun t x ↦ if c then f t x else g t x) := by
  by_cases hc : c
  · simp only [hc, ite_true]; exact hf
  · simp only [hc, ite_false]; exact hg

/-- The zero function is a continuous family of smooth functions. -/
private theorem reg_mul_pkg_aux_zero (I : Set ℝ) :
    SmoothFam I univ (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) :=
  smoothFam_const univ continuousOn_const

/-- A constant multiple of a continuous family of smooth functions is such a family. -/
private theorem reg_mul_pkg_aux_cmul {I : Set ℝ} (c : ℝ) {f : ℝ → R2 → ℝ}
    (hf : SmoothFam I univ f) :
    SmoothFam I univ (fun t x ↦ c * f t x) :=
  smoothFam_mul isOpen_univ (smoothFam_const univ continuousOn_const) hf

/-- Half of a continuous family of smooth functions is such a family. -/
private theorem reg_mul_pkg_aux_half {I : Set ℝ} {f : ℝ → R2 → ℝ} (hf : SmoothFam I univ f) :
    SmoothFam I univ (fun t x ↦ f t x / 2) := by
  have h : (fun t x ↦ f t x / 2) = fun t x ↦ f t x * (2 : ℝ)⁻¹ := by funext t x; ring
  rw [h]
  exact smoothFam_mul isOpen_univ hf (smoothFam_const univ continuousOn_const)

/-- One term of the product of two presentations, the product-to-sum formula for harmonics `l₁` and
`l₂` landing in harmonic `l`, is a continuous family of smooth functions. -/
private theorem reg_mul_pkg_aux_term {I : Set ℝ} {K : ℝ → Set R2} {P Q : Analysis.Pres}
    (hP : PresPkg I K P)
    (hQ : PresPkg I K Q)
    (l : ℕ) (s : Fin 2) (l₁ l₂ : ℕ) :
    SmoothFam I univ (fun t x ↦
      (if s = 0 then
        ((if l₁ + l₂ =
            l then (P.g l₁ 0 t x * Q.g l₂ 1 t x + P.g l₁ 1 t x * Q.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P.g l₁ 0 t x * Q.g l₂ 1 t x - P.g l₁ 1 t x * Q.g l₂ 0 t x) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P.g l₁ 1 t x * Q.g l₂ 1 t x - P.g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P.g l₁ 1 t x * Q.g l₂ 1 t x + P.g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0)))) := by
  have p0 := hP.fam l₁ 0
  have p1 := hP.fam l₁ 1
  have q0 := hQ.fam l₂ 0
  have q1 := hQ.fam l₂ 1
  have m01 := smoothFam_mul isOpen_univ p0 q1
  have m10 := smoothFam_mul isOpen_univ p1 q0
  have m11 := smoothFam_mul isOpen_univ p1 q1
  have m00 := smoothFam_mul isOpen_univ p0 q0
  have z := reg_mul_pkg_aux_zero I
  exact reg_mul_pkg_aux_ite
    (smoothFam_add isOpen_univ
      (reg_mul_pkg_aux_ite (reg_mul_pkg_aux_half (smoothFam_add isOpen_univ m01 m10)) z)
      (reg_mul_pkg_aux_ite (reg_mul_pkg_aux_half
        (reg_mul_pkg_aux_cmul (((l₁ : ℤ) - l₂).sign : ℝ) (smoothFam_sub isOpen_univ m01 m10))) z))
    (smoothFam_add isOpen_univ
      (reg_mul_pkg_aux_ite (reg_mul_pkg_aux_half (smoothFam_sub isOpen_univ m11 m00)) z)
      (reg_mul_pkg_aux_ite (reg_mul_pkg_aux_half (smoothFam_add isOpen_univ m11 m00)) z))

/-- The product of two packaged presentations is packaged. -/
theorem reg_mul_pkg {I : Set ℝ} {K : ℝ → Set R2} {P Q : Analysis.Pres} (hP : PresPkg I K P)
    (hQ : PresPkg I K Q) :
    PresPkg I K (Analysis.Pres.mul P Q) := by
  classical
  refine ⟨fun l s ↦ ?_, fun l s t ht ↦ ?_, fun l hl s t ht x ↦ ?_⟩
  · change SmoothFam I univ (fun t x ↦ ∑ l₁ ∈ Finset.range (P.L + 1),
        ∑ l₂ ∈ Finset.range (Q.L + 1), _)
    refine smoothFam_sum isOpen_univ _ _ (fun l₁ _ ↦ ?_)
    refine smoothFam_sum isOpen_univ _ _ (fun l₂ _ ↦ ?_)
    exact reg_mul_pkg_aux_term hP hQ l s l₁ l₂
  · set C : Set R2 := ⋃ l₁ ∈ Finset.range (P.L + 1), ⋃ q : Fin 2, tsupport (P.g l₁ q t)
    have hCcl : IsClosed C :=
      isClosed_biUnion_finset fun l₁ _ ↦ isClosed_iUnion_of_finite fun q ↦ isClosed_tsupport _
    have hCK : C ⊆ K t := by
      refine Set.iUnion₂_subset fun l₁ _ ↦ Set.iUnion_subset fun q ↦ hP.supp l₁ q t ht
    refine (closure_minimal (fun x hx ↦ ?_) hCcl).trans hCK
    by_contra hxC
    apply hx
    have hz : ∀ l₁ ∈ Finset.range (P.L + 1), ∀ q : Fin 2, P.g l₁ q t x = 0 := by
      intro l₁ h₁ q
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact hxC (Set.mem_iUnion₂.2 ⟨l₁, h₁, Set.mem_iUnion.2 ⟨q, hmem⟩⟩)
    change (∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1), _) = (0 : ℝ)
    refine Finset.sum_eq_zero fun l₁ h₁ ↦ Finset.sum_eq_zero fun l₂ _ ↦ ?_
    simp [hz l₁ h₁ 0, hz l₁ h₁ 1]
  · change (∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1), _) = (0 : ℝ)
    refine Finset.sum_eq_zero fun l₁ h₁ ↦ Finset.sum_eq_zero fun l₂ h₂ ↦ ?_
    have h₁' := Finset.mem_range.1 h₁
    have h₂' := Finset.mem_range.1 h₂
    have hL : (Analysis.Pres.mul P Q).L = P.L + Q.L := rfl
    rw [hL] at hl
    have ha : l₁ + l₂ ≠ l := by omega
    have hb : ((l₁ : ℤ) - l₂).natAbs ≠ l := by omega
    simp [ha, hb]

/-- A case split between `f` and `0` keeps a `C^n` bound for `f`. -/
private theorem reg_mul_size_aux_ite {n : ℕ} {c : Prop} [Decidable c] {f : R2 → ℝ}
    {b : ℝ} (hb : 0 ≤ b)
    (h : Analysis.cnormOn univ n f ≤ ENNReal.ofReal b) :
    Analysis.cnormOn univ n (fun x ↦ if c then f x else 0) ≤ ENNReal.ofReal b := by
  by_cases hc : c
  · simp only [hc, ite_true]; exact h
  · simp only [hc, ite_false]
    exact (cnormOn_const_le univ n 0).trans (by rw [abs_zero]; exact ENNReal.ofReal_le_ofReal hb)

/-- A case split between a smooth `f` and `0` is smooth. -/
private theorem reg_mul_size_aux_iteC {c : Prop} [Decidable c] {f : R2 → ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (fun x ↦ if c then f x else 0) univ := by
  by_cases hc : c
  · simp only [hc, ite_true]; exact h.contDiffOn
  · simp only [hc, ite_false]; exact contDiffOn_const

/-- Halving turns a `C^n` bound `2m` into `m`, also after multiplying by `σ` with `|σ| ≤ 1`. -/
private theorem reg_mul_size_aux_half {n : ℕ} {F : R2 → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (σ : ℝ) (hσ : |σ| ≤ 1)
    (h : Analysis.cnormOn univ n F ≤ ENNReal.ofReal (m + m)) :
    Analysis.cnormOn univ n (fun x ↦ F x / 2) ≤ ENNReal.ofReal m ∧
      Analysis.cnormOn univ n (fun x ↦ σ * F x / 2) ≤ ENNReal.ofReal m := by
  constructor
  · have e : (fun x ↦ F x / 2) = fun x ↦ (1 / 2 : ℝ) * F x := by funext x; ring
    rw [e]
    refine (cnormOn_const_mul_le (1 / 2 : ℝ) h).trans (le_of_eq ?_)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring_nf
  · have e : (fun x ↦ σ * F x / 2) = fun x ↦ (σ / 2) * F x := by funext x; ring
    rw [e]
    refine (cnormOn_const_mul_le (σ / 2) h).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_div, abs_two]
    nlinarith [abs_nonneg σ]

/-- The `C^n` bound `2 · 2^n β β'` for one product-to-sum term, from bounds `β` and `β'` on the slot
coefficients of the two factors. -/
private theorem reg_mul_size_aux_term {n : ℕ} (p0 p1 q0 q1 : R2 → ℝ) {β β' : ℝ}
    (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (hp0 : ContDiff ℝ ∞ p0) (hp1 : ContDiff ℝ ∞ p1) (hq0 : ContDiff ℝ ∞ q0) (hq1 : ContDiff ℝ ∞ q1)
    (bp0 : Analysis.cnormOn univ n p0 ≤ ENNReal.ofReal β)
    (bp1 : Analysis.cnormOn univ n p1 ≤ ENNReal.ofReal β)
    (bq0 : Analysis.cnormOn univ n q0 ≤ ENNReal.ofReal β')
    (bq1 : Analysis.cnormOn univ n q1 ≤ ENNReal.ofReal β')
    (s : Fin 2) (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂] (σ : ℝ) (hσ : |σ| ≤ 1) :
    Analysis.cnormOn univ n (fun x ↦
      (if s = 0 then
        ((if c₁ then (p0 x * q1 x + p1 x * q0 x) / 2 else 0) +
         (if c₂ then σ * (p0 x * q1 x - p1 x * q0 x) / 2 else 0))
      else
        ((if c₁ then (p1 x * q1 x - p0 x * q0 x) / 2 else 0) +
         (if c₂ then (p1 x * q1 x + p0 x * q0 x) / 2 else 0)))) ≤
      ENNReal.ofReal (2 * (2 ^ n * β * β')) := by
  set m : ℝ := 2 ^ n * β * β' with hmdef
  have hm : 0 ≤ m := by positivity
  have m01 := cnormOn_mul_le isOpen_univ hp0.contDiffOn hq1.contDiffOn hβ hβ' bp0 bq1
  have m10 := cnormOn_mul_le isOpen_univ hp1.contDiffOn hq0.contDiffOn hβ hβ' bp1 bq0
  have m11 := cnormOn_mul_le isOpen_univ hp1.contDiffOn hq1.contDiffOn hβ hβ' bp1 bq1
  have m00 := cnormOn_mul_le isOpen_univ hp0.contDiffOn hq0.contDiffOn hβ hβ' bp0 bq0
  have hF := cnormOn_add_le isOpen_univ (hp0.mul hq1).contDiffOn
      (hp1.mul hq0).contDiffOn hm hm m01 m10
  have hG := cnormOn_sub_le isOpen_univ (hp0.mul hq1).contDiffOn
      (hp1.mul hq0).contDiffOn hm hm m01 m10
  have hF' := cnormOn_sub_le isOpen_univ (hp1.mul hq1).contDiffOn
      (hp0.mul hq0).contDiffOn hm hm m11 m00
  have hG' := cnormOn_add_le isOpen_univ (hp1.mul hq1).contDiffOn
      (hp0.mul hq0).contDiffOn hm hm m11 m00
  have one : |(1 : ℝ)| ≤ 1 := by simp
  have a1 := (reg_mul_size_aux_half hm σ hσ hF).1
  have a2 := (reg_mul_size_aux_half hm σ hσ hG).2
  have a3 := (reg_mul_size_aux_half hm 1 one hF').1
  have a4 := (reg_mul_size_aux_half hm 1 one hG').1
  have c1 : ContDiff ℝ ∞ (fun x ↦ (p0 x * q1 x + p1 x * q0 x) / 2) :=
    ((hp0.mul hq1).add (hp1.mul hq0)).div_const 2
  have c2 : ContDiff ℝ ∞ (fun x ↦ σ * (p0 x * q1 x - p1 x * q0 x) / 2) :=
    (contDiff_const.mul ((hp0.mul hq1).sub (hp1.mul hq0))).div_const 2
  have c3 : ContDiff ℝ ∞ (fun x ↦ (p1 x * q1 x - p0 x * q0 x) / 2) :=
    ((hp1.mul hq1).sub (hp0.mul hq0)).div_const 2
  have c4 : ContDiff ℝ ∞ (fun x ↦ (p1 x * q1 x + p0 x * q0 x) / 2) :=
    ((hp1.mul hq1).add (hp0.mul hq0)).div_const 2
  have h2m : 2 * (2 ^ n * β * β') = m + m := by rw [hmdef]; ring
  rw [h2m]
  by_cases hs : s = 0
  · simp only [hs, ite_true]
    exact cnormOn_add_le isOpen_univ (reg_mul_size_aux_iteC c1) (reg_mul_size_aux_iteC c2) hm hm
      (reg_mul_size_aux_ite hm a1) (reg_mul_size_aux_ite hm a2)
  · simp only [hs, ite_false]
    exact cnormOn_add_le isOpen_univ (reg_mul_size_aux_iteC c3) (reg_mul_size_aux_iteC c4) hm hm
      (reg_mul_size_aux_ite hm a3) (reg_mul_size_aux_ite hm a4)

/-- The product of two packaged presentations with at most `Lmax` harmonics and sizes `β` and `β'`
has size `C β β'`. -/
theorem reg_mul_size (n Lmax : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I : Set ℝ) (K : ℝ → Set R2) (P Q : Analysis.Pres) (β β' : ℝ), 0 ≤ β → 0 ≤ β' →
    P.L ≤ Lmax → Q.L ≤ Lmax →
      PresPkg I K P → PresPkg I K Q → PresSize I n β P → PresSize I n β' Q →
      PresSize I n (C * β * β') (Analysis.Pres.mul P Q) := by
  classical
  refine ⟨2 * 2 ^ n * ((Lmax : ℝ) + 1) ^ 2, by positivity, ?_⟩
  intro I K P Q β β' hβ hβ' hPL hQL hP hQ hPs hQs l s t ht
  rw [← Analysis.cnormOn_univ]
  have cd : ∀ (R : Analysis.Pres), PresPkg I K R → ∀ (l' : ℕ) (q' : Fin 2),
      ContDiff ℝ ∞ (R.g l' q' t) :=
    fun R hR l' q' ↦ contDiffOn_univ.1 ((hR.fam l' q').smooth t ht)
  have bd : ∀ (R : Analysis.Pres) (b : ℝ), PresSize I n b R → ∀ (l' : ℕ) (q' : Fin 2),
      Analysis.cnormOn univ n (R.g l' q' t) ≤ ENNReal.ofReal b :=
    fun R b h l' q' ↦ by rw [Analysis.cnormOn_univ]; exact h l' q' t ht
  have hterm : ∀ l₁ l₂ : ℕ, Analysis.cnormOn univ n (fun x ↦
      (if s = 0 then
        ((if l₁ + l₂ =
            l then (P.g l₁ 0 t x * Q.g l₂ 1 t x + P.g l₁ 1 t x * Q.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P.g l₁ 0 t x * Q.g l₂ 1 t x - P.g l₁ 1 t x * Q.g l₂ 0 t x) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P.g l₁ 1 t x * Q.g l₂ 1 t x - P.g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P.g l₁ 1 t x * Q.g l₂ 1 t x + P.g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0)))) ≤
      ENNReal.ofReal (2 * (2 ^ n * β * β')) := fun l₁ l₂ ↦
    reg_mul_size_aux_term (P.g l₁ 0 t) (P.g l₁ 1 t) (Q.g l₂ 0 t) (Q.g l₂ 1 t) hβ hβ'
      (cd P hP l₁ 0) (cd P hP l₁ 1) (cd Q hQ l₂ 0) (cd Q hQ l₂ 1)
      (bd P β hPs l₁ 0) (bd P β hPs l₁ 1) (bd Q β' hQs l₂ 0) (bd Q β' hQs l₂ 1)
      s _ _ _ (abs_int_sign_le_one _)
  have hsm : ∀ l₁ l₂ : ℕ, ContDiffOn ℝ ∞ (fun x ↦
      (if s = 0 then
        ((if l₁ + l₂ =
            l then (P.g l₁ 0 t x * Q.g l₂ 1 t x + P.g l₁ 1 t x * Q.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P.g l₁ 0 t x * Q.g l₂ 1 t x - P.g l₁ 1 t x * Q.g l₂ 0 t x) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P.g l₁ 1 t x * Q.g l₂ 1 t x - P.g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P.g l₁ 1 t x * Q.g l₂ 1 t x + P.g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0)))) univ :=
    fun l₁ l₂ ↦ (reg_mul_pkg_aux_term hP hQ l s l₁ l₂).smooth t ht
  change Analysis.cnormOn univ n (fun x ↦ ∑ l₁ ∈ Finset.range (P.L + 1),
      ∑ l₂ ∈ Finset.range (Q.L + 1), _) ≤ _
  refine le_trans (cnormOn_sum_le isOpen_univ (Finset.range (P.L + 1)) _
    (fun l₁ _ ↦ ContDiffOn.sum fun l₂ _ ↦ hsm l₁ l₂)
    (fun _ ↦ ((Q.L : ℝ) + 1) * (2 * (2 ^ n * β * β'))) (fun _ _ ↦ by positivity) (fun l₁ _ ↦ ?_)) ?_
  · refine le_trans (cnormOn_sum_le isOpen_univ (Finset.range (Q.L + 1)) _ (fun l₂ _ ↦ hsm l₁ l₂)
      (fun _ ↦ 2 * (2 ^ n * β * β')) (fun _ _ ↦ by positivity)
        (fun l₂ _ ↦ hterm l₁ l₂)) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    have h1 : ((P.L + 1 : ℕ) : ℝ) ≤ Lmax + 1 := by exact_mod_cast Nat.succ_le_succ hPL
    have h2 : (Q.L : ℝ) + 1 ≤ Lmax + 1 := by have := (Nat.cast_le (α := ℝ)).2 hQL; linarith
    calc ((P.L + 1 : ℕ) : ℝ) * (((Q.L : ℝ) + 1) * (2 * (2 ^ n * β * β')))
        ≤ ((Lmax : ℝ) + 1) * (((Lmax : ℝ) + 1) * (2 * (2 ^ n * β * β'))) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
            (by positivity)
      _ = 2 * 2 ^ n * ((Lmax : ℝ) + 1) ^ 2 * β * β' := by ring

/-- The product rule for differences: `‖p q - p' q'‖_{C^n} ≤ 2^n (β βd' + β' βd)`. -/
private theorem reg_mul_lip_aux_prod {n : ℕ} (p p' q q' : R2 → ℝ) {β β' βd βd' : ℝ}
    (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (hβd : 0 ≤ βd) (hβd' : 0 ≤ βd') (hp : ContDiff ℝ ∞ p) (hp' : ContDiff ℝ ∞ p')
    (hq : ContDiff ℝ ∞ q)
    (hq' : ContDiff ℝ ∞ q') (bp : Analysis.cnormOn univ n p ≤ ENNReal.ofReal β)
    (bq' : Analysis.cnormOn univ n q' ≤ ENNReal.ofReal β')
    (dp : Analysis.cnormOn univ n (fun x ↦ p x - p' x) ≤ ENNReal.ofReal βd)
    (dq : Analysis.cnormOn univ n (fun x ↦ q x - q' x) ≤ ENNReal.ofReal βd') :
    Analysis.cnormOn univ n (fun x ↦ p x * q x - p' x * q' x) ≤
      ENNReal.ofReal (2 ^ n * (β * βd' + β' * βd)) := by
  have e : (fun x ↦ p x * q x - p' x * q' x) = fun x ↦
      p x * (q x - q' x) + (p x - p' x) * q' x := by
    grind
  have e2 : 2 ^ n * β * βd' + 2 ^ n * βd * β' = 2 ^ n * (β * βd' + β' * βd) := by ring
  rw [e, ← e2]
  exact cnormOn_add_le isOpen_univ (hp.mul (hq.sub hq')).contDiffOn
      ((hp.sub hp').mul hq').contDiffOn
    (by positivity) (by positivity)
    (cnormOn_mul_le isOpen_univ hp.contDiffOn (hq.sub hq').contDiffOn hβ hβd' bp dq)
    (cnormOn_mul_le isOpen_univ (hp.sub hp').contDiffOn hq'.contDiffOn hβd hβ' dp bq')

/-- The difference bound `2 · 2^n (β βd' + β' βd)` for one product-to-sum term. -/
private theorem reg_mul_lip_aux_term {n : ℕ} (p0 p1 q0 q1 p0' p1' q0' q1' : R2 → ℝ)
    {β β' βd βd' : ℝ}
    (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hβd : 0 ≤ βd) (hβd' : 0 ≤ βd')
    (hp0 : ContDiff ℝ ∞ p0) (hp1 : ContDiff ℝ ∞ p1) (hq0 : ContDiff ℝ ∞ q0) (hq1 : ContDiff ℝ ∞ q1)
    (hp0' : ContDiff ℝ ∞ p0') (hp1' : ContDiff ℝ ∞ p1') (hq0' : ContDiff ℝ ∞ q0')
    (hq1' : ContDiff ℝ ∞ q1')
    (bp0 : Analysis.cnormOn univ n p0 ≤ ENNReal.ofReal β)
    (bp1 : Analysis.cnormOn univ n p1 ≤ ENNReal.ofReal β)
    (bq0' : Analysis.cnormOn univ n q0' ≤ ENNReal.ofReal β')
    (bq1' : Analysis.cnormOn univ n q1' ≤ ENNReal.ofReal β')
    (dp0 : Analysis.cnormOn univ n (fun x ↦ p0 x - p0' x) ≤ ENNReal.ofReal βd)
    (dp1 : Analysis.cnormOn univ n (fun x ↦ p1 x - p1' x) ≤ ENNReal.ofReal βd)
    (dq0 : Analysis.cnormOn univ n (fun x ↦ q0 x - q0' x) ≤ ENNReal.ofReal βd')
    (dq1 : Analysis.cnormOn univ n (fun x ↦ q1 x - q1' x) ≤ ENNReal.ofReal βd')
    (s : Fin 2) (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂] (σ : ℝ) (hσ : |σ| ≤ 1) :
    Analysis.cnormOn univ n (fun x ↦
      (if s = 0 then
        ((if c₁ then (p0 x * q1 x + p1 x * q0 x) / 2 else 0) +
         (if c₂ then σ * (p0 x * q1 x - p1 x * q0 x) / 2 else 0))
      else
        ((if c₁ then (p1 x * q1 x - p0 x * q0 x) / 2 else 0) +
         (if c₂ then (p1 x * q1 x + p0 x * q0 x) / 2 else 0))) -
      (if s = 0 then
        ((if c₁ then (p0' x * q1' x + p1' x * q0' x) / 2 else 0) +
         (if c₂ then σ * (p0' x * q1' x - p1' x * q0' x) / 2 else 0))
      else
        ((if c₁ then (p1' x * q1' x - p0' x * q0' x) / 2 else 0) +
         (if c₂ then (p1' x * q1' x + p0' x * q0' x) / 2 else 0)))) ≤
      ENNReal.ofReal (2 * (2 ^ n * (β * βd' + β' * βd))) := by
  set m : ℝ := 2 ^ n * (β * βd' + β' * βd) with hmdef
  have hm : 0 ≤ m := by positivity
  have d01 := reg_mul_lip_aux_prod p0 p0' q1 q1' hβ hβ' hβd hβd' hp0 hp0' hq1 hq1' bp0 bq1' dp0 dq1
  have d10 := reg_mul_lip_aux_prod p1 p1' q0 q0' hβ hβ' hβd hβd' hp1 hp1' hq0 hq0' bp1 bq0' dp1 dq0
  have d11 := reg_mul_lip_aux_prod p1 p1' q1 q1' hβ hβ' hβd hβd' hp1 hp1' hq1 hq1' bp1 bq1' dp1 dq1
  have d00 := reg_mul_lip_aux_prod p0 p0' q0 q0' hβ hβ' hβd hβd' hp0 hp0' hq0 hq0' bp0 bq0' dp0 dq0
  have s01 : ContDiff ℝ ∞ (fun x ↦ p0 x * q1 x - p0' x * q1' x) := (hp0.mul hq1).sub (hp0'.mul hq1')
  have s10 : ContDiff ℝ ∞ (fun x ↦ p1 x * q0 x - p1' x * q0' x) := (hp1.mul hq0).sub (hp1'.mul hq0')
  have s11 : ContDiff ℝ ∞ (fun x ↦ p1 x * q1 x - p1' x * q1' x) := (hp1.mul hq1).sub (hp1'.mul hq1')
  have s00 : ContDiff ℝ ∞ (fun x ↦ p0 x * q0 x - p0' x * q0' x) := (hp0.mul hq0).sub (hp0'.mul hq0')
  have hF := cnormOn_add_le isOpen_univ s01.contDiffOn s10.contDiffOn hm hm d01 d10
  have hG := cnormOn_sub_le isOpen_univ s01.contDiffOn s10.contDiffOn hm hm d01 d10
  have hF' := cnormOn_sub_le isOpen_univ s11.contDiffOn s00.contDiffOn hm hm d11 d00
  have hG' := cnormOn_add_le isOpen_univ s11.contDiffOn s00.contDiffOn hm hm d11 d00
  have one : |(1 : ℝ)| ≤ 1 := by simp
  have a1 := (reg_mul_size_aux_half hm σ hσ hF).1
  have a2 := (reg_mul_size_aux_half hm σ hσ hG).2
  have a3 := (reg_mul_size_aux_half hm 1 one hF').1
  have a4 := (reg_mul_size_aux_half hm 1 one hG').1
  have c1 : ContDiff ℝ ∞ (fun x ↦
      ((p0 x * q1 x - p0' x * q1' x) + (p1 x * q0 x - p1' x * q0' x)) / 2) :=
    (s01.add s10).div_const 2
  have c2 : ContDiff ℝ ∞ (fun x ↦
      σ * ((p0 x * q1 x - p0' x * q1' x) - (p1 x * q0 x - p1' x * q0' x)) / 2) :=
    (contDiff_const.mul (s01.sub s10)).div_const 2
  have c3 : ContDiff ℝ ∞ (fun x ↦
      ((p1 x * q1 x - p1' x * q1' x) - (p0 x * q0 x - p0' x * q0' x)) / 2) :=
    (s11.sub s00).div_const 2
  have c4 : ContDiff ℝ ∞ (fun x ↦
      ((p1 x * q1 x - p1' x * q1' x) + (p0 x * q0 x - p0' x * q0' x)) / 2) :=
    (s11.add s00).div_const 2
  have e : (fun x ↦
      (if s = 0 then
        ((if c₁ then (p0 x * q1 x + p1 x * q0 x) / 2 else 0) +
         (if c₂ then σ * (p0 x * q1 x - p1 x * q0 x) / 2 else 0))
      else
        ((if c₁ then (p1 x * q1 x - p0 x * q0 x) / 2 else 0) +
         (if c₂ then (p1 x * q1 x + p0 x * q0 x) / 2 else 0))) -
      (if s = 0 then
        ((if c₁ then (p0' x * q1' x + p1' x * q0' x) / 2 else 0) +
         (if c₂ then σ * (p0' x * q1' x - p1' x * q0' x) / 2 else 0))
      else
        ((if c₁ then (p1' x * q1' x - p0' x * q0' x) / 2 else 0) +
         (if c₂ then (p1' x * q1' x + p0' x * q0' x) / 2 else 0)))) =
      fun x ↦
      (if s = 0 then
        ((if c₁ then ((p0 x * q1 x - p0' x * q1' x) + (p1 x * q0 x - p1' x * q0' x)) / 2 else 0) +
         (if c₂ then
            σ * ((p0 x * q1 x - p0' x * q1' x) - (p1 x * q0 x - p1' x * q0' x)) / 2 else 0))
      else
        ((if c₁ then ((p1 x * q1 x - p1' x * q1' x) - (p0 x * q0 x - p0' x * q0' x)) / 2 else 0) +
         (if c₂ then
            ((p1 x * q1 x - p1' x * q1' x) + (p0 x * q0 x - p0' x * q0' x)) / 2 else 0))) := by
    funext x; split_ifs <;> ring
  have h2m : 2 * (2 ^ n * (β * βd' + β' * βd)) = m + m := by rw [hmdef]; ring
  rw [e, h2m]
  by_cases hs : s = 0
  · simp only [hs, ite_true]
    exact cnormOn_add_le isOpen_univ (reg_mul_size_aux_iteC c1) (reg_mul_size_aux_iteC c2) hm hm
      (reg_mul_size_aux_ite hm a1) (reg_mul_size_aux_ite hm a2)
  · simp only [hs, ite_false]
    exact cnormOn_add_le isOpen_univ (reg_mul_size_aux_iteC c3) (reg_mul_size_aux_iteC c4) hm hm
      (reg_mul_size_aux_ite hm a3) (reg_mul_size_aux_ite hm a4)

/-- Products of packaged presentations with at most `Lmax` harmonics that differ by `βd` and `βd'`
differ by at most `C (β βd' + β' βd)`. -/
theorem reg_mul_lip (n Lmax : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I : Set ℝ) (K₁ K₂ : ℝ → Set R2) (P₁ Q₁ P₂ Q₂ : Analysis.Pres) (β β' βd βd' : ℝ),
      0 ≤ β → 0 ≤ β' → 0 ≤ βd → 0 ≤ βd' → P₁.L ≤ Lmax → Q₁.L ≤ Lmax →
      PresPkg I K₁ P₁ → PresPkg I K₁ Q₁ → PresPkg I K₂ P₂ → PresPkg I K₂ Q₂ →
      PresSize I n β P₁ → PresSize I n β P₂ → PresSize I n β' Q₁ → PresSize I n β' Q₂ →
      PresDiff I n βd P₁ P₂ → PresDiff I n βd' Q₁ Q₂ →
      PresDiff I n (C * (β * βd' + β' * βd)) (Analysis.Pres.mul P₁ Q₁)
        (Analysis.Pres.mul P₂ Q₂) := by
  classical
  refine ⟨2 * 2 ^ n * ((Lmax : ℝ) + 1) ^ 2, by positivity, ?_⟩
  intro I K₁ K₂ P₁ Q₁ P₂ Q₂ β β' βd βd' hβ hβ' hβd hβd' hPL hQL hP₁ hQ₁ hP₂ hQ₂ hsP₁
      _ _ hsQ₂ hdP hdQ
  have hLP : P₂.L = P₁.L := hdP.1.symm
  have hLQ : Q₂.L = Q₁.L := hdQ.1.symm
  refine ⟨?_, fun l s t ht ↦ ?_⟩
  · change P₁.L + Q₁.L = P₂.L + Q₂.L
    rw [hLP, hLQ]
  rw [← Analysis.cnormOn_univ]
  have cd : ∀ (R : Analysis.Pres) (K : ℝ → Set R2), PresPkg I K R → ∀ (l' : ℕ) (q' : Fin 2),
      ContDiff ℝ ∞ (R.g l' q' t) :=
    fun R K hR l' q' ↦ contDiffOn_univ.1 ((hR.fam l' q').smooth t ht)
  have bd : ∀ (R : Analysis.Pres) (b : ℝ), PresSize I n b R → ∀ (l' : ℕ) (q' : Fin 2),
      Analysis.cnormOn univ n (R.g l' q' t) ≤ ENNReal.ofReal b :=
    fun R b h l' q' ↦ by rw [Analysis.cnormOn_univ]; exact h l' q' t ht
  have dd : ∀ (R₁ R₂ : Analysis.Pres) (b : ℝ), PresDiff I n b R₁ R₂ → ∀ (l' : ℕ) (q' : Fin 2),
      Analysis.cnormOn univ n (fun x ↦ R₁.g l' q' t x - R₂.g l' q' t x) ≤ ENNReal.ofReal b :=
    fun R₁ R₂ b h l' q' ↦ by rw [Analysis.cnormOn_univ]; exact h.2 l' q' t ht
  have hfun : (fun x ↦ (Analysis.Pres.mul P₁ Q₁).g l s t x - (Analysis.Pres.mul P₂ Q₂).g l s t x) =
      fun x ↦ ∑ l₁ ∈ Finset.range (P₁.L + 1), ∑ l₂ ∈ Finset.range (Q₁.L + 1),
        ((if s = 0 then
        ((if l₁ + l₂ =
            l then (P₁.g l₁ 0 t x * Q₁.g l₂ 1 t x + P₁.g l₁ 1 t x * Q₁.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P₁.g l₁ 0 t x * Q₁.g l₂ 1 t x - P₁.g l₁ 1 t x * Q₁.g l₂ 0 t x) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P₁.g l₁ 1 t x * Q₁.g l₂ 1 t x - P₁.g l₁ 0 t x * Q₁.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P₁.g l₁ 1 t x * Q₁.g l₂ 1 t x + P₁.g l₁ 0 t x * Q₁.g l₂ 0 t x) / 2 else 0))) -
         (if s = 0 then
        ((if l₁ + l₂ =
            l then (P₂.g l₁ 0 t x * Q₂.g l₂ 1 t x + P₂.g l₁ 1 t x * Q₂.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P₂.g l₁ 0 t x * Q₂.g l₂ 1 t x - P₂.g l₁ 1 t x * Q₂.g l₂ 0 t x) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P₂.g l₁ 1 t x * Q₂.g l₂ 1 t x - P₂.g l₁ 0 t x * Q₂.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P₂.g l₁ 1 t x * Q₂.g l₂ 1 t x + P₂.g l₁ 0 t x * Q₂.g l₂ 0 t x) / 2 else 0)))) := by
    funext x
    simp only [Analysis.Pres.mul, hLP, hLQ, ← Finset.sum_sub_distrib]
  rw [hfun]
  have hterm : ∀ l₁ l₂ : ℕ, Analysis.cnormOn univ n (fun x ↦
        (if s = 0 then
        ((if l₁ + l₂ =
            l then (P₁.g l₁ 0 t x * Q₁.g l₂ 1 t x + P₁.g l₁ 1 t x * Q₁.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P₁.g l₁ 0 t x * Q₁.g l₂ 1 t x - P₁.g l₁ 1 t x * Q₁.g l₂ 0 t x) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P₁.g l₁ 1 t x * Q₁.g l₂ 1 t x - P₁.g l₁ 0 t x * Q₁.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P₁.g l₁ 1 t x * Q₁.g l₂ 1 t x + P₁.g l₁ 0 t x * Q₁.g l₂ 0 t x) / 2 else 0))) -
        (if s = 0 then
        ((if l₁ + l₂ =
            l then (P₂.g l₁ 0 t x * Q₂.g l₂ 1 t x + P₂.g l₁ 1 t x * Q₂.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P₂.g l₁ 0 t x * Q₂.g l₂ 1 t x - P₂.g l₁ 1 t x * Q₂.g l₂ 0 t x) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P₂.g l₁ 1 t x * Q₂.g l₂ 1 t x - P₂.g l₁ 0 t x * Q₂.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P₂.g l₁ 1 t x * Q₂.g l₂ 1 t x + P₂.g l₁ 0 t x * Q₂.g l₂ 0 t x) / 2 else 0)))) ≤
      ENNReal.ofReal (2 * (2 ^ n * (β * βd' + β' * βd))) := fun l₁ l₂ ↦
    reg_mul_lip_aux_term (P₁.g l₁ 0 t) (P₁.g l₁ 1 t) (Q₁.g l₂ 0 t) (Q₁.g l₂ 1 t)
      (P₂.g l₁ 0 t) (P₂.g l₁ 1 t) (Q₂.g l₂ 0 t) (Q₂.g l₂ 1 t) hβ hβ' hβd hβd'
      (cd P₁ K₁ hP₁ l₁ 0) (cd P₁ K₁ hP₁ l₁ 1) (cd Q₁ K₁ hQ₁ l₂ 0) (cd Q₁ K₁ hQ₁ l₂ 1)
      (cd P₂ K₂ hP₂ l₁ 0) (cd P₂ K₂ hP₂ l₁ 1) (cd Q₂ K₂ hQ₂ l₂ 0) (cd Q₂ K₂ hQ₂ l₂ 1)
      (bd P₁ β hsP₁ l₁ 0) (bd P₁ β hsP₁ l₁ 1) (bd Q₂ β' hsQ₂ l₂ 0) (bd Q₂ β' hsQ₂ l₂ 1)
      (dd P₁ P₂ βd hdP l₁ 0) (dd P₁ P₂ βd hdP l₁ 1) (dd Q₁ Q₂ βd' hdQ l₂ 0) (dd Q₁ Q₂ βd' hdQ l₂ 1)
      s _ _ _ (abs_int_sign_le_one _)
  have hsm : ∀ l₁ l₂ : ℕ, ContDiffOn ℝ ∞ (fun x ↦
        (if s = 0 then
        ((if l₁ + l₂ =
            l then (P₁.g l₁ 0 t x * Q₁.g l₂ 1 t x + P₁.g l₁ 1 t x * Q₁.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P₁.g l₁ 0 t x * Q₁.g l₂ 1 t x - P₁.g l₁ 1 t x * Q₁.g l₂ 0 t x) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P₁.g l₁ 1 t x * Q₁.g l₂ 1 t x - P₁.g l₁ 0 t x * Q₁.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P₁.g l₁ 1 t x * Q₁.g l₂ 1 t x + P₁.g l₁ 0 t x * Q₁.g l₂ 0 t x) / 2 else 0))) -
        (if s = 0 then
        ((if l₁ + l₂ =
            l then (P₂.g l₁ 0 t x * Q₂.g l₂ 1 t x + P₂.g l₁ 1 t x * Q₂.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P₂.g l₁ 0 t x * Q₂.g l₂ 1 t x - P₂.g l₁ 1 t x * Q₂.g l₂ 0 t x) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P₂.g l₁ 1 t x * Q₂.g l₂ 1 t x - P₂.g l₁ 0 t x * Q₂.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P₂.g l₁ 1 t x * Q₂.g l₂ 1 t x + P₂.g l₁ 0 t x * Q₂.g l₂ 0 t x) / 2 else 0)))) univ :=
    fun l₁ l₂ ↦ (((reg_mul_pkg_aux_term hP₁ hQ₁ l s l₁ l₂).smooth t ht).sub
      ((reg_mul_pkg_aux_term hP₂ hQ₂ l s l₁ l₂).smooth t ht))
  refine le_trans (cnormOn_sum_le isOpen_univ (Finset.range (P₁.L + 1)) _
    (fun l₁ _ ↦ ContDiffOn.sum fun l₂ _ ↦ hsm l₁ l₂)
    (fun _ ↦ ((Q₁.L : ℝ) + 1) * (2 * (2 ^ n * (β * βd' + β' * βd)))) (fun _ _ ↦ by positivity)
    (fun l₁ _ ↦ ?_)) ?_
  · refine le_trans (cnormOn_sum_le isOpen_univ (Finset.range (Q₁.L + 1)) _ (fun l₂ _ ↦ hsm l₁ l₂)
      (fun _ ↦ 2 * (2 ^ n * (β * βd' + β' * βd))) (fun _ _ ↦ by positivity)
        (fun l₂ _ ↦ hterm l₁ l₂))
      (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    have h1 : ((P₁.L + 1 : ℕ) : ℝ) ≤ Lmax + 1 := by exact_mod_cast Nat.succ_le_succ hPL
    have h2 : (Q₁.L : ℝ) + 1 ≤ Lmax + 1 := by have := (Nat.cast_le (α := ℝ)).2 hQL; linarith
    calc ((P₁.L + 1 : ℕ) : ℝ) * (((Q₁.L : ℝ) + 1) * (2 * (2 ^ n * (β * βd' + β' * βd))))
        ≤ ((Lmax : ℝ) + 1) * (((Lmax : ℝ) + 1) * (2 * (2 ^ n * (β * βd' + β' * βd)))) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
            (by positivity)
      _ = 2 * 2 ^ n * ((Lmax : ℝ) + 1) ^ 2 * (β * βd' + β' * βd) := by ring

/-- The dot product of two vectors of packaged presentations is packaged. -/
theorem reg_dot_pkg {I : Set ℝ} {K : ℝ → Set R2} {U V : Fin 2 → Analysis.Pres}
    (hU : ∀ m : Fin 2, PresPkg I K (U m))
    (hV : ∀ m : Fin 2, PresPkg I K (V m)) : PresPkg I K (Analysis.Pres.dot U V) := by
  exact reg_add_pkg (reg_mul_pkg (hU 0) (hV 0)) (reg_mul_pkg (hU 1) (hV 1))

/-- The dot product of vectors of presentations of sizes `β` and `β'` with at most `Lmax` harmonics
has size `C β β'`. -/
theorem reg_dot_size (n Lmax : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I : Set ℝ) (K : ℝ → Set R2) (U V : Fin 2 → Analysis.Pres) (β β' : ℝ), 0 ≤ β → 0 ≤ β' →
      (∀ m : Fin 2, (U m).L ≤ Lmax ∧ (V m).L ≤ Lmax) →
      (∀ m : Fin 2, PresPkg I K (U m) ∧ PresPkg I K (V m)) →
      (∀ m : Fin 2, PresSize I n β (U m) ∧ PresSize I n β' (V m)) →
      PresSize I n (C * β * β') (Analysis.Pres.dot U V) := by
  obtain ⟨C, hC0, hC⟩ := reg_mul_size n Lmax
  refine ⟨2 * C, by positivity, ?_⟩
  intro I K U V β β' hβ hβ' hL hpkg hsz
  have h0 := hC I K (U 0) (V 0) β β' hβ hβ' (hL 0).1 (hL 0).2 (hpkg 0).1 (hpkg 0).2
      (hsz 0).1 (hsz 0).2
  have h1 := hC I K (U 1) (V 1) β β' hβ hβ' (hL 1).1 (hL 1).2 (hpkg 1).1 (hpkg 1).2
      (hsz 1).1 (hsz 1).2
  have hnn : 0 ≤ C * β * β' := by positivity
  have h := reg_add_size hnn hnn (reg_mul_pkg (hpkg 0).1 (hpkg 0).2)
      (reg_mul_pkg (hpkg 1).1 (hpkg 1).2) h0 h1
  have heq : 2 * C * β * β' = C * β * β' + C * β * β' := by ring
  rw [heq]
  exact h

/-- Dot products of vectors of presentations that differ by `βd` and `βd'` differ by at most
`C (β βd' + β' βd)`. -/
theorem reg_dot_lip (n Lmax : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I : Set ℝ) (K₁ K₂ : ℝ → Set R2) (U₁ V₁ U₂ V₂ : Fin 2 → Analysis.Pres) (β β' βd βd' : ℝ),
      0 ≤ β → 0 ≤ β' → 0 ≤ βd → 0 ≤ βd' →
      (∀ m : Fin 2, (U₁ m).L ≤ Lmax ∧ (V₁ m).L ≤ Lmax) →
      (∀ m : Fin 2, PresPkg I K₁ (U₁ m) ∧ PresPkg I K₁ (V₁ m) ∧
        PresPkg I K₂ (U₂ m) ∧ PresPkg I K₂ (V₂ m)) →
      (∀ m : Fin 2, PresSize I n β (U₁ m) ∧ PresSize I n β (U₂ m) ∧ PresSize I n β' (V₁ m) ∧
        PresSize I n β' (V₂ m)) →
      (∀ m : Fin 2, PresDiff I n βd (U₁ m) (U₂ m) ∧ PresDiff I n βd' (V₁ m) (V₂ m)) →
      PresDiff I n (C * (β * βd' + β' * βd)) (Analysis.Pres.dot U₁ V₁)
        (Analysis.Pres.dot U₂ V₂) := by
  obtain ⟨C, hC0, hC⟩ := reg_mul_lip n Lmax
  refine ⟨2 * C, by positivity, ?_⟩
  intro I K₁ K₂ U₁ V₁ U₂ V₂ β β' βd βd' hβ hβ' hβd hβd' hL hpkg hsz hd
  have h0 := hC I K₁ K₂ (U₁ 0) (V₁ 0) (U₂ 0) (V₂ 0) β β' βd βd' hβ hβ' hβd hβd' (hL 0).1 (hL 0).2
    (hpkg 0).1 (hpkg 0).2.1 (hpkg 0).2.2.1 (hpkg 0).2.2.2 (hsz 0).1 (hsz 0).2.1
      (hsz 0).2.2.1 (hsz 0).2.2.2
    (hd 0).1 (hd 0).2
  have h1 := hC I K₁ K₂ (U₁ 1) (V₁ 1) (U₂ 1) (V₂ 1) β β' βd βd' hβ hβ' hβd hβd' (hL 1).1 (hL 1).2
    (hpkg 1).1 (hpkg 1).2.1 (hpkg 1).2.2.1 (hpkg 1).2.2.2 (hsz 1).1 (hsz 1).2.1
      (hsz 1).2.2.1 (hsz 1).2.2.2
    (hd 1).1 (hd 1).2
  have hnn : 0 ≤ C * (β * βd' + β' * βd) := by positivity
  have h := reg_add_lip hnn hnn (reg_mul_pkg (hpkg 0).1 (hpkg 0).2.1)
      (reg_mul_pkg (hpkg 1).1 (hpkg 1).2.1)
    (reg_mul_pkg (hpkg 0).2.2.1 (hpkg 0).2.2.2) (reg_mul_pkg (hpkg 1).2.2.1 (hpkg 1).2.2.2) h0 h1
  have heq : 2 * C * (β * βd' + β' * βd) = C * (β * βd' + β' * βd) +
      C * (β * βd' + β' * βd) := by ring
  rw [heq]
  exact h

end Evolution
end BoussinesqBlowup
