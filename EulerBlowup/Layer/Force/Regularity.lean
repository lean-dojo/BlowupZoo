/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.Layer.Recipe.RowsG1G4.TransportTaylorFrozen
import PDE.FDeriv.PartialDeriv.Regularity
import PDE.FDeriv.PartialDeriv.Support

import EulerBlowup.Geometry.Objects
import EulerBlowup.Geometry.Merid
public import EulerBlowup.Layer.Recipe.GamUpTo
import BoussinesqBlowup.Layer.Force.Total
import EulerBlowup.Layer.NodeJets
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Ring.IsFormallyReal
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
# Smoothness and support of the force parts

The global hypotheses `S4GlobalHypRing` of a ring layer, and the regularity of the parts of the
force: each is smooth with compact support in a fixed ball, and its vorticity part is an admissible
source (`FgParts_sum_reg_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE

variable {g : RingGeom}

/-- Global hypotheses on a node background for the force of a ring layer: on the stage the swirl and
vorticity are supported in the disc of radius `2 R₀`, and the swirl, vorticity and velocity
components have `C^k` norms at most `P ^ (k + 1)` on the half-plane `x 1 > -3 r₀ / 4` for every
order the force uses. -/
structure S4GlobalHypRing {g : RingGeom} (B : NodeBackground g) (p : Layer.LayerParams)
    (K : Layer.S4Const) :
    Prop where
  /-- The background swirl is supported in the disc of radius `2 R₀`. -/
  thSupp : ∀ t ∈ Icc B.tIn B.τ, tsupport (B.Th t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)
  /-- The background vorticity is supported in the disc of radius `2 R₀`. -/
  omSupp : ∀ t ∈ Icc B.tIn B.τ, tsupport (B.Om t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)
  /-- The background swirl has `C^k` norm at most `P ^ (k + 1)` on the half-plane. -/
  thGlobal : ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k (B.Th t) ≤ ENNReal.ofReal (K.P ^ (k + 1))
  /-- The background vorticity has `C^k` norm at most `P ^ (k + 1)` on the half-plane. -/
  omGlobal : ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k (B.Om t) ≤ ENNReal.ofReal (K.P ^ (k + 1))
  /-- Each background velocity component has `C^k` norm at most `P ^ (k + 1)` on the half-plane. -/
  uGlobal : ∀ t ∈ Icc B.tIn B.τ, ∀ i : Fin 2, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k (fun x ↦ B.U t x i) ≤
      ENNReal.ofReal (K.P ^ (k + 1))

/-- The model-velocity presentation `vMpres` has smooth envelopes when the `sin` and `cos` velocity
coefficients are smooth. -/
private theorem FgParts_reg_ring_aux_asm_vmCD (rg : RingGeom) (xc : ℝ → R2) (M : ℕ)
    (X : ℝ → R2 → ℝ) (N : ℝ) {P : Analysis.Pres} {t : ℝ} (m : Fin 2)
    (hV : ∀ (l : ℕ) (q : Fin 2),
      ContDiff ℝ ∞ (fun x ↦ (vSRing rg (xc t) N l (X t) (P.g l q t) M x) m) ∧
      ContDiff ℝ ∞ (fun x ↦ (vCRing rg (xc t) N l (X t) (P.g l q t) M x) m)) :
    (∀ (l : ℕ) (sl : Fin 2), ContDiff ℝ ∞ ((vMpres rg xc M X N P m).g l sl t)) := fun l sl ↦ by
  have e : (vMpres rg xc M X N P m).g l sl t = fun x ↦ ∑ q : Fin 2,
      Layer.requad q ((vSRing rg (xc t) N l (X t) (P.g l q t) M x) m)
        ((vCRing rg (xc t) N l (X t) (P.g l q t) M x) m) sl := rfl
  rw [e]
  fin_cases sl
  · simp only [Fin.sum_univ_two, Layer.requad, Fin.isValue, ite_true, ite_false,
      show ((1 : Fin 2) = 0) = False by decide]
    exact (hV l 0).1.add (hV l 1).2.neg
  · simp only [Fin.sum_univ_two, Layer.requad, Fin.isValue, ite_true, ite_false,
      show ((1 : Fin 2) = 0) = False by decide]
    exact (hV l 0).2.add (hV l 1).1

/-- The piece family is stable: the `i`-th entry of the family at stage `j` is the `i`-th piece for
`i ≤ j` and zero beyond. -/
private theorem FgParts_reg_ring_aux_asm_famStable {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) :
    ∀ j i, pieceFam Pr p R Nprev j i = if i ≤
      j then pieceFam Pr p R Nprev i i else Layer.Pres2.zero := by
  intro j
  induction j with
  | zero =>
      intro i
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; simp [pieceFam]
      · have : ¬ i ≤ 0 := by omega
        simp [pieceFam, this]
  | succ j ih =>
      intro i
      by_cases h1 : i ≤ j
      · have h2 : i ≤ j + 1 := by omega
        rw [show pieceFam Pr p R Nprev (j + 1) i =
            pieceFam Pr p R Nprev j i by simp [pieceFam, h1], ih i,
          ite_eq_left h1, ite_eq_left h2]
      · by_cases h2 : i = j + 1
        · subst h2; simp
        · have h3 : ¬ i ≤ j + 1 := by omega
          simp [pieceFam, h1, h2, h3]

/-- The zero function has empty support. -/
private theorem FgParts_reg_ring_aux_asm_zeroTs (K : Set R2) :
    tsupport (fun _ : R2 ↦ (0 : ℝ)) ⊆ K := by norm_num

/-- The seed support of a layer is closed. -/
private theorem FgParts_reg_ring_aux_asm_seedClosed {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ p.M B) (t : ℝ) :
    IsClosed (seedSupp Pr p R t) := (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous

/-- Under the recipe hypotheses the packet radius `γ* ℓ` is at most `R₀ / 2`, so its ball lies in
the core. -/
private theorem FgParts_reg_ring_aux_asm_ballR0 {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    {p : Layer.LayerParams}
    {R : NodeRecipeKin κ p.M B} {K : Layer.S4Const} {Nprev Cg : ℝ} (hH : RecipeHyp p R K Nprev Cg)
    {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) :
    p.gammaStar * p.ell ≤ g.R₀ / 2 ∧ Metric.ball (0 : R2) (p.gammaStar * p.ell) ⊆
      Metric.closedBall 0 g.R₀ := by
  have h1 := (hH.phase t ht).ℓ'_le
  have h2 : ell0Ring g p.gammaStar K.CX ≤ g.R₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 := g.R₀_pos
  refine ⟨h1.trans h2, Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))⟩

/-- The envelopes of the force presentation `Ftilde` are smooth and supported in the seed support,
which lies in the ball of radius `γ* ℓ`. -/
private theorem FgParts_reg_ring_aux_asm_env {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (Pr : Layer.Profiles) (β Cg : ℝ) (p : Layer.LayerParams) (hp : p.β = β)
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ) (hH : RecipeHyp p R K Nprev Cg)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) :
    (∀ i (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((pieceFam Pr p R Nprev j i).th.g l q t) ∧
        tsupport ((pieceFam Pr p R Nprev j i).th.g l q t) ⊆ seedSupp Pr p R t) ∧
      (ContDiff ℝ ∞ ((pieceFam Pr p R Nprev j i).om.g l q t) ∧
        tsupport ((pieceFam Pr p R Nprev j i).om.g l q t) ⊆ seedSupp Pr p R t)) ∧
    (∀ n (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((sumTo (pieceFam Pr p R Nprev j) n).th.g l q t) ∧
        tsupport ((sumTo (pieceFam Pr p R Nprev j) n).th.g l q t) ⊆ seedSupp Pr p R t) ∧
      (ContDiff ℝ ∞ ((sumTo (pieceFam Pr p R Nprev j) n).om.g l q t) ∧
        tsupport ((sumTo (pieceFam Pr p R Nprev j) n).om.g l q t) ⊆ seedSupp Pr p R t)) ∧
    (1 ≤ j → ∀ (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((Ftilde Pr p R Nprev j).th.g l q t) ∧
        tsupport ((Ftilde Pr p R Nprev j).th.g l q t) ⊆ seedSupp Pr p R t) ∧
      (ContDiff ℝ ∞ ((Ftilde Pr p R Nprev j).om.g l q t) ∧
        tsupport ((Ftilde Pr p R Nprev j).om.g l q t) ⊆ seedSupp Pr p R t)) ∧
    seedSupp Pr p R t ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have hsm := piece_smooth_ring Pr β Cg p hp R K Nprev hH
  have hK := FgParts_reg_ring_aux_asm_seedClosed Pr p R t
  set K := seedSupp Pr p R t
  have hdiag : ∀ i (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((pieceFam Pr p R Nprev i i).th.g l q t) ∧
        tsupport ((pieceFam Pr p R Nprev i i).th.g l q t) ⊆ K) ∧
      (ContDiff ℝ ∞ ((pieceFam Pr p R Nprev i i).om.g l q t) ∧
        tsupport ((pieceFam Pr p R Nprev i i).om.g l q t) ⊆ K) := by
    intro i l q
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      have : pieceFam Pr p R Nprev 0 0 = Layer.Pres2.zero := rfl
      rw [this]
      exact ⟨⟨contDiff_const, FgParts_reg_ring_aux_asm_zeroTs K⟩,
          ⟨contDiff_const, FgParts_reg_ring_aux_asm_zeroTs K⟩⟩
    · have h1 := hsm i hi t ht l q
      have h2 := hsp i hi l q
      exact ⟨⟨h1.1.1, h2.1⟩, ⟨h1.2.1.1, h2.2.1⟩⟩
  have hmem : ∀ i (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((pieceFam Pr p R Nprev j i).th.g l q t) ∧
        tsupport ((pieceFam Pr p R Nprev j i).th.g l q t) ⊆ K) ∧
      (ContDiff ℝ ∞ ((pieceFam Pr p R Nprev j i).om.g l q t) ∧
        tsupport ((pieceFam Pr p R Nprev j i).om.g l q t) ⊆ K) := by
    intro i l q
    rw [FgParts_reg_ring_aux_asm_famStable Pr p R Nprev j i]
    split_ifs
    · exact hdiag i l q
    · exact ⟨⟨contDiff_const, FgParts_reg_ring_aux_asm_zeroTs K⟩,
          ⟨contDiff_const, FgParts_reg_ring_aux_asm_zeroTs K⟩⟩
  have toTs : ∀ {f : R2 → ℝ}, (∀ x ∉ K, f x = 0) → tsupport f ⊆ K :=
    fun hf ↦ closure_minimal (fun x hx ↦ by_contra fun hx' ↦ hx (hf x hx')) hK
  have ofTs : ∀ {f : R2 → ℝ}, tsupport f ⊆ K → ∀ x ∉ K, f x = 0 :=
    fun hf x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hf h)
  have hvan : ∀ i, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      ((pieceFam Pr p R Nprev j (i + 1)).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((pieceFam Pr p R Nprev j (i + 1)).om).g l sl t x = 0) :=
    fun i ↦ ⟨fun l q ↦ ofTs (hmem (i + 1) l q).1.2, fun l q ↦ ofTs (hmem (i + 1) l q).2.2⟩
  have hcd : ∀ i, (∀ (l : ℕ) (sl : Fin 2),
      ContDiff ℝ ∞ (((pieceFam Pr p R Nprev j (i + 1)).th).g l sl t)) ∧
      (∀ (l : ℕ) (sl : Fin 2), ContDiff ℝ ∞ (((pieceFam Pr p R Nprev j (i + 1)).om).g l sl t)) :=
    fun i ↦ ⟨fun l q ↦ (hmem (i + 1) l q).1.1, fun l q ↦ (hmem (i + 1) l q).2.1⟩
  have hsumV := fun n ↦ Layer.pres2_sum_eq_zero_off (F := fun i ↦
      pieceFam Pr p R Nprev j (i + 1)) hvan n
  have hsumC := fun n ↦ src_rows_smooth_ring_aux_sum2 (F := fun i ↦
      pieceFam Pr p R Nprev j (i + 1)) hcd n
  refine ⟨hmem, fun n l q ↦ ?_, fun hj l q ↦ ?_, hball⟩
  · exact ⟨⟨(hsumC n).1 l q, toTs ((hsumV n).1 l q)⟩, ⟨(hsumC n).2 l q, toTs ((hsumV n).2 l q)⟩⟩
  · have h1 := hsm j hj t ht l q
    have h2 := hsp j hj l q
    exact ⟨⟨h1.2.2.1.1, h2.2.2.1⟩, ⟨h1.2.2.2.1, h2.2.2.2⟩⟩

/-- The realized swirl and vorticity of a presentation with such envelopes are smooth, compactly
supported, in the ball of radius `γ* ℓ`. -/
private theorem FgParts_reg_ring_aux_asm_real {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (Pr : Layer.Profiles) (β Cg : ℝ) (p : Layer.LayerParams) (hp : p.β = β)
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ) (hH : RecipeHyp p R K Nprev Cg)
    (hX : ∀ t ∈ Icc B.tIn B.τ, ContDiff ℝ ∞ (R.X t))
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) (Q : Layer.Pres2)
    (hQ : (∃ i, Q = pieceFam Pr p R Nprev j i) ∨
      (∃ n, Q = sumTo (pieceFam Pr p R Nprev j) n) ∨
      (1 ≤ j ∧ Q = Ftilde Pr p R Nprev j)) :
    (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N Q t) ∧
      tsupport (Layer.Pres2.realTh R.X p.N Q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
      HasCompactSupport (Layer.Pres2.realTh R.X p.N Q t)) ∧
    (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N Q t) ∧
      tsupport (Layer.Pres2.realOm R.X p.N Q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
      HasCompactSupport (Layer.Pres2.realOm R.X p.N Q t)) := by
  obtain ⟨hmem, hsum, hft, hball⟩ := FgParts_reg_ring_aux_asm_env Pr β Cg p hp R K Nprev hH j ht
  rcases hQ with ⟨i, rfl⟩ | ⟨n, rfl⟩ | ⟨hj, rfl⟩
  · exact Layer.contDiff_realTh_realOm R.X t (hX t ht) p.N _ (p.gammaStar * p.ell)
      (fun l _ q ↦ ⟨(hmem i l q).1.1, (hmem i l q).1.2.trans hball⟩)
      (fun l _ q ↦ ⟨(hmem i l q).2.1, (hmem i l q).2.2.trans hball⟩)
  · exact Layer.contDiff_realTh_realOm R.X t (hX t ht) p.N _ (p.gammaStar * p.ell)
      (fun l _ q ↦ ⟨(hsum n l q).1.1, (hsum n l q).1.2.trans hball⟩)
      (fun l _ q ↦ ⟨(hsum n l q).2.1, (hsum n l q).2.2.trans hball⟩)
  · exact Layer.contDiff_realTh_realOm R.X t (hX t ht) p.N _ (p.gammaStar * p.ell)
      (fun l _ q ↦ ⟨(hft hj l q).1.1, (hft hj l q).1.2.trans hball⟩)
      (fun l _ q ↦ ⟨(hft hj l q).2.1, (hft hj l q).2.2.trans hball⟩)

/-- The quadratic and zero-mode bilinear force parts of piece `j` are smooth, compactly supported,
and supported in the core. -/
private theorem FgParts_reg_ring_aux_asm_P0 {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (Pr : Layer.Profiles) (β Cg : ℝ) (p : Layer.LayerParams) (hp : p.β = β)
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ) (hH : RecipeHyp p R K Nprev Cg)
    {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) (hX : ContDiff ℝ ∞ (R.X t))
    (hV : ∀ (f : R2 → ℝ), ContDiff ℝ ∞ f → tsupport f ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      ∀ (l : ℕ) (m : Fin 2),
        ContDiff ℝ ∞ (fun x ↦ (vSRing g (B.xc t) p.N l (R.X t) f p.M x) m) ∧
        ContDiff ℝ ∞ (fun x ↦ (vCRing g (B.xc t) p.N l (R.X t) f p.M x) m))
    (j : ℕ) : (ContDiff ℝ ∞ (Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev j) j t) ∧
      HasCompactSupport (Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev j) j t) ∧
      tsupport (Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev j) j t) ⊆ Metric.closedBall 0 g.R₀) ∧
    (ContDiff ℝ ∞ (Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev j) j t) ∧
      HasCompactSupport (Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev j) j t) ∧
      tsupport (Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev j) j t) ⊆ Metric.closedBall 0 g.R₀) ∧
    (ContDiff ℝ ∞ (Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev j) j t) ∧
      HasCompactSupport (Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev j) j t) ∧
      tsupport (Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev j) j t) ⊆
        Metric.closedBall 0 g.R₀) := by
  obtain ⟨hmem, hsum, -, hball⟩ := FgParts_reg_ring_aux_asm_env Pr β Cg p hp R K Nprev hH j ht
  obtain ⟨-, hR0⟩ := FgParts_reg_ring_aux_asm_ballR0 hH ht
  have hK := FgParts_reg_ring_aux_asm_seedClosed Pr p R t
  set Kc := seedSupp Pr p R t
  set Z := pieceFam Pr p R Nprev j
  have ofTs : ∀ {f : R2 → ℝ}, tsupport f ⊆ Kc → ∀ x ∉ Kc, f x = 0 :=
    fun hf x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hf h)
  have hKcpt : IsCompact Kc :=
    (isCompact_closedBall (0 : R2) g.R₀).of_isClosed_subset hK ((hball.trans hR0))
  have cdj : (∀ (l : ℕ) (sl : Fin 2), ContDiff ℝ ∞ (((Z j).th).g l sl t)) ∧
      (∀ (l : ℕ) (sl : Fin 2), ContDiff ℝ ∞ (((Z j).om).g l sl t)) :=
    ⟨fun l q ↦ (hmem j l q).1.1, fun l q ↦ (hmem j l q).2.1⟩
  have cds : ∀ n, (∀ (l : ℕ) (sl : Fin 2), ContDiff ℝ ∞ (((sumTo Z n).th).g l sl t)) ∧
      (∀ (l : ℕ) (sl : Fin 2), ContDiff ℝ ∞ (((sumTo Z n).om).g l sl t)) :=
    fun n ↦ ⟨fun l q ↦ (hsum n l q).1.1, fun l q ↦ (hsum n l q).2.1⟩
  have vkj : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc, (Z j).th.g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc, (Z j).om.g l sl t x = 0) :=
    ⟨fun l q ↦ ofTs (hmem j l q).1.2, fun l q ↦ ofTs (hmem j l q).2.2⟩
  have vks : ∀ n, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc, (sumTo Z n).th.g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc, (sumTo Z n).om.g l sl t x = 0) :=
    fun n ↦ ⟨fun l q ↦ ofTs (hsum n l q).1.2, fun l q ↦ ofTs (hsum n l q).2.2⟩
  have vmj : ∀ m, (∀ (l : ℕ) (sl : Fin 2),
      ContDiff ℝ ∞ ((vMpres g B.xc p.M R.X p.N (Z j).om m).g l sl t)) := fun m ↦
    FgParts_reg_ring_aux_asm_vmCD g B.xc p.M R.X p.N m
      (fun l q ↦ hV _ (hmem j l q).2.1 ((hmem j l q).2.2.trans hball) l m)
  have vms : ∀ n m, (∀ (l : ℕ) (sl : Fin 2),
      ContDiff ℝ ∞ ((vMpres g B.xc p.M R.X p.N (sumTo Z n).om m).g l sl t)) := fun n m ↦
    FgParts_reg_ring_aux_asm_vmCD g B.xc p.M R.X p.N m
      (fun l q ↦ hV _ (hsum n l q).2.1 ((hsum n l q).2.2.trans hball) l m)
  have vmjK : ∀ m, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc,
      (vMpres g B.xc p.M R.X p.N (Z j).om m).g l sl t x = 0) :=
    fun m ↦ vMpres_eq_zero_off g B.xc hK p.M vkj.2 m
  have vmsK : ∀ n m, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc,
      (vMpres g B.xc p.M R.X p.N (sumTo Z n).om m).g l sl t x = 0) :=
    fun n m ↦ vMpres_eq_zero_off g B.xc hK p.M (vks n).2 m
  have hInvR : ContDiff ℝ ∞ (fun x ↦ -B.PMinvR p.M t x) := (Layer.brace_split_aux_taylor _ _).neg
  have hInvR3 : ContDiff ℝ ∞ (fun x ↦ -B.PMinvR3 p.M t x) := (Layer.brace_split_aux_taylor _ _).neg
  have cdQuadG : (∀ (l : ℕ) (sl : Fin 2), ContDiff ℝ ∞ ((Def46r.quadG B R p.N Z j).g l sl t)) :=
    src_rows_smooth_ring_aux_add
      (src_rows_smooth_ring_aux_dot vmj (fun m ↦
        src_rows_smooth_ring_aux_presGrad hX _ (cds j).1 m))
      (src_rows_smooth_ring_aux_dot (vms (j - 1)) (fun m ↦
        src_rows_smooth_ring_aux_presGrad hX _ cdj.1 m))
  have cdQuadO : (∀ (l : ℕ) (sl : Fin 2), ContDiff ℝ ∞ ((Def46r.quadO B R p.N Z j).g l sl t)) :=
    src_rows_smooth_ring_aux_add
      (src_rows_smooth_ring_aux_dot vmj
        (fun m ↦ src_rows_smooth_ring_aux_presGrad hX _
          (src_rows_smooth_ring_aux_omToTrig (cds j).2) m))
      (src_rows_smooth_ring_aux_dot (vms (j - 1))
        (fun m ↦ src_rows_smooth_ring_aux_presGrad hX _
          (src_rows_smooth_ring_aux_omToTrig cdj.2) m))
  have cdStretch : (∀ (l : ℕ) (sl : Fin 2),
      ContDiff ℝ ∞ ((Def46r.stretchQuadO B R p.N Z j).g l sl t)) :=
    src_rows_smooth_ring_aux_smulFun hInvR
      (src_rows_smooth_ring_aux_add
        (src_rows_smooth_ring_aux_mul (vmj 1) (src_rows_smooth_ring_aux_omToTrig (cds j).2))
        (src_rows_smooth_ring_aux_mul (vms (j - 1) 1) (src_rows_smooth_ring_aux_omToTrig cdj.2)))
  have cdBil : (∀ (l : ℕ) (sl : Fin 2),
      ContDiff ℝ ∞ ((Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 p.M t x)
      (Layer.presGrad R.X p.N 0 (Analysis.Pres.mul (Z j).th
        (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th)))).g l sl t)) :=
    src_rows_smooth_ring_aux_smulFun hInvR3
      (src_rows_smooth_ring_aux_presGrad hX _
        (src_rows_smooth_ring_aux_mul cdj.1
          (src_rows_smooth_ring_aux_add (cds (j - 1)).1 (cds j).1)) 0)
  have vkQuadG : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc, (Def46r.quadG B R p.N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off (Layer.pres_dot_eq_zero_off vmjK)
      (Layer.pres_dot_eq_zero_off (vmsK (j - 1)))
  have vkQuadO : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc, (Def46r.quadO B R p.N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off (Layer.pres_dot_eq_zero_off vmjK)
      (Layer.pres_dot_eq_zero_off (vmsK (j - 1)))
  have vkStretch : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc,
      (Def46r.stretchQuadO B R p.N Z j).g l sl t x = 0) := Layer.pres_smulFun_eq_zero_off _
      (Layer.pres_add_eq_zero_off (Layer.pres_mul_eq_zero_off (vmjK 1))
      (Layer.pres_mul_eq_zero_off (vmsK (j - 1) 1)))
  have vkBil : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc,
      (Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 p.M t x)
        (Layer.presGrad R.X p.N 0 (Analysis.Pres.mul (Z j).th
          (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th)))).g
            l sl t x = 0) := Layer.pres_smulFun_eq_zero_off _
      (Layer.presGrad_eq_zero_off hK (Layer.pres_mul_eq_zero_off vkj.1) 0)
  have toTsR0 : ∀ {f : R2 → ℝ}, (∀ x ∉ Kc, f x = 0) → tsupport f ⊆ Metric.closedBall 0 g.R₀ := by
    intro f hf
    have h1 : tsupport f ⊆ Kc := closure_minimal
      (fun x (hx : x ∈ Function.support f) ↦ by_contra fun hx' ↦
        (Function.mem_support.mp hx) (hf x hx')) hK
    exact h1.trans (hball.trans hR0)
  refine ⟨⟨cdQuadG 0 1, Layer.hasCompactSupport_of_eq_zero_off hKcpt hK fun x hx ↦ vkQuadG 0 1 x hx,
    toTsR0 fun x hx ↦ vkQuadG 0 1 x hx⟩, ⟨?_, ?_, ?_⟩, ⟨cdBil 0 1, ?_, ?_⟩⟩
  · change ContDiff ℝ ∞ (fun x ↦
        (Def46r.quadO B R p.N Z j).g 0 1 t x + (Def46r.stretchQuadO B R p.N Z j).g 0 1 t x)
    exact (cdQuadO 0 1).add (cdStretch 0 1)
  · refine Layer.hasCompactSupport_of_eq_zero_off hKcpt hK fun x hx ↦ ?_
    change (Def46r.quadO B R p.N Z j).g 0 1 t x + (Def46r.stretchQuadO B R p.N Z j).g 0 1 t x = 0
    rw [vkQuadO 0 1 x hx, vkStretch 0 1 x hx, add_zero]
  · refine toTsR0 fun x hx ↦ ?_
    change (Def46r.quadO B R p.N Z j).g 0 1 t x + (Def46r.stretchQuadO B R p.N Z j).g 0 1 t x = 0
    rw [vkQuadO 0 1 x hx, vkStretch 0 1 x hx, add_zero]
  · exact Layer.hasCompactSupport_of_eq_zero_off hKcpt hK fun x hx ↦ vkBil 0 1 x hx
  · exact toTsR0 fun x hx ↦ vkBil 0 1 x hx

/-- A function vanishes outside any set containing its support. -/
theorem FgParts_reg_ring_aux_zero_of_tsub {F : R2 → ℝ} {S : Set R2} (h : tsupport F ⊆ S) :
    ∀ x ∉ S, F x = 0 := fun _x hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hx (h hm)

/-- For the zeroth harmonic the amplitude terms all vanish. -/
private theorem FgParts_reg_ring_aux_aRing0 (rg : RingGeom) (xc : R2) (N : ℝ) (X gf : R2 → ℝ) :
    ∀ (k : ℕ) (x : R2), aRing rg xc N (Layer.phiL 0 X) gf k x = 0 := by
  have h0 : ∀ x, Layer.gradSq (Layer.phiL 0 X) x = 0 := by
    intro x
    have : Layer.phiL 0 X = fun _ ↦ (0 : ℝ) := by funext y; simp [Layer.phiL]
    simp [Layer.gradSq, pd, this]
  intro k
  cases k with
  | zero => intro x; simp [aRing, h0]
  | succ k => intro x; simp [aRing, h0]

/-- Each amplitude term of a smooth envelope has smooth real and imaginary parts supported in the
support of the envelope. -/
private theorem FgParts_reg_ring_aux_aRing (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ)
    (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (gf : R2 → ℝ)
    (hg : ContDiff ℝ ∞ gf) (hsupp : tsupport gf ⊆ Metric.ball (0 : R2) ℓ') (k : ℕ) :
    (ContDiff ℝ ∞ (fun x ↦ (aRing rg xc N (Layer.phiL l X) gf k x).re) ∧
      tsupport (fun x ↦ (aRing rg xc N (Layer.phiL l X) gf k x).re) ⊆ tsupport gf) ∧
    (ContDiff ℝ ∞ (fun x ↦ (aRing rg xc N (Layer.phiL l X) gf k x).im) ∧
      tsupport (fun x ↦ (aRing rg xc N (Layer.phiL l X) gf k x).im) ⊆ tsupport gf) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hz := FgParts_reg_ring_aux_aRing0 rg xc N X gf k
    have e1 : (fun x ↦ (aRing rg xc N (Layer.phiL 0 X) gf k x).re) = fun _ ↦ 0 := by
      funext x; rw [hz]; simp
    have e2 : (fun x ↦ (aRing rg xc N (Layer.phiL 0 X) gf k x).im) = fun _ ↦ 0 := by
      funext x; rw [hz]; simp
    rw [e1, e2]
    exact ⟨⟨contDiff_const, by simp⟩, ⟨contDiff_const, by simp⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l
        hl gf hg hsupp k
    exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩

/-- The truncated amplitude has smooth real and imaginary parts supported in the support of the
envelope. -/
private theorem FgParts_reg_ring_aux_ARing (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ)
    (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (gf : R2 → ℝ)
    (hg : ContDiff ℝ ∞ gf) (hsupp : tsupport gf ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    (ContDiff ℝ ∞ (fun x ↦ (ARing rg xc N (Layer.phiL l X) gf K x).re) ∧
      tsupport (fun x ↦ (ARing rg xc N (Layer.phiL l X) gf K x).re) ⊆ tsupport gf) ∧
    (ContDiff ℝ ∞ (fun x ↦ (ARing rg xc N (Layer.phiL l X) gf K x).im) ∧
      tsupport (fun x ↦ (ARing rg xc N (Layer.phiL l X) gf K x).im) ⊆ tsupport gf) := by
  have hcl : IsClosed (tsupport gf) := isClosed_tsupport _
  have hA := fun k ↦ FgParts_reg_ring_aux_aRing rg xc hxc X M γ CX ℓ' h N hN l gf hg hsupp k
  constructor
  · have e : (fun x ↦ (ARing rg xc N (Layer.phiL l X) gf K x).re) =
        fun x ↦ ∑ k ∈ Finset.range (K + 1), (aRing rg xc N (Layer.phiL l X) gf k x).re := by
      funext x; simp only [ARing, Complex.re_sum]
    rw [e]
    refine ⟨ContDiff.sum fun k _ ↦
        (hA k).1.1, Layer.tsupport_subset_of_eq_zero_off hcl fun x hx ↦ ?_⟩
    exact Finset.sum_eq_zero fun k _ ↦ FgParts_reg_ring_aux_zero_of_tsub (hA k).1.2 x hx
  · have e : (fun x ↦ (ARing rg xc N (Layer.phiL l X) gf K x).im) =
        fun x ↦ ∑ k ∈ Finset.range (K + 1), (aRing rg xc N (Layer.phiL l X) gf k x).im := by
      funext x; simp only [ARing, Complex.im_sum]
    rw [e]
    refine ⟨ContDiff.sum fun k _ ↦
        (hA k).2.1, Layer.tsupport_subset_of_eq_zero_off hcl fun x hx ↦ ?_⟩
    exact Finset.sum_eq_zero fun k _ ↦ FgParts_reg_ring_aux_zero_of_tsub (hA k).2.2 x hx

/-- For an admissible node the half-plane `r > 0` of offsets is open and contains the disc of radius
`2 R₀`, the radius is smooth, its inverse is smooth there, and an offset lies in it exactly when the
point lies in the half-plane of the ring. -/
theorem FgParts_reg_ring_aux_hp (g : RingGeom) (xc : R2) (hxc : g.NodeOK xc) :
    IsOpen (halfPlaneN g xc) ∧ Metric.closedBall (0 : R2) (2 * g.R₀) ⊆ halfPlaneN g xc ∧
    ContDiff ℝ ∞ (fun y ↦ g.radN xc y) ∧
    ContDiffOn ℝ ∞ (fun y ↦ (g.radN xc y)⁻¹) (halfPlaneN g xc) ∧
    (∀ x, x ∈ halfPlaneN g xc ↔ xc + x ∈ Ring3D.halfPlane g.r₀) := by
  have hrad : ContDiff ℝ ∞ (fun y ↦ g.radN xc y) := by
    change ContDiff ℝ ∞ (fun x ↦ Ring3D.rr g.r₀ (xc + x))
    have hrr : ContDiff ℝ ∞ (fun y : R2 ↦ Ring3D.rr g.r₀ y) := by
      unfold Ring3D.rr
      exact contDiff_const.add ((contDiff_euclidean (𝕜 := ℝ)).mp contDiff_id 1)
    exact hrr.comp (contDiff_const.add contDiff_id)
  refine ⟨isOpen_lt continuous_const hrad.continuous, ?_, hrad,
    hrad.contDiffOn.inv fun y hy ↦ ne_of_gt hy, ?_⟩
  · intro x hx
    change 0 < g.r₀ + (xc 1 + x 1)
    have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
    have h2 : ‖x‖ ≤ 2 * g.R₀ := mem_closedBall_zero_iff.mp hx
    have hxc1 : |xc 1| ≤ g.R₀ / 2 := (abs_apply_le_norm xc 1).trans hxc
    have := abs_le.mp hxc1; have := abs_le.mp (h1.trans h2); have := g.R₀_le; have := g.r₀_pos
    linarith
  · intro x
    change 0 < g.r₀ + (xc + x) 1 ↔ -g.r₀ < (xc + x) 1
    constructor <;> intro h <;> linarith

/-- The explicit packet velocity is smooth and vanishes off the support of the envelope. -/
private theorem FgParts_reg_ring_aux_vK (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ)
    (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ)
    (ϑ : ℝ) (gf : R2 → ℝ)
    (hg : ContDiff ℝ ∞ gf) (hsupp : tsupport gf ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    ContDiff ℝ ∞ (vKRing rg xc N (Layer.phiL l X) ϑ gf K) ∧
      ∀ x ∉ tsupport gf, vKRing rg xc N (Layer.phiL l X) ϑ gf K x = 0 := by
  have hcl : IsClosed (tsupport gf) := isClosed_tsupport _
  have hXs : ContDiff ℝ ∞ X := by
    obtain ⟨G, hG⟩ := h.hx.poly
    have hE : X = Analysis.taylorTrunc M (Analysis.Poly.eval G) := by
      funext y
      rw [hG y]
      conv_lhs => rw [← Analysis.D3_1_jet_eval M G]
      rw [Analysis.D3_1_eval_jet]
    rw [hE]; exact Layer.brace_split_aux_taylor _ _
  obtain ⟨⟨hAre1, hAre2⟩, ⟨hAim1, hAim2⟩⟩ :=
    FgParts_reg_ring_aux_ARing rg xc hxc X M γ CX ℓ' h N hN l gf hg hsupp K
  have hAre : ContDiff ℝ ∞ (fun x ↦ (ARing rg xc N (Layer.phiL l X) gf K x).re) ∧
      ∀ x ∉ tsupport gf, (ARing rg xc N (Layer.phiL l X) gf K x).re = 0 :=
    ⟨hAre1, FgParts_reg_ring_aux_zero_of_tsub hAre2⟩
  have hAim : ContDiff ℝ ∞ (fun x ↦ (ARing rg xc N (Layer.phiL l X) gf K x).im) ∧
      ∀ x ∉ tsupport gf, (ARing rg xc N (Layer.phiL l X) gf K x).im = 0 :=
    ⟨hAim1, FgParts_reg_ring_aux_zero_of_tsub hAim2⟩
  have hΦ : ContDiff ℝ ∞ (fun x ↦ N * Layer.phiL l X x + ϑ) :=
    (contDiff_const.mul (contDiff_const.mul hXs)).add contDiff_const
  have hPsi_eq : PsiK_ring rg xc N (Layer.phiL l X) ϑ gf K = fun x ↦
      (ARing rg xc N (Layer.phiL l X) gf K x).re * Real.cos (N * Layer.phiL l X x + ϑ) -
        (ARing rg xc N (Layer.phiL l X) gf K x).im * Real.sin (N * Layer.phiL l X x + ϑ) := by
    funext x
    simp only [PsiK_ring]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
        mul_one, zero_add]
  have hPsi : ContDiff ℝ ∞ (PsiK_ring rg xc N (Layer.phiL l X) ϑ gf K) ∧
      ∀ x ∉ tsupport gf, PsiK_ring rg xc N (Layer.phiL l X) ϑ gf K x = 0 := by
    rw [hPsi_eq]
    refine ⟨(hAre.1.mul (Real.contDiff_cos.comp hΦ)).sub (hAim.1.mul (Real.contDiff_sin.comp hΦ)),
      fun x hx ↦ ?_⟩
    simp only [hAre.2 x hx, hAim.2 x hx, zero_mul, sub_zero]
  have hPsiT : tsupport (PsiK_ring rg xc N (Layer.phiL l X) ϑ gf K) ⊆ tsupport gf :=
    Layer.tsupport_subset_of_eq_zero_off hcl hPsi.2
  have hpdP : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i (PsiK_ring rg xc N (Layer.phiL l X) ϑ gf K)) ∧
      tsupport (pd i (PsiK_ring rg xc N (Layer.phiL l X) ϑ gf K)) ⊆ tsupport gf := fun i ↦
    ⟨(contDiff_top_partialDeriv (i := i) hPsi.1), (PDE.tsupport_partialDeriv_subset i).trans hPsiT⟩
  have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsub : tsupport gf ⊆ Metric.ball (0 : R2) rg.R₀ :=
    hsupp.trans (Metric.ball_subset_ball (by linarith [rg.R₀_pos]))
  have hxc1 : |xc 1| ≤ rg.R₀ / 2 := (abs_apply_le_norm xc 1).trans hxc
  have hpos : ∀ y ∈ Metric.ball (0 : R2) rg.R₀, 0 < rg.radN xc y := by
    intro y hy
    change 0 < rg.r₀ + (xc 1 + y 1)
    have h1 : |y 1| ≤ ‖y‖ := abs_apply_le_norm y 1
    have h2 : ‖y‖ < rg.R₀ := mem_ball_zero_iff.mp hy
    have := abs_le.mp hxc1; have := abs_le.mp (h1.trans h2.le); have := rg.R₀_le; have := rg.r₀_pos
    linarith
  have hrad : ContDiff ℝ ∞ (fun y ↦ rg.radN xc y) := by
    change ContDiff ℝ ∞ (fun x ↦ Ring3D.rr rg.r₀ (xc + x))
    have hrr : ContDiff ℝ ∞ (fun y : R2 ↦ Ring3D.rr rg.r₀ y) := by
      unfold Ring3D.rr
      exact contDiff_const.add ((contDiff_euclidean (𝕜 := ℝ)).mp contDiff_id 1)
    exact hrr.comp (contDiff_const.add contDiff_id)
  have hinv : ContDiffOn ℝ ∞ (fun y ↦ (rg.radN xc y)⁻¹) (Metric.ball (0 : R2) rg.R₀) :=
    hrad.contDiffOn.inv fun y hy ↦ (hpos y hy).ne'
  have hcomp : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ vKRing rg xc N (Layer.phiL l X) ϑ gf K x i) := by
    intro i
    have e0 : (fun x ↦ vKRing rg xc N (Layer.phiL l X) ϑ gf K x 0) =
        fun x ↦ -((rg.radN xc x)⁻¹ * (-(pd 1 (PsiK_ring rg xc N (Layer.phiL l X) ϑ gf K) x))) := by
      funext x; simp [vKRing, perpGrad, e]
    have e1 : (fun x ↦ vKRing rg xc N (Layer.phiL l X) ϑ gf K x 1) =
        fun x ↦ -((rg.radN xc x)⁻¹ * pd 0 (PsiK_ring rg xc N (Layer.phiL l X) ϑ gf K) x) := by
      funext x; simp [vKRing, perpGrad, e]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [e0]
      exact (row_G3_aux_mulU Metric.isOpen_ball hinv (hpdP 1).1.neg
        ((tsupport_neg _).le.trans ((hpdP 1).2.trans hsub))).1.neg
    · rw [e1]
      exact (row_G3_aux_mulU Metric.isOpen_ball hinv (hpdP 0).1 ((hpdP 0).2.trans hsub)).1.neg
  refine ⟨contDiff_euclidean.2 hcomp, fun x hx ↦ ?_⟩
  have h0 := FgParts_reg_ring_aux_zero_of_tsub (hpdP 0).2 x hx
  have h1 := FgParts_reg_ring_aux_zero_of_tsub (hpdP 1).2 x hx
  simp [vKRing, perpGrad, h0, h1]

/-- The components of the `sin` and `cos` velocity coefficients are smooth and supported in the
support of the envelope. -/
private theorem FgParts_reg_ring_aux_vSC (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ)
    (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (gf : R2 → ℝ)
    (hg : ContDiff ℝ ∞ gf) (hsupp : tsupport gf ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (m : Fin 2) :
    (ContDiff ℝ ∞ (fun x ↦ vSRing rg xc N l X gf K x m) ∧
      tsupport (fun x ↦ vSRing rg xc N l X gf K x m) ⊆ tsupport gf) ∧
    (ContDiff ℝ ∞ (fun x ↦ vCRing rg xc N l X gf K x m) ∧
      tsupport (fun x ↦ vCRing rg xc N l X gf K x m) ⊆ tsupport gf) := by
  obtain ⟨hU, hball, _, hinv, -⟩ := FgParts_reg_ring_aux_hp rg xc hxc
  obtain ⟨⟨hAre1, hAre2⟩, ⟨hAim1, hAim2⟩⟩ :=
    FgParts_reg_ring_aux_ARing rg xc hxc X M γ CX ℓ' h N hN l gf hg hsupp K
  have hXs : ContDiff ℝ ∞ X := by
    obtain ⟨G, hG⟩ := h.hx.poly
    have hE : X = Analysis.taylorTrunc M (Analysis.Poly.eval G) := by
      funext y
      rw [hG y]
      conv_lhs => rw [← Analysis.D3_1_jet_eval M G]
      rw [Analysis.D3_1_eval_jet]
    rw [hE]; exact Layer.brace_split_aux_taylor _ _
  have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsubU : tsupport gf ⊆ halfPlaneN rg xc :=
    hsupp.trans ((Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [rg.R₀_pos]))).trans hball)
  have hpX := displacedSiteJets_ring_perp_smooth_aux hXs m
  have hpI := displacedSiteJets_ring_perp_smooth_aux hAim1 m
  have hpR := displacedSiteJets_ring_perp_smooth_aux hAre1 m
  have ePS : (fun x ↦ vParSRing rg xc N l X gf K x m) =
      fun x ↦ (rg.radN xc x)⁻¹ *
        ((N * l * (ARing rg xc N (Layer.phiL l X) gf K x).re) * perpGrad X x m) := by
    funext x; simp only [vParSRing, PiLp.smul_apply, smul_eq_mul]; ring
  have ePC : (fun x ↦ vParCRing rg xc N l X gf K x m) =
      fun x ↦ (rg.radN xc x)⁻¹ *
        ((N * l * (ARing rg xc N (Layer.phiL l X) gf K x).im) * perpGrad X x m) := by
    funext x; simp only [vParCRing, PiLp.smul_apply, smul_eq_mul]; ring
  have hinS : tsupport (fun x ↦
      (N * l * (ARing rg xc N (Layer.phiL l X) gf K x).re) * perpGrad X x m) ⊆
      tsupport gf := tsupport_mul_subset_left.trans (tsupport_mul_subset_right.trans hAre2)
  have hinC : tsupport (fun x ↦
      (N * l * (ARing rg xc N (Layer.phiL l X) gf K x).im) * perpGrad X x m) ⊆
      tsupport gf := tsupport_mul_subset_left.trans (tsupport_mul_subset_right.trans hAim2)
  have hPS := row_G3_aux_mulU hU hinv ((contDiff_const.mul hAre1).mul hpX.1) (hinS.trans hsubU)
  have hPC := row_G3_aux_mulU hU hinv ((contDiff_const.mul hAim1).mul hpX.1) (hinC.trans hsubU)
  have eQS : (fun x ↦ vPerpSRing rg xc N l X gf K x m) =
      fun x ↦ (rg.radN xc x)⁻¹ * perpGrad (fun y ↦
        (ARing rg xc N (Layer.phiL l X) gf K y).im) x m := by
    rfl
  have eQC : (fun x ↦ vPerpCRing rg xc N l X gf K x m) =
      fun x ↦
        -((rg.radN xc x)⁻¹ * perpGrad (fun y ↦
          (ARing rg xc N (Layer.phiL l X) gf K y).re) x m) := by
    rfl
  have hQS := row_G3_aux_mulU hU hinv hpI.1 ((hpI.2.trans hAim2).trans hsubU)
  have hQC := row_G3_aux_mulU hU hinv hpR.1 ((hpR.2.trans hAre2).trans hsubU)
  constructor
  · have e : (fun x ↦ vSRing rg xc N l X gf K x m) =
        fun x ↦ vParSRing rg xc N l X gf K x m + vPerpSRing rg xc N l X gf K x m := by rfl
    rw [e]
    rw [← ePS] at hPS
    rw [← eQS] at hQS
    refine ⟨hPS.1.add hQS.1, ?_⟩
    exact (tsupport_add _ _).trans
        (union_subset (hPS.2.trans hinS) (hQS.2.trans (hpI.2.trans hAim2)))
  · have e : (fun x ↦ vCRing rg xc N l X gf K x m) =
        fun x ↦ vParCRing rg xc N l X gf K x m + vPerpCRing rg xc N l X gf K x m := by rfl
    rw [e]
    have hQC' : ContDiff ℝ ∞ (fun x ↦ vPerpCRing rg xc N l X gf K x m) ∧
        tsupport (fun x ↦ vPerpCRing rg xc N l X gf K x m) ⊆ tsupport gf := by
      rw [eQC]
      exact ⟨hQC.1.neg, (tsupport_neg _).le.trans (hQC.2.trans (hpR.2.trans hAre2))⟩
    rw [← ePC] at hPC
    exact ⟨hPC.1.add hQC'.1, (tsupport_add _ _).trans (union_subset (hPC.2.trans hinC) hQC'.2)⟩

/-- The model velocity `Def46r.vMfun` of a presentation with envelopes supported in the ball of
radius `ℓ'` is smooth and vanishes outside that ball. -/
private theorem FgParts_reg_ring_aux_vMfun {κ : ℝ} {g : RingGeom} {B : NodeBackground g} {M : ℕ}
    (R : NodeRecipeKin κ M B) (N : ℝ) (hN : 1 ≤ N) (t : ℝ) (hxc : g.NodeOK (B.xc t)) (γ CX ℓ' : ℝ)
    (hph : PhaseRegimeRing g (R.X t) M γ CX ℓ') (P : Analysis.Pres)
    (hP : ∀ l ≤ P.L, ∀ q : Fin 2, ContDiff ℝ ∞ (P.g l q t) ∧ tsupport (P.g l q t) ⊆
      Metric.ball (0 : R2) ℓ') :
    ContDiff ℝ ∞ (Def46r.vMfun B R N P t) ∧ ∀ x ∉ Metric.ball (0 : R2) ℓ',
      Def46r.vMfun B R N P t x = 0 := by
  have hrng : ∀ l ∈ Finset.range (P.L + 1), l ≤ P.L :=
    fun l hl ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hv := fun l (hl : l ≤ P.L) (q : Fin 2) ↦
      FgParts_reg_ring_aux_vK g (B.xc t) hxc (R.X t) M γ CX ℓ' hph N hN
    l (Analysis.slotPhase q) (P.g l q t) (hP l hl q).1 (hP l hl q).2 M
  have e : Def46r.vMfun B R N P t = fun x ↦ ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
      vKRing g (B.xc t) N (Layer.phiL l (R.X t)) (Analysis.slotPhase q) (P.g l q t) M x := by rfl
  rw [e]
  refine ⟨ContDiff.sum fun l hl ↦ ContDiff.sum fun q _ ↦ (hv l (hrng l hl) q).1, fun x hx ↦ ?_⟩
  exact Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun q _ ↦
    (hv l (hrng l hl) q).2 x fun hm ↦ hx ((hP l (hrng l hl) q).2 hm)

/-- A smooth function supported in the disc of radius `ρ ≤ 2 R₀`, translated to an admissible node,
is an admissible source for the velocity law. -/
theorem FgParts_reg_ring_aux_adm (g : RingGeom) (xc : R2) (hxc : g.NodeOK xc) (f : R2 → ℝ)
    (hf : ContDiff ℝ ∞ f) (ρ : ℝ) (hρ : ρ ≤ 2 * g.R₀) (hsupp : tsupport f ⊆ Metric.closedBall 0 ρ) :
    Ring3D.AdmSrc g.r₀ (fun y ↦ f (y - xc)) := by
  have hsub : tsupport (fun y ↦ f (y - xc)) ⊆ Metric.closedBall xc ρ := by
    have h1 : Function.support (fun y ↦ f (y - xc)) ⊆ (fun y ↦ y - xc) ⁻¹' tsupport f := by
      intro y hy
      exact subset_tsupport f hy
    have h2 : IsClosed ((fun y : R2 ↦ y - xc) ⁻¹' tsupport f) :=
      (isClosed_tsupport f).preimage (by fun_prop)
    intro y hy
    have hy' := (closure_minimal h1 h2) hy
    have hy'' := hsupp hy'
    rw [Metric.mem_closedBall, dist_eq_norm] at hy'' ⊢
    simpa using hy''
  refine ⟨hf.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
  · exact IsCompact.of_isClosed_subset (isCompact_closedBall xc ρ) (isClosed_tsupport _) hsub
  · intro y hy
    have h1 : ‖y - xc‖ ≤ ρ := by
      have := hsub hy
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    have h2 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have h3 : ‖y‖ ≤ ρ + g.R₀ / 2 := by
      have := norm_add_le (y - xc) xc
      simp only [sub_add_cancel] at this
      linarith
    have h4 : |y 1| ≤ ‖y‖ := by
      have := PiLp.norm_apply_le y 1
      simpa [Real.norm_eq_abs] using this
    have h5 := g.R₀_le
    have h6 := g.r₀_pos
    change -g.r₀ < y 1
    have := (abs_le.mp (h4.trans h3)).1
    linarith

/-- The recentred velocity law of an admissible source is smooth on the half-plane `r > 0`. -/
theorem FgParts_reg_ring_aux_KN_smooth {g : RingGeom} {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (xc : R2) (hxc : g.NodeOK xc) (f : R2 → ℝ)
    (hf : Ring3D.AdmSrc g.r₀ (fun y ↦ f (y - xc))) :
    ContDiffOn ℝ ∞ (KN Kop xc f) (halfPlaneN g xc) := by
  have hs := hK.smooth _ hf
  have hmaps : Set.MapsTo (fun x : R2 ↦ xc + x) (halfPlaneN g xc) (Ring3D.halfPlane g.r₀) :=
    fun x hx ↦ ((FgParts_reg_ring_aux_hp g xc hxc).2.2.2.2 x).mp hx
  exact hs.comp (contDiff_const.add contDiff_id).contDiffOn hmaps

/-- The half-plane `x 1 > -3 r₀ / 4` is open, contains the disc of radius `2 R₀` and lies in the
half-plane `r > 0` of offsets from an admissible node. -/
private theorem FgParts_reg_ring_aux_V (g : RingGeom) (xc : R2) (hxc : g.NodeOK xc) :
    IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) ∧ Metric.closedBall (0 : R2) (2 * g.R₀) ⊆
      Ring3D.halfPlane (3 * g.r₀ / 4) ∧
    Ring3D.halfPlane (3 * g.r₀ / 4) ⊆ halfPlaneN g xc := by
  have hr := g.r₀_pos; have hR := g.R₀_le; have hR0 := g.R₀_pos
  have hopen : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    change IsOpen {x : R2 | -(3 * g.r₀ / 4) < x 1}
    exact isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)
  refine ⟨hopen, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
    have h2 : ‖x‖ ≤ 2 * g.R₀ := mem_closedBall_zero_iff.mp hx
    change -(3 * g.r₀ / 4) < x 1
    have := (abs_le.mp (h1.trans h2)).1
    linarith
  · have h1 : |xc 1| ≤ ‖xc‖ := abs_apply_le_norm xc 1
    have h2 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have h3 : -(3 * g.r₀ / 4) < x 1 := hx
    have h4 := (abs_le.mp (h1.trans h2)).1
    change 0 < g.r₀ + (xc + x) 1
    rw [PiLp.add_apply]
    linarith

/-- Regularity of a well-formed background satisfying the support hypotheses: swirl and vorticity
and their Taylor truncations are smooth, and the velocity is smooth on the half-plane
`x 1 > -3 r₀ / 4`. -/
private theorem FgParts_reg_ring_aux_bg {g : RingGeom} {B : NodeBackground g} (hwf : B.WellFormed)
    (M : ℕ) {t : ℝ}
    (ht : t ∈ Icc B.tIn B.τ) (hThS : tsupport (B.Th t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀))
    (hOmS : tsupport (B.Om t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)) :
    ContDiff ℝ ∞ (B.Th t) ∧ ContDiffOn ℝ ∞ (B.U t) (Ring3D.halfPlane (3 * g.r₀ / 4)) ∧
    ContDiff ℝ ∞ (B.Om t) ∧
    ContDiff ℝ ∞ (B.PMTh M t) ∧ ContDiff ℝ ∞ (B.PMOm M t) ∧ ContDiff ℝ ∞ (B.PMU M t) ∧
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ B.U t x i) (Ring3D.halfPlane (3 * g.r₀ / 4))) ∧
    (∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ B.PMU M t x i)) := by
  obtain ⟨hVo, hVball, hVN⟩ := FgParts_reg_ring_aux_V g (B.xc t) (hwf.node_ok t ht)
  have hmaps : MapsTo (fun x : R2 ↦ (t, x)) (Ring3D.halfPlane (3 * g.r₀ / 4))
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := fun x hx ↦ ⟨ht, hx⟩
  have hsub : Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := fun z hz ↦
    ⟨hz.1, (FgParts_reg_ring_aux_V g (B.xc z.1) (hwf.node_ok z.1 hz.1)).2.2 hz.2⟩
  have hThV : ContDiffOn ℝ ∞ (B.Th t) (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact (hwf.smoothTh.mono hsub).comp (contDiffOn_const.prodMk contDiffOn_id) hmaps
  have hTh : ContDiff ℝ ∞ (B.Th t) :=
    BoussinesqBlowup.Evolution.contDiff_of_contDiffOn_of_tsupport hVo hThV (hThS.trans hVball)
  have hU : ContDiffOn ℝ ∞ (B.U t) (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact (hwf.smoothU.mono hsub).comp (contDiffOn_const.prodMk contDiffOn_id) hmaps
  have hUi : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y ↦ B.U t y i)
      (Ring3D.halfPlane (3 * g.r₀ / 4)) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp_contDiffOn hU
  have hOmV : ContDiffOn ℝ ∞ (B.Om t) (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    have hc : ContDiffOn ℝ ∞ (fun x ↦ curl2 (B.U t) x) (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
      unfold curl2
      exact (ContDiffOn.partialDeriv (k := ∞) (hUi 1) 0 hVo le_rfl).sub
          (ContDiffOn.partialDeriv (k := ∞) (hUi 0) 1 hVo le_rfl)
    exact hc.congr fun x hx ↦ by
      exact hwf.Om_eq t ht x (hVN hx)
  have hOm : ContDiff ℝ ∞ (B.Om t) :=
    BoussinesqBlowup.Evolution.contDiff_of_contDiffOn_of_tsupport hVo hOmV (hOmS.trans hVball)
  have hPMUi : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ B.PMU M t x i) := by
    intro i
    have : (fun x ↦ B.PMU M t x i) = Analysis.taylorTrunc M (fun y ↦ B.U t y i) := by
      funext x; fin_cases i <;> simp [Layer.Background.PMU, Analysis.taylorTruncVec]
    rw [this]; exact Layer.brace_split_aux_taylor _ _
  exact ⟨hTh, hU, hOm, Layer.brace_split_aux_taylor _ _, Layer.brace_split_aux_taylor _ _,
    contDiff_euclidean.2 hPMUi, hUi, hPMUi⟩

/-- Advection of a smooth compactly supported function by a field smooth on an open set containing
its support is smooth, compactly supported and supported in the support of the function. -/
private theorem FgParts_reg_ring_aux_advU {U : Set R2} (hU : IsOpen U) {u : R2 → R2} {f : R2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) :
    ContDiff ℝ ∞ (advect u f) ∧ HasCompactSupport (advect u f) ∧ tsupport (advect u f) ⊆
      tsupport f := by
  have hui : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ u x i) U := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp_contDiffOn hu
  have hpd : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i f) ∧ tsupport (pd i f) ⊆ tsupport f := fun i ↦
    ⟨(contDiff_top_partialDeriv (i := i) hf), PDE.tsupport_partialDeriv_subset i⟩
  have h0 := row_G3_aux_mulU hU (hui 0) (hpd 0).1 ((hpd 0).2.trans hfU)
  have h1 := row_G3_aux_mulU hU (hui 1) (hpd 1).1 ((hpd 1).2.trans hfU)
  have e : advect u f = fun x ↦ u x 0 * pd 0 f x + u x 1 * pd 1 f x := by funext x; rfl
  have hts : tsupport (advect u f) ⊆ tsupport f := by
    rw [e]; exact (tsupport_add _ _).trans
        (union_subset (h0.2.trans (hpd 0).2) (h1.2.trans (hpd 1).2))
  refine ⟨by rw [e]; exact h0.1.add h1.1, ?_, hts⟩
  exact IsCompact.of_isClosed_subset hfc (isClosed_tsupport _) hts

/-- The envelopes of the insertion force are smooth and supported in the seed support. -/
private theorem FgParts_reg_ring_aux_ins {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (t : ℝ)
    (l : ℕ) (q : Fin 2) : (ContDiff ℝ ∞ ((insertionForce Pr p R Nprev).th.g l q t) ∧
      tsupport ((insertionForce Pr p R Nprev).th.g l q t) ⊆ seedSupp Pr p R t) ∧
    (ContDiff ℝ ∞ ((insertionForce Pr p R Nprev).om.g l q t) ∧
      tsupport ((insertionForce Pr p R Nprev).om.g l q t) ⊆ seedSupp Pr p R t) := by
  have hcl : IsClosed (seedSupp Pr p R t) := FgParts_reg_ring_aux_asm_seedClosed Pr p R t
  have hf : ContDiff ℝ ∞ (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) :=
    Pr.hf.smooth.smooth.comp ((contDiff_const (c := p.ell⁻¹)).smul contDiff_id : ContDiff ℝ ∞
      (fun y : R2 ↦ p.ell⁻¹ • y))
  have hgθ : ∃ c : ℝ, (BoussinesqBlowup.Layer.seedMode Pr p).th.coef l q B.tIn = fun x ↦
      c * Pr.f (p.ell⁻¹ • x) := by
    by_cases h1 : l ≤ 1
    · by_cases h2 : l = 1 ∧ q = 0
      · exact ⟨-p.thetaSeed,
            by funext x; simp [Analysis.Pres.coef, BoussinesqBlowup.Layer.seedMode, h2]⟩
      · exact ⟨0, by funext x; simp [Analysis.Pres.coef, BoussinesqBlowup.Layer.seedMode, h1, h2]⟩
    · exact ⟨0, by funext x; simp [Analysis.Pres.coef, BoussinesqBlowup.Layer.seedMode, h1]⟩
  have hgω : (BoussinesqBlowup.Layer.seedMode Pr p).om.coef l q B.tIn = fun _ ↦ 0 := by
    funext x; simp [Analysis.Pres.coef, BoussinesqBlowup.Layer.seedMode, Analysis.Pres.zero]
  obtain ⟨c, hc⟩ := hgθ
  have hΦ : ContDiff ℝ ∞ (fun x : R2 ↦ R.Phi B.tIn t x) := (R.Phi B.tIn t).contDiff
  have hRh : ContDiff ℝ ∞ (fun v : R2 ↦ R.Rhat t B.tIn v) := (R.Rhat t B.tIn).contDiff
  have hv : ContDiff ℝ ∞ (fun x : R2 ↦
      ((BoussinesqBlowup.Layer.seedMode Pr p).th.coef l q B.tIn (R.Phi B.tIn t x)) • e 0 +
        ((BoussinesqBlowup.Layer.seedMode Pr p).om.coef l q B.tIn
          (R.Phi B.tIn t x) / (B.nu κ p.N * l)) • e 1) := by
    rw [hc, hgω]
    simp only [zero_div, zero_smul, add_zero]
    exact ((contDiff_const.mul hf).comp hΦ).smul contDiff_const
  have hvz : ∀ x ∉ seedSupp Pr p R t,
      ((BoussinesqBlowup.Layer.seedMode Pr p).th.coef l q B.tIn (R.Phi B.tIn t x)) • e 0 +
        ((BoussinesqBlowup.Layer.seedMode Pr p).om.coef l q B.tIn
          (R.Phi B.tIn t x) / (B.nu κ p.N * l)) • e 1 = 0 := by
    intro x hx
    have h0 : (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) (R.backLabel t B.tIn x) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) hx
    simp only [NodeRecipeKin.backLabel] at h0
    rw [hc, hgω]
    simp [h0]
  have eTh : (insertionForce Pr p R Nprev).th.g l q t = fun x ↦ rampDeriv Pr B Nprev t *
      R.Rhat t B.tIn
        (((BoussinesqBlowup.Layer.seedMode Pr p).th.coef l q B.tIn (R.Phi B.tIn t x)) • e 0 +
        ((BoussinesqBlowup.Layer.seedMode Pr p).om.coef l q B.tIn
          (R.Phi B.tIn t x) / (B.nu κ p.N * l)) • e 1) 0 := rfl
  have eOm : (insertionForce Pr p R Nprev).om.g l q t = fun x ↦ rampDeriv Pr B Nprev t *
      ((B.nu κ p.N * l) * R.Rhat t B.tIn
        (((BoussinesqBlowup.Layer.seedMode Pr p).th.coef l q B.tIn (R.Phi B.tIn t x)) • e 0 +
        ((BoussinesqBlowup.Layer.seedMode Pr p).om.coef l q B.tIn
          (R.Phi B.tIn t x) / (B.nu κ p.N * l)) • e 1) 1) := rfl
  rw [eTh, eOm]
  refine ⟨⟨contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp (hRh.comp hv)),
      Layer.tsupport_subset_of_eq_zero_off hcl fun x hx ↦ ?_⟩,
    ⟨contDiff_const.mul (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp (hRh.comp hv))),
      Layer.tsupport_subset_of_eq_zero_off hcl fun x hx ↦ ?_⟩⟩
  · show rampDeriv Pr B Nprev t * R.Rhat t B.tIn _ 0 = 0
    rw [hvz x hx, map_zero]; simp
  · show rampDeriv Pr B Nprev t * ((B.nu κ p.N * l) * R.Rhat t B.tIn _ 1) = 0
    rw [hvz x hx, map_zero]; simp

/-- Splitting of a difference of advections, `u · ∇f - v · ∇k = (u - v) · ∇f + v · ∇(f - k)`, for
the swirl brace term. -/
private theorem FgParts_reg_ring_aux_braceG {u v : R2 → R2} {f k : R2 → ℝ} (hf : Differentiable ℝ f)
    (hk : Differentiable ℝ k) (x : R2) :
    advect u f x - advect v k x = advect (fun y ↦ u y - v y) f x +
      advect v (fun y ↦ f y - k y) x := by
  simp only [advect, PiLp.sub_apply, pd_sub (hf _) (hk _)]; ring

/-- The same splitting for the vorticity brace term with the stretching parts `(u_r / r) f` and
`v_r w`. -/
private theorem FgParts_reg_ring_aux_braceO {u v : R2 → R2} {f k r w : R2 → ℝ}
    (hf : Differentiable ℝ f) (hk : Differentiable ℝ k) (x : R2) :
    (advect u f x - (u x) 1 / r x * f x) - (advect v k x - (v x) 1 * w x) =
      (advect (fun y ↦ u y - v y) f x - ((u x - v x) 1 / r x) * f x) +
        (advect v (fun y ↦ f y - k y) x - (v x) 1 * (f x / r x - w x)) := by
  simp only [advect, PiLp.sub_apply, pd_sub (hf _) (hk _)]; ring

/-- Regularity of each part of the force of piece `j`: the background fields are smooth, and every
swirl and vorticity part, from the quadratic terms to the stretching and `RX` remainders, is smooth
with compact support in the disc of radius `2 R₀`. -/
theorem FgParts_reg_ring_aux_core (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        (ContDiff ℝ ∞ (B.Th t) ∧ ContDiff ℝ ∞ (B.PMTh p.M t) ∧ ContDiff ℝ ∞ (B.Om t) ∧
          ContDiff ℝ ∞ (B.PMOm p.M t)) ∧
        (ContDiff ℝ ∞ (Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (Def46r.FgG_leakSelf B Kop R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46r.FgG_leakSelf B Kop R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46r.FgG_leakSelf B Kop R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (Def46r.FgG_leakOlder B Kop R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46r.FgG_leakOlder B Kop R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46r.FgG_leakOlder B Kop R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (advect (fun y ↦ Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
            Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Th t)) ∧
            HasCompactSupport (advect (fun y ↦
              Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
            Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Th t)) ∧
          tsupport (advect (fun y ↦ Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
            Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Th t)) ⊆
              Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t)
            (fun y ↦ B.Th t y - B.PMTh p.M t y)) ∧
            HasCompactSupport (advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t)
            (fun y ↦ B.Th t y - B.PMTh p.M t y)) ∧
          tsupport (advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t)
            (fun y ↦ B.Th t y - B.PMTh p.M t y)) ⊆ Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (Def46r.FgG_transport B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46r.FgG_transport B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46r.FgG_transport B R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (Def46r.FgG_RX B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46r.FgG_RX B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46r.FgG_RX B R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (Def46r.FgO_leakSelf B Kop R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46r.FgO_leakSelf B Kop R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46r.FgO_leakSelf B Kop R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (Def46r.FgO_leakOlder B Kop R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46r.FgO_leakOlder B Kop R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46r.FgO_leakOlder B Kop R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (fun x ↦ advect (fun y ↦
          Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
                Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Om t) x -
              ((Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t x -
                Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 / B.rad t x) * B.Om t x) ∧
                HasCompactSupport (fun x ↦ advect (fun y ↦
                  Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
                Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Om t) x -
              ((Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t x -
                Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 / B.rad t x) * B.Om t x) ∧
          tsupport (fun x ↦ advect (fun y ↦
            Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
                Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Om t) x -
              ((Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t x -
                Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 / B.rad t x) * B.Om t x) ⊆
                  Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (fun x ↦ advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
          B.Om t y - B.PMOm p.M t y) x -
              (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
                (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)) ∧ HasCompactSupport (fun x ↦
                advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
                  B.Om t y - B.PMOm p.M t y) x -
              (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
                (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)) ∧
          tsupport (fun x ↦ advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
            B.Om t y - B.PMOm p.M t y) x -
              (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
                (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)) ⊆ Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.closedBall 0 (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (Def46r.FgO_RX B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46r.FgO_RX B R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46r.FgO_RX B R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.closedBall 0 (2 * g.R₀)) := by
  classical
  intro p hp κ B R K Nprev hH hGl j _ _ t ht
  have hwf := hH.wf
  have hxc : g.NodeOK (B.xc t) := hwf.node_ok t ht
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hH.gauge.N_ge
  obtain ⟨hUo, hball2, hrad, hinv, -⟩ := FgParts_reg_ring_aux_hp g (B.xc t) hxc
  have hR₀ := g.R₀_pos
  have hS1 : Metric.closedBall (0 : R2) g.R₀ ⊆ halfPlaneN g (B.xc t) :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hball2
  have hS12 : Metric.closedBall (0 : R2) g.R₀ ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) :=
    Metric.closedBall_subset_closedBall (by linarith [g.R₀_pos])
  have hS2c : IsCompact (Metric.closedBall (0 : R2) (2 * g.R₀)) := isCompact_closedBall _ _
  have hS2cl : IsClosed (Metric.closedBall (0 : R2) (2 * g.R₀)) := Metric.isClosed_closedBall
  have hThS : tsupport (B.Th t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) := hGl.thSupp t ht
  have hThc : HasCompactSupport (B.Th t) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) hThS
  have hOmS : tsupport (B.Om t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) := by
    exact hGl.omSupp t ht
  have hOmc : HasCompactSupport (B.Om t) :=
    IsCompact.of_isClosed_subset hS2c (isClosed_tsupport _) hOmS
  obtain ⟨hTh, hUU, hOm, hPMTh, hPMOm, hPMU, hUi, hPMUi⟩ :=
    FgParts_reg_ring_aux_bg hwf p.M ht hThS hOmS
  obtain ⟨hVo, hVball, hVN⟩ := FgParts_reg_ring_aux_V g (B.xc t) hxc
  have hV1 : Metric.closedBall (0 : R2) g.R₀ ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := hS12.trans hVball
  have hradV : ∀ x ∈ Ring3D.halfPlane (3 * g.r₀ / 4), 0 < B.rad t x := fun x hx ↦ hVN hx
  have hOmz := FgParts_reg_ring_aux_zero_of_tsub hOmS
  have hX : ContDiff ℝ ∞ (R.X t) := src_rows_smooth_ring_aux_X R t
  have hphs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (fun x ↦ Layer.Pres2.phase R.X p.N l q t x) :=
    fun l q ↦ by
    unfold Layer.Pres2.phase; exact (contDiff_const.mul hX).add contDiff_const
  have hRXs : ContDiff ℝ ∞ (R.RX t) := by
    change ContDiff ℝ ∞ (fun x ↦ advect (B.PMU p.M t) (R.X t) x -
      Analysis.taylorTrunc p.M (advect (B.PMU p.M t) (R.X t)) x)
    exact (Layer.contDiff_advect hPMU hX).1.sub (Layer.brace_split_aux_taylor _ _)
  have hph := hH.phase t ht
  obtain ⟨hmem, hsum, _, hballS⟩ := FgParts_reg_ring_aux_asm_env Pr β Cg p hp R K Nprev hH j ht
  obtain ⟨_, hR0⟩ := FgParts_reg_ring_aux_asm_ballR0 hH ht
  have hballU : Metric.ball (0 : R2) (p.gammaStar * p.ell) ⊆ halfPlaneN g (B.xc t) := hR0.trans hS1
  have hRj := FgParts_reg_ring_aux_asm_real Pr β Cg p hp R K Nprev hH (fun s _ ↦
      src_rows_smooth_ring_aux_X R s)
    j ht ((pieceFam Pr p R Nprev j) j) (Or.inl ⟨j, rfl⟩)
  have hRs := fun n ↦ FgParts_reg_ring_aux_asm_real Pr β Cg p hp R K Nprev hH
    (fun s _ ↦ src_rows_smooth_ring_aux_X R s) j ht (sumTo (pieceFam Pr p R Nprev j) n)
      (Or.inr (Or.inl ⟨n, rfl⟩))
  have hnot : ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), x ∉
      Metric.ball (0 : R2) (p.gammaStar * p.ell) := fun x hx hm ↦ hx (hS12 (hR0 hm))
  have hzTh : ∀ P : Layer.Pres2, tsupport (Layer.Pres2.realTh R.X p.N P t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      (∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), (Layer.Pres2.realTh R.X p.N P t) x = 0) ∧
      ∀ i : Fin 2, ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
        pd i (Layer.Pres2.realTh R.X p.N P t) x = 0 := fun P hP ↦
    ⟨FgParts_reg_ring_aux_zero_of_tsub ((hP.trans hR0).trans hS12),
      fun i ↦ FgParts_reg_ring_aux_zero_of_tsub
        ((((PDE.tsupport_partialDeriv_subset i).trans hP).trans hR0).trans hS12)⟩
  have hzOm : ∀ P : Layer.Pres2, tsupport (Layer.Pres2.realOm R.X p.N P t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      (∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), (Layer.Pres2.realOm R.X p.N P t) x = 0) ∧
      ∀ i : Fin 2, ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
        pd i (Layer.Pres2.realOm R.X p.N P t) x = 0 := fun P hP ↦
    ⟨FgParts_reg_ring_aux_zero_of_tsub ((hP.trans hR0).trans hS12),
      fun i ↦ FgParts_reg_ring_aux_zero_of_tsub
        ((((PDE.tsupport_partialDeriv_subset i).trans hP).trans hR0).trans hS12)⟩
  have hvMj : ContDiff ℝ ∞ (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) ∧
      ∀ x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell),
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x = 0 :=
    FgParts_reg_ring_aux_vMfun R p.N hN1 t hxc p.gammaStar K.CX _ hph
      ((pieceFam Pr p R Nprev j) j).om
      (fun l _ q ↦ ⟨(hmem j l q).2.1, (hmem j l q).2.2.trans hballS⟩)
  have hvMs : ContDiff ℝ ∞ (Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t) ∧
      ∀ x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell),
        Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t x = 0 :=
    FgParts_reg_ring_aux_vMfun R p.N hN1 t hxc p.gammaStar K.CX _ hph
      (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om
      (fun l _ q ↦ ⟨(hsum (j - 1) l q).2.1, (hsum (j - 1) l q).2.2.trans hballS⟩)
  have hvEj : ContDiffOn ℝ ∞ (Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t)
      (halfPlaneN g (B.xc t)) := FgParts_reg_ring_aux_KN_smooth hK (B.xc t) hxc _
      (FgParts_reg_ring_aux_adm g (B.xc t) hxc _ hRj.2.1 g.R₀ (by linarith [g.R₀_pos])
      (hRj.2.2.1.trans hR0))
  have hvEs :
      ContDiffOn ℝ ∞ (Def46r.vEx B Kop R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t)
      (halfPlaneN g (B.xc t)) := FgParts_reg_ring_aux_KN_smooth hK (B.xc t) hxc _
      (FgParts_reg_ring_aux_adm g (B.xc t) hxc _ (hRs (j - 1)).2.1
      g.R₀ (by linarith [g.R₀_pos]) ((hRs (j - 1)).2.2.1.trans hR0))
  have huj : ContDiffOn ℝ ∞ (fun y ↦ Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
      Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) (halfPlaneN g (B.xc t)) :=
    hvEj.sub hvMj.1.contDiffOn
  have hus : ContDiffOn ℝ ∞ (fun y ↦
      Def46r.vEx B Kop R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y -
      Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y)
      (halfPlaneN g (B.xc t)) := hvEs.sub hvMs.1.contDiffOn
  have huj1 : ContDiffOn ℝ ∞ (fun x ↦
      (fun y ↦ Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) x 1 / B.rad t x)
      (halfPlaneN g (B.xc t)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp_contDiffOn huj).div hrad.contDiffOn
      fun x hx ↦ ne_of_gt hx
  have hus1 : ContDiffOn ℝ ∞ (fun x ↦
      (fun y ↦ Def46r.vEx B Kop R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y -
        Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y) x 1 / B.rad t x)
      (halfPlaneN g (B.xc t)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp_contDiffOn hus).div hrad.contDiffOn
      fun x hx ↦ ne_of_gt hx
  have hTjU : tsupport (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ⊆
      halfPlaneN g (B.xc t) := (hRs j).1.2.1.trans hballU
  have hTU : tsupport (Layer.Pres2.realTh R.X p.N ((pieceFam Pr p R Nprev j) j) t) ⊆
      halfPlaneN g (B.xc t) := hRj.1.2.1.trans hballU
  have hOjU : tsupport (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ⊆
      halfPlaneN g (B.xc t) := (hRs j).2.2.1.trans hballU
  have hOU : tsupport (Layer.Pres2.realOm R.X p.N ((pieceFam Pr p R Nprev j) j) t) ⊆
      halfPlaneN g (B.xc t) := hRj.2.2.1.trans hballU
  have omI : ∀ Q : R2 → ℝ, ContDiff ℝ ∞ Q → (∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), Q x = 0) →
      ContDiff ℝ ∞ Q ∧ HasCompactSupport Q ∧ tsupport Q ⊆ Metric.closedBall 0 (2 * g.R₀) :=
        fun Q hQ hz ↦ ⟨hQ, Layer.hasCompactSupport_of_eq_zero_off hS2c hS2cl hz,
      Layer.tsupport_subset_of_eq_zero_off hS2cl hz⟩
  have gaI : ∀ Q : R2 → ℝ, ContDiff ℝ ∞ Q → tsupport Q ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) →
      ContDiff ℝ ∞ Q ∧ HasCompactSupport Q ∧ tsupport Q ⊆ Metric.closedBall 0 (2 * g.R₀) :=
        fun Q hQ hs ↦ ⟨hQ, IsCompact.of_isClosed_subset hS2c (isClosed_tsupport _) hs, hs⟩
  obtain ⟨hP0G, hP0O, hP0B⟩ := FgParts_reg_ring_aux_asm_P0 Pr β Cg p hp R K Nprev hH ht hX
    (fun f hf hfs l m ↦
      ⟨(FgParts_reg_ring_aux_vSC g (B.xc t) hxc (R.X t) p.M p.gammaStar K.CX _ hph p.N hN1 l f
        hf hfs p.M m).1.1,
      (FgParts_reg_ring_aux_vSC g (B.xc t) hxc (R.X t) p.M p.gammaStar K.CX _ hph p.N
        hN1 l f hf hfs p.M m).2.1⟩) j
  refine ⟨⟨hTh, hPMTh, hOm, hPMOm⟩, ⟨hP0G.1, hP0G.2.1, hP0G.2.2.trans hS12⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨hP0O.1, hP0O.2.1, hP0O.2.2.trans hS12⟩, ⟨hP0B.1, hP0B.2.1, hP0B.2.2.trans hS12⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := FgParts_reg_ring_aux_advU hUo huj (hRs j).1.1 (hRs j).1.2.2 hTjU
    exact gaI _ h.1 ((h.2.2.trans ((hRs j).1.2.1.trans hR0)).trans hS12)
  · have h := FgParts_reg_ring_aux_advU hUo hus hRj.1.1 hRj.1.2.2 hTU
    exact gaI _ h.1 ((h.2.2.trans (hRj.1.2.1.trans hR0)).trans hS12)
  · have h := FgParts_reg_ring_aux_advU hUo huj hTh hThc (hThS.trans hball2)
    exact gaI _ h.1 (h.2.2.trans hThS)
  · refine gaI _ (Layer.contDiff_advect hvMj.1 (hTh.sub hPMTh)).1
      (Layer.tsupport_subset_of_eq_zero_off hS2cl fun x hx ↦ ?_)
    exact Layer.advect_eq_zero_of_vel_eq_zero
        (K := Metric.ball (0 : R2) (p.gammaStar * p.ell)) hvMj.2
        _ x (hnot x hx)
  · have h := FgParts_reg_ring_aux_advU hVo (hUU.sub hPMU.contDiffOn) hRj.1.1 hRj.1.2.2
        (hRj.1.2.1.trans (hR0.trans hV1))
    exact gaI _ h.1 ((h.2.2.trans (hRj.1.2.1.trans hR0)).trans hS12)
  · refine gaI _ ?_ (Layer.tsupport_subset_of_eq_zero_off hS2cl fun x hx ↦ ?_)
    · change ContDiff ℝ ∞ (fun x ↦
          ∑ l ∈ Finset.range (((pieceFam Pr p R Nprev j) j).th.L + 1), ∑ q : Fin 2,
        ((pieceFam Pr p R Nprev j) j).th.g l q t x * (p.N * l * R.RX t x) *
          Real.cos (Layer.Pres2.phase R.X p.N l q t x))
      exact ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦
        (((hmem j l q).1.1.mul (contDiff_const.mul hRXs)).mul (Real.contDiff_cos.comp (hphs l q)))
    · change (∑ l ∈ Finset.range (((pieceFam Pr p R Nprev j) j).th.L + 1), ∑ q : Fin 2,
        ((pieceFam Pr p R Nprev j) j).th.g l q t x * (p.N * l * R.RX t x) *
          Real.cos (Layer.Pres2.phase R.X p.N l q t x)) = 0
      exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by
        rw [FgParts_reg_ring_aux_zero_of_tsub
            ((((hmem j l q).1.2.trans hballS).trans hR0).trans hS12) x hx]; simp
  · have h1 := FgParts_reg_ring_aux_advU hUo huj (hRs j).2.1 (hRs j).2.2.2 hOjU
    have h2 := row_G3_aux_mulU hUo huj1 (hRs j).2.1 hOjU
    refine omI _ (h1.1.sub h2.1) fun x hx ↦ ?_
    have z1 :=
      FgParts_reg_ring_aux_zero_of_tsub ((h1.2.2.trans ((hRs j).2.2.1.trans hR0)).trans hS12) x hx
    have z2 := (hzOm _ (hRs j).2.2.1).1 x hx
    change advect (fun y ↦ Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y)
        (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) x -
      ((fun y ↦ Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) x 1 / B.rad t x) *
        (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) x = 0
    rw [z1, z2, mul_zero, sub_zero]
  · have h1 := FgParts_reg_ring_aux_advU hUo hus hRj.2.1 hRj.2.2.2 hOU
    have h2 := row_G3_aux_mulU hUo hus1 hRj.2.1 hOU
    refine omI _ (h1.1.sub h2.1) fun x hx ↦ ?_
    have z1 :=
      FgParts_reg_ring_aux_zero_of_tsub ((h1.2.2.trans (hRj.2.2.1.trans hR0)).trans hS12) x hx
    have z2 := (hzOm _ hRj.2.2.1).1 x hx
    change advect (fun y ↦ Def46r.vEx B Kop R p.N
        (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y
        - Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y)
        (Layer.Pres2.realOm R.X p.N ((pieceFam Pr p R Nprev j) j) t) x -
        ((fun y ↦ Def46r.vEx B Kop R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y -
          Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y) x 1 /
        B.rad t x) * (Layer.Pres2.realOm R.X p.N ((pieceFam Pr p R Nprev j) j) t) x = 0
    rw [z1, z2, mul_zero, sub_zero]
  · have h1 := FgParts_reg_ring_aux_advU hUo huj hOm hOmc (hOmS.trans hball2)
    have h2 := row_G3_aux_mulU hUo huj1 hOm (hOmS.trans hball2)
    refine omI _ (h1.1.sub h2.1) fun x hx ↦ ?_
    have z1 := FgParts_reg_ring_aux_zero_of_tsub (h1.2.2.trans hOmS) x hx
    change advect (fun y ↦ Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Om t) x -
        ((fun y ↦ Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
          Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) x 1 / B.rad t x) * B.Om t x = 0
    rw [z1, hOmz x hx, mul_zero, sub_zero]
  · have h1 := (Layer.contDiff_advect hvMj.1 (hOm.sub hPMOm)).1
    have hco : ContDiffOn ℝ ∞ (fun x ↦ B.Om t x / B.rad t x - B.PMOmOverR p.M t x)
        (halfPlaneN g (B.xc t)) := (hOm.contDiffOn.div hrad.contDiffOn fun x hx ↦ ne_of_gt hx).sub
        (Layer.brace_split_aux_taylor _ _).contDiffOn
    have hv1 : ContDiff ℝ ∞ (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp hvMj.1
    have hv1s : tsupport (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1) ⊆
        halfPlaneN g (B.xc t) := by
      refine (Layer.tsupport_subset_of_eq_zero_off hS2cl fun x hx ↦ ?_).trans hball2
      change Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1 = 0
      rw [hvMj.2 x (hnot x hx)]; rfl
    have h2 := row_G3_aux_mulU hUo hco hv1 hv1s
    have e : (fun x ↦ advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
        B.Om t y - B.PMOm p.M t y) x -
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1 *
          (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)) =
        fun x ↦ advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
          B.Om t y - B.PMOm p.M t y) x -
          (B.Om t x / B.rad t x - B.PMOmOverR p.M t x) *
            Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1 := by
      cas
    rw [e]
    refine omI _ (h1.sub h2.1) fun x hx ↦ ?_
    have z := hvMj.2 x (hnot x hx)
    change advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
        B.Om t y - B.PMOm p.M t y) x -
      (B.Om t x / B.rad t x - B.PMOmOverR p.M t x) *
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1 = 0
    rw [Layer.advect_eq_zero_of_vel_eq_zero (K := Metric.ball (0 : R2) (p.gammaStar * p.ell))
        hvMj.2 _ x (hnot x hx), z]
    simp
  · have h1 := FgParts_reg_ring_aux_advU hVo (hUU.sub hPMU.contDiffOn) hRj.2.1 hRj.2.2.2
        (hRj.2.2.1.trans (hR0.trans hV1))
    have hco : ContDiffOn ℝ ∞ (fun x ↦ B.U t x 1 / B.rad t x - B.PMU p.M t x 1 * B.PMinvR p.M t x +
        B.mu t * (B.rc t / B.rad t x - B.PMrcOverR p.M t x)) (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
      (((hUi 1).div hrad.contDiffOn fun x hx ↦ ne_of_gt (hradV x hx)).sub
        ((hPMUi 1).mul (Layer.brace_split_aux_taylor _ _)).contDiffOn).add
        (contDiffOn_const.mul ((contDiffOn_const.div hrad.contDiffOn fun x hx ↦
          ne_of_gt (hradV x hx)).sub
          (Layer.brace_split_aux_taylor _ _).contDiffOn))
    have h2 := row_G3_aux_mulU hVo hco hRj.2.1 (hRj.2.2.1.trans (hR0.trans hV1))
    refine omI _ (h1.1.sub h2.1) fun x hx ↦ ?_
    have z1 := Layer.advect_eq_zero_of_vel_eq_zero (K := Metric.closedBall (0 : R2) g.R₀)
        (u := fun y ↦ B.U t y - B.PMU p.M t y)
    have z2 := (hzOm _ hRj.2.2.1).1 x hx
    have z3 := (hzOm _ hRj.2.2.1).2
    change advect (fun y ↦ B.U t y - B.PMU p.M t y)
        (Layer.Pres2.realOm R.X p.N ((pieceFam Pr p R Nprev j) j) t) x -
      (B.U t x 1 / B.rad t x - B.PMU p.M t x 1 * B.PMinvR p.M t x +
        B.mu t * (B.rc t / B.rad t x - B.PMrcOverR p.M t x)) * (Layer.Pres2.realOm R.X p.N
          ((pieceFam Pr p R Nprev j) j) t) x = 0
    rw [z2, mul_zero, sub_zero]
    change (B.U t x - B.PMU p.M t x) 0 *
        pd 0 (Layer.Pres2.realOm R.X p.N ((pieceFam Pr p R Nprev j) j) t) x +
        (B.U t x - B.PMU p.M t x) 1 *
        pd 1 (Layer.Pres2.realOm R.X p.N ((pieceFam Pr p R Nprev j) j) t) x = 0
    rw [z3 0 x hx, z3 1 x hx, mul_zero, mul_zero, add_zero]
  · have hr3 : ContDiffOn ℝ ∞ (fun x ↦ (B.rad t x ^ 3)⁻¹) (halfPlaneN g (B.xc t)) :=
      (hrad.contDiffOn.pow 3).inv fun x hx ↦ pow_ne_zero 3 (ne_of_gt hx)
    have hk : ContDiffOn ℝ ∞ (fun x ↦ B.kappaEffN t x - B.PMkappa p.M t x)
        (halfPlaneN g (B.xc t)) := by
      refine ContDiffOn.sub ?_ (Layer.brace_split_aux_taylor _ _).contDiffOn
      change ContDiffOn ℝ ∞ (fun x ↦ 2 * B.Th t x / B.rad t x ^ 3) (halfPlaneN g (B.xc t))
      exact (contDiffOn_const.mul hTh.contDiffOn).div (hrad.contDiffOn.pow 3) fun x hx ↦
          pow_ne_zero 3 (ne_of_gt hx)
    have hgz : ContDiffOn ℝ ∞ (fun x ↦ B.gzField t x - B.PMgz p.M t x) (halfPlaneN g (B.xc t)) := by
      refine ContDiffOn.sub ?_ (Layer.brace_split_aux_taylor _ _).contDiffOn
      change ContDiffOn ℝ ∞ (fun x ↦ 2 * pd 0 (B.Th t) x / B.rad t x ^ 3) (halfPlaneN g (B.xc t))
      exact (contDiffOn_const.mul (contDiff_top_partialDeriv (i := 0) hTh).contDiffOn).div
          (hrad.contDiffOn.pow 3)
        fun x hx ↦ pow_ne_zero 3 (ne_of_gt hx)
    have hi3 : ContDiffOn ℝ ∞ (fun x ↦ (B.rad t x ^ 3)⁻¹ - B.PMinvR3 p.M t x)
        (halfPlaneN g (B.xc t)) := hr3.sub (Layer.brace_split_aux_taylor _ _).contDiffOn
    have hf1 : ContDiff ℝ ∞ (pd 0 (Layer.Pres2.realTh R.X p.N ((pieceFam Pr p R Nprev j) j) t)) ∧
        tsupport (pd 0 (Layer.Pres2.realTh R.X p.N ((pieceFam Pr p R Nprev j) j) t)) ⊆
        halfPlaneN g (B.xc t) :=
      ⟨(contDiff_top_partialDeriv (i := 0) hRj.1.1), (PDE.tsupport_partialDeriv_subset 0).trans hTU⟩
    have hprod : ContDiff ℝ ∞ (fun y ↦
        (Layer.Pres2.realTh R.X p.N ((pieceFam Pr p R Nprev j) j) t) y *
        ((Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t) y +
          (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) y)) :=
      hRj.1.1.mul ((hRs (j - 1)).1.1.add (hRs j).1.1)
    have hprodS : tsupport (fun y ↦ (Layer.Pres2.realTh R.X p.N ((pieceFam Pr p R Nprev j) j) t) y *
        ((Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t) y +
          (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) y)) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) := tsupport_mul_subset_left.trans hRj.1.2.1
    have hf3 :
        ContDiff ℝ ∞ (pd 0 (fun y ↦ (Layer.Pres2.realTh R.X p.N ((pieceFam Pr p R Nprev j) j) t) y *
          ((Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t) y +
            (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) y))) ∧
        tsupport (pd 0 (fun y ↦ (Layer.Pres2.realTh R.X p.N ((pieceFam Pr p R Nprev j) j) t) y *
          ((Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t) y +
            (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) y))) ⊆
          halfPlaneN g (B.xc t) := ⟨(contDiff_top_partialDeriv (i := 0) hprod),
        ((PDE.tsupport_partialDeriv_subset 0).trans hprodS).trans hballU⟩
    have hA := row_G3_aux_mulU hUo hk hf1.1 hf1.2
    have hB := row_G3_aux_mulU hUo hgz hRj.1.1 hTU
    have hC := row_G3_aux_mulU hUo hi3 hf3.1 hf3.2
    refine omI _ ((hA.1.neg.sub hB.1).sub hC.1) fun x hx ↦ ?_
    have z1 := (hzTh _ hRj.1.2.1).2 0 x hx
    have z2 := (hzTh _ hRj.1.2.1).1 x hx
    have z3 : pd 0 (fun y ↦ (Layer.Pres2.realTh R.X p.N ((pieceFam Pr p R Nprev j) j) t) y *
        ((Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t) y +
          (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) y)) x = 0 :=
      FgParts_reg_ring_aux_zero_of_tsub
        ((((PDE.tsupport_partialDeriv_subset 0).trans hprodS).trans hR0).trans hS12) x hx
    change -((B.kappaEffN t x - B.PMkappa p.M t x) *
        pd 0 (Layer.Pres2.realTh R.X p.N ((pieceFam Pr p R Nprev j) j) t) x) -
      (B.gzField t x - B.PMgz p.M t x) *
        (Layer.Pres2.realTh R.X p.N ((pieceFam Pr p R Nprev j) j) t) x -
      ((B.rad t x ^ 3)⁻¹ - B.PMinvR3 p.M t x) *
        pd 0 (fun y ↦ (Layer.Pres2.realTh R.X p.N ((pieceFam Pr p R Nprev j) j) t) y *
          ((Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t) y +
            (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) y)) x = 0
    rw [z1, z2, z3]; ring
  · have hco : ContDiffOn ℝ ∞ (fun x ↦ (B.rad t x)⁻¹ - B.PMinvR p.M t x) (halfPlaneN g (B.xc t)) :=
      hinv.sub (Layer.brace_split_aux_taylor _ _).contDiffOn
    have hvj1 : ContDiff ℝ ∞ (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp hvMj.1
    have hvs1 : ContDiff ℝ ∞ (fun x ↦
        Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp hvMs.1
    have hin : ContDiff ℝ ∞ (fun x ↦
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1 *
        (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) x +
        Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t x 1 *
        (Layer.Pres2.realOm R.X p.N ((pieceFam Pr p R Nprev j) j) t) x) :=
      (hvj1.mul (hRs j).2.1).add (hvs1.mul hRj.2.1)
    have hinS : tsupport (fun x ↦
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1 *
        (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) x +
        Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t x 1 *
        (Layer.Pres2.realOm R.X p.N ((pieceFam Pr p R Nprev j) j) t) x) ⊆
        halfPlaneN g (B.xc t) := by
      refine (Layer.tsupport_subset_of_eq_zero_off hS2cl fun x hx ↦ ?_).trans hball2
      change Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1 *
          (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) x +
          Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t x 1 *
          (Layer.Pres2.realOm R.X p.N ((pieceFam Pr p R Nprev j) j) t) x = 0
      rw [(hzOm _ (hRs j).2.2.1).1 x hx, (hzOm _ hRj.2.2.1).1 x hx, mul_zero, mul_zero, add_zero]
    have h2 := row_G3_aux_mulU hUo hco hin hinS
    refine omI _ h2.1.neg fun x hx ↦ ?_
    change -(((B.rad t x)⁻¹ - B.PMinvR p.M t x) *
      (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1 *
        (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) x +
        Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t x 1 *
        (Layer.Pres2.realOm R.X p.N ((pieceFam Pr p R Nprev j) j) t) x)) = 0
    rw [(hzOm _ (hRs j).2.2.1).1 x hx, (hzOm _ hRj.2.2.1).1 x hx, mul_zero, mul_zero,
        add_zero, mul_zero, neg_zero]
  · refine omI _ ?_ fun x hx ↦ ?_
    · change ContDiff ℝ ∞ (fun x ↦
          -∑ l ∈ Finset.range (((pieceFam Pr p R Nprev j) j).om.L + 1), ∑ q : Fin 2,
        ((pieceFam Pr p R Nprev j) j).om.g l q t x * (p.N * l * R.RX t x) *
          Real.sin (Layer.Pres2.phase R.X p.N l q t x))
      exact (ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦
        (((hmem j l q).2.1.mul (contDiff_const.mul hRXs)).mul
          (Real.contDiff_sin.comp (hphs l q)))).neg
    · change -(∑ l ∈ Finset.range (((pieceFam Pr p R Nprev j) j).om.L + 1), ∑ q : Fin 2,
        ((pieceFam Pr p R Nprev j) j).om.g l q t x * (p.N * l * R.RX t x) *
          Real.sin (Layer.Pres2.phase R.X p.N l q t x)) = 0
      rw [neg_eq_zero]
      exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by
        rw [FgParts_reg_ring_aux_zero_of_tsub
            ((((hmem j l q).2.2.trans hballS).trans hR0).trans hS12) x hx]; simp

/-- The good force of piece `j ≤ M` is smooth with compact support in the disc of radius `2 R₀`, in
both its swirl and vorticity parts, its realized force presentation is too, and the vorticity part
translated to the node is an admissible source for the velocity law. -/
theorem FgParts_sum_reg_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K →
      ∀ j ≤ p.M, ∀ t ∈ Icc B.tIn B.τ,
        (ContDiff ℝ ∞ (FgoodG Kop Pr p R Nprev j t) ∧
          HasCompactSupport (FgoodG Kop Pr p R Nprev j t) ∧
          tsupport (FgoodG Kop Pr p R Nprev j t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (FgoodO Kop Pr p R Nprev j t) ∧
          HasCompactSupport (FgoodO Kop Pr p R Nprev j t) ∧
          tsupport (FgoodO Kop Pr p R Nprev j t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) ∧
          Ring3D.AdmSrc g.r₀ (fun y ↦ FgoodO Kop Pr p R Nprev j t (y - B.xc t))) ∧
        (1 ≤ j →
          ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j) t) ∧
          HasCompactSupport (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j) t) ∧
          tsupport (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j) t) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (1 ≤ j →
          ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t) ∧
          HasCompactSupport (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t) ∧
          tsupport (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀) ∧
          Ring3D.AdmSrc g.r₀ (fun y ↦
            Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t (y - B.xc t))) := by
  classical
  intro p hp κ B R K Nprev hH hGl j hjM t ht
  have hxc : g.NodeOK (B.xc t) := hH.wf.node_ok t ht
  have hR₀ := g.R₀_pos
  obtain ⟨_, hR0⟩ := FgParts_reg_ring_aux_asm_ballR0 hH ht
  have hS12 : Metric.closedBall (0 : R2) g.R₀ ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hb2 : Metric.ball (0 : R2) (p.gammaStar * p.ell) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) :=
    hR0.trans hS12
  have hS2c : IsCompact (Metric.closedBall (0 : R2) (2 * g.R₀)) := isCompact_closedBall _ _
  have hS2cl : IsClosed (Metric.closedBall (0 : R2) (2 * g.R₀)) := Metric.isClosed_closedBall
  have pk : ∀ Q : R2 → ℝ, ContDiff ℝ ∞ Q → tsupport Q ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) →
      ContDiff ℝ ∞ Q ∧ HasCompactSupport Q ∧ tsupport Q ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) :=
    fun Q hQ hs ↦ ⟨hQ, IsCompact.of_isClosed_subset hS2c (isClosed_tsupport _) hs, hs⟩
  have pkA : ∀ Q : R2 → ℝ, ContDiff ℝ ∞ Q → tsupport Q ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) →
      ContDiff ℝ ∞ Q ∧ HasCompactSupport Q ∧ tsupport Q ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) ∧
        Ring3D.AdmSrc g.r₀ (fun y ↦ Q (y - B.xc t)) := fun Q hQ hs ↦
    ⟨hQ, IsCompact.of_isClosed_subset hS2c (isClosed_tsupport _) hs, hs,
      FgParts_reg_ring_aux_adm g (B.xc t) hxc Q hQ (2 * g.R₀) le_rfl hs⟩
  have hX : ∀ s ∈ Icc B.tIn B.τ, ContDiff ℝ ∞ (R.X s) := fun s _ ↦ src_rows_smooth_ring_aux_X R s
  obtain ⟨hmem, hsum, hft, hballS⟩ := FgParts_reg_ring_aux_asm_env Pr β Cg p hp R K Nprev hH j ht
  have hFt : 1 ≤ j →
      (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j) t) ∧
        HasCompactSupport (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j) t) ∧
        tsupport (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j) t) ⊆
        Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
      (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t) ∧
        HasCompactSupport (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t) ∧
        tsupport (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t) ⊆
        Metric.closedBall (0 : R2) (2 * g.R₀) ∧
        Ring3D.AdmSrc g.r₀ (fun y ↦
          Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t (y - B.xc t))) := by
    intro hj1
    have h := FgParts_reg_ring_aux_asm_real Pr β Cg p hp R K Nprev hH hX j ht
        (Ftilde Pr p R Nprev j)
      (Or.inr (Or.inr ⟨hj1, rfl⟩))
    exact ⟨pk _ h.1.1 (h.1.2.1.trans hb2), pkA _ h.2.1 (h.2.2.1.trans hb2)⟩
  by_cases hj0 : j = 0
  · subst hj0
    have hins := fun l q ↦ FgParts_reg_ring_aux_ins Pr p R Nprev t l q
    have hre := Layer.contDiff_realTh_realOm R.X t (hX t ht) p.N (insertionForce Pr p R Nprev)
        (p.gammaStar * p.ell)
      (fun l _ q ↦ ⟨(hins l q).1.1, (hins l q).1.2.trans hballS⟩)
      (fun l _ q ↦ ⟨(hins l q).2.1, (hins l q).2.2.trans hballS⟩)
    have eG : FgoodG Kop Pr p R Nprev 0 t =
        Layer.Pres2.realTh R.X p.N (insertionForce Pr p R Nprev) t := by
      rfl
    have eO : FgoodO Kop Pr p R Nprev 0 t =
        Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t := by
      rfl
    rw [eG, eO]
    exact ⟨pk _ hre.1.1 (hre.1.2.1.trans hb2), pkA _ hre.2.1 (hre.2.2.1.trans hb2),
      fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    obtain ⟨⟨hTh, hPMTh, hOm, hPMOm⟩, hq, hls, hlo, hbd, hbe, htr, hrx, hoq, hob, hols, holo, hobd,
        hobe, hotr, hotq,
      hosr, horx⟩ := FgParts_reg_ring_aux_core g Kop hK Pr β Cg p hp R K Nprev hH hGl j hj1 hjM t ht
    have hThd : Differentiable ℝ (B.Th t) := hTh.differentiable (by simp)
    have hPMThd : Differentiable ℝ (B.PMTh p.M t) := hPMTh.differentiable (by simp)
    have hOmd : Differentiable ℝ (B.Om t) := hOm.differentiable (by simp)
    have hPMOmd : Differentiable ℝ (B.PMOm p.M t) := hPMOm.differentiable (by simp)
    have z := fun {Q : R2 → ℝ} (h : tsupport Q ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)) ↦
      FgParts_reg_ring_aux_zero_of_tsub h
    have eBG : Def46r.FgG_brace B Kop R p.N (pieceFam Pr p R Nprev j) j t = fun x ↦
        advect (fun y ↦ Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
          Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Th t) x +
          advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
            B.Th t y - B.PMTh p.M t y) x := funext fun x ↦ FgParts_reg_ring_aux_braceG hThd hPMThd x
    have eBO : Def46r.FgO_brace B Kop R p.N (pieceFam Pr p R Nprev j) j t = fun x ↦
        (advect (fun y ↦ Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
          Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Om t) x -
          ((fun y ↦ Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
            Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) x 1 / B.rad t x) * B.Om t x) +
        (advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
          B.Om t y - B.PMOm p.M t y) x -
          Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1 *
            (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)) :=
      funext fun x ↦ FgParts_reg_ring_aux_braceO hOmd hPMOmd x
    have hBG : ContDiff ℝ ∞ (Def46r.FgG_brace B Kop R p.N (pieceFam Pr p R Nprev j) j t) ∧
        ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
          Def46r.FgG_brace B Kop R p.N (pieceFam Pr p R Nprev j) j t x = 0 := by
      rw [eBG]
      exact ⟨hbd.1.add hbe.1, fun x hx ↦ by cas⟩
    have hBO : ContDiff ℝ ∞ (Def46r.FgO_brace B Kop R p.N (pieceFam Pr p R Nprev j) j t) ∧
        ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
          Def46r.FgO_brace B Kop R p.N (pieceFam Pr p R Nprev j) j t x = 0 := by
      rw [eBO]
      refine ⟨hobd.1.add hobe.1, fun x hx ↦ ?_⟩
      have z1 := z hobd.2.2 x hx
      have z2 := z hobe.2.2 x hx
      simp only at z1 z2
      change (advect _ _ x - _) + (advect _ _ x - _) = 0
      rw [z1, z2, add_zero]
    have eG : FgoodG Kop Pr p R Nprev j t = fun x ↦
        Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev j) j t x +
          Def46r.FgG_leakSelf B Kop R p.N (pieceFam Pr p R Nprev j) j t x +
        Def46r.FgG_leakOlder B Kop R p.N (pieceFam Pr p R Nprev j) j t x +
          Def46r.FgG_brace B Kop R p.N (pieceFam Pr p R Nprev j) j t x +
        Def46r.FgG_transport B R p.N (pieceFam Pr p R Nprev j) j t x +
          Def46r.FgG_RX B R p.N (pieceFam Pr p R Nprev j) j t x := by
      funext x; simp [FgoodG, hj0, Def46r.FgG]
    have eO : FgoodO Kop Pr p R Nprev j t = fun x ↦
        Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev j) j t x +
          Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev j) j t x +
        Def46r.FgO_leakSelf B Kop R p.N (pieceFam Pr p R Nprev j) j t x +
          Def46r.FgO_leakOlder B Kop R p.N (pieceFam Pr p R Nprev j) j t x +
        Def46r.FgO_brace B Kop R p.N (pieceFam Pr p R Nprev j) j t x +
          Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev j) j t x +
        Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev j) j t x +
          Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev j) j t x +
        Def46r.FgO_RX B R p.N (pieceFam Pr p R Nprev j) j t x := by
      funext x; simp [FgoodO, hj0, Def46r.FgO]
    refine ⟨?_, ?_, fun _ ↦ (hFt hj1).1, fun _ ↦ (hFt hj1).2⟩
    · rw [eG]
      refine pk _ (((((hq.1.add hls.1).add hlo.1).add hBG.1).add htr.1).add hrx.1)
        (Layer.tsupport_subset_of_eq_zero_off hS2cl fun x hx ↦ ?_)
      show _ + _ + _ + _ + _ + _ = (0 : ℝ)
      rw [z hq.2.2 x hx, z hls.2.2 x hx, z hlo.2.2 x hx, hBG.2 x hx, z htr.2.2 x hx, z hrx.2.2 x hx]
      ring
    · rw [eO]
      refine pkA _
          ((((((((hoq.1.add hob.1).add hols.1).add holo.1).add hBO.1).add hotr.1).add hotq.1).add
        hosr.1).add horx.1) (Layer.tsupport_subset_of_eq_zero_off hS2cl fun x hx ↦ ?_)
      show _ + _ + _ + _ + _ + _ + _ + _ + _ = (0 : ℝ)
      rw [z hoq.2.2 x hx, z hob.2.2 x hx, z hols.2.2 x hx,
        z holo.2.2 x hx, hBO.2 x hx, z hotr.2.2 x hx, z hotq.2.2 x hx,
        z hosr.2.2 x hx, z horx.2.2 x hx]
      ring

end EulerBlowup.Ring.Layer
