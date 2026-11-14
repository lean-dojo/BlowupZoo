/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit.WeightedBounds
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness

public import EulerBlowup.SolutionConstruction.FanRing.Identity
import PDE.FDeriv.PartialDeriv
import CAS.CEGA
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
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The junk ratio and the segment rows

The junk ratio `JunkRatioR` of a layer weighs the site coefficients of the lower layers, with their
logarithmic factors, against the fifth root of the previous frequency. It is nonnegative and
eventually at most one (`junkRatio_nonneg_ring`, `junkRatio_eventually_ring`). We also prove the
segment mean value step (`timeReg_layer_ampRows_ring_s_asm_2_auxfb_segMVT`) and the weighted rows of
the older displacement differences (`timeReg_layer_ampRows_ring_s_for_2_aux_olderDisp`) used by the
amplitude rows.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
open PDE

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- The junk ratio of layer `m`: `(n + 3)^n (n + 1)` times the sum over the lower layers of the rate
constants `CfR (log N)^CfR`, divided by `N_(m-1)^(1/5)`. -/
@[expose]
def JunkRatioR (Cr : ℝ → ℝ) (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr) (n m : ℕ) : ℝ :=
((n : ℝ) + 3) ^ n * ((n : ℝ) + 1) *
    (∑ l ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.pl.P m).β + 2),
      CfR Cr K hK χ₀ hχ T l j * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l j) / T.pl.N (m -
        1) ^ (1 / 5 : ℝ)

/-- The junk ratio is nonnegative. -/
theorem junkRatio_nonneg_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n m : ℕ) :
    0 ≤ JunkRatioR Cr K hK χ₀ hχ T n m := by
  have hS1 : T.StateRed Cg 1 := (hT.state 1 le_rfl).1
  have hbase := hS1.S7_base
  have hN0 := hT.base.N0_ge
  have hsmall := hT.basesmall.1
  have h316 : (316 : ℝ) ≤ Real.sqrt (κc * T.pl.base.A0) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hN0eq : T.pl.N 0 = T.pl.base.N0 := by unfold Tower.TowerData.N; rw [ite_eq_left rfl]
  have h100 : 100 ≤ Real.log (T.pl.N 1) := by linarith
  have hdbl : ∀ n, 1 ≤ n → 2 * Real.log (T.pl.N n) ≤ Real.log (T.pl.N (n + 1)) := fun n hn ↦
    ((hT.state (n + 1) (by omega)).1.S7_gauge n hn le_rfl).2.2.2
  have hlog1 : ∀ n, 1 ≤ n → 100 ≤ Real.log (T.pl.N n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h100
    | succ k hk ih => have := hdbl k hk; linarith
  have hpos : ∀ n, 0 < T.pl.N n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; rw [hN0eq]; linarith
    · have : T.pl.N n = (T.pl.P n).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
      rw [this]; exact Real.exp_pos _
  have hN : ∀ n, 1 ≤ T.pl.N n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; rw [hN0eq]; linarith
    · exact (Real.log_nonneg_iff (hpos n)).1 (by linarith [hlog1 n hn])
  unfold JunkRatioR
  apply div_nonneg
  · refine mul_nonneg (by positivity) ?_
    refine Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    have hc : 0 ≤ CfR Cr K hK χ₀ hχ T l j := by
      obtain ⟨Ccr, h0, -⟩ := Classical.choose_spec (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P l).β
        (max (Cr (T.pl.P l).β) 0) (le_max_right _ _) χ₀ hχ)
      exact (h0 j).1
    exact mul_nonneg hc (Real.rpow_nonneg (Real.log_nonneg (hN l)) _)
  · exact Real.rpow_nonneg (by linarith [hN (m - 1)]) _

/-- The frequency ladder: `log N` and `N` are monotone and `N_n² ≤ N_(n+1)`. -/
theorem junkRatio_eventually_ring_aux_ladder {pde : Tower.PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    100 ≤ Real.log (T.pl.N 1) ∧
    (∀ n, 1 ≤ n → 2 * Real.log (T.pl.N n) ≤ Real.log (T.pl.N (n + 1))) ∧
    (∀ n, 1 ≤ T.pl.N n) ∧
    (∀ l m, 1 ≤ l → l ≤ m → Real.log (T.pl.N l) ≤ Real.log (T.pl.N m)) ∧
    (∀ n, T.pl.N n ^ 2 ≤ T.pl.N (n + 1)) ∧
    (∀ l m, l ≤ m → T.pl.N l ≤ T.pl.N m) :=
  SolutionConstruction.junkRatio_ladder_of_core hT.toCore hT.basesmall.1

/-- The order constants `kmaxβ` and `Kreg` are monotone along the tower, and `kmaxβ` is the jet
order of the layer. -/
theorem junkRatio_eventually_ring_aux_beta {pde : Tower.PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (l m : ℕ) (hl : 1 ≤ l) (hlm : l ≤ m) :
    0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ (T.pl.P l).β ∧ (T.pl.P l).β ≤ 1 / 80 ∧
    (T.pl.P l).β ∈ Layer.halvingChain (T.pl.P m).β ∧ Layer.halvingChain (T.pl.P l).β ⊆
      Layer.halvingChain (T.pl.P m).β ∧
    Layer.kmaxβ (T.pl.P l).β ≤ Layer.kmaxβ (T.pl.P m).β ∧
    (∀ n, Layer.Kreg n (T.pl.P l).β ≤ Layer.Kreg n (T.pl.P m).β) ∧
    (T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2) = Layer.kmaxβ (T.pl.P m).β :=
  SolutionConstruction.junkRatio_beta_of_core hT.toCore hT.halving.1 l m hl hlm

/-- The junk ratio is at most 1 for all late layers. -/
theorem junkRatio_eventually_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNregR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n : ℕ) :
    ∃ m₂ : ℕ, ∀ m, m₂ ≤ m → JunkRatioR Cr K hK χ₀ hχ T n m ≤ 1 := by
  obtain ⟨h100, hdbl, hN1, hlogmono, -, _⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hCf : ∀ l, CfR Cr K hK χ₀ hχ T l = CfAtR (g := g) (Pr := Pr) Cr K hK χ₀ hχ (T.pl.P l).β :=
    fun l ↦ rfl
  have hCf0 : ∀ b j, 0 ≤ CfAtR (g := g) (Pr := Pr) Cr K hK χ₀ hχ b j := fun b j ↦ by
    obtain ⟨Ccr, h0, -⟩ :=
      Classical.choose_spec (Layer.nthrRatesRing_spec g K hK Pr b (max (Cr b) 0)
          (le_max_right _ _) χ₀ hχ)
    exact (h0 j).1
  have hlog0 : ∀ l, 0 ≤ Real.log (T.pl.N l) := fun l ↦ Real.log_nonneg (hN1 l)
  have hlogbig : ∀ m : ℕ, 1 ≤ m → (100 : ℝ) * 2 ^ (m - 1) ≤ Real.log (T.pl.N m) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simpa using h100
      · have := ih hk
        have h2 := hdbl k hk
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
        linarith
  have hm_le_log : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Real.log (T.pl.N m) := by
    intro m hm
    have h1 := hlogbig m hm
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3 : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [h3] at h2
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (m - 1)]
  have hhalf : ∀ m, 2 ≤ m → (T.pl.P (m - 1)).β / 2 ≤ (T.pl.P m).β := by
    intro m hm
    obtain ⟨hβ1, hβ2, hrule⟩ := hT.halving
    have hβpos : 0 < (T.pl.P (m - 1)).β :=
      (junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT (m - 1) (m - 1) (by omega) le_rfl).1
    rcases Nat.lt_or_ge m 3 with h3 | h3
    · have : m = 2 := by omega
      subst this
      have e1 : (T.pl.P 1).β = 1 / 80 := hβ1
      have e2 : (T.pl.P 2).β = 1 / 80 := hβ2
      change (T.pl.P 1).β / 2 ≤ (T.pl.P 2).β
      rw [e1, e2]; norm_num
    · obtain ⟨hyes, hno⟩ := hrule (m - 2) (by omega)
      have e1 : m - 2 + 1 = m - 1 := by omega
      have e2 : m - 2 + 2 = m := by omega
      rw [e1, e2] at hyes hno
      by_cases hE : SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho (m - 1)
          ((T.pl.P (m - 1)).β / 2)
      · have h' : (T.pl.P m).β = (T.pl.P (m - 1)).β / 2 := hyes hE
        rw [h']
      · have h' : (T.pl.P m).β = (T.pl.P (m - 1)).β := hno hE
        rw [h']; linarith
  suffices key : ∃ m₂ : ℕ, 2 ≤ m₂ ∧ ∀ m, m₂ ≤ m → ∃ G : ℝ, 0 ≤ G ∧
      (∑ l ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.pl.P m).β + 2),
        CfR Cr K hK χ₀ hχ T l j * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l j) ≤
          ((m : ℝ) - 1) * G ∧
      Real.log (T.pl.N (m - 1)) * G ≤ T.pl.N (m - 1) ^ (1 / 5 : ℝ) by
    obtain ⟨m₂, _, h⟩ := key
    set cn : ℝ := ((n : ℝ) + 3) ^ n * ((n : ℝ) + 1)
    have hcn0 : 0 < cn := by positivity
    have hev : ∀ᶠ m : ℕ in Filter.atTop, ((m : ℝ) ^ 1 / 2 ^ m) < 25 / cn :=
      (tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two).eventually
        (Iio_mem_nhds (by positivity))
    obtain ⟨m₄, hm₄⟩ := Filter.eventually_atTop.1 hev
    refine ⟨max m₂ (max m₄ 2), fun m hm ↦ ?_⟩
    have hm2' : m₂ ≤ m := le_trans (le_max_left _ _) hm
    have hm4 : m₄ ≤ m := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
    have hm2 : 2 ≤ m := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hm
    obtain ⟨G, hG0, hnum, hxG⟩ := h m hm2'
    have hNpos : 0 < T.pl.N (m - 1) := by linarith [hN1 (m - 1)]
    set x := Real.log (T.pl.N (m - 1))
    have hcx : cn * ((m : ℝ) - 1) ≤ x := by
      have h1 := hm₄ m hm4
      rw [pow_one, div_lt_div_iff₀ (by positivity) hcn0] at h1
      have h2 := hlogbig (m - 1) (by omega)
      have e2 : (2 : ℝ) ^ m = 4 * 2 ^ (m - 1 - 1) := by grind
      rw [e2] at h1
      have : cn * ((m : ℝ) - 1) ≤ cn * m := by nlinarith
      linarith
    unfold JunkRatioR
    rw [div_le_one (Real.rpow_pos_of_pos hNpos _)]
    calc ((n : ℝ) + 3) ^ n * ((n : ℝ) + 1) * (∑ l ∈ Finset.Ico 1 m,
        ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.pl.P m).β + 2),
        CfR Cr K hK χ₀ hχ T l j * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l j)
        ≤ cn * (((m : ℝ) - 1) * G) := mul_le_mul_of_nonneg_left hnum hcn0.le
      _ = (cn * ((m : ℝ) - 1)) * G := by ring
      _ ≤ x * G := mul_le_mul_of_nonneg_right hcx hG0
      _ ≤ T.pl.N (m - 1) ^ (1 / 5 : ℝ) := hxG
  have hcmp : ∀ m, 2 ≤ m → ∀ (b : ℝ), 0 < b → b ≤ (T.pl.P m).β →
      ∀ J : ℕ, n + Layer.kmaxβ (T.pl.P m).β + 2 ≤ J →
      (∑ l ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.pl.P m).β + 2),
        CfR Cr K hK χ₀ hχ T l j * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l j) ≤
      ((m : ℝ) - 1) * ∑ b' ∈ Layer.halvingChain b, ∑ j ∈ Finset.range J,
        CfAtR (g := g) (Pr := Pr) Cr K hK χ₀ hχ b' j * Real.log (T.pl.N (m - 1)) ^ CfAtR (g := g)
        (Pr := Pr) Cr K hK χ₀ hχ b' j := by
    intro m hm b hb hbm J hJ
    set x := Real.log (T.pl.N (m - 1))
    have hx0 : 0 ≤ x := hlog0 _
    set G := ∑ b' ∈ Layer.halvingChain b, ∑ j ∈ Finset.range J, CfAtR (g := g)
        (Pr := Pr) Cr K hK χ₀ hχ b' j * x ^ CfAtR (g := g) (Pr := Pr) Cr K hK χ₀ hχ b' j with hG
    have hterm : ∀ l ∈ Finset.Ico 1 m, (∑ j ∈ Finset.range (n + Layer.kmaxβ (T.pl.P m).β + 2),
        CfR Cr K hK χ₀ hχ T l j * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l j) ≤ G := by
      intro l hl
      obtain ⟨hl1, hlm⟩ := Finset.mem_Ico.1 hl
      obtain ⟨-, -, -, hmem, -⟩ :=
        junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT l m hl1 hlm.le
      have hmem' : (T.pl.P l).β ∈ Layer.halvingChain b :=
        junkRatio_eventually_aux_chain_mono hb hbm hmem
      have hlx : Real.log (T.pl.N l) ≤ x := hlogmono l (m - 1) hl1 (by omega)
      rw [hCf]
      calc ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.pl.P m).β + 2),
              CfAtR (g := g) (Pr := Pr) Cr K hK χ₀ hχ (T.pl.P l).β j * Real.log (T.pl.N l) ^
                CfAtR (g := g) (Pr := Pr) Cr K hK χ₀ hχ (T.pl.P l).β j
          ≤ ∑ j ∈ Finset.range J, CfAtR (g := g) (Pr := Pr) Cr K hK χ₀ hχ (T.pl.P l).β j * x ^
            CfAtR (g := g) (Pr := Pr) Cr K hK χ₀ hχ (T.pl.P l).β j := by
            refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hJ) fun j _ _ ↦
                mul_nonneg (hCf0 _ j) (Real.rpow_nonneg hx0 _))
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hlog0 l) hlx (hCf0 _ j)) (hCf0 _ j)
        _ ≤ G := by
            rw [hG]
            exact Finset.single_le_sum (f := fun b' ↦ ∑ j ∈ Finset.range J, CfAtR (g := g)
                (Pr := Pr) Cr K hK χ₀ hχ b' j * x ^ CfAtR (g := g) (Pr := Pr) Cr K hK χ₀ hχ b' j)
              (fun b' _ ↦ Finset.sum_nonneg fun j _ ↦
                mul_nonneg (hCf0 b' j) (Real.rpow_nonneg hx0 _)) hmem'
    calc (∑ l ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.pl.P m).β + 2),
          CfR Cr K hK χ₀ hχ T l j * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l j) ≤
            ∑ _ ∈ Finset.Ico 1 m, G := Finset.sum_le_sum hterm
      _ = ((m : ℝ) - 1) * G := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul];
              push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
  have hGnn : ∀ (b x : ℝ), 0 ≤ x → ∀ J : ℕ, 0 ≤ ∑ b' ∈ Layer.halvingChain b, ∑ j ∈ Finset.range J,
      CfAtR (g := g) (Pr := Pr) Cr K hK χ₀ hχ b' j * x ^ CfAtR (g := g)
      (Pr := Pr) Cr K hK χ₀ hχ b' j := fun b x hx J ↦
    Finset.sum_nonneg fun b' _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hCf0 b' j) (Real.rpow_nonneg hx _)
  by_cases hA : ∃ m₁, 1 ≤ m₁ ∧ n ≤ Tower.m0β ((T.pl.P m₁).β / 2)
  · obtain ⟨m₁, hm₁, hn⟩ := hA
    refine ⟨m₁ + 1, by omega, fun m hm ↦ ?_⟩
    have hm2 : 2 ≤ m := by omega
    have hm1 : 1 ≤ m - 1 := by omega
    set β := (T.pl.P (m - 1)).β
    obtain ⟨hβ0, hββ1, -, -⟩ :=
      junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT m₁ (m - 1) hm₁ (by omega)
    have hthr := nthrRegR_spec g K hK Pr Cr χ₀ hχ β hβ0 (T.pl.N (m - 1))
        ((hNregR β hβ0).trans (hT.thresholds (m - 1) hm1))
    have hb2 : 0 < β / 2 := by linarith
    have hb2m : β / 2 ≤ (T.pl.P m).β := hhalf m hm2
    have hJ : n + Layer.kmaxβ (T.pl.P m).β + 2 ≤ Tower.m0β (β / 2) + Layer.kmaxβ (β / 2) + 2 := by
      have h1 : n ≤ Tower.m0β (β / 2) :=
        hn.trans (junkRatio_eventually_aux_m0_mono hb2 (by linarith))
      have h2 := junkRatio_eventually_aux_kmax_mono hb2 hb2m
      omega
    refine ⟨_, hGnn _ _ (hlog0 _) _, hcmp m hm2 (β / 2) hb2 hb2m _ hJ, hthr.trans ?_⟩
    exact Real.rpow_le_rpow_of_exponent_le (hN1 _) (by norm_num)
  · push Not at hA
    set b₀ : ℝ := 1 / (4 * ((n : ℝ) + 11)) with hb₀
    have hb₀pos : 0 < b₀ := by rw [hb₀]; positivity
    have hb₀le : ∀ m, 1 ≤ m → b₀ ≤ (T.pl.P m).β := fun m hm ↦
      (junkRatio_eventually_aux_m0_lt
        (junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT m m hm le_rfl).1 (hA m hm)).le
    obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = n + Layer.kmaxβ b₀ + 2 := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ := junkRatio_eventually_aux_growth
      ((Layer.halvingChain b₀) ×ˢ (Finset.range J)) (fun q ↦
        CfAtR (g := g) (Pr := Pr) Cr K hK χ₀ hχ q.1 q.2)
    obtain ⟨m₂, hm₂2, hm₂X⟩ : ∃ m₂ : ℕ, 2 ≤ m₂ ∧ X ≤ Real.log (T.pl.N (m₂ - 1)) := by
      obtain ⟨k, hk⟩ := exists_nat_gt X
      refine ⟨k + 2, by omega, ?_⟩
      have := hm_le_log (k + 1) (by omega)
      rw [show k + 2 - 1 = k + 1 by omega]
      push_cast at this ⊢; linarith
    refine ⟨m₂, hm₂2, fun m hm ↦ ?_⟩
    have hm2 : 2 ≤ m := hm₂2.trans hm
    set x := Real.log (T.pl.N (m - 1)) with hx
    have hxX : X ≤ x := hm₂X.trans (hlogmono (m₂ - 1) (m - 1) (by omega) (by omega))
    have hJm : n + Layer.kmaxβ (T.pl.P m).β + 2 ≤ J := by
      have := junkRatio_eventually_aux_kmax_mono hb₀pos (hb₀le m (by omega)); omega
    have hprod : ∑ b' ∈ Layer.halvingChain b₀, ∑ j ∈ Finset.range J, CfAtR (g := g)
        (Pr := Pr) Cr K hK χ₀ hχ b' j * x ^ CfAtR (g := g) (Pr := Pr) Cr K hK χ₀ hχ b' j =
        ∑ q ∈ (Layer.halvingChain b₀) ×ˢ (Finset.range J), CfAtR (g := g)
        (Pr := Pr) Cr K hK χ₀ hχ q.1 q.2 * x ^ CfAtR (g := g) (Pr := Pr) Cr K hK χ₀ hχ q.1 q.2 := by
      rw [Finset.sum_product]
    have hNx : T.pl.N (m - 1) ^ (1 / 5 : ℝ) = Real.exp (x / 5) := by
      rw [hx, Real.rpow_def_of_pos (by linarith [hN1 (m - 1)])]; congr 1; ring
    refine ⟨_, hGnn _ _ (hlog0 _) _, hcmp m hm2 b₀ hb₀pos (hb₀le m (by omega)) J hJm, ?_⟩
    rw [hNx, hprod]
    exact hX x hxX

/-- On its era, the node background velocity of layer `m` is the stirrer plus the older layers seen
from the node minus the node velocity. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_bg_nbgEra {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (m : ℕ) (τ' s : ℝ) (hs : s ∈ Icc (T.pl.tIn m) τ') (x : R2) :
    (T.nbg m τ').Th s x = T.GamBar (T.node m s + x) + ∑ i ∈ Finset.range m,
      T.pl.θL i s (T.nodeRel m s + x) ∧
    (T.nbg m τ').Om s x = T.omSt s (T.node m s + x) + ∑ i ∈ Finset.range m,
      T.pl.omL i s (T.nodeRel m s + x) ∧
    (T.nbg m τ').U s x = T.vSt s (T.node m s + x) + ∑ i ∈ Finset.range m,
      T.pl.uL i s (T.nodeRel m s + x) -
      derivWithin (T.node m) (Icc (T.pl.tIn m) τ') s ∧
    (T.nbg m τ').tIn = T.pl.tIn m ∧ (T.nbg m τ').τ = τ' := by
  have hmin : min s τ' = s := min_eq_left hs.2
  have hcl : max (min s τ') (T.pl.tIn m) = s := by rw [hmin]; exact max_eq_left hs.1
  have hxc : T.xc s + (T.nodeRel m s + x) = T.node m s + x := by
    simp only [Tower.TowerData.nodeRel]; abel
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · change T.GamFlat m (min s τ') (T.nodeRel m (max (min s τ') (T.pl.tIn m)) + x) = _
    rw [hcl, hmin]
    simp only [Tower.TowerData.GamFlat, Tower.TowerData.GamBarS, hxc]
  · change T.Wlt m (min s τ') (T.nodeRel m (max (min s τ') (T.pl.tIn m)) + x) = _
    rw [hcl, hmin]
    simp only [Tower.TowerData.Wlt, Tower.TowerData.omStS, hxc]
  · change T.Vlt m (min s τ') (T.nodeRel m (max (min s τ') (T.pl.tIn m)) + x) -
      derivWithin (T.node m) (Icc (T.pl.tIn m) τ') (max (min s τ') (T.pl.tIn m)) = _
    rw [hcl, hmin]
    simp only [Tower.TowerData.Vlt, Tower.TowerData.vStS, hxc]

/-- The base swirl `GamBar` is smooth. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_bg_gamBar_smooth (b : Tower.RingBaseParams g) :
    ContDiff ℝ ∞ b.GamBar := by
  have hR := g.R₀_pos
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < g.R₀ / 2
  · have hev : b.GamBar =ᶠ[nhds x] fun _ ↦ b.Gbar0 := by
      have hopen : IsOpen (Metric.ball (0 : R2) (g.R₀ / 2)) := Metric.isOpen_ball
      filter_upwards [hopen.mem_nhds (by simpa using hx)] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      change b.Gbar0 * b.η ‖y‖ = b.Gbar0
      rw [b.η_one _ hy.le, mul_one]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := by
      intro h; rw [h, norm_zero] at hx; exact hx (by linarith)
    have h1 : ContDiffAt ℝ ∞ (fun y : R2 ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
    exact contDiffAt_const.mul (b.η_smooth.contDiffAt.comp x h1)

/-- Mean value step on a segment: the time rows of `G(s, 1) - G(s, 0)` are bounded by those of
`∂σ G`. -/
theorem timeReg_layer_ampRows_ring_s_asm_2_auxfb_segMVT {a b : ℝ} (hab : a < b) (G : ℝ → ℝ → ℝ)
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ G z.1 z.2) (Icc a b ×ˢ univ)) (i : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b)
    (M : ℝ) (hM : ∀ σ ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin i (fun s ↦ deriv (G s) σ) (Icc a b) t| ≤ M) :
    |iteratedDerivWithin i (fun s ↦ G s 1) (Icc a b) t -
        iteratedDerivWithin i (fun s ↦ G s 0) (Icc a b) t| ≤ M := by
  set H : ℝ → R2 → ℝ := fun s y ↦ G s (y 0) with hHdef
  have hproj : ContDiff ℝ ∞ (fun y : R2 ↦ y 0) := contDiff_euclidean.1 contDiff_id 0
  have hH : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H z.1 z.2) (Icc a b ×ˢ univ) := by
    have hm : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, z.2 0) : ℝ × ℝ)) :=
      contDiff_fst.prodMk (hproj.comp contDiff_snd)
    exact hG.comp hm.contDiffOn (fun z hz ↦ ⟨(Set.mem_prod.mp hz).1, mem_univ _⟩)
  set ψ : R2 → ℝ := fun y ↦ iteratedDerivWithin i (fun s ↦ H s y) (Icc a b) t with hψdef
  have hψs : ContDiff ℝ ∞ ψ := Layer.timeRows_mul_fun_aux_xsmooth hab H hH i t ht
  have hcomm : ∀ y : R2, pd 0 ψ y = iteratedDerivWithin i (fun s ↦ pd 0 (H s) y) (Icc a b) t := by
    intro y
    have h := Layer.timeRows_Xt_aux_comm hab [0] H hH i t ht y
    simp only [iteratedPartialDeriv_word] at h
    exact h.symm
  have he0 : ∀ σ : ℝ, (σ • e 0 : R2) 0 = σ := by intro σ; simp [e]
  have hpdH : ∀ s ∈ Icc a b, ∀ σ : ℝ, pd 0 (H s) (σ • e 0) = deriv (G s) σ := by
    intro s hs σ
    have hGs : ContDiff ℝ ∞ (G s) := by
      have hm : ContDiff ℝ ∞ (fun σ : ℝ ↦ ((s, σ) : ℝ × ℝ)) := contDiff_const.prodMk contDiff_id
      exact contDiffOn_univ.1 (hG.comp hm.contDiffOn (fun σ _ ↦ ⟨hs, mem_univ _⟩))
    have hd : HasDerivAt (G s) (deriv (G s) σ) σ := (hGs.differentiable (by simp) σ).hasDerivAt
    have hHs : DifferentiableAt ℝ (H s) (σ • e 0) :=
      ((hGs.differentiable (by simp)).comp (hproj.differentiable (by simp))) _
    have hline : HasDerivAt (fun τ : ℝ ↦ H s (σ • e 0 + τ • e 0))
        (fderiv ℝ (H s) (σ • e 0) (e 0)) 0 := by
      have hl : HasDerivAt (fun τ : ℝ ↦ (σ • e 0 + τ • e 0 : R2)) (e 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e 0 : R2)).const_add (σ • e 0)
      have h0 : (σ • e 0 + (0 : ℝ) • e 0 : R2) = σ • e 0 := by simp
      have hF : HasFDerivAt (H s) (fderiv ℝ (H s) (σ • e 0 + (0 : ℝ) • e 0))
          (σ • e 0 + (0 : ℝ) • e 0) := by
        rw [h0]; exact hHs.hasFDerivAt
      have hc := hF.comp_hasDerivAt (0 : ℝ) hl
      rw [h0] at hc
      exact hc
    have hline2 : HasDerivAt (fun τ : ℝ ↦ H s (σ • e 0 + τ • e 0)) (deriv (G s) σ) 0 := by
      have e2 : (fun τ : ℝ ↦ H s (σ • e 0 + τ • e 0)) = fun τ ↦ G s (σ + τ) := by cas
      rw [e2]
      have hσ : HasDerivAt (fun τ : ℝ ↦ σ + τ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add σ
      have hd' : HasDerivAt (G s) (deriv (G s) σ) (σ + 0) := by simpa using hd
      have hc2 := hd'.comp (0 : ℝ) hσ
      rw [mul_one] at hc2
      exact hc2
    change fderiv ℝ (H s) (σ • e 0) (e 0) = _
    exact hline.unique hline2
  set Φ : ℝ → ℝ := fun σ ↦ ψ (σ • e 0) with hΦdef
  have hΦd : ∀ σ, HasDerivAt Φ (pd 0 ψ (σ • e 0)) σ := by
    intro σ
    have hl : HasDerivAt (fun σ : ℝ ↦ (σ • e 0 : R2)) (e 0) σ := by
      simpa using (hasDerivAt_id σ).smul_const (e 0)
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ (σ • e 0)) (σ • e 0) :=
      ((hψs.differentiable (by simp)) _).hasFDerivAt
    have hc := hψd.comp_hasDerivAt σ hl
    exact hc
  have hΦ' : ∀ σ ∈ Icc (0 : ℝ) 1, ‖pd 0 ψ (σ • e 0)‖ ≤ M := by
    intro σ hσ
    rw [hcomm, Real.norm_eq_abs]
    have := hM σ hσ
    have e1 : (fun s ↦ pd 0 (H s) (σ • e 0)) =ᶠ[𝓝[Icc a b] t] fun s ↦ deriv (G s) σ :=
      eventually_nhdsWithin_of_forall fun s hs ↦ hpdH s hs σ
    rw [e1.iteratedDerivWithin_eq (hpdH t ht σ)]
    exact this
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun σ _ ↦ (hΦd σ).hasDerivWithinAt) hΦ' (convex_Icc (0 : ℝ) 1) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
  have e1 : Φ 1 = iteratedDerivWithin i (fun s ↦ G s 1) (Icc a b) t := by
    simp [hΦdef, hψdef, hHdef, he0]
  have e0 : Φ 0 = iteratedDerivWithin i (fun s ↦ G s 0) (Icc a b) t := by
    simp [hΦdef, hψdef, hHdef, he0]
  rw [← e1, ← e0, ← Real.norm_eq_abs]
  simpa using hmvt

/-- The segment composition `G(s, σ) = g(s, x_c + σ y)` with its derivative in `σ`. -/
theorem siteRows_of_nodeRows_ring_s_pot_3_aux_segCompBaseOn {a b : ℝ} {U : Set R2} (hU : IsOpen U)
    (g : ℝ → R2 → ℝ)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ U)) (xc y : ℝ → R2)
    (hxc : ContDiffOn ℝ ∞ xc (Icc a b)) (hy : ContDiffOn ℝ ∞ y (Icc a b))
    (hseg : ∀ s ∈ Icc a b, ∀ c : ℝ, |c| ≤ 4 → xc s + c • y s ∈ U) :
    ∃ G : ℝ → ℝ → ℝ, ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ G z.1 z.2) (Icc a b ×ˢ univ) ∧
      (∀ s, G s 1 = g s (xc s + y s)) ∧ (∀ s, G s 0 = g s (xc s)) ∧
      (∀ s ∈ Icc a b, ∀ σ ∈ Icc (0 : ℝ) 1, deriv (G s) σ =
        fderiv ℝ (g s) (xc s + σ • y s) (y s)) := by
  obtain ⟨ψ, hψs, hψid, hψb, hψev⟩ := Layer.timeRows_weights_ring_s_asm_1_aux_clamp 2 two_pos
  refine ⟨fun s σ ↦ g s (xc s + ψ σ • y s), ?_, fun s ↦ ?_, fun s ↦ ?_, fun s hs σ hσ ↦ ?_⟩
  · have hm : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ ((z.1, xc z.1 + ψ z.2 • y z.1) : ℝ × R2))
        (Icc a b ×ˢ univ) :=
      contDiffOn_fst.prodMk ((hxc.comp contDiffOn_fst (fun z hz ↦ (Set.mem_prod.mp hz).1)).add
        (((hψs.comp contDiff_snd).contDiffOn).smul
          (hy.comp contDiffOn_fst (fun z hz ↦ (Set.mem_prod.mp hz).1))))
    refine hg.comp hm (fun z hz ↦ ?_)
    have hs : z.1 ∈ Icc a b := (Set.mem_prod.mp hz).1
    exact Set.mem_prod.mpr ⟨hs, hseg z.1 hs (ψ z.2) (by have := hψb z.2; linarith)⟩
  · change g s (xc s + ψ 1 • y s) = g s (xc s + y s)
    rw [hψid 1 (by norm_num), one_smul]
  · change g s (xc s + ψ 0 • y s) = g s (xc s)
    rw [hψid 0 (by norm_num), zero_smul, add_zero]
  · have hσ2 : |σ| < 2 := by rw [abs_lt]; constructor <;> linarith [hσ.1, hσ.2]
    have hev : (fun σ' ↦ g s (xc s + ψ σ' • y s)) =ᶠ[𝓝 σ] fun σ' ↦ g s (xc s + σ' • y s) :=
      (hψev σ hσ2).mono fun z hz ↦ by simp only [hz]
    rw [hev.deriv_eq]
    have hgs : ContDiffOn ℝ ∞ (g s) U := by
      have hm : ContDiff ℝ ∞ (fun y : R2 ↦ ((s, y) : ℝ × R2)) := contDiff_const.prodMk contDiff_id
      exact hg.comp hm.contDiffOn (fun y hy ↦ Set.mem_prod.mpr ⟨hs, hy⟩)
    have hx : xc s + σ • y s ∈ U := hseg s hs σ (by rw [abs_of_nonneg hσ.1]; linarith [hσ.2])
    have hga : HasFDerivAt (g s) (fderiv ℝ (g s) (xc s + σ • y s)) (xc s + σ • y s) :=
      ((hgs.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hl : HasDerivAt (fun σ' : ℝ ↦ xc s + σ' • y s) (y s) σ := by
      simpa using ((hasDerivAt_id σ).smul_const (y s)).const_add (xc s)
    exact (hga.comp_hasDerivAt σ hl).deriv

/-- The segment composition `G(s, σ) = g(s, σ d)` with its derivative in `σ`. -/
private theorem timeReg_layer_ampRows_ring_s_asm_2_auxfb_segComp {a b : ℝ} {V : Set R2}
    (hV : IsOpen V) (g : ℝ → R2 → ℝ)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ V)) (d : ℝ → R2)
    (hd : ContDiffOn ℝ ∞ d (Icc a b))
    (hseg : ∀ s ∈ Icc a b, ∀ c : ℝ, |c| ≤ 4 → c • d s ∈ V) :
    ∃ G : ℝ → ℝ → ℝ, ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ G z.1 z.2) (Icc a b ×ˢ univ) ∧
      (∀ s, G s 1 = g s (d s)) ∧ (∀ s, G s 0 = g s 0) ∧
      (∀ s ∈ Icc a b, ∀ σ ∈ Icc (0 : ℝ) 1, deriv (G s) σ = fderiv ℝ (g s) (σ • d s) (d s)) := by
  obtain ⟨G, hGs, h1, h0, hd'⟩ :=
    siteRows_of_nodeRows_ring_s_pot_3_aux_segCompBaseOn hV g hg (fun _ ↦ 0) d
    contDiffOn_const hd fun s hs c hc ↦ by simpa using hseg s hs c hc
  exact ⟨G, hGs, fun s ↦ by simpa using h1 s, fun s ↦ by simpa using h0 s, fun s hs σ hσ ↦ by
    simpa using hd' s hs σ hσ⟩

/-- Rows of `s ↦ f(s, σ d(s))` uniformly in `σ ∈ [0, 1]`. -/
private theorem timeReg_layer_ampRows_ring_s_asm_2_auxfb_transPt (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (d : ℝ → R2) (V : Set R2) (ρ : ℝ), IsOpen V → 0 < ρ →
    (∀ s ∈ Icc a b, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : R2) ρ, x + σ • d s ∈ V) →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ d (Icc a b) →
    ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
    (∀ p ≤ j, ∀ k ≤ j, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k)) →
    ∀ (Nd : ℝ), 0 ≤ Nd → (∀ l, 1 ≤ l → l ≤ j →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin l d (Icc a b) t‖ ≤ Nd) →
    ∀ σ ∈ Icc (0 : ℝ) 1, ∀ i ≤ j, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i (fun s ↦ f s (σ • d s)) (Icc a b) t| ≤
        C * (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), A p q) * (1 + Nd) ^ i := by
  obtain ⟨C, hC0, hT⟩ := rowTransportOn_ring j 0
  refine ⟨C, hC0, ?_⟩
  intro a b hab f d V ρ hV hρ hseg hf hd A hA0 hrows Nd hNd0 hNd σ hσ i hi t ht
  set α : ℝ → R2 := fun s ↦ σ • d s with hαdef
  have hα : ContDiffOn ℝ ∞ α (Icc a b) := hd.const_smul σ
  have hαrows : ∀ l, 1 ≤ l → l ≤ j → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Nd := by
    intro l hl1 hlj s hs
    have e1 : iteratedDerivWithin l α (Icc a b) s = σ • iteratedDerivWithin l d (Icc a b) s := by
      cas
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1]
    calc σ * ‖iteratedDerivWithin l d (Icc a b) s‖ ≤ 1 * ‖iteratedDerivWithin l d (Icc a b) s‖ :=
          mul_le_mul_of_nonneg_right hσ.2 (norm_nonneg _)
      _ ≤ Nd := by rw [one_mul]; exact hNd l hl1 hlj s hs
  have hW : ∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, x + α s ∈ V :=
    fun s hs x hx ↦ hseg s hs σ hσ x hx
  have h := hT hab f α V (Metric.ball (0 : R2) ρ) hV Metric.isOpen_ball hW hf hα A hA0
    (fun p hp k hk s hs ↦ hrows p hp k (by omega) s hs) Nd hNd0 hαrows i hi 0 le_rfl t ht
  simp only [zero_add] at h
  have hB : 0 ≤ C * (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), A p q) *
      (1 + Nd) ^ i := by
    have : 0 ≤ ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), A p q :=
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hA0 p q
    positivity
  have hpt := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hB h [] (by simp) 0
      (Metric.mem_ball_self hρ)
  simpa [iteratedPartialDeriv_word, hαdef] using hpt

/-- Weighted bounds of a finite sum are the sums of the bounds. -/
theorem timeReg_layer_ampRows_ring_s_for_2_aux_bdd_sum {a b : ℝ} (hab : a < b) {W : ℕ → ℝ} (n : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (F : ι → ℝ)
    (hf : ∀ i ∈ s, ContDiffOn ℝ n (f i) (Icc a b))
    (hF : ∀ i ∈ s, Kit.Weight.Bdd (F i) W n (f i) (Icc a b)) :
    Kit.Weight.Bdd (∑ i ∈ s, F i) W n (fun x ↦ ∑ i ∈ s, f i x) (Icc a b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m _ x _
    simp only [Finset.sum_empty, zero_mul]
    have : iteratedDerivWithin m (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) x = 0 := by norm_num
    rw [this, abs_zero]
  | insert i s hi ih =>
    have hfs : ContDiffOn ℝ n (fun x ↦ ∑ i' ∈ s, f i' x) (Icc a b) :=
      ContDiffOn.sum fun i' hi' ↦ hf i' (Finset.mem_insert_of_mem hi')
    have h := Kit.Weight.Bdd.add hab (hf i (Finset.mem_insert_self _ _)) hfs
        (hF i (Finset.mem_insert_self _ _))
      (ih (fun i' hi' ↦ hf i' (Finset.mem_insert_of_mem hi')) (fun i' hi' ↦
        hF i' (Finset.mem_insert_of_mem hi')))
    rw [Finset.sum_insert hi]
    have heq : (fun x ↦ f i x + ∑ i' ∈ s, f i' x) = fun x ↦ ∑ i' ∈ insert i s, f i' x := by grind
    rw [heq] at h; exact h

/-- `C^k` bounds on `S` transfer between functions that agree on `S`. -/
theorem timeReg_layer_ampRows_ring_s_asm_2_aux_cnormOn_congr {S : Set R2} (hS : IsOpen S)
    {f g : R2 → ℝ} (hfg : ∀ x ∈ S, f x = g x) {k : ℕ} {r : ℝ}
    (hr : 0 ≤ r) (hg : Analysis.cnormOn S k g ≤ ENNReal.ofReal r) : Analysis.cnormOn S k f ≤
      ENNReal.ofReal r := by
  refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hS.mem_nhds hx) hfg
  rw [(Filter.EventuallyEq.iteratedPartialDeriv hev w).self_of_nhds]
  exact Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hr hg w hw x hx

/-- A family smooth on `[a, b] × U` vanishing outside a compact set inside `U` is smooth on
`[a, b] × R2`. -/
private theorem timeReg_layer_ampRows_ring_s_asm_2_aux_glueU {a b : ℝ} (U : Set R2) (hU : IsOpen U)
    (Kc : Set R2) (hK : IsClosed Kc) (hKU : Kc ⊆ U)
    (F : ℝ → R2 → ℝ) (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ U))
    (hz : ∀ s ∈ Icc a b, ∀ x ∉ Kc, F s x = 0) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) := by
  intro z hzS
  have hs : z.1 ∈ Icc a b := (Set.mem_prod.mp hzS).1
  by_cases hx : z.2 ∈ U
  · have hD : Icc a b ×ˢ U ∈ 𝓝[Icc a b ×ˢ univ] z := by
      have h2 : {w : ℝ × R2 | w.2 ∈ U} ∈ 𝓝 z :=
        continuous_snd.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with w hw hwS
      exact Set.mem_prod.mpr ⟨(Set.mem_prod.mp hwS).1, hw⟩
    exact (hF z (Set.mem_prod.mpr ⟨hs, hx⟩)).mono_of_mem_nhdsWithin hD
  · have hxK : z.2 ∉ Kc := fun h ↦ hx (hKU h)
    have h2 : {w : ℝ × R2 | w.2 ∈ Kcᶜ} ∈ 𝓝 z :=
      continuous_snd.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hxK)
    have hev : (fun w : ℝ × R2 ↦ F w.1 w.2) =ᶠ[𝓝[Icc a b ×ˢ univ] z] fun _ ↦ 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with w hw hwS
      exact hz w.1 (Set.mem_prod.mp hwS).1 w.2 hw
    exact contDiffWithinAt_const.congr_of_eventuallyEq hev (hz z.1 hs z.2 hxK)

/-- A family defined near the disc of radius `8ρ` extends to a globally smooth family with the same
rows there. -/
theorem timeReg_layer_ampRows_ring_s_asm_2_aux_globalise {a b : ℝ} (U : Set R2) (hU : IsOpen U)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hballU : Metric.closedBall (0 : R2) (9 * ρ) ⊆ U)
    (F : ℝ → R2 → ℝ) (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ U)) :
    ∃ Ft : ℝ → R2 → ℝ, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ft z.1 z.2) (Icc a b ×ˢ univ) ∧
      (∀ s, ∀ x ∈ Metric.ball (0 : R2) (17 * ρ / 2), Ft s x = F s x) ∧
      (∀ s ∈ Icc a b, ∀ w : List (Fin 2), iteratedPartialDeriv w (Ft s) 0 =
        iteratedPartialDeriv w (F s) 0) ∧
      (∀ (p k : ℕ) (t : ℝ) (r : ℝ), 0 ≤ r → t ∈ Icc a b →
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) k (fun x ↦
          iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤ ENNReal.ofReal r →
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) k (fun x ↦
          iteratedDerivWithin p (fun s ↦ Ft s x) (Icc a b) t) ≤ ENNReal.ofReal r) := by
  let χ : ContDiffBump (0 : R2) := ⟨17 * ρ / 2, 35 * ρ / 4, by positivity, by linarith⟩
  refine ⟨fun s x ↦ χ x * F s x, ?_, ?_, ?_, ?_⟩
  · refine timeReg_layer_ampRows_ring_s_asm_2_aux_glueU U hU
        (Metric.closedBall (0 : R2) (35 * ρ / 4))
        Metric.isClosed_closedBall
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hballU)
        (fun s x ↦ χ x * F s x) ?_ ?_
    · exact ((χ.contDiff.comp contDiff_snd).contDiffOn).mul hF
    · intro s _ x hx
      have : χ x = 0 := by
        apply χ.zero_of_le_dist
        have hx' : ¬ dist x 0 ≤ 35 * ρ / 4 := by simpa [Metric.mem_closedBall] using hx
        push Not at hx'; exact hx'.le
      simp [this]
  · intro s x hx
    have : χ x = 1 := χ.one_of_mem_closedBall (by
      have : dist x 0 < 17 * ρ / 2 := by simpa [Metric.mem_ball] using hx
      simpa [Metric.mem_closedBall] using this.le)
    simp [this]
  · intro s _ w
    refine (Filter.EventuallyEq.iteratedPartialDeriv
        (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by positivity : (0 : ℝ) < 17 * ρ / 2))) fun x hx ↦ ?_) w).self_of_nhds
    have : χ x = 1 := χ.one_of_mem_closedBall (by
      have : dist x 0 < 17 * ρ / 2 := by simpa [Metric.mem_ball] using hx
      simpa [Metric.mem_closedBall] using this.le)
    simp [this]
  · intro p k t r hr _ h
    refine timeReg_layer_ampRows_ring_s_asm_2_aux_cnormOn_congr Metric.isOpen_ball
        (fun x hx ↦ ?_) hr h
    have hx' : x ∈ Metric.ball (0 : R2) (17 * ρ / 2) := Metric.ball_subset_ball (by linarith) hx
    have hχ : χ x = 1 := χ.one_of_mem_closedBall (by
      have : dist x 0 < 17 * ρ / 2 := by simpa [Metric.mem_ball] using hx'
      simpa [Metric.mem_closedBall] using this.le)
    change iteratedDerivWithin p (fun s ↦ χ x * F s x) (Icc a b) t =
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t
    simp [hχ]

/-- Rows of the partials of a family from its rows of one more spatial order. -/
theorem timeReg_layer_ampRows_ring_s_asm_5_aux_partialRowsK {a b : ℝ} (hab : a < b) (U : Set R2)
    (hU : IsOpen U) (ρ : ℝ) (hρ : 0 < ρ)
    (hballU : Metric.closedBall (0 : R2) (9 * ρ) ⊆ U)
    (F : ℝ → R2 → ℝ) (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ U))
    (n K : ℕ) (A : ℕ → ℕ → ℝ) (hA0 : ∀ p k, 0 ≤ A p k)
    (hrows : ∀ p ≤ n, ∀ kk ≤ K + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) kk (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤ ENNReal.ofReal (A p kk)) :
    ∀ c : Fin 2, ∀ p ≤ n, ∀ kk ≤ K, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) kk (fun x ↦
        iteratedDerivWithin p (fun s ↦ ∂[c] (F s) x) (Icc a b) t) ≤
        ENNReal.ofReal (A p (kk + 1)) := by
  intro c p hp kk hkk t ht
  obtain ⟨Ft, hFt, hagree, -, htrans⟩ :=
    timeReg_layer_ampRows_ring_s_asm_2_aux_globalise U hU ρ hρ hballU F hF
  set V : Set R2 := Metric.ball (0 : R2) (8 * ρ)
  have hVopen : IsOpen V := Metric.isOpen_ball
  have hVsub : V ⊆ Metric.ball (0 : R2) (17 * ρ / 2) := Metric.ball_subset_ball (by linarith)
  have hpd : ∀ s, ∀ x ∈ V, ∂[c] (F s) x = ∂[c] (Ft s) x := by
    intro s x hx
    unfold PDE.partialDeriv
    have hev : F s =ᶠ[nhds x] Ft s := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hVsub hx)] with y hy
      exact (hagree s y hy).symm
    rw [hev.fderiv_eq]
  have hEq : Set.EqOn (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c] (F s) x) (Icc a b) t)
      (∂[c] (fun y ↦ iteratedDerivWithin p (fun s ↦ Ft s y) (Icc a b) t)) V := by
    intro x hx
    have h1 : (fun s ↦ ∂[c] (F s) x) = fun s ↦ iteratedPartialDeriv [c] (Ft s) x := by
      funext s; rw [hpd s x hx]; rfl
    change iteratedDerivWithin p (fun s ↦ ∂[c] (F s) x) (Icc a b) t = _
    rw [h1, Layer.timeRows_Xt_aux_comm hab [c] Ft hFt p t ht x]
    rfl
  rw [BoussinesqBlowup.Evolution.cnormOn_congr hVopen hEq kk]
  refine (Evolution.cnormOn_partialDeriv_le (S := V) kk _ c).trans ?_
  exact htrans p (kk + 1) t (A p (kk + 1)) (hA0 _ _) ht (hrows p hp (kk + 1) (by omega) t ht)

/-- Weighted rows of the displacement differences `g(s, y) - g(s, 0)` summed over the older
layers. -/
theorem timeReg_layer_ampRows_ring_s_for_2_aux_olderDisp (n : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧
    ∀ {a b : ℝ}, a < b → ∀ {Kw : ℝ} {W : ℕ → ℝ}, Kit.Weight.SubMult Kw W → 1 ≤ Kw → (∀ l, 1 ≤ W l) →
    ∀ (V : Set R2) (ρ : ℝ), IsOpen V → 0 < ρ →
    ∀ (m : ℕ) (g : ℕ → Fin 2 → ℝ → R2 → ℝ),
    (∀ i < m, ∀ c, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g i c z.1 z.2) (Icc a b ×ˢ V)) →
    ∀ (A : ℕ → ℕ → ℕ → ℝ), (∀ i p k, 0 ≤ A i p k) →
    (∀ i < m, ∀ c c' : Fin 2, ∀ p ≤ n, ∀ k ≤ n, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (g i c s) x) (Icc a b) t) ≤
        ENNReal.ofReal (A i p k)) →
    ∀ (y : ℝ → R2), ContDiffOn ℝ ∞ y (Icc a b) →
    (∀ s ∈ Icc a b, ∀ σ : ℝ, |σ| ≤ 4 → ∀ x ∈ Metric.ball (0 : R2) ρ, x + σ • y s ∈ V) →
    ∀ (My : ℝ), 0 ≤ My → (∀ l, 1 ≤ l → l ≤ n →
      ∀ s ∈ Icc a b, ‖iteratedDerivWithin l y (Icc a b) s‖ ≤ My) →
    ∀ j ≤ n, ∀ δ : ℝ, 0 < δ → (∀ c' : Fin 2, Kit.Weight.Bdd δ W j (fun s ↦ y s c') (Icc a b)) →
      ∀ c : Fin 2, Kit.Weight.Bdd
        (Cr * Kw * (∑ i ∈ Finset.range m, ∑ p ∈ Finset.range (n + 1),
          ∑ q ∈ Finset.range (n + 1), A i p q) * (1 + My) ^ n * δ)
        W j (fun s ↦ ∑ i ∈ Finset.range m, (g i c s (y s) - g i c s 0)) (Icc a b) := by
  obtain ⟨Ct, hCt0, htr⟩ := timeReg_layer_ampRows_ring_s_asm_2_auxfb_transPt n
  refine ⟨2 * 2 ^ n * Ct, by positivity, ?_⟩
  intro a b hab Kw W hW hKw1 hW1 V ρ hV hρ m g hg A hA0 hrows y hy hgeo My hMy hycap j hj δ hδ hyB c
  have hM1 : 1 ≤ 1 + My := by linarith
  have hMn : 0 ≤ (1 + My) ^ n := by positivity
  have hsegV : ∀ s ∈ Icc a b, ∀ σ : ℝ, |σ| ≤ 4 → σ • y s ∈ V := fun s hs σ hσ ↦ by
    simpa using hgeo s hs σ hσ 0 (Metric.mem_ball_self hρ)
  have h0V : (0 : R2) ∈ V := by
    have := hsegV a (left_mem_Icc.2 hab.le) 0 (by norm_num); simpa using this
  set S : ℕ → ℝ := fun i ↦ ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
      A i p q with hSdef
  have hS0 : ∀ i, 0 ≤ S i := fun i ↦ Finset.sum_nonneg fun p _ ↦
      Finset.sum_nonneg fun q _ ↦ hA0 i p q
  have hone : ∀ i < m, Kit.Weight.Bdd (2 * 2 ^ n * Ct * (1 + My) ^ n * Kw * S i * δ) W j (fun s ↦
      g i c s (y s) - g i c s 0) (Icc a b) := by
    intro i hi
    have hgi := hg i hi c
    have hread : ∀ (z : ℝ → R2), ContDiffOn ℝ ∞ z (Icc a b) → (∀ s ∈ Icc a b, z s ∈ V) →
        ContDiffOn ℝ ∞ (fun s ↦ g i c s (z s)) (Icc a b) := fun z hz hzV ↦
      hgi.comp (contDiffOn_id.prodMk hz) (fun s hs ↦ ⟨hs, hzV s hs⟩)
    have hy1 : ContDiffOn ℝ ∞ (fun s ↦ g i c s (y s)) (Icc a b) :=
      hread y hy (fun s hs ↦ by simpa using hsegV s hs 1 (by norm_num))
    have hy0 : ContDiffOn ℝ ∞ (fun s ↦ g i c s 0) (Icc a b) :=
      hread (fun _ ↦ 0) contDiffOn_const (fun s _ ↦ h0V)
    obtain ⟨G, hGsm, hG1, hG0, hGd⟩ :=
      timeReg_layer_ampRows_ring_s_asm_2_auxfb_segComp hV (g i c) hgi y hy
      (fun s hs cc hcc ↦ hsegV s hs cc hcc)
    intro ii hii t ht
    have hM : ∀ σ ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin ii (fun s ↦ deriv (G s) σ) (Icc a b) t| ≤
        (2 * 2 ^ n * Ct * (1 + My) ^ n * Kw * S i * δ) * W ii := by
      intro σ hσ
      have hσ4 : |σ| ≤ 4 := by rw [abs_of_nonneg hσ.1]; linarith [hσ.2]
      have hfac : ∀ c' : Fin 2, Kit.Weight.Bdd (Ct * S i * (1 + My) ^ n) W j
          (fun s ↦ ∂[c'] (g i c s) (σ • y s)) (Icc a b) := by
        intro c' l hl s hs
        have hpd : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∂[c'] (g i c z.1) z.2) (Icc a b ×ˢ V) :=
          (Layer.contDiffOn_iteratedPartialDeriv_jets (g i c) a b hab V hV h0V hgi [c']).1
        have h := htr hab (fun s x ↦ ∂[c'] (g i c s) x) y V ρ hV hρ
          (fun s hs σ' hσ' x hx ↦ hgeo s hs σ' (by rw [abs_of_nonneg hσ'.1]; linarith [hσ'.2]) x hx)
          hpd hy (A i) (hA0 i) (fun p hp k hk t ht ↦ hrows i hi c c' p hp k hk t ht) My hMy
          hycap σ hσ l (hl.trans hj) s hs
        calc |iteratedDerivWithin l (fun s ↦ ∂[c'] (g i c s) (σ • y s)) (Icc a b) s|
            ≤ Ct * (∑ p ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (l + 1), A i p q) *
              (1 + My) ^ l := h
          _ ≤ Ct * S i * (1 + My) ^ n := by
              have hl' : l ≤ n := hl.trans hj
              have hsub : (∑ p ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (l + 1), A i p q) ≤ S i :=
                calc (∑ p ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (l + 1), A i p q)
                    ≤ ∑ p ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (n + 1), A i p q :=
                      Finset.sum_le_sum fun p _ ↦
                        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                        (fun q _ _ ↦ hA0 i p q)
                  _ ≤ S i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                      (fun p _ _ ↦ Finset.sum_nonneg fun q _ ↦ hA0 i p q)
              have h2 : (1 + My) ^ l ≤ (1 + My) ^ n := pow_le_pow_right₀ hM1 hl'
              exact mul_le_mul (mul_le_mul_of_nonneg_left hsub hCt0) h2 (pow_nonneg (by linarith) l)
                  (mul_nonneg hCt0 (hS0 i))
          _ ≤ Ct * S i * (1 + My) ^ n * W l :=
            le_mul_of_one_le_right (mul_nonneg (mul_nonneg hCt0 (hS0 i)) hMn) (hW1 l)
      have hfacS : ∀ c' : Fin 2, ContDiffOn ℝ j (fun s ↦ ∂[c'] (g i c s) (σ • y s)) (Icc a b) := by
        intro c'
        have hinf : ContDiffOn ℝ ∞ (fun s ↦ ∂[c'] (g i c s) (σ • y s)) (Icc a b) := by
          have h :=
            (Layer.contDiffOn_iteratedPartialDeriv_jets (g i c) a b
                hab V hV h0V hgi [c']).1.comp
            (contDiffOn_id.prodMk (hy.const_smul σ)) (fun s hs ↦ ⟨hs, hsegV s hs σ hσ4⟩)
          exact h.congr (fun s _ ↦ rfl)
        exact hinf.of_le (by exact_mod_cast le_top)
      have hyS : ∀ c' : Fin 2, ContDiffOn ℝ j (fun s ↦ y s c') (Icc a b) := by
        intro c'
        have hinf : ContDiffOn ℝ ∞ (fun s ↦
            (EuclideanSpace.proj c' : R2 →L[ℝ] ℝ) (y s)) (Icc a b) :=
          (EuclideanSpace.proj c' : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hy
        exact (hinf.of_le (by exact_mod_cast le_top)).congr fun s _ ↦ rfl
      have hprod : ∀ c' : Fin 2, Kit.Weight.Bdd (2 ^ j * Kw * (Ct * S i * (1 + My) ^ n) * δ) W j
          (fun s ↦ ∂[c'] (g i c s) (σ • y s) * y s c') (Icc a b) := fun c' ↦
        Kit.Weight.Bdd.mul hab hW (hfacS c') (hyS c') (hfac c') (hyB c')
      have hsum2 := Kit.Weight.Bdd.add hab ((hfacS 0).mul (hyS 0)) ((hfacS 1).mul (hyS 1))
          (hprod 0) (hprod 1)
      have hder : Set.EqOn (fun s ↦ deriv (G s) σ)
          (fun s ↦ ∂[0] (g i c s) (σ • y s) * y s 0 + ∂[1] (g i c s) (σ • y s) * y s 1)
            (Icc a b) := by
        intro s hs
        change deriv (G s) σ = _
        rw [hGd s hs σ hσ]
        have hv : y s = (y s 0) • e 0 + (y s 1) • e 1 := by ext i'; fin_cases i' <;> simp [e]
        have hL := congrArg (fderiv ℝ (g i c s) (σ • y s)) hv
        rw [hL, map_add, map_smul, map_smul]
        simp only [PDE.partialDeriv, smul_eq_mul]
        have he : ∀ i', (EuclideanSpace.single i' (1 : ℝ) : R2) = e i' := fun i' ↦ rfl
        rw [he, he]; ring
      rw [iteratedDerivWithin_congr hder ht]
      refine (hsum2 ii (hii) t ht).trans ?_
      have hWii : 0 ≤ W ii := (hW.pos ii).le
      apply mul_le_mul_of_nonneg_right _ hWii
      have h2j : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hj
      have hS := hS0 i
      have hX : 0 ≤ Kw * (Ct * S i * (1 + My) ^ n) * δ := by positivity
      have key := mul_le_mul_of_nonneg_right h2j hX
      have e1 : 2 ^ j * Kw * (Ct * S i * (1 + My) ^ n) * δ =
          2 ^ j * (Kw * (Ct * S i * (1 + My) ^ n) * δ) := by ring
      have e2 : 2 * 2 ^ n * Ct * (1 + My) ^ n * Kw * S i * δ =
          2 * (2 ^ n * (Kw * (Ct * S i * (1 + My) ^ n) * δ)) := by ring
      rw [e1, e2]; linarith
    have hseg := timeReg_layer_ampRows_ring_s_asm_2_auxfb_segMVT hab G hGsm ii ht _ hM
    have hfun1 : (fun s ↦ G s 1) = fun s ↦ g i c s (y s) := funext hG1
    have hfun0 : (fun s ↦ G s 0) = fun s ↦ g i c s 0 := funext hG0
    rw [hfun1, hfun0] at hseg
    rw [SolutionConstruction.fan_kit_aux_dsub ht (uniqueDiffOn_Icc hab)
        ((hy1.contDiffWithinAt ht).of_le (by exact_mod_cast (le_top : (ii : ℕ∞) ≤ ⊤)))
      ((hy0.contDiffWithinAt ht).of_le (by exact_mod_cast (le_top : (ii : ℕ∞) ≤ ⊤)))]
    exact hseg
  have hsum := timeReg_layer_ampRows_ring_s_for_2_aux_bdd_sum hab j (Finset.range m) (fun i s ↦
      g i c s (y s) - g i c s 0)
    (fun i ↦ 2 * 2 ^ n * Ct * (1 + My) ^ n * Kw * S i * δ)
    (fun i hi ↦ by
      have hgi := hg i (Finset.mem_range.mp hi) c
      have hread : ∀ (z : ℝ → R2), ContDiffOn ℝ ∞ z (Icc a b) → (∀ s ∈ Icc a b, z s ∈ V) →
          ContDiffOn ℝ ∞ (fun s ↦ g i c s (z s)) (Icc a b) := fun z hz hzV ↦
        hgi.comp (contDiffOn_id.prodMk hz) (fun s hs ↦ ⟨hs, hzV s hs⟩)
      have hinf := (hread y hy (fun s hs ↦ by simpa using hsegV s hs 1 (by norm_num))).sub
        (hread (fun _ ↦ 0) contDiffOn_const (fun s _ ↦ h0V))
      exact hinf.of_le (by exact_mod_cast le_top))
    (fun i hi ↦ hone i (Finset.mem_range.mp hi))
  refine hsum.mono le_rfl (le_of_eq ?_) hW
  simp only [hSdef]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- The gradient error `G - Glt` of the node background is the difference of the swirl gradients at
0 and at `-nodeRel`. -/
theorem timeReg_layer_ampRows_ring_s_asm_5_aux_Eident (T : Tower.TowerData g κc Pr)
    (m : ℕ) (t' s : ℝ)
    (htIn : T.pl.tIn m ≤ s) (hs : s ≤ t')
    (hF : DifferentiableAt ℝ ((T.nbg m t').Th s) (-T.nodeRel m s))
    (hcore : HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc s)) (c : Fin 2) :
    ((T.nbg m t').G s - T.pl.Glt m s) c =
      ∂[c] ((T.nbg m t').Th s) 0 - ∂[c] ((T.nbg m t').Th s) (-T.nodeRel m s) := by
  set p := T.nodeRel m s with hp
  have hcoord : ∀ u v : ℝ, (u • (e 0 : R2) + v • e 1) c = if c = 0 then u else v := by
    intro u v
    fin_cases c <;> simp [e]
  have he : (EuclideanSpace.single c (1 : ℝ) : R2) = e c := rfl
  have hTh : (T.nbg m t').Th s = fun x ↦ T.GamFlat m s (p + x) := by
    funext x; simp only [Tower.TowerData.nbg, min_eq_left hs, max_eq_left htIn, hp]
  have hGn : ((T.nbg m t').G s) c = ∂[c] ((T.nbg m t').Th s) 0 := by
    show (Layer.Background.G (T.nbg m t').toBackground s) c = _
    rw [Layer.Background.G, hcoord]
    unfold PDE.partialDeriv pd
    rw [he]
    fin_cases c <;> simp
  have hThl : (T.pl.bg m s).Th s = fun x ↦ (T.nbg m t').Th s (-p + x) - T.GamBar (T.xc s + x) := by
    funext x
    rw [hTh]
    simp only [Tower.TowerData.bg, Tower.TowerData.Thlt, min_self, Tower.TowerData.GamFlat,
        Tower.TowerData.GamBarS, add_neg_cancel_left]
    ring
  have hΓ : DifferentiableAt ℝ (fun x ↦ T.GamBar (T.xc s + x)) 0 := by
    have h := hcore.differentiableAt
    rw [← add_zero (T.xc s)] at h
    exact h.comp (0 : R2) ((differentiableAt_const _).add differentiableAt_id)
  have hF' : DifferentiableAt ℝ (fun x ↦ (T.nbg m t').Th s (-p + x)) 0 := by
    have h := hF
    rw [show -p = -p + 0 by simp] at h
    exact h.comp (0 : R2) ((differentiableAt_const _).add differentiableAt_id)
  have hGlt : (T.pl.Glt m s) c = ∂[c] ((T.nbg m t').Th s) (-p) := by
    change (Layer.Background.G (T.pl.bg m s) s) c = _
    rw [Layer.Background.G, hcoord, hThl]
    unfold PDE.partialDeriv pd
    rw [he]
    have h1 : fderiv ℝ (fun x ↦ (T.nbg m t').Th s (-p + x) - T.GamBar (T.xc s + x)) 0 =
        fderiv ℝ (fun x ↦ (T.nbg m t').Th s (-p + x)) 0 -
          fderiv ℝ (fun x ↦ T.GamBar (T.xc s + x)) 0 :=
      fderiv_fun_sub hF' hΓ
    have h2 : fderiv ℝ (fun x ↦ (T.nbg m t').Th s (-p + x)) 0 =
        fderiv ℝ ((T.nbg m t').Th s) (-p) := by
      rw [fderiv_comp_add_left, add_zero]
    have h3 : fderiv ℝ (fun x ↦ T.GamBar (T.xc s + x)) 0 = 0 := by
      rw [fderiv_comp_add_left, add_zero, hcore.fderiv]
    fin_cases c <;> simp [h1, h2, h3]
  rw [PiLp.sub_apply, hGn, hGlt]

/-- Weighted rows of the partial differences `∂_c F(s, y) - ∂_c F(s, 0)`. -/
theorem timeReg_layer_ampRows_ring_s_asm_5_aux_ErowsCore (n : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧
    ∀ {a b : ℝ}, a < b → ∀ {Kw : ℝ} {W : ℕ → ℝ}, Kit.Weight.SubMult Kw W → 1 ≤ Kw → (∀ l, 1 ≤ W l) →
    ∀ (F : ℝ → R2 → ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) →
    ∀ (P L : ℝ), 0 ≤ P → 0 ≤ L →
    (∀ p ≤ n, ∀ kk ≤ n + 1 + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * 2)) kk (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (P ^ (kk + 1) * L ^ p)) →
    ∀ (y : ℝ → R2), ContDiffOn ℝ ∞ y (Icc a b) → (∀ s ∈ Icc a b, ‖y s‖ ≤ 2) →
    ∀ (My : ℝ), 0 ≤ My → (∀ l, 1 ≤ l → l ≤ n →
      ∀ s ∈ Icc a b, ‖iteratedDerivWithin l y (Icc a b) s‖ ≤ My) →
    ∀ (δ : ℝ), 0 < δ → (∀ c' : Fin 2, Kit.Weight.Bdd δ W n (fun s ↦ y s c') (Icc a b)) →
    ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ ∂[c] (F s) (y s) - ∂[c] (F s) 0) (Icc a b) ∧
      Kit.Weight.Bdd (Cr * Kw * (∑ p ∈ Finset.range (n + 1),
        ∑ q ∈ Finset.range (n + 1), P ^ (q + 3) * L ^ p) * (1 + My) ^ n * δ)
        W n (fun s ↦ ∂[c] (F s) (y s) - ∂[c] (F s) 0) (Icc a b) := by
  obtain ⟨Cr, hCr0, hOD⟩ := timeReg_layer_ampRows_ring_s_for_2_aux_olderDisp n
  refine ⟨Cr, hCr0, ?_⟩
  intro a b hab Kw W hW hKw hW1 F hFw P L hP hL hrowsW y hyS hy2 My hMy hyMy δ hδ hyB c
  have hV8 : Metric.closedBall (0 : R2) (9 * 2) ⊆ (univ : Set R2) := subset_univ _
  obtain ⟨-, hder⟩ := Kit.fderiv_slice_contDiffOn_open F a b hab univ isOpen_univ hFw
  have hg1s : ∀ c₁ : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∂[c₁] (F z.1) z.2) (Icc a b ×ˢ univ) := by
    intro c₁
    exact ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single c₁ (1 : ℝ))).contDiff.comp_contDiffOn hder).congr fun z _ ↦ rfl
  have hA1 := timeReg_layer_ampRows_ring_s_asm_5_aux_partialRowsK hab univ isOpen_univ 2 two_pos hV8
      F hFw n (n + 1)
    (fun p kk ↦ P ^ (kk + 1) * L ^ p) (fun p kk ↦ by positivity) hrowsW
  have hA2 : ∀ c₁ c₂ : Fin 2, ∀ p ≤ n, ∀ kk ≤ n, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * 2)) kk
        (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c₂] (fun x' ↦ ∂[c₁] (F s) x') x) (Icc a b) t) ≤
        ENNReal.ofReal (P ^ (kk + 1 + 1 + 1) * L ^ p) := by
    intro c₁ c₂
    exact timeReg_layer_ampRows_ring_s_asm_5_aux_partialRowsK hab univ isOpen_univ 2 two_pos hV8
        (fun s x ↦ ∂[c₁] (F s) x)
      (hg1s c₁) n n (fun p kk ↦ P ^ (kk + 1 + 1) * L ^ p) (fun p kk ↦ by positivity)
      (fun p hp kk hkk t ht ↦ hA1 c₁ p hp kk hkk t ht) c₂
  have hyV : ∀ s ∈ Icc a b, ∀ σ : ℝ, |σ| ≤ 4 → ∀ x ∈ Metric.ball (0 : R2) 1, x + σ • y s ∈
      Metric.ball (0 : R2) (8 * 2) := by
    intro s hs σ hσ x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have h1 : ‖σ • y s‖ ≤ 8 := by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [hy2 s hs, abs_nonneg σ, norm_nonneg (y s)]
    linarith [norm_add_le x (σ • y s)]
  have hOD' := hOD hab hW hKw hW1 (Metric.ball (0 : R2) (8 * 2)) 1 Metric.isOpen_ball one_pos 1
    (fun _ c₁ s x ↦ ∂[c₁] (F s) x) (fun _ _ c₁ ↦
      (hg1s c₁).mono (Set.prod_mono subset_rfl (subset_univ _)))
    (fun _ p q ↦ P ^ (q + 1 + 1 + 1) * L ^ p) (fun _ p q ↦ by positivity)
    (fun i _ c₁ c₂ p hp k hk t ht ↦ hA2 c₁ c₂ p hp k hk t ht) y hyS hyV My hMy hyMy n
      le_rfl δ hδ hyB c
  simp only [Finset.sum_range_one] at hOD'
  have hDsm : ContDiffOn ℝ ∞ (fun s ↦ ∂[c] (F s) (y s) - ∂[c] (F s) 0) (Icc a b) := by
    have hread : ∀ (z : ℝ → R2), ContDiffOn ℝ ∞ z (Icc a b) →
        ContDiffOn ℝ ∞ (fun s ↦ ∂[c] (F s) (z s)) (Icc a b) := fun z hz ↦
      (hg1s c).comp (contDiffOn_id.prodMk hz) (fun s hs ↦ ⟨hs, mem_univ _⟩)
    exact (hread y hyS).sub (hread (fun _ ↦ 0) contDiffOn_const)
  exact ⟨hDsm, hOD'⟩

/-- The base swirl `GamBar` has compact support. -/
theorem timeReg_bgTimeData_ring_s_tr_1_aux_gamBar_supp (b : Tower.RingBaseParams g) :
    HasCompactSupport b.GamBar := by
  refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : R2) g.R₀) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  push Not at h
  apply hx
  change b.Gbar0 * b.η ‖x‖ = 0
  rw [b.η_zero _ h.le, mul_zero]

/-- The regularity exponent leaves room for the constants `CHAt`, `CxAt` and `CbKinAt`. -/
theorem timeReg_bgTimeData_ring_s_tr_1_aux_E (NStar Cr Cg : ℝ → ℝ) {pde : Tower.PDEIface g κc Pr}
    {Kop : (R2 → ℝ) → R2 → R2}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde Kop NStar Cr Cg b T) (n l m : ℕ)
    (hl : 1 ≤ l) (hlm : l ≤ m) :
    1 ≤ RchiAt Pr ∧
    RchiAt Pr + 13 ≤ EregS7 Pr Cg n (T.pl.P l).β - 4 * Cg (T.pl.P l).β ∧
    EregS7 Pr Cg n (T.pl.P l).β - 4 * Cg (T.pl.P l).β ≤ EregS7 Pr Cg n (T.pl.P m).β -
      4 * Cg (T.pl.P m).β ∧
    (∀ j, j < n + Layer.kmaxβ (T.pl.P m).β + 2 →
      2 * CBAt Pr j ≤ EregS7 Pr Cg n (T.pl.P m).β - 4 * Cg (T.pl.P m).β) ∧
    (∑ k ∈ Finset.range (n + Layer.kmaxβ (T.pl.P m).β + 3), CHAt Pr k) ≤
      EregS7 Pr Cg n (T.pl.P m).β -
      4 * Cg (T.pl.P m).β ∧
    (∀ j, j < n + 3 → 2 * (CxAt Cg (T.pl.P m).β j + CbKinAt Cg (T.pl.P m).β j) ≤
      EregS7 Pr Cg n (T.pl.P m).β - 4 * Cg (T.pl.P m).β) := by
  obtain ⟨hβm0, hml, hβl1, -, hsub, hk, -, -⟩ :=
    junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT l m hl hlm
  exact eregS7_layer_bounds Cg n hβm0 hml hβl1 hsub hk
    (junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT m m (hl.trans hlm) le_rfl).2.2.2.1

end SolutionConstruction
end Ring
end EulerBlowup
