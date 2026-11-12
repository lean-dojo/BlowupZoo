/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Num.OverTiltCertP
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Dressed over-tilt tubes

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `otPBarrierOK`: The barrier check of a dressed over-tilt chain: it starts at `0`, covers `[0, E]`,
  the lower wall of `r` is at least `-K` and the lower wall of `C` at least `Cmin > 0`.
* `otP_tube_of_cert`: From a checked dressed over-tilt chain to the dressed window.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The barrier check of a dressed over-tilt chain: it starts at `0`, covers `[0, E]`, the lower
wall of `r` is at least `-K` and the lower wall of `C` at least `Cmin > 0`. -/
@[expose] def otPBarrierOK (pcs : List PieceCert) (E K Cmin : ℤ) : Bool :=
  headIs pcs 0 && covers pcs 0 E && decide (0 < Cmin) &&
    match infLo pcs 2 0 E, infLo pcs 0 0 E with
    | some v, some w => decide (-K ≤ v ∧ Cmin ≤ w)
    | _, _ => false

/-- From a checked dressed over-tilt chain to the dressed window. If the chain and its perturbed
pieces check, the barrier and perturbation-box checks hold, `D ≤ E`, the parameters and the crossing
state lie in their boxes and the dressing is in the additive box with `εbar < 1`, then `Θ` and `C`
stay positive on `[s_v, s_v + D]` and the trajectory stays in the tube on `[0, D]`. -/
theorem otP_tube_of_cert (tab : List HCell) (hs : TableSound tab) (pcs : List PieceCert)
    (Om P init : Array FixedInterval)
    (E K Cmin : ℤ) (εbar ηbar : ℚ) (hchain : chainOK (otField3P tab).toFieldData init pcs = true)
    (hpcs : ∀ pc ∈ pcs, pCheckPiece (otField3P tab) Om P pc = true)
    (hbar : otPBarrierOK pcs E K Cmin = true)
    (hOm : otOmOK Om εbar ηbar = true) (hε : (εbar : ℝ) < 1)
    {ψ₀ σv D sv : ℝ} {xv : St} {y : ℝ → St} {d : Dressing} (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100)
    (hd : d.InAdditiveBox (εbar : ℝ) (ηbar : ℝ)) (hD : 0 < D) (hxC : 0 < xv.C) (hxΘ : 0 < xv.Θ)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y)
    (hP : FixedInterval.mem (ψ₀ ^ 2) (P.getD 0 ⟨0, 0⟩) ∧
      FixedInterval.mem (tan ψ₀ / ψ₀) (P.getD 1 ⟨0, 0⟩) ∧
      FixedInterval.mem σv (P.getD 2 ⟨0, 0⟩) ∧ FixedInterval.mem D (P.getD 3 ⟨0, 0⟩))
    (hinit : FixedInterval.mem xv.C (init.getD 0 ⟨0, 0⟩) ∧
      FixedInterval.mem xv.Φ (init.getD 1 ⟨0, 0⟩) ∧
      FixedInterval.mem (xv.V / xv.Θ) (init.getD 2 ⟨0, 0⟩))
    (hDE : D * 2 ^ 60 ≤ (E : ℝ)) :
    (∀ s ∈ Icc sv (sv + D), 0 < (y s).Θ ∧ 0 < (y s).C) ∧
    (∀ u ∈ Icc 0 D, InTube 3 pcs (yB y sv) u) := by
  have h20 : (0 : ℝ) < 2 ^ 60 := by positivity
  have hbar' := hbar
  simp only [otPBarrierOK, Bool.and_eq_true, decide_eq_true_eq] at hbar'
  obtain ⟨⟨⟨hhead, hcov⟩, hCmin⟩, hmatch⟩ := hbar'
  split at hmatch
  swap
  · exact absurd hmatch Bool.false_ne_true
  rename_i v w hv hw
  simp only [decide_eq_true_eq] at hmatch
  obtain ⟨hKv, hCw⟩ := hmatch
  have hs₀ : ∀ pc, pcs.head? = some pc → (0 : ℝ) = ((pc.u0 : ℤ) : ℝ) / 2 ^ 60 := fun pc h ↦ by
    rw [pre_rows_of_cert_head_aux hhead pc h]; simp
  have hp : (otSem3P tab hs).pOK (otParams ψ₀ σv D) := by
    have hψsq : ψ₀ ^ 2 ≤ 1 / 10000 :=
      calc ψ₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hψ.le hψ' 2
        _ = 1 / 10000 := by norm_num
    change 0 < ψ₀ ^ 2 ∧ ψ₀ ^ 2 ≤ 1 / 10000 ∧ 0 < D
    exact ⟨by positivity, hψsq, hD⟩
  have hP' : ∀ k : Fin 4, FixedInterval.mem (otParams ψ₀ σv D k) (P.getD k ⟨0, 0⟩) := by
    obtain ⟨h0, h1, h2, h3⟩ := hP
    intro k
    fin_cases k
    exacts [h0, h1, h2, h3]
  have hinit' : ∀ i : Fin 3, FixedInterval.mem (yB y sv i 0) (init.getD i.val ⟨0, 0⟩) := by
    obtain ⟨h0, h1, h2⟩ := hinit
    intro i
    fin_cases i
    · convert h0 using 2; simp [yB, hy.1]
    · convert h1 using 2; simp [yB, hy.1]
    · convert h2 using 2; simp [yB, hy.1]
  have hω : ∀ u (j : Fin 4), FixedInterval.mem (otOmega d y sv u j) (Om.getD j ⟨0, 0⟩) :=
    fun u ↦ otOmOK_sound Om εbar ηbar hOm hd y sv u
  have tube : ∀ b' ∈ Ioc sv (sv + D), (∀ s ∈ Icc sv b', 0 < (y s).Θ ∧ 0 < (y s).C) →
      ∀ u ∈ Icc 0 (b' - sv), InTube 3 pcs (yB y sv) u := by
    intro b' hb' hpos'
    obtain ⟨hxc, hxd⟩ := overTilt_solvesP tab hs hy hb' (fun s hs' ↦ (hpos' s hs').1)
        (fun s hs' ↦ (hpos' s hs').2)
    exact pChainOK_sound (otField3P tab) (otSem3P tab hs) Om P init pcs hchain hpcs
        (otParams ψ₀ σv D) hp hP'
      (fun u ↦ otOmega d y sv u) hω 0 hs₀ (b' - sv) (yB y sv) hxc hxd hinit'
  have hK' : (0 : ℝ) ≤ ((max K 0 : ℤ) : ℝ) / 2 ^ 60 := by positivity
  have hCmin' : (0 : ℝ) < (Cmin : ℝ) / 2 ^ 60 := by
    have : (0 : ℝ) < (Cmin : ℝ) := by exact_mod_cast hCmin
    positivity
  have hbarrier : ∀ b' ∈ Ioc sv (sv + D), (∀ s ∈ Icc sv b', 0 < (y s).Θ ∧ 0 < (y s).C) →
      ∀ s ∈ Icc sv b', (Cmin : ℝ) / 2 ^ 60 ≤ (y s).C ∧ -(((max K 0 : ℤ) : ℝ) / 2 ^ 60) ≤
        (y s).V / (y s).Θ := by
    intro b' hb' hpos' s hs'
    have hu : s - sv ∈ Icc 0 (b' - sv) := ⟨by linarith only [hs'.1], by linarith only [hs'.2]⟩
    have hIn := tube b' hb' hpos' (s - sv) hu
    have hmem : FixedInterval.mem (s - sv) ⟨0, E⟩ := by
      change (((0 : ℤ) : ℤ) : ℝ) ≤ (s - sv) * 2 ^ 60 ∧ (s - sv) * 2 ^ 60 ≤ ((E : ℤ) : ℝ)
      push_cast
      refine ⟨mul_nonneg hu.1 h20.le, ?_⟩
      have : (s - sv) * 2 ^ 60 ≤ D * 2 ^ 60 :=
        mul_le_mul_of_nonneg_right (by linarith only [hs'.2, hb'.2]) h20.le
      exact this.trans hDE
    obtain ⟨hsome, -, hlo2⟩ := supHi_infLo_sound pcs 2 0 E hcov (s - sv) hmem
    obtain ⟨-, -, hlo0⟩ := supHi_infLo_sound pcs 0 0 E hcov (s - sv) hmem
    have h2 : tubeLo pcs 2 (s - sv) ≤ (y s).V / (y s).Θ ∧ (y s).V / (y s).Θ ≤
        tubeHi pcs 2 (s - sv) := by
      have := tube_bounds_of_InTube pcs (yB y sv) (s - sv) hIn hsome 2
      simpa [yB, add_sub_cancel] using this
    have h0 : tubeLo pcs 0 (s - sv) ≤ (y s).C ∧ (y s).C ≤ tubeHi pcs 0 (s - sv) := by
      have := tube_bounds_of_InTube pcs (yB y sv) (s - sv) hIn hsome 0
      simpa [yB, add_sub_cancel] using this
    have hK1 : -(((max K 0 : ℤ) : ℝ) / 2 ^ 60) ≤ (v : ℝ) / 2 ^ 60 := by
      rw [← neg_div, ← Int.cast_neg]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show -max K 0 ≤ v by omega)) h20.le
    have hC1 : (Cmin : ℝ) / 2 ^ 60 ≤ (w : ℝ) / 2 ^ 60 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hCw) h20.le
    exact ⟨(hC1.trans (hlo0 w hw)).trans h0.1, (hK1.trans (hlo2 v hv)).trans h2.1⟩
  have hΘC := theta_C_pos_of_barrier hd hε hxC hxΘ hCmin' hK' hy hbarrier
  refine ⟨hΘC, fun u hu ↦ ?_⟩
  have hDmem : sv + D ∈ Ioc sv (sv + D) := ⟨by linarith only [hD], le_rfl⟩
  exact tube (sv + D) hDmem hΘC u (by rw [add_sub_cancel_left]; exact hu)

end BoussinesqBlowup.Num
