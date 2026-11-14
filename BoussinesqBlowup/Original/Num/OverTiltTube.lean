/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.OverTiltCertF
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
# Over-tilt tubes and the positivity of Θ

`ot_tube_of_cert` turns a checked over-tilt chain into a statement about every undressed window
trajectory with parameters and launch state in the certificate's boxes: `Θ` stays positive on the
whole window and the trajectory stays in the tube. The positivity comes from the barrier check
`otBarrierOK`, a lower bound `-K` on the lower wall of `r`, through `theta_pos_of_slope_barrier`.
-/

public section

noncomputable section

open Real Set

namespace BoussinesqBlowup.Num

open ReducedSystem

/-- The barrier check of an over-tilt chain: it starts at local time `0`, covers `[0, E]`, and the
lower wall of `r` there is at least `-K`. -/
@[expose] def otBarrierOK (pcs : List PieceCert) (E K : ℤ) : Bool :=
  headIs pcs 0 && covers pcs 0 E &&
    match infLo pcs 2 0 E with
    | some v => decide (-K ≤ v)
    | none => false

/-- From a checked over-tilt chain to the window. If the chain and its pieces check against
`otField3F`, `otBarrierOK` holds, `D ≤ E`, the parameters `ψ₀², tan ψ₀ / ψ₀, σ, D` lie in `P` and
the crossing state lies in `init`, then `Θ > 0` on `[s_v, s_v + D]` and the trajectory stays in the
tube on `[0, D]`. -/
theorem ot_tube_of_cert (tab : List HCell) (hs : TableSound tab) (pcs : List PieceCert)
    (P init : Array FixedInterval)
    (E K : ℤ) (hchain : chainOK (otField3F tab) init pcs = true)
    (hpcs : ∀ pc ∈ pcs, checkPiece (otField3F tab) P pc = true) (hbar : otBarrierOK pcs E K = true)
    {ψ₀ σv D sv Cv : ℝ} {xv : St} {y : ℝ → St} (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100)
    (hCv0 : 0 < Cv) (hτ : Cv * (tan ψ₀ / ψ₀) = 1) (hσ : 0 ≤ σv) (hD : 0 < D) (hxC : xv.C = Cv)
    (hxΦ : 0 ≤ xv.Φ) (hxΘ : 0 < xv.Θ)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y)
    (hP : FixedInterval.mem (ψ₀ ^ 2) (P.getD 0 ⟨0, 0⟩) ∧
      FixedInterval.mem (tan ψ₀ / ψ₀) (P.getD 1 ⟨0, 0⟩) ∧
      FixedInterval.mem σv (P.getD 2 ⟨0, 0⟩) ∧ FixedInterval.mem D (P.getD 3 ⟨0, 0⟩))
    (hinit : FixedInterval.mem xv.C (init.getD 0 ⟨0, 0⟩) ∧
      FixedInterval.mem xv.Φ (init.getD 1 ⟨0, 0⟩) ∧
      FixedInterval.mem (xv.V / xv.Θ) (init.getD 2 ⟨0, 0⟩))
    (hDE : D * 2 ^ 60 ≤ (E : ℝ)) :
    (∀ s ∈ Icc sv (sv + D), 0 < (y s).Θ) ∧ (∀ u ∈ Icc 0 D, InTube 3 pcs (yB y sv) u) := by
  have h20 : (0 : ℝ) < 2 ^ 60 := by positivity
  simp only [otBarrierOK, Bool.and_eq_true] at hbar
  obtain ⟨⟨hhead, hcov⟩, hinf⟩ := hbar
  obtain ⟨v, hv, hKv⟩ : ∃ v, infLo pcs 2 0 E = some v ∧ -K ≤ v := by
    cases h : infLo pcs 2 0 E with
    | none => simp [h] at hinf
    | some v => simp only [h, decide_eq_true_eq] at hinf; exact ⟨v, rfl, hinf⟩
  have hs₀ : ∀ pc, pcs.head? = some pc → (0 : ℝ) = ((pc.u0 : ℤ) : ℝ) / 2 ^ 60 := fun pc h ↦ by
    rw [pre_rows_of_cert_head_aux hhead pc h]; simp
  have hp : (otSem3F tab hs).pOK (otParams ψ₀ σv D) := by
    simp only [otSem3F, otParams]
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getD_eq_getElem?_getD,
        List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.ofNat_pos, getElem?_pos,
        List.getElem_cons_zero, Option.getD_some, one_div, Nat.mod_succ, Nat.lt_add_one,
        List.getElem_cons_succ]
    exact ⟨by positivity, by nlinarith, hD⟩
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
  have tube : ∀ b' ∈ Ioc sv (sv + D), (∀ s ∈ Icc sv b', 0 < (y s).Θ) →
      ∀ u ∈ Icc 0 (b' - sv), InTube 3 pcs (yB y sv) u := by
    intro b' hb' hpos'
    obtain ⟨hxc, hxd⟩ := overTilt_solves3F tab hs hψ hψ' hCv0 hτ hσ hxC hxΦ hy hb' hpos'
    exact chainOK_sound (otField3F tab) (otSem3F tab hs) P init pcs hchain hpcs
        (otParams ψ₀ σv D) hp hP'
      0 hs₀ (b' - sv) (yB y sv) hxc hxd hinit'
  have hK' : (0 : ℝ) ≤ ((max K 0 : ℤ) : ℝ) / 2 ^ 60 := by positivity
  have hbarrier : ∀ b' ∈ Ioc sv (sv + D), (∀ s ∈ Icc sv b', 0 < (y s).Θ) →
      ∀ s ∈ Icc sv b', -(((max K 0 : ℤ) : ℝ) / 2 ^ 60) ≤ (y s).V / (y s).Θ := by
    intro b' hb' hpos' s hs'
    have hu : s - sv ∈ Icc 0 (b' - sv) := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    have hIn := tube b' hb' hpos' (s - sv) hu
    have hmem : FixedInterval.mem (s - sv) ⟨0, E⟩ := by
      constructor
      · simp only [Int.cast_zero]; nlinarith [hs'.1]
      · have : (s - sv) * 2 ^ 60 ≤ D * 2 ^ 60 := by nlinarith [hs'.2, hb'.2]
        exact this.trans hDE
    obtain ⟨hsome, -, hlo⟩ := supHi_infLo_sound pcs 2 0 E hcov (s - sv) hmem
    have h1 := hlo v hv
    have h2 := (tube_bounds_of_InTube pcs (yB y sv) (s - sv) hIn hsome (2 : Fin 3)).1
    have e2 : yB y sv (2 : Fin 3) (s - sv) = (y s).V / (y s).Θ := by
      simp [yB, add_sub_cancel]
    have hK1 : -(((max K 0 : ℤ) : ℝ) / 2 ^ 60) ≤ (v : ℝ) / 2 ^ 60 := by
      rw [← neg_div, ← Int.cast_neg]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show -max K 0 ≤ v by omega)) h20.le
    have h2' : tubeLo pcs 2 (s - sv) ≤ (y s).V / (y s).Θ := by rw [← e2]; exact h2
    linarith
  have hΘ := theta_pos_of_slope_barrier hψ hψ' hCv0 hσ hxC hxΦ hxΘ hK' hy hbarrier
  refine ⟨hΘ, fun u hu ↦ ?_⟩
  have hDmem : sv + D ∈ Ioc sv (sv + D) := ⟨by linarith, le_rfl⟩
  exact tube (sv + D) hDmem hΘ u (by rw [add_sub_cancel_left]; exact hu)

end BoussinesqBlowup.Num
