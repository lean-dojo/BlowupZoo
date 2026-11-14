/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
# Upper recovery of steer box 10: the normalised vorticity `W` in its sharp box

We prove `SteerPrevNormVorticitySharpUpperStatement`, the stage-schema leaf for the upper edge of
steer box 10 at every generic stage. The box is the normalised vorticity `W` in its sharp box,
recovered in `[wSharpLoR, wHiR]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

namespace AffineCore
namespace Leaves

/-- At a stage in standing the steer list of `recordOf` is the generic `steerList`. -/
theorem SteerPrevNormVorticitySharpUpperStatement.steer_list_at_j (d : LeafData)
    (hd : GenStanding d) :
    (recordOf d).steer d.pd d.j
      = Skeleton.StageAux.BoxesGeneric.steerList d.cS d.pd d.j := by
  obtain ⟨i, hi⟩ : ∃ m : ℕ, d.j = m + 1 := ⟨d.j - 1, by have h1 := hd.one_le; omega⟩
  rw [hi]; rfl

/-- The two steer lists of `steer_list_at_j` have the same length. -/
private theorem SteerPrevNormVorticitySharpUpperStatement.steer_length_at_j (d : LeafData)
    (hd : GenStanding d) :
    ((recordOf d).steer d.pd d.j).length
      = (Skeleton.StageAux.BoxesGeneric.steerList d.cS d.pd d.j).length := by
  rw [Leaves.SteerPrevNormVorticitySharpUpperStatement.steer_list_at_j d hd]

/-- Index `10` is in range for the generic steer list when it is for the steer list of
`recordOf`. -/
private theorem SteerPrevNormVorticitySharpUpperStatement.steer_lt_len_generic (d : LeafData)
    (hd : GenStanding d) (hn : 10 < ((recordOf d).steer d.pd d.j).length) :
    10 < (Skeleton.StageAux.BoxesGeneric.steerList d.cS d.pd d.j).length := by
  rwa [Leaves.SteerPrevNormVorticitySharpUpperStatement.steer_length_at_j d hd] at hn

/-- Equal lists have equal entries at every index in range. -/
theorem SteerPrevNormVorticitySharpUpperStatement.get_of_eq_s10 {α : Type*} {L L' : List α}
    (h : L = L') (n : ℕ) (hn : n < L.length) (hn' : n < L'.length) :
    L.get ⟨n, hn⟩ = L'.get ⟨n, hn'⟩ := by grind

/-- Any index in range for the steer list of `recordOf` is in range for the generic steer list. -/
private theorem SteerPrevNormVorticitySharpUpperStatement.lt_len_at_s10 (d : LeafData)
    (hd : GenStanding d)
    (p : ℕ) (hp : p < ((recordOf d).steer d.pd d.j).length) :
    p < (Skeleton.StageAux.BoxesGeneric.steerList d.cS d.pd d.j).length := by
  rwa [Leaves.SteerPrevNormVorticitySharpUpperStatement.steer_length_at_j d hd] at hp

/-- Entry 10 of the steer list of `recordOf` is the sharp vorticity box `specWnormSharp`. -/
private theorem SteerPrevNormVorticitySharpUpperStatement.steer_get_ten_spec_s10 (d : LeafData)
    (hd : GenStanding d) (hn : 10 < ((recordOf d).steer d.pd d.j).length) :
    ((recordOf d).steer d.pd d.j).get ⟨10, hn⟩
      = Skeleton.StageAux.BoxesGeneric.specWnormSharp d.cS d.pd d.j := by
  rw [Leaves.SteerPrevNormVorticitySharpUpperStatement.get_of_eq_s10
    (Leaves.SteerPrevNormVorticitySharpUpperStatement.steer_list_at_j d hd) 10 hn
    (Leaves.SteerPrevNormVorticitySharpUpperStatement.steer_lt_len_generic d hd hn)]
  exact Skeleton.StageAux.BoxesGeneric.steerList_get_ten d.cS d.pd d.j _

/-- The upper recovery of steer box 10 at a state follows from `Ω_prev / σ_{j-1} ≤ wHiR`. -/
private theorem SteerPrevNormVorticitySharpUpperStatement.goal_of_bound_s10 (d : LeafData)
    (hd : GenStanding d) (hn : 10 < ((recordOf d).steer d.pd d.j).length)
    (y : StageState (d.j + 1))
    (hb : y.Omega (Skeleton.StageAux.BoxesGeneric.prevIdx d.j)
        / Skeleton.StageAux.BoxesGeneric.sigAt d.pd (d.j - 1) ≤ d.cS.wHiR) :
    (((recordOf d).steer d.pd d.j).get ⟨10, hn⟩).f y
      ≤ (((recordOf d).steer d.pd d.j).get ⟨10, hn⟩).hi' := by
  rw [Leaves.SteerPrevNormVorticitySharpUpperStatement.steer_get_ten_spec_s10 d hd hn]
  exact hb

/-- If entry `p` of the generic steer list is the plain vorticity box `specWnorm`, the upper bound
of entry `p` of the steer list of `recordOf` at a state gives `Ω_prev / σ_{j-1} ≤ wHiR`. -/
private theorem SteerPrevNormVorticitySharpUpperStatement.bound_of_wnorm_s10 (d : LeafData)
    (hd : GenStanding d) (p : ℕ) (hp : p < ((recordOf d).steer d.pd d.j).length)
    (hp' : p < (Skeleton.StageAux.BoxesGeneric.steerList d.cS d.pd d.j).length)
    (hspec : (Skeleton.StageAux.BoxesGeneric.steerList d.cS d.pd d.j).get ⟨p, hp'⟩
      = Skeleton.StageAux.BoxesGeneric.specWnorm d.cS d.pd d.j)
    (y : StageState (d.j + 1))
    (hy : (((recordOf d).steer d.pd d.j).get ⟨p, hp⟩).f y
      ≤ (((recordOf d).steer d.pd d.j).get ⟨p, hp⟩).hi') :
    y.Omega (Skeleton.StageAux.BoxesGeneric.prevIdx d.j)
        / Skeleton.StageAux.BoxesGeneric.sigAt d.pd (d.j - 1) ≤ d.cS.wHiR := by
  rw [Leaves.SteerPrevNormVorticitySharpUpperStatement.get_of_eq_s10
    (Leaves.SteerPrevNormVorticitySharpUpperStatement.steer_list_at_j d hd) p hp hp', hspec] at hy
  exact hy

/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the normalised vorticity `W` in its sharp box stays at or below the upper edge of its
recovered band `[wSharpLoR, wHiR]`. It is derived from `SteerPrevNormVorticityUpperStatement`. -/
theorem SteerPrevNormVorticitySharpUpperStatement.proof
    (h8 : SteerPrevNormVorticityUpperStatement) :
    SteerPrevNormVorticitySharpUpperStatement := by
  intro d hd hn hG hGsol hamp heq hpre hB l hl c hc x hx hx0 hA t ht
  refine Leaves.SteerPrevNormVorticitySharpUpperStatement.goal_of_bound_s10 d hd hn (x t) ?_
  have hn8 : 8 < ((recordOf d).steer d.pd d.j).length := by omega
  have hp8 : 8 < (Skeleton.StageAux.BoxesGeneric.steerList d.cS d.pd d.j).length :=
    Leaves.SteerPrevNormVorticitySharpUpperStatement.lt_len_at_s10 d hd 8 hn8
  have h8t : (((recordOf d).steer d.pd d.j).get ⟨8, hn8⟩).f (x t)
      ≤ (((recordOf d).steer d.pd d.j).get ⟨8, hn8⟩).hi' := by
    have h8d := h8 d hd
    exact h8d hn8 hG hGsol hamp heq hpre hB l hl c hc x hx hx0 hA t ht
  exact Leaves.SteerPrevNormVorticitySharpUpperStatement.bound_of_wnorm_s10 d hd 8 hn8 hp8
    (Skeleton.StageAux.BoxesGeneric.steerList_get_eight d.cS d.pd d.j hp8) (x t) h8t

end Leaves
end AffineCore
