/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.ReducedSystem.FlatInterface

public import BoussinesqBlowup.Num.CheckP
public import BoussinesqBlowup.Num.PreCrossingCert
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
# Dressed pre-crossing certificates

The pre-crossing certificates for a dressed run, where the errors of the partial differential
equation enter as perturbations. In phase A the perturbations are `η`, `Λ` and `ε₁`, in phase B also
`ε₂` and `ε₃`, and `preRhsAP`, `preRhsBP` are the dressed fields. `omPOKA` and `omPOKB` check that a
perturbation box contains given bounds, and `preP_tight_of_cert` turns checked dressed tubes into
the crossing state of every dressed run with perturbations in those bounds, plus the bounds on `η`
and on `Φ(s_v)²` that the dressed crossing rows need. Chapter 06 of the book follows `ε₁` through
`preRhsAP`.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The dressed phase B field: `C' = Φ + Λ C + η`, `Φ' = (1 + ε₁) S` and
`r' = (1 + ε₃)(K - C S) - (1 + ε₂) r² / (e + C²)`, with the perturbations in slots 6 to 10. -/
@[expose] def preRhsBP : Fin 3 → Expr := fun i ↦
  [Expr.add (Expr.add (Expr.var 1) (Expr.mul (Expr.var 7) (Expr.var 0))) (Expr.var 6),
   Expr.add (Expr.var 4) (Expr.mul (Expr.var 8) (Expr.var 4)),
   Expr.sub (Expr.sub
      (Expr.add (Expr.sub (Expr.var 5) (Expr.mul (Expr.var 0) (Expr.var 4)))
        (Expr.mul (Expr.var 10) (Expr.sub (Expr.var 5) (Expr.mul (Expr.var 0) (Expr.var 4)))))
      (Expr.div (Expr.sqr (Expr.var 2)) (Expr.add (Expr.var 3) (Expr.sqr (Expr.var 0)))))
     (Expr.mul (Expr.var 9) (Expr.div (Expr.sqr (Expr.var 2))
       (Expr.add (Expr.var 3) (Expr.sqr (Expr.var 0)))))
  ].getD i.val (Expr.const 0)

/-- The dressed phase A field: `C' = Φ + Λ C + η` and `Φ' = (1 + ε₁) S`, with `η`, `Λ`, `ε₁` in
slots 5 to 7. -/
@[expose] def preRhsAP : Fin 2 → Expr := fun i ↦
  [Expr.add (Expr.add (Expr.var 1) (Expr.mul (Expr.var 6) (Expr.var 0))) (Expr.var 5),
   Expr.add (Expr.var 3) (Expr.mul (Expr.var 7) (Expr.var 3))].getD i.val (Expr.const 0)

/-- The dressed phase B field as `PFieldData`, with five perturbations. -/
abbrev preFieldBP (tab : List HCell) : PFieldData := ⟨⟨3, 1, 2, preRhsBP, preAux tab⟩, 5⟩
/-- The dressed phase A field as `PFieldData`, with three perturbations. -/
abbrev preFieldAP (tab : List HCell) : PFieldData := ⟨⟨2, 1, 2, preRhsAP, preAux tab⟩, 3⟩

/-- The real meaning of the dressed phase B field, with parameter condition `0 < e ≤ 1/10000`. -/
def preSemBP (tab : List HCell) (hs : TableSound tab) : FieldSem (preFieldBP tab).toFieldData where
  pOK p := 0 < p 0 ∧ p 0 ≤ 1 / 10000
  auxR u p k := preAuxR u (p 0) k.val
  auxR' u p k := preAuxR' u (p 0) k.val
  aux_hasDeriv p hp k u := preAuxR_hasDerivAt (p 0) hp.1 k.val u
  aux_sound p P hp hP U arr harr u hu k :=
    preAux_sound tab hs (p 0) hp P (hP 0) U arr harr u hu k.val k.isLt

/-- The real meaning of the dressed phase A field, with parameter condition `0 < e ≤ 1/10000`. -/
def preSemAP (tab : List HCell) (hs : TableSound tab) : FieldSem (preFieldAP tab).toFieldData where
  pOK p := 0 < p 0 ∧ p 0 ≤ 1 / 10000
  auxR u p k := preAuxR u (p 0) k.val
  auxR' u p k := preAuxR' u (p 0) k.val
  aux_hasDeriv p hp k u := preAuxR_hasDerivAt (p 0) hp.1 k.val u
  aux_sound p P hp hP U arr harr u hu k :=
    preAux_sound tab hs (p 0) hp P (hP 0) U arr harr u hu k.val k.isLt

/-- The phase B unknowns `C`, `Φ` and `r = V / Θ` of a dressed run. -/
def xBP {ψ₀ c₀ Θ₀ w : ℝ} {d : Dressing} (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    Fin 3 → ℝ → ℝ :=
  fun i s ↦ [ (R.x s).C, (R.x s).Φ, (R.x s).V / (R.x s).Θ ].getD i.val 0
/-- The phase A unknowns `C` and `Φ` of a dressed run. -/
def xAP {ψ₀ c₀ Θ₀ w : ℝ} {d : Dressing} (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    Fin 2 → ℝ → ℝ :=
  fun i s ↦ [ (R.x s).C, (R.x s).Φ ].getD i.val 0

/-- The phase B perturbations of a dressing: `η`, `Λ`, `ε₁`, `ε₂`, `ε₃`. -/
def ωBP (d : Dressing) : ℝ → Fin 5 → ℝ :=
  fun s j ↦ [d.ηadd s, d.Λ s, d.ε₁ s, d.ε₂ s, d.ε₃ s].getD j.val 0
/-- The phase A perturbations of a dressing: `η`, `Λ`, `ε₁`. -/
def ωAP (d : Dressing) : ℝ → Fin 3 → ℝ :=
  fun s j ↦ [d.ηadd s, d.Λ s, d.ε₁ s].getD j.val 0

/-- The equations of a dressed pre-crossing run in the certificate's variables, for a `C^1` dressing
with `|εᵢ| ≤ 0.0015`, `|Λ| ≤ 0.00032` and `|η| ≤ 0.002`, together with the initial values, signs,
`1 < s_v ≤ 4`, `C(s_v) = ψ₀ / tan ψ₀` and `Φ(s_v) ≤ 1.55`. -/
theorem preRunP_components {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (d : Dressing) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    ContinuousOn (fun s ↦ (R.x s).C) (Icc 0 R.sv) ∧
    ContinuousOn (fun s ↦ (R.x s).Φ) (Icc 0 R.sv) ∧
    ContinuousOn (fun s ↦ (R.x s).V / (R.x s).Θ) (Icc 0 R.sv) ∧
    (∀ s ∈ Ioo 0 R.sv, HasDerivAt (fun s ↦ (R.x s).C) ((R.x s).Φ + d.η s (R.x s).C) s) ∧
    (∀ s ∈ Ioo 0 R.sv, HasDerivAt (fun s ↦ (R.x s).Φ)
      ((1 + d.ε₁ s) * (sin (ψ₀ * flatStep s) / ψ₀)) s) ∧
    (∀ s ∈ Ioo 0 R.sv, HasDerivAt (fun s ↦ (R.x s).V / (R.x s).Θ)
        ((1 + d.ε₃ s) * (cos (ψ₀ * flatStep s) - (R.x s).C * sin (ψ₀ * flatStep s) / ψ₀)
          - (1 + d.ε₂ s) * (((R.x s).V / (R.x s).Θ) ^ 2 / (ψ₀ ^ 2 + (R.x s).C ^ 2))) s) ∧
    (R.x 0).C = ψ₀ * c₀ ∧ (R.x 0).Φ = 0 ∧ (R.x 0).V / (R.x 0).Θ = ψ₀ * w ∧
    (∀ s ∈ Icc 0 R.sv, 0 < (R.x s).Θ) ∧ (∀ s ∈ Ioc 0 R.sv, 0 < (R.x s).V) ∧
    (∀ s ∈ Icc 0 R.sv, |(R.x s).C| ≤ 1 ∧ 0 ≤ (R.x s).Φ ∧ (R.x s).Φ ≤ (R.x R.sv).Φ) ∧
    R.sv ≤ 4 ∧ 1 < R.sv ∧ (R.x R.sv).C = ψ₀ / tan ψ₀ ∧ (R.x R.sv).Φ ≤ 1.55 := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  obtain ⟨hxc, hxd⟩ := R.solves
  have hpos := dressedRun_pos_unique_a_aux ψ₀ c₀ Θ₀ w ⟨hB, hΘ₀⟩ d hd heps R
  obtain ⟨hsv4, hbnd, hΦ155⟩ :=
    ReducedSystem.flat_preCrossingRun_exists_dressed_bounds_aux ψ₀ c₀ Θ₀ w hB d heps hΛ hη R
  obtain ⟨h1sv, hCsv, -, -, -, -, -, -⟩ := stretch_bound_run_aux ⟨hB, hΘ₀⟩ d hd heps hΛ hη R
  have hΘ0 : (R.x 0).Θ = Θ₀ := by rw [R.init]; simp [rsInit, St.Θ]
  have hV0 : (R.x 0).V = ψ₀ * (w * Θ₀) := by rw [R.init]; simp [rsInit, St.V]
  have hC0 : (R.x 0).C = ψ₀ * c₀ := by rw [R.init]; simp [rsInit, St.C]
  have hΦ0 : (R.x 0).Φ = 0 := by rw [R.init]; simp [rsInit, St.Φ]
  have hΘpos : ∀ s ∈ Icc 0 R.sv, 0 < (R.x s).Θ := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, hΘ0]; exact hΘ₀
    · exact (hpos s ⟨h, hs.2⟩).1
  have hCc : ContinuousOn (fun s ↦ (R.x s).C) (Icc 0 R.sv) :=
    (continuous_apply 0).comp_continuousOn hxc
  have hΦc : ContinuousOn (fun s ↦ (R.x s).Φ) (Icc 0 R.sv) :=
    (continuous_apply 1).comp_continuousOn hxc
  have hΘc : ContinuousOn (fun s ↦ (R.x s).Θ) (Icc 0 R.sv) :=
    (continuous_apply 2).comp_continuousOn hxc
  have hVc : ContinuousOn (fun s ↦ (R.x s).V) (Icc 0 R.sv) :=
    (continuous_apply 3).comp_continuousOn hxc
  have hrc : ContinuousOn (fun s ↦ (R.x s).V / (R.x s).Θ) (Icc 0 R.sv) :=
    hVc.div hΘc (fun s hs ↦ (hΘpos s hs).ne')
  have hCd : ∀ s ∈ Ioo 0 R.sv, HasDerivAt (fun s ↦ (R.x s).C) ((R.x s).Φ + d.η s (R.x s).C) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s hs)) 0
    simpa [ReducedSystem.dressedRsField, St.C] using this
  have hΦd : ∀ s ∈ Ioo 0 R.sv,
      HasDerivAt (fun s ↦ (R.x s).Φ) ((1 + d.ε₁ s) * (sin (ψ₀ * flatStep s) / ψ₀)) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s hs)) 1
    simpa [ReducedSystem.dressedRsField, St.Φ, flatControl] using this
  have hrd : ∀ s ∈ Ioo 0 R.sv, HasDerivAt (fun s ↦ (R.x s).V / (R.x s).Θ)
      ((1 + d.ε₃ s) * (cos (ψ₀ * flatStep s) - (R.x s).C * sin (ψ₀ * flatStep s) / ψ₀)
        - (1 + d.ε₂ s) * (((R.x s).V / (R.x s).Θ) ^ 2 / (ψ₀ ^ 2 + (R.x s).C ^ 2))) s := by
    intro s hs
    have h := ReducedSystem.dressed_riccati ψ₀ d flatControl R.x R.sv R.solves hΘpos s hs
    convert h using 1
    simp only [torque, feedDen, flatControl]
    field_simp
  have hr0 : (R.x 0).V / (R.x 0).Θ = ψ₀ * w := by rw [hV0, hΘ0]; field_simp
  exact ⟨hCc, hΦc, hrc, hCd, hΦd, hrd, hC0, hΦ0, hr0, hΘpos, fun s hs ↦ (hpos s hs).2, hbnd,
      hsv4, h1sv, hCsv, hΦ155⟩

/-- A dressed run with small perturbations solves the dressed phase B field with `e = ψ₀²` and
perturbation `ωBP d`. -/
theorem preRunP_solvesB (tab : List HCell) (hs : TableSound tab) {ψ₀ c₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (d : Dressing) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    (∀ i, ContinuousOn (xBP R i) (Icc 0 R.sv)) ∧
    (∀ i, ∀ s ∈ Ioo 0 R.sv,
      HasDerivAt (xBP R i) (prhsR (preSemBP tab hs) i s (fun j ↦ xBP R j s)
        (fun _ ↦ ψ₀ ^ 2) (ωBP d s)) s) := by
  have hψ := hbox.1.ψ₀_pos
  have hsq : Real.sqrt (ψ₀ ^ 2) = ψ₀ := Real.sqrt_sq hψ.le
  obtain ⟨hCc, hΦc, hrc, hCd, hΦd, hrd, -⟩ := preRunP_components hbox d hd heps hΛ hη R
  constructor
  · intro i
    fin_cases i
    · exact hCc
    · exact hΦc
    · exact hrc
  · intro i s hs
    fin_cases i
    · refine (hCd s hs).congr_deriv ?_
      simp [prhsR, penv, PFieldData.pBase, FieldSem.env, preRhsBP, evalR, xBP, ωBP, Dressing.η]
      ring
    · refine (hΦd s hs).congr_deriv ?_
      simp [prhsR, penv, PFieldData.pBase, FieldSem.env, preRhsBP, evalR, xBP,
          preSemBP, preAuxR, hsq, ωBP]
      ring
    · refine (hrd s hs).congr_deriv ?_
      simp [prhsR, penv, PFieldData.pBase, FieldSem.env, preRhsBP, evalR, xBP,
          preSemBP, preAuxR, hsq, ωBP]
      ring

/-- A dressed run with small perturbations solves the dressed phase A field with `e = ψ₀²` and
perturbation `ωAP d`. -/
theorem preRunP_solvesA (tab : List HCell) (hs : TableSound tab) {ψ₀ c₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (d : Dressing) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    (∀ i, ContinuousOn (xAP R i) (Icc 0 R.sv)) ∧
    (∀ i, ∀ s ∈ Ioo 0 R.sv,
      HasDerivAt (xAP R i) (prhsR (preSemAP tab hs) i s (fun j ↦ xAP R j s)
        (fun _ ↦ ψ₀ ^ 2) (ωAP d s)) s) := by
  have hψ := hbox.1.ψ₀_pos
  have hsq : Real.sqrt (ψ₀ ^ 2) = ψ₀ := Real.sqrt_sq hψ.le
  obtain ⟨hCc, hΦc, -, hCd, hΦd, -⟩ := preRunP_components hbox d hd heps hΛ hη R
  refine ⟨fun i ↦ ?_, fun i s hs ↦ ?_⟩
  · fin_cases i
    · exact hCc
    · exact hΦc
  · fin_cases i
    · refine (hCd s hs).congr_deriv ?_
      simp [prhsR, penv, PFieldData.pBase, FieldSem.env, preRhsAP, evalR, xAP, ωAP, Dressing.η]
      ring
    · refine (hΦd s hs).congr_deriv ?_
      simp [prhsR, penv, PFieldData.pBase, FieldSem.env, preRhsAP, evalR, xAP,
          preSemAP, preAuxR, hsq, ωAP]
      ring

/-- If each perturbation is bounded by its constant and each slot of `OmB` and `OmA` contains every
number within that constant, then the perturbations of the dressing lie in the boxes at all times.
-/
theorem ωP_mem (d : Dressing) (ε₁b ε₂b ε₃b Λb ηb : ℝ)
    (hε₁ : ∀ s, |d.ε₁ s| ≤ ε₁b) (hε₂ : ∀ s, |d.ε₂ s| ≤ ε₂b) (hε₃ : ∀ s, |d.ε₃ s| ≤ ε₃b)
    (hΛb : ∀ s, |d.Λ s| ≤ Λb) (hηb : ∀ s, |d.ηadd s| ≤ ηb) (OmB : Array FixedInterval)
    (h0 : ∀ v : ℝ, |v| ≤ ηb → FixedInterval.mem v (OmB.getD 0 ⟨0, 0⟩))
    (h1 : ∀ v : ℝ, |v| ≤ Λb → FixedInterval.mem v (OmB.getD 1 ⟨0, 0⟩))
    (h2 : ∀ v : ℝ, |v| ≤ ε₁b → FixedInterval.mem v (OmB.getD 2 ⟨0, 0⟩))
    (h3 : ∀ v : ℝ, |v| ≤ ε₂b → FixedInterval.mem v (OmB.getD 3 ⟨0, 0⟩))
    (h4 : ∀ v : ℝ, |v| ≤ ε₃b → FixedInterval.mem v (OmB.getD 4 ⟨0, 0⟩)) (OmA : Array FixedInterval)
    (h0' : ∀ v : ℝ, |v| ≤ ηb → FixedInterval.mem v (OmA.getD 0 ⟨0, 0⟩))
    (h1' : ∀ v : ℝ, |v| ≤ Λb → FixedInterval.mem v (OmA.getD 1 ⟨0, 0⟩))
    (h2' : ∀ v : ℝ, |v| ≤ ε₁b → FixedInterval.mem v (OmA.getD 2 ⟨0, 0⟩)) :
    (∀ u (j : Fin 5), FixedInterval.mem (ωBP d u j) (OmB.getD j ⟨0, 0⟩)) ∧
    (∀ u (j : Fin 3), FixedInterval.mem (ωAP d u j) (OmA.getD j ⟨0, 0⟩)) := by
  constructor
  · intro u j
    fin_cases j
    · simpa [ωBP] using h0 _ (hηb u)
    · simpa [ωBP] using h1 _ (hΛb u)
    · simpa [ωBP] using h2 _ (hε₁ u)
    · simpa [ωBP] using h3 _ (hε₂ u)
    · simpa [ωBP] using h4 _ (hε₃ u)
  · intro u j
    fin_cases j
    · simpa [ωAP] using h0' _ (hηb u)
    · simpa [ωAP] using h1' _ (hΛb u)
    · simpa [ωAP] using h2' _ (hε₁ u)

/-- The phase A perturbation box contains `[-ηb, ηb]`, `[-Λb, Λb]` and `[-ε₁b, ε₁b]`, compared with
the rounded constants. -/
@[expose] def omPOKA (Om : Array FixedInterval) (ε₁b Λb ηb : ℚ) : Bool :=
  decide ((Om.getD 0 ⟨0, 0⟩).lo ≤ -(FixedInterval.const ηb).hi ∧ (FixedInterval.const ηb).hi ≤
    (Om.getD 0 ⟨0, 0⟩).hi) &&
  decide ((Om.getD 1 ⟨0, 0⟩).lo ≤ -(FixedInterval.const Λb).hi ∧ (FixedInterval.const Λb).hi ≤
    (Om.getD 1 ⟨0, 0⟩).hi) &&
  decide ((Om.getD 2 ⟨0, 0⟩).lo ≤ -(FixedInterval.const ε₁b).hi ∧ (FixedInterval.const ε₁b).hi ≤
    (Om.getD 2 ⟨0, 0⟩).hi)

/-- The phase B perturbation box contains the phase A ranges and `[-ε₂b, ε₂b]`, `[-ε₃b, ε₃b]`. -/
@[expose] def omPOKB (Om : Array FixedInterval) (ε₁b ε₂b ε₃b Λb ηb : ℚ) : Bool :=
  omPOKA Om ε₁b Λb ηb &&
  decide ((Om.getD 3 ⟨0, 0⟩).lo ≤ -(FixedInterval.const ε₂b).hi ∧ (FixedInterval.const ε₂b).hi ≤
    (Om.getD 3 ⟨0, 0⟩).hi) &&
  decide ((Om.getD 4 ⟨0, 0⟩).lo ≤ -(FixedInterval.const ε₃b).hi ∧ (FixedInterval.const ε₃b).hi ≤
    (Om.getD 4 ⟨0, 0⟩).hi)

/-- An interval whose ends are beyond `∓m` with `b 2^60 ≤ m` contains every `v` with `|v| ≤ b`. -/
private theorem omPOK_sound_aux (I : FixedInterval) (m : ℤ) (b : ℝ) (hl : I.lo ≤ -m) (hh : m ≤ I.hi)
    (hb : b * 2 ^ 60 ≤ (m : ℝ)) :
    ∀ v : ℝ, |v| ≤ b → FixedInterval.mem v I := by
  intro v hv
  rw [abs_le] at hv
  have hl' : ((I.lo : ℤ) : ℝ) ≤ -(m : ℝ) := by exact_mod_cast hl
  have hh' : (m : ℝ) ≤ ((I.hi : ℤ) : ℝ) := by exact_mod_cast hh
  constructor
  · change ((I.lo : ℤ) : ℝ) ≤ v * 2 ^ 60
    nlinarith
  · change v * 2 ^ 60 ≤ ((I.hi : ℤ) : ℝ)
    nlinarith

/-- Soundness of `omPOKA`: the first three slots contain every number within `ηb`, `Λb` and `ε₁b`.
-/
theorem omPOKA_sound (Om : Array FixedInterval) (ε₁b Λb ηb : ℚ) (h : omPOKA Om ε₁b Λb ηb = true) :
    (∀ v : ℝ, |v| ≤ (ηb : ℝ) → FixedInterval.mem v (Om.getD 0 ⟨0, 0⟩)) ∧
    (∀ v : ℝ, |v| ≤ (Λb : ℝ) → FixedInterval.mem v (Om.getD 1 ⟨0, 0⟩)) ∧
    (∀ v : ℝ, |v| ≤ (ε₁b : ℝ) → FixedInterval.mem v (Om.getD 2 ⟨0, 0⟩)) := by
  simp only [omPOKA, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0l, h0h⟩, h1l, h1h⟩, h2l, h2h⟩ := h
  exact ⟨omPOK_sound_aux _ _ _ h0l h0h (FixedInterval.mem_const ηb).2,
      omPOK_sound_aux _ _ _ h1l h1h (FixedInterval.mem_const Λb).2,
    omPOK_sound_aux _ _ _ h2l h2h (FixedInterval.mem_const ε₁b).2⟩

/-- Soundness of `omPOKB`: the five slots contain every number within their bounds. -/
theorem omPOK_sound (Om : Array FixedInterval) (ε₁b ε₂b ε₃b Λb ηb : ℚ)
    (h : omPOKB Om ε₁b ε₂b ε₃b Λb ηb = true) :
    (∀ v : ℝ, |v| ≤ (ηb : ℝ) → FixedInterval.mem v (Om.getD 0 ⟨0, 0⟩)) ∧
    (∀ v : ℝ, |v| ≤ (Λb : ℝ) → FixedInterval.mem v (Om.getD 1 ⟨0, 0⟩)) ∧
    (∀ v : ℝ, |v| ≤ (ε₁b : ℝ) → FixedInterval.mem v (Om.getD 2 ⟨0, 0⟩)) ∧
    (∀ v : ℝ, |v| ≤ (ε₂b : ℝ) → FixedInterval.mem v (Om.getD 3 ⟨0, 0⟩)) ∧
    (∀ v : ℝ, |v| ≤ (ε₃b : ℝ) → FixedInterval.mem v (Om.getD 4 ⟨0, 0⟩)) := by
  simp only [omPOKB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hA, h3l, h3h⟩, h4l, h4h⟩ := h
  obtain ⟨h0, h1, h2⟩ := omPOKA_sound Om ε₁b Λb ηb hA
  exact ⟨h0, h1, h2, omPOK_sound_aux _ _ _ h3l h3h (FixedInterval.mem_const ε₂b).2,
      omPOK_sound_aux _ _ _ h4l h4h (FixedInterval.mem_const ε₃b).2⟩

/-- The analytic bound for a dressed run on `[0, 1/2]` when `6 Λb + ηb ≤ 0.002`: `s_v > 1/2` and
`0 ≤ r(1/2) ≤ 0.075`. -/
theorem preRunP_half {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (d : Dressing) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (Λb ηb : ℝ) (hΛb : ∀ s, |d.Λ s| ≤ Λb) (hηb : ∀ s, |d.ηadd s| ≤ ηb) (hsum : Λb * 6 + ηb ≤ 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    (1 / 2 : ℝ) < R.sv ∧ 0 ≤ (R.x (1 / 2)).V / (R.x (1 / 2)).Θ ∧
    (R.x (1 / 2)).V / (R.x (1 / 2)).Θ ≤ 0.075 := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  obtain ⟨hsv1, -, hΘv, -, -, hσ, hCv0, -⟩ := stretch_bound_run_aux ⟨hB, hΘ₀⟩ d hd heps hΛ hη R
  have hhalf : (1 / 2 : ℝ) < R.sv := by linarith
  refine ⟨hhalf, ?_⟩
  obtain ⟨Y, -, hY⟩ :=
    flatOverTilt_endState_continuous ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d hd
    (R.x R.sv) hB.ψ₀_pos (by linarith [hB.ψ₀_le]) hCv0 hσ
  obtain ⟨y, hy, -⟩ := hY 1 one_pos
  obtain ⟨-, -, Cfun, hC1, hCb, -, hCeq, -⟩ :=
    stretch_bound ψ₀ c₀ Θ₀ w ⟨hB, hΘ₀⟩ d hd heps hΛ hη R 1 ⟨one_pos, by unfold rbD2; norm_num⟩ y hy
  obtain ⟨hd', hbox', -⟩ := fold_mem_box d hd 0.0015 Λb ηb 6 0.002 heps hΛb hηb Cfun hC1 hCb hsum
  obtain ⟨R', hx, hsv⟩ := (fold_trajectories ψ₀ c₀ Θ₀ w d Cfun).1 R hCeq
  have h := flat_E1c_r_half_dressed ψ₀ c₀ Θ₀ w hB hΘ₀ (d.fold Cfun) hbox' R'
      (by rw [hsv]; exact hhalf.le)
  rw [hx] at h
  exact h

/-- For a dressed run, `C tan ψ₀ / ψ₀ < 1` at every time of `[1, s₁]` before the crossing puts the
crossing after `s₁`. -/
theorem svP_gt_of_subcritical {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (d : Dressing) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) {s₁ : ℝ}
    (h : ∀ s ∈ Icc 1 s₁, s ≤ R.sv → (R.x s).C * (tan ψ₀ / ψ₀) < 1) : s₁ < R.sv := by
  by_contra hle
  have hle' : R.sv ≤ s₁ := le_of_not_gt hle
  obtain ⟨hB, hΘ₀⟩ := hbox
  have h1 := (stretch_bound_run_aux ⟨hB, hΘ₀⟩ d hd heps hΛ hη R).1
  have hc := R.crossing
  rw [overTilt_coast h1.le] at hc
  have := h R.sv ⟨h1.le, hle'⟩ le_rfl
  rw [← mul_div_assoc] at this
  linarith

/-- For a dressed run, `C(s₂) ≥ 1` (whenever `s₂` precedes the crossing) puts the crossing at or
before `s₂ ≥ 1`. -/
theorem svP_le_of_one_le_C {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (d : Dressing)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) {s₂ : ℝ} (hs₂ : 1 ≤ s₂)
    (h : s₂ < R.sv → 1 ≤ (R.x s₂).C) : R.sv ≤ s₂ := by
  obtain ⟨hB, -⟩ := hbox
  by_contra hlt
  have hlt' : s₂ < R.sv := lt_of_not_ge hlt
  have hb := R.before s₂ ⟨by linarith, hlt'⟩
  rw [overTilt_coast hs₂, mul_div_assoc] at hb
  obtain ⟨-, hT, -⟩ := ReducedSystem.flat_E1g_smallD_tau_aux hB.ψ₀_pos hB.ψ₀_le
  have hC := h hlt'
  have : (1 : ℝ) ≤ (R.x s₂).C * (tan ψ₀ / ψ₀) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (R.x s₂).C * (tan ψ₀ / ψ₀) := mul_le_mul hC hT zero_le_one (by linarith)
  linarith

/-- An energy bound on the coast of a dressed run: for `s ∈ [1, s_v]`,
`Φ(s)² - Φ(1)² ≤ 2 (1 + ε₁b) ((C(s) - C(1)) + (Λb + ηb)(s - 1))`. -/
theorem coast_energy_bound {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (d : Dressing) (hd : d.IsC1)
    (ε₁b Λb ηb : ℝ) (hε₁ : ∀ s, |d.ε₁ s| ≤ ε₁b) (hΛb : ∀ s, |d.Λ s| ≤ Λb)
    (hηb : ∀ s, |d.ηadd s| ≤ ηb)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    ∀ s ∈ Icc 1 R.sv, (R.x s).Φ ^ 2 - (R.x 1).Φ ^ 2 ≤
      2 * (1 + ε₁b) * (((R.x s).C - (R.x 1).C) + (Λb + ηb) * (s - 1)) := by
  obtain ⟨hCc, hΦc, -, hCd, hΦd, -, -, -, -, -, -, hbd, -, hsv1, -, -⟩ :=
    preRunP_components hbox d hd heps hΛ hη R
  have hψ := hbox.1.ψ₀_pos
  have hψ' := hbox.1.ψ₀_le
  have hq0 : 0 ≤ sin ψ₀ / ψ₀ :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hψ.le (by linarith [Real.pi_gt_three])) hψ.le
  have hq1 : sin ψ₀ / ψ₀ ≤ 1 := (div_le_one hψ).2 (Real.sin_le hψ.le)
  have hk0 : 0 ≤ 1 + ε₁b := by linarith [(abs_nonneg _).trans (hε₁ 0)]
  have hsub : Icc 1 R.sv ⊆ Icc 0 R.sv := Icc_subset_Icc (by norm_num) le_rfl
  have hsub' : Ioo 1 R.sv ⊆ Ioo 0 R.sv := Ioo_subset_Ioo (by norm_num) le_rfl
  have hanti : AntitoneOn (fun t ↦
      (R.x t).Φ * (R.x t).Φ - 2 * (1 + ε₁b) * ((R.x t).C + (Λb + ηb) * t))
      (Icc 1 R.sv) := by
    have hder : ∀ t ∈ Ioo 1 R.sv,
        HasDerivAt (fun t ↦ (R.x t).Φ * (R.x t).Φ - 2 * (1 + ε₁b) * ((R.x t).C + (Λb + ηb) * t))
          ((1 + d.ε₁ t) * (sin (ψ₀ * flatStep t) / ψ₀) * (R.x t).Φ
            + (R.x t).Φ * ((1 + d.ε₁ t) * (sin (ψ₀ * flatStep t) / ψ₀))
            - 2 * (1 + ε₁b) * (((R.x t).Φ + d.η t (R.x t).C) + (Λb + ηb) * 1)) t := by
      intro t ht
      exact ((hΦd t (hsub' ht)).fun_mul (hΦd t (hsub' ht))).fun_sub
        (((hCd t (hsub' ht)).fun_add ((hasDerivAt_id' t).const_mul (Λb + ηb))).const_mul
          (2 * (1 + ε₁b)))
    apply antitoneOn_of_deriv_nonpos (convex_Icc 1 R.sv)
    · exact ((hΦc.mono hsub).mul (hΦc.mono hsub)).sub
        (continuousOn_const.mul ((hCc.mono hsub).add (continuousOn_const.mul continuousOn_id)))
    · rw [interior_Icc]
      intro t ht
      exact (hder t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hder t ht).deriv, BoussinesqBlowup.ReducedSystem.flatStep_of_one_le t ht.1.le, mul_one]
      obtain ⟨hCabs, hΦ0, -⟩ := hbd t (Ioo_subset_Icc_self (hsub' ht))
      have hε := abs_le.1 (hε₁ t)
      have h1 : (1 + d.ε₁ t) * (sin ψ₀ / ψ₀) ≤ 1 + ε₁b := by
        nlinarith [mul_nonneg hk0 (sub_nonneg.2 hq1), mul_nonneg hq0 (sub_nonneg.2 hε.2)]
      have hΛC : |d.Λ t * (R.x t).C| ≤ Λb := by
        rw [abs_mul]
        calc |d.Λ t| * |(R.x t).C| ≤ Λb * 1 :=
              mul_le_mul (hΛb t) hCabs (abs_nonneg _) ((abs_nonneg _).trans (hΛb t))
          _ = Λb := mul_one _
      have hη' : -(Λb + ηb) ≤ d.η t (R.x t).C := by
        unfold Dressing.η
        linarith [(abs_le.1 hΛC).1, (abs_le.1 (hηb t)).1]
      have h2 : (1 + d.ε₁ t) * (sin ψ₀ / ψ₀) * (R.x t).Φ ≤ (1 + ε₁b) * (R.x t).Φ :=
        mul_le_mul_of_nonneg_right h1 hΦ0
      nlinarith [mul_nonneg hk0 (by linarith [hη'] : 0 ≤ d.η t (R.x t).C + (Λb + ηb))]
  intro s hs
  have h1 : (1 : ℝ) ∈ Icc 1 R.sv := ⟨le_rfl, hsv1.le⟩
  have h := hanti h1 hs hs.1
  simp only at h
  nlinarith [h]

/-- The start check of the dressed phases: phase B starts in a box containing phase A's walls at
`1/2` and `[0, 0.075]` for `r`. -/
@[expose] def initBPOK (A : List PieceCert) (initB : Array FixedInterval) : Bool :=
  let half : ℤ := ONE / 2
  decide (initB.size = 3) &&
  (match infLo A 0 half half, supHi A 0 half half, infLo A 1 half half, supHi A 1 half half with
   | some lC, some hC, some lΦ, some hΦ =>
     decide ((initB.getD 0 ⟨0,0⟩).lo ≤ lC ∧ hC ≤ (initB.getD 0 ⟨0,0⟩).hi ∧
             (initB.getD 1 ⟨0,0⟩).lo ≤ lΦ ∧ hΦ ≤ (initB.getD 1 ⟨0,0⟩).hi ∧
             (initB.getD 2 ⟨0,0⟩).lo ≤ 0 ∧ (FixedInterval.const 0.075).hi ≤ (initB.getD 2 ⟨0,0⟩).hi)
   | _, _, _, _ => false)

/-- The dressed crossing reading: the phases start at `0` and `1/2` and cover up to `sHi`,
`1 ≤ sLo ≤ sHi`, the upper wall of `C` times `Thi` stays below `1` on `[1, sLo]` and the lower wall
of `C` reaches `1` at `sHi`. -/
@[expose] def preRowsPOK (A B : List PieceCert) (sLo sHi Thi : ℤ) : Bool :=
  let half : ℤ := ONE / 2
  headIs A 0 && covers A 0 half && headIs B half && covers B half sHi &&
    decide (ONE ≤ sLo ∧ sLo ≤ sHi) &&
  (match supHi B 0 ONE sLo, infLo B 0 sHi sHi with
   | some hC, some lC => decide (hC * Thi < ONE * ONE) && decide (ONE * ONE ≤ lC * ONE)
   | _, _ => false)

/-- Phase B starts inside `initB`: if `initBPOK A initB` holds, phase A covers `[0, 1/2]` and its
tube contains the run at `1/2`, and `0 ≤ r(1/2) ≤ 0.075`, then the phase B state at `1/2` lies in
`initB`. -/
private theorem initB_mem_of_tube {ψ₀ c₀ Θ₀ w : ℝ} {d : Dressing}
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) (A : List PieceCert)
    (initB : Array FixedInterval) (hinitB : initBPOK A initB = true)
    (hAcov : covers A 0 (ONE / 2) = true) (hInA : InTube 2 A (xAP R) (1 / 2))
    (hr0 : 0 ≤ (R.x (1 / 2)).V / (R.x (1 / 2)).Θ)
    (hr01 : (R.x (1 / 2)).V / (R.x (1 / 2)).Θ ≤ 0.075) :
    ∀ i : Fin 3, FixedInterval.mem (xBP R i (1 / 2)) (initB.getD i.val ⟨0, 0⟩) := by
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hhalf : ((ONE / 2 : ℤ) : ℝ) = 1 / 2 * 2 ^ 60 := by norm_num [ONE]
  have hc8 := pre_rows_of_cert_const_aux 0.075
  have hq8 : ((0.075 : ℚ) : ℝ) = (0.075 : ℝ) := by norm_num
  rw [hq8] at hc8
  have hinitB' := hinitB
  simp only [initBPOK, Bool.and_eq_true, decide_eq_true_eq] at hinitB'
  obtain ⟨-, hmatchB⟩ := hinitB'
  split at hmatchB
  swap
  · exact absurd hmatchB Bool.false_ne_true
  rename_i lC0 hC0 lΦ0 hΦ0 f1 f2 f3 f4
  simp only [decide_eq_true_eq] at hmatchB
  obtain ⟨hiC1, hiC2, hiΦ1, hiΦ2, hir1, hir2⟩ := hmatchB
  have hmemHalf : FixedInterval.mem (1 / 2 : ℝ) ⟨ONE / 2, ONE / 2⟩ := by
    change ((ONE / 2 : ℤ) : ℝ) ≤ 1 / 2 * 2 ^ 60 ∧ 1 / 2 * 2 ^ 60 ≤ ((ONE / 2 : ℤ) : ℝ)
    rw [hhalf]; exact ⟨le_rfl, le_rfl⟩
  have h0half : (0 : ℤ) ≤ ONE / 2 := by norm_num [ONE]
  have hAcov' : covers A (ONE / 2) (ONE / 2) = true :=
    pre_rows_of_cert_covers_mono_aux h0half le_rfl hAcov
  obtain ⟨hsomeA, hsupA0, hinfA0⟩ :=
    supHi_infLo_sound A 0 (ONE / 2) (ONE / 2) hAcov' (1 / 2) hmemHalf
  obtain ⟨-, hsupA1, hinfA1⟩ := supHi_infLo_sound A 1 (ONE / 2) (ONE / 2) hAcov' (1 / 2) hmemHalf
  have hbC : tubeLo A 0 (1 / 2) ≤ (R.x (1 / 2)).C ∧ (R.x (1 / 2)).C ≤ tubeHi A 0 (1 / 2) :=
    tube_bounds_of_InTube A (xAP R) (1 / 2) hInA hsomeA 0
  have hbΦ : tubeLo A 1 (1 / 2) ≤ (R.x (1 / 2)).Φ ∧ (R.x (1 / 2)).Φ ≤ tubeHi A 1 (1 / 2) :=
    tube_bounds_of_InTube A (xAP R) (1 / 2) hInA hsomeA 1
  intro i
  fin_cases i
  · change (((initB.getD 0 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (R.x (1 / 2)).C * 2 ^ 60 ∧
      (R.x (1 / 2)).C * 2 ^ 60 ≤ (((initB.getD 0 ⟨0, 0⟩).hi : ℤ) : ℝ)
    have h1 := (div_le_iff₀ h2pos).1 (hinfA0 lC0 f1)
    have h2 := (le_div_iff₀ h2pos).1 (hsupA0 hC0 f2)
    have h3 : (((initB.getD 0 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (lC0 : ℝ) := by exact_mod_cast hiC1
    have h4 : (hC0 : ℝ) ≤ (((initB.getD 0 ⟨0, 0⟩).hi : ℤ) : ℝ) := by exact_mod_cast hiC2
    have m1 := mul_le_mul_of_nonneg_right hbC.1 h2pos.le
    have m2 := mul_le_mul_of_nonneg_right hbC.2 h2pos.le
    exact ⟨(h3.trans h1).trans m1, (m2.trans h2).trans h4⟩
  · change (((initB.getD 1 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (R.x (1 / 2)).Φ * 2 ^ 60 ∧
      (R.x (1 / 2)).Φ * 2 ^ 60 ≤ (((initB.getD 1 ⟨0, 0⟩).hi : ℤ) : ℝ)
    have h1 := (div_le_iff₀ h2pos).1 (hinfA1 lΦ0 f3)
    have h2 := (le_div_iff₀ h2pos).1 (hsupA1 hΦ0 f4)
    have h3 : (((initB.getD 1 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (lΦ0 : ℝ) := by exact_mod_cast hiΦ1
    have h4 : (hΦ0 : ℝ) ≤ (((initB.getD 1 ⟨0, 0⟩).hi : ℤ) : ℝ) := by exact_mod_cast hiΦ2
    have m1 := mul_le_mul_of_nonneg_right hbΦ.1 h2pos.le
    have m2 := mul_le_mul_of_nonneg_right hbΦ.2 h2pos.le
    exact ⟨(h3.trans h1).trans m1, (m2.trans h2).trans h4⟩
  · change (((initB.getD 2 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (R.x (1 / 2)).V / (R.x (1 / 2)).Θ * 2 ^ 60 ∧
      (R.x (1 / 2)).V / (R.x (1 / 2)).Θ * 2 ^ 60 ≤ (((initB.getD 2 ⟨0, 0⟩).hi : ℤ) : ℝ)
    have h3 : (((initB.getD 2 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := by exact_mod_cast hir1
    have h4 : (((FixedInterval.const 0.075).hi : ℤ) : ℝ) ≤
        (((initB.getD 2 ⟨0, 0⟩).hi : ℤ) : ℝ) := by
      exact_mod_cast hir2
    have m1 : 0 ≤ (R.x (1 / 2)).V / (R.x (1 / 2)).Θ * 2 ^ 60 := mul_nonneg hr0 h2pos.le
    have m2 := mul_le_mul_of_nonneg_right hr01 h2pos.le
    push_cast at h3
    exact ⟨h3.trans m1, (m2.trans hc8.2).trans h4⟩

/-- The energy bound at the crossing: from the coast energy bound at `s_v`, the phase B tube at
`s = 1` read off by `supHi B 1 ONE ONE` and `infLo B 0 ONE ONE`, `Φ(1) ≥ 0`,
`C(s_v) = ψ₀ / tan ψ₀` and `s_v ≤ sHi`, `Φ(s_v)²` is at most `Φ(1)²` plus the energy gain. -/
private theorem energy_at_sv {ψ₀ c₀ Θ₀ w : ℝ} {d : Dressing}
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) (B : List PieceCert)
    {sHi hΦ1 lC1 : ℤ} {ε₁b Λb ηb : ℝ}
    (hE : (R.x R.sv).Φ ^ 2 - (R.x 1).Φ ^ 2 ≤
      2 * (1 + ε₁b) * (((R.x R.sv).C - (R.x 1).C) + (Λb + ηb) * (R.sv - 1)))
    (hε₁0 : 0 ≤ ε₁b) (hΛ0 : 0 ≤ Λb) (hη0 : 0 ≤ ηb)
    (hIn1 : InTube 3 B (xBP R) 1) (hcov4 : covers B ONE ONE = true)
    (hhΦ1 : supHi B 1 ONE ONE = some hΦ1) (hlC1 : infLo B 0 ONE ONE = some lC1)
    (hΦ1nn : 0 ≤ (R.x 1).Φ) (hCsv : (R.x R.sv).C = ψ₀ / tan ψ₀)
    (hhi' : R.sv ≤ (sHi : ℝ) / 2 ^ 60) :
    (R.x R.sv).Φ ^ 2 ≤ ((hΦ1 : ℝ) / 2 ^ 60) ^ 2 +
      2 * (1 + ε₁b) * ((ψ₀ / tan ψ₀ - (lC1 : ℝ) / 2 ^ 60) + (Λb + ηb) *
        ((sHi : ℝ) / 2 ^ 60 - 1)) := by
  have hONE : ((ONE : ℤ) : ℝ) = 2 ^ 60 := ONE_eq
  have hmem1 : FixedInterval.mem (1 : ℝ) ⟨ONE, ONE⟩ := by
    change ((ONE : ℤ) : ℝ) ≤ 1 * 2 ^ 60 ∧ 1 * 2 ^ 60 ≤ ((ONE : ℤ) : ℝ)
    rw [hONE, one_mul]; exact ⟨le_rfl, le_rfl⟩
  obtain ⟨hsome4, hsup4, -⟩ := supHi_infLo_sound B 1 ONE ONE hcov4 1 hmem1
  obtain ⟨-, -, hinf4⟩ := supHi_infLo_sound B 0 ONE ONE hcov4 1 hmem1
  have hbΦ1 : tubeLo B 1 1 ≤ (R.x 1).Φ ∧ (R.x 1).Φ ≤ tubeHi B 1 1 :=
    tube_bounds_of_InTube B (xBP R) 1 hIn1 hsome4 1
  have hbC1 : tubeLo B 0 1 ≤ (R.x 1).C ∧ (R.x 1).C ≤ tubeHi B 0 1 :=
    tube_bounds_of_InTube B (xBP R) 1 hIn1 hsome4 0
  have hΦat1 : (R.x 1).Φ ≤ (hΦ1 : ℝ) / 2 ^ 60 := hbΦ1.2.trans (hsup4 hΦ1 hhΦ1)
  have hCat1 : (lC1 : ℝ) / 2 ^ 60 ≤ (R.x 1).C := (hinf4 lC1 hlC1).trans hbC1.1
  have hΦ1sq : (R.x 1).Φ ^ 2 ≤ ((hΦ1 : ℝ) / 2 ^ 60) ^ 2 := pow_le_pow_left₀ hΦ1nn hΦat1 2
  rw [hCsv] at hE
  have hk : 0 ≤ 2 * (1 + (ε₁b : ℝ)) := by linarith
  have hmono : (ψ₀ / tan ψ₀ - (R.x 1).C) + ((Λb : ℝ) + (ηb : ℝ)) * (R.sv - 1) ≤
      (ψ₀ / tan ψ₀ - (lC1 : ℝ) / 2 ^ 60) + ((Λb : ℝ) + (ηb : ℝ)) * ((sHi : ℝ) / 2 ^ 60 - 1) := by
    have := mul_le_mul_of_nonneg_left (show R.sv - 1 ≤ (sHi : ℝ) / 2 ^ 60 - 1 by linarith)
        (add_nonneg hΛ0 hη0)
    linarith
  have := mul_le_mul_of_nonneg_left hmono hk
  linarith

/-- The crossing time from the phase B tube: if the tube covers `[1/2, sHi]`, the upper wall of `C`
times `Thi` stays below `1` on `[1, sLo]` and the lower wall of `C` reaches `1` at `sHi`, then
`sLo < s_v ≤ sHi`. -/
private theorem sv_mem_of_tube {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (d : Dressing)
    (hd : d.IsC1) (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) (B : List PieceCert) {sLo sHi hC lC : ℤ}
    (hTubeB : ∀ s ∈ Icc (1 / 2 : ℝ) R.sv, InTube 3 B (xBP R) s)
    (hBcov : covers B (ONE / 2) sHi = true) (hONEsLo : ONE ≤ sLo) (hsLosHi : sLo ≤ sHi)
    (e1 : supHi B 0 ONE sLo = some hC) (e2 : infLo B 0 sHi sHi = some lC)
    (hsub : hC * ThiM < ONE * ONE) (hsup : ONE * ONE ≤ lC * ONE) :
    (sLo : ℝ) / 2 ^ 60 < R.sv ∧ R.sv ≤ (sHi : ℝ) / 2 ^ 60 := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have hψ := hIB.ψ₀_pos
  have hψ1 := hIB.ψ₀_le
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hhalf : ((ONE / 2 : ℤ) : ℝ) = 1 / 2 * 2 ^ 60 := by norm_num [ONE]
  have hONE : ((ONE : ℤ) : ℝ) = 2 ^ 60 := ONE_eq
  have hψsq : ψ₀ ^ 2 ≤ 1 / 10000 :=
    calc ψ₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hψ.le hψ1 2
      _ = 1 / 10000 := by norm_num
  have hsubR : (hC : ℝ) * (ThiM : ℝ) < 2 ^ 60 * 2 ^ 60 := by
    have h := (Int.cast_lt (R := ℝ)).2 hsub
    push_cast at h; rw [hONE] at h; exact h
  have hsupR : (2 : ℝ) ^ 60 * 2 ^ 60 ≤ (lC : ℝ) * 2 ^ 60 := by
    have h := (Int.cast_le (R := ℝ)).2 hsup
    push_cast at h; rw [hONE] at h; exact h
  have hONEsLoR : (2 : ℝ) ^ 60 ≤ (sLo : ℝ) := by rw [← hONE]; exact_mod_cast hONEsLo
  have hsLosHiR : (sLo : ℝ) ≤ (sHi : ℝ) := by exact_mod_cast hsLosHi
  have hcT := pre_rows_of_cert_const_aux (1 + 1 / 30000 + 14 / 10000000000)
  have hqT : ((1 + 1 / 30000 + 14 / 10000000000 : ℚ) : ℝ) =
      (1 + 1 / 30000 + 14 / 10000000000 : ℝ) := by
    norm_num
  rw [hqT] at hcT
  have hThi_ge : (1 : ℝ) + 1 / 30000 + 14 / 10000000000 ≤ (ThiM : ℝ) / 2 ^ 60 := by
    rw [le_div_iff₀ h2pos]; unfold ThiM; exact hcT.2
  have hT : tan ψ₀ / ψ₀ ≤ (ThiM : ℝ) / 2 ^ 60 := by
    have ht := (tan_ratio_bounds hψ hψ1).2
    have h4 : ψ₀ ^ 4 ≤ 1 / 100000000 := by
      have := mul_le_mul hψsq hψsq (sq_nonneg ψ₀) (by norm_num)
      rw [show ψ₀ ^ 4 = ψ₀ ^ 2 * ψ₀ ^ 2 by ring]; linarith only [this]
    linarith only [ht, h4, hψsq, hThi_ge]
  have hThi_pos : 0 < (ThiM : ℝ) / 2 ^ 60 := by linarith only [hThi_ge]
  have hTpos : 0 < tan ψ₀ / ψ₀ := by
    obtain ⟨-, hT1, -⟩ := ReducedSystem.flat_E1g_smallD_tau_aux hψ hψ1
    linarith
  have hhalfONE : ONE / 2 ≤ ONE := by norm_num [ONE]
  have hcov1 : covers B ONE sLo = true := pre_rows_of_cert_covers_mono_aux hhalfONE hsLosHi hBcov
  have hcov2 : covers B sHi sHi = true :=
    pre_rows_of_cert_covers_mono_aux (hhalfONE.trans (hONEsLo.trans hsLosHi)) le_rfl hBcov
  have hmemB : ∀ s : ℝ, 1 / 2 ≤ s → s ≤ (sHi : ℝ) / 2 ^ 60 →
      FixedInterval.mem s ⟨ONE / 2, sHi⟩ := by
    intro s h1 h2
    change ((ONE / 2 : ℤ) : ℝ) ≤ s * 2 ^ 60 ∧ s * 2 ^ 60 ≤ ((sHi : ℤ) : ℝ)
    rw [hhalf]
    exact ⟨mul_le_mul_of_nonneg_right h1 h2pos.le, (le_div_iff₀ h2pos).1 h2⟩
  have h1sLo : (1 : ℝ) ≤ (sLo : ℝ) / 2 ^ 60 := by rw [le_div_iff₀ h2pos, one_mul]; exact hONEsLoR
  have hsLosHi' : (sLo : ℝ) / 2 ^ 60 ≤ (sHi : ℝ) / 2 ^ 60 :=
    (div_le_div_iff_of_pos_right h2pos).2 hsLosHiR
  have hlo' : (sLo : ℝ) / 2 ^ 60 < R.sv := by
    refine svP_gt_of_subcritical ⟨hIB, hΘ₀⟩ d hd heps hΛ hη R (fun s hs hsv ↦ ?_)
    have h12 : (1 / 2 : ℝ) ≤ s := by linarith only [hs.1]
    have hsE : s ≤ (sHi : ℝ) / 2 ^ 60 := hs.2.trans hsLosHi'
    obtain ⟨hsome, -, -⟩ := supHi_infLo_sound B 0 (ONE / 2) sHi hBcov s (hmemB s h12 hsE)
    have hbC : tubeLo B 0 s ≤ (R.x s).C ∧ (R.x s).C ≤ tubeHi B 0 s :=
      tube_bounds_of_InTube B (xBP R) s (hTubeB s ⟨h12, hsv⟩) hsome 0
    have hmem : FixedInterval.mem s ⟨ONE, sLo⟩ := by
      change ((ONE : ℤ) : ℝ) ≤ s * 2 ^ 60 ∧ s * 2 ^ 60 ≤ ((sLo : ℤ) : ℝ)
      rw [hONE]
      exact ⟨by have := mul_le_mul_of_nonneg_right hs.1 h2pos.le; linarith only [this],
        (le_div_iff₀ h2pos).1 hs.2⟩
    obtain ⟨-, hsup', -⟩ := supHi_infLo_sound B 0 ONE sLo hcov1 s hmem
    have h1 := hsup' hC e1
    by_cases hCnn : 0 ≤ (R.x s).C
    · calc (R.x s).C * (tan ψ₀ / ψ₀) ≤ (R.x s).C * ((ThiM : ℝ) / 2 ^ 60) :=
            mul_le_mul_of_nonneg_left hT hCnn
        _ ≤ tubeHi B 0 s * ((ThiM : ℝ) / 2 ^ 60) := mul_le_mul_of_nonneg_right hbC.2 hThi_pos.le
        _ ≤ (hC : ℝ) / 2 ^ 60 * ((ThiM : ℝ) / 2 ^ 60) := mul_le_mul_of_nonneg_right h1 hThi_pos.le
        _ = (hC : ℝ) * (ThiM : ℝ) / (2 ^ 60 * 2 ^ 60) := by ring
        _ < 1 := by rw [div_lt_one (by positivity)]; exact hsubR
    · have : (R.x s).C * (tan ψ₀ / ψ₀) ≤
          0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hCnn) hTpos.le
      linarith
  have hhi' : R.sv ≤ (sHi : ℝ) / 2 ^ 60 := by
    have h12 : (1 / 2 : ℝ) ≤ (sHi : ℝ) / 2 ^ 60 := by linarith only [h1sLo, hsLosHi']
    refine svP_le_of_one_le_C ⟨hIB, hΘ₀⟩ d R (h1sLo.trans hsLosHi') (fun hlt ↦ ?_)
    obtain ⟨hsome, -, hinf'⟩ := supHi_infLo_sound B 0 sHi sHi hcov2 _ (FixedInterval.mem_exact sHi)
    have hbC : tubeLo B 0 ((sHi : ℝ) / 2 ^ 60) ≤ (R.x ((sHi : ℝ) / 2 ^ 60)).C ∧
        (R.x ((sHi : ℝ) / 2 ^ 60)).C ≤ tubeHi B 0 ((sHi : ℝ) / 2 ^ 60) :=
      tube_bounds_of_InTube B (xBP R) _ (hTubeB _ ⟨h12, hlt.le⟩) hsome 0
    have h1 := hinf' lC e2
    have h2 : (1 : ℝ) ≤ (lC : ℝ) / 2 ^ 60 := by
      rw [le_div_iff₀ h2pos, one_mul]; exact le_of_mul_le_mul_right hsupR h2pos
    exact (h2.trans h1).trans hbC.1
  exact ⟨hlo', hhi'⟩

/-- The crossing state of a dressed run from checked dressed tubes. With perturbation boxes that
contain the bounds `ε₁b, ε₂b, ε₃b, Λb, ηb` (small enough), checked chains and pieces for both
phases, `initBPOK` and `preRowsPOK`, every dressed run from the sub-box has `s_v ∈ [sLo, sHi]`,
`C(s_v) = ψ₀ / tan ψ₀`, `Φ(s_v)` and `r(s_v)` within the bounds read off phase B, `r ≤ hr6` on
`[1/2, s_v]`, positive `Θ` and `V`, `|η| ≤ Λb + ηb` at the crossing, and an energy bound on
`Φ(s_v)²`. -/
theorem preP_tight_of_cert (tab : List HCell) (hs : TableSound tab) (A B : List PieceCert)
    (P OmA OmB : Array FixedInterval)
    (initA initB : Array FixedInterval) (Clo Chi0 sLo sHi : ℤ) (ε₁b ε₂b ε₃b Λb ηb : ℚ)
    (hP : P = #[⟨0, (FixedInterval.const (1 / 10000)).hi⟩])
    (hinitA : initA = #[⟨Clo, Chi0⟩, ⟨0, 0⟩])
    (hOmA : omPOKA OmA ε₁b Λb ηb = true) (hOmB : omPOKB OmB ε₁b ε₂b ε₃b Λb ηb = true)
    (hA : chainOK (preFieldAP tab).toFieldData initA A = true)
    (hApcs : ∀ pc ∈ A, pCheckPiece (preFieldAP tab) OmA P pc = true)
    (hB : chainOK (preFieldBP tab).toFieldData initB B = true)
    (hBpcs : ∀ pc ∈ B, pCheckPiece (preFieldBP tab) OmB P pc = true)
    (hinitB : initBPOK A initB = true)
    (hrows : preRowsPOK A B sLo sHi ThiM = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (hsb : (Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ (Chi0 : ℝ) / 2 ^ 60)
    (d : Dressing) (hd : d.IsC1)
    (hε₁ : ∀ s, |d.ε₁ s| ≤ (ε₁b : ℝ)) (hε₂ : ∀ s, |d.ε₂ s| ≤ (ε₂b : ℝ))
    (hε₃ : ∀ s, |d.ε₃ s| ≤ (ε₃b : ℝ))
    (hΛb : ∀ s, |d.Λ s| ≤ (Λb : ℝ)) (hηb : ∀ s, |d.ηadd s| ≤ (ηb : ℝ))
    (hm : (ε₁b : ℝ) ≤ 0.0015 ∧ (ε₂b : ℝ) ≤ 0.0015 ∧ (ε₃b : ℝ) ≤ 0.0015 ∧ (Λb : ℝ) ≤ 0.00032 ∧
      (ηb : ℝ) ≤ 0.002 ∧
      (Λb : ℝ) * 6 + (ηb : ℝ) ≤ 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d)
    (lΦ hΦ lr hr hr6 hΦ1 lC1 : ℤ) (hlΦ : infLo B 1 sLo sHi = some lΦ)
    (hhΦ : supHi B 1 sLo sHi = some hΦ)
    (hlr : infLo B 2 sLo sHi = some lr) (hhr : supHi B 2 sLo sHi = some hr)
    (hhr6 : supHi B 2 (ONE / 2) sHi = some hr6)
    (hhΦ1 : supHi B 1 ONE ONE = some hΦ1) (hlC1 : infLo B 0 ONE ONE = some lC1) :
    (sLo : ℝ) / 2 ^ 60 ≤ R.sv ∧ R.sv ≤ (sHi : ℝ) / 2 ^ 60 ∧ 1 < R.sv ∧
    (R.x R.sv).C = ψ₀ / tan ψ₀ ∧
    (lΦ : ℝ) / 2 ^ 60 ≤ (R.x R.sv).Φ ∧ (R.x R.sv).Φ ≤ (hΦ : ℝ) / 2 ^ 60 ∧
    (lr : ℝ) / 2 ^ 60 ≤ (R.x R.sv).V / (R.x R.sv).Θ ∧ (R.x R.sv).V / (R.x R.sv).Θ ≤
      (hr : ℝ) / 2 ^ 60 ∧
    (∀ s ∈ Icc (1 / 2 : ℝ) R.sv, (R.x s).V / (R.x s).Θ ≤ (hr6 : ℝ) / 2 ^ 60) ∧
    0 < (R.x R.sv).Θ ∧ 0 < (R.x R.sv).V ∧
    |d.η R.sv (R.x R.sv).C| ≤ (Λb : ℝ) + (ηb : ℝ) ∧
    (R.x R.sv).Φ ^ 2 ≤ ((hΦ1 : ℝ) / 2 ^ 60) ^ 2 +
      2 * (1 + (ε₁b : ℝ)) * ((ψ₀ / tan ψ₀ - (lC1 : ℝ) / 2 ^ 60) + ((Λb : ℝ) + (ηb : ℝ)) *
        ((sHi : ℝ) / 2 ^ 60 - 1)) := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have hψ := hIB.ψ₀_pos
  have hψ1 := hIB.ψ₀_le
  obtain ⟨_, -⟩ := hIB.c₀_mem
  subst hP hinitA
  obtain ⟨hm1, hm2, hm3, hmΛ, hmη, hm6⟩ := hm
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨(hε₁ s).trans hm1, (hε₂ s).trans hm2, (hε₃ s).trans hm3⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := fun s ↦ (hΛb s).trans hmΛ
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hηb s).trans hmη
  have hΛ0 : (0 : ℝ) ≤ Λb := le_trans (abs_nonneg _) (hΛb 0)
  have hη0 : (0 : ℝ) ≤ ηb := le_trans (abs_nonneg _) (hηb 0)
  have hε₁0 : (0 : ℝ) ≤ ε₁b := le_trans (abs_nonneg _) (hε₁ 0)
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hhalf : ((ONE / 2 : ℤ) : ℝ) = 1 / 2 * 2 ^ 60 := by norm_num [ONE]
  have hONE : ((ONE : ℤ) : ℝ) = 2 ^ 60 := ONE_eq
  have hrows' := hrows
  simp only [preRowsPOK, Bool.and_eq_true, decide_eq_true_eq] at hrows'
  obtain ⟨⟨⟨⟨⟨hAhead, hAcov⟩, hBhead⟩, hBcov⟩, hONEsLo, hsLosHi⟩, hmatch⟩ := hrows'
  split at hmatch
  swap
  · exact absurd hmatch Bool.false_ne_true
  rename_i hC lC e1 e2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
  obtain ⟨hsub, hsup⟩ := hmatch
  have hc9 := pre_rows_of_cert_const_aux (1 / 10000)
  have hq9 : ((1 / 10000 : ℚ) : ℝ) = (1 / 10000 : ℝ) := by norm_num
  rw [hq9] at hc9
  have hψsq : ψ₀ ^ 2 ≤ 1 / 10000 :=
    calc ψ₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hψ.le hψ1 2
      _ = 1 / 10000 := by norm_num
  have hψsq0 : 0 < ψ₀ ^ 2 := by positivity
  have hpOKB : (preSemBP tab hs).pOK (fun _ ↦ ψ₀ ^ 2) := by
    change 0 < ψ₀ ^ 2 ∧ ψ₀ ^ 2 ≤ 1 / 10000
    exact ⟨hψsq0, hψsq⟩
  have hpOKA : (preSemAP tab hs).pOK (fun _ ↦ ψ₀ ^ 2) := by
    change 0 < ψ₀ ^ 2 ∧ ψ₀ ^ 2 ≤ 1 / 10000
    exact ⟨hψsq0, hψsq⟩
  have hPmem : ∀ k : Fin 1, FixedInterval.mem ((fun _ : Fin 1 ↦ ψ₀ ^ 2) k)
      ((#[⟨0, (FixedInterval.const (1 / 10000)).hi⟩] : Array FixedInterval).getD k ⟨0, 0⟩) := by
    intro k
    fin_cases k
    change (((0 : ℤ) : ℤ) : ℝ) ≤ ψ₀ ^ 2 * 2 ^ 60 ∧
        ψ₀ ^ 2 * 2 ^ 60 ≤ (((FixedInterval.const (1 / 10000)).hi : ℤ) : ℝ)
    refine ⟨by push_cast; positivity, ?_⟩
    exact (mul_le_mul_of_nonneg_right hψsq h2pos.le).trans hc9.2
  obtain ⟨g0, g1, g2, g3, g4⟩ := omPOK_sound OmB ε₁b ε₂b ε₃b Λb ηb hOmB
  obtain ⟨g0', g1', g2'⟩ := omPOKA_sound OmA ε₁b Λb ηb hOmA
  obtain ⟨hωB, hωA⟩ := ωP_mem d ε₁b ε₂b ε₃b Λb ηb hε₁ hε₂ hε₃ hΛb hηb OmB g0 g1 g2 g3 g4
      OmA g0' g1' g2'
  obtain ⟨-, -, -, -, -, -, hCzero, hΦzero, -, hΘpos, hVpos, hbnd, -, h1sv, hCsv, -⟩ :=
    preRunP_components ⟨hIB, hΘ₀⟩ d hd heps hΛ hη R
  obtain ⟨hxcA, hxdA⟩ := preRunP_solvesA tab hs ⟨hIB, hΘ₀⟩ d hd heps hΛ hη R
  have hs0A : ∀ pc, A.head? = some pc → (0 : ℝ) = ((pc.u0 : ℤ) : ℝ) / 2 ^ 60 := by
    intro pc hpc; rw [pre_rows_of_cert_head_aux hAhead pc hpc]; simp
  have hinitA' : ∀ i : Fin 2,
      FixedInterval.mem (xAP R i 0)
        ((#[⟨Clo, Chi0⟩, ⟨0, 0⟩] : Array FixedInterval).getD i.val ⟨0, 0⟩) := by
    intro i
    fin_cases i
    · change (((Clo : ℤ) : ℤ) : ℝ) ≤ (R.x 0).C * 2 ^ 60 ∧ (R.x 0).C * 2 ^ 60 ≤ ((Chi0 : ℤ) : ℝ)
      rw [hCzero]
      exact ⟨(div_le_iff₀ h2pos).1 hsb.1, (le_div_iff₀ h2pos).1 hsb.2⟩
    · change (((0 : ℤ) : ℤ) : ℝ) ≤ (R.x 0).Φ * 2 ^ 60 ∧ (R.x 0).Φ * 2 ^ 60 ≤ (((0 : ℤ) : ℤ) : ℝ)
      rw [hΦzero]; simp
  have hTubeA := pChainOK_sound (preFieldAP tab) (preSemAP tab hs) OmA _ _ A hA hApcs
      (fun _ ↦ ψ₀ ^ 2) hpOKA hPmem
    (ωAP d) hωA 0 hs0A R.sv (xAP R) hxcA hxdA hinitA'
  obtain ⟨hhalf_sv, hr0, hr01⟩ := preRunP_half ⟨hIB, hΘ₀⟩ d hd heps hΛ hη Λb ηb hΛb hηb hm6 R
  have hInA : InTube 2 A (xAP R) (1 / 2) := hTubeA (1 / 2) ⟨by norm_num, hhalf_sv.le⟩
  have hinitB' := initB_mem_of_tube R A initB hinitB hAcov hInA hr0 hr01
  obtain ⟨hxcB, hxdB⟩ := preRunP_solvesB tab hs ⟨hIB, hΘ₀⟩ d hd heps hΛ hη R
  have hs0B : ∀ pc, B.head? = some pc → (1 / 2 : ℝ) = ((pc.u0 : ℤ) : ℝ) / 2 ^ 60 := by
    intro pc hpc
    rw [pre_rows_of_cert_head_aux hBhead pc hpc, hhalf, mul_div_assoc, div_self h2pos.ne', mul_one]
  have hTubeB := pChainOK_sound (preFieldBP tab) (preSemBP tab hs) OmB _ initB B hB hBpcs
      (fun _ ↦ ψ₀ ^ 2) hpOKB
    hPmem (ωBP d) hωB (1 / 2) hs0B R.sv (xBP R) (fun i ↦
      (hxcB i).mono (Icc_subset_Icc_left (by norm_num)))
    (fun i u hu ↦ hxdB i u ⟨lt_trans (by norm_num) hu.1, hu.2⟩) hinitB'
  have hhalfONE : ONE / 2 ≤ ONE := by norm_num [ONE]
  have hcov3 : covers B sLo sHi = true :=
    pre_rows_of_cert_covers_mono_aux (hhalfONE.trans hONEsLo) le_rfl hBcov
  have hcov4 : covers B ONE ONE = true :=
    pre_rows_of_cert_covers_mono_aux hhalfONE (hONEsLo.trans hsLosHi) hBcov
  have hmemB : ∀ s : ℝ, 1 / 2 ≤ s → s ≤ (sHi : ℝ) / 2 ^ 60 →
      FixedInterval.mem s ⟨ONE / 2, sHi⟩ := by
    intro s h1 h2
    change ((ONE / 2 : ℤ) : ℝ) ≤ s * 2 ^ 60 ∧ s * 2 ^ 60 ≤ ((sHi : ℤ) : ℝ)
    rw [hhalf]
    exact ⟨mul_le_mul_of_nonneg_right h1 h2pos.le, (le_div_iff₀ h2pos).1 h2⟩
  obtain ⟨hlo', hhi'⟩ := sv_mem_of_tube ⟨hIB, hΘ₀⟩ d hd heps hΛ hη R B hTubeB hBcov hONEsLo
    hsLosHi e1 e2 hsub hsup
  have h12sv : (1 / 2 : ℝ) ≤ R.sv := by linarith only [h1sv]
  have hInB := hTubeB R.sv ⟨h12sv, le_rfl⟩
  have hmemsv : FixedInterval.mem R.sv ⟨sLo, sHi⟩ := by
    change ((sLo : ℤ) : ℝ) ≤ R.sv * 2 ^ 60 ∧ R.sv * 2 ^ 60 ≤ ((sHi : ℤ) : ℝ)
    exact ⟨(div_le_iff₀ h2pos).1 hlo'.le, (le_div_iff₀ h2pos).1 hhi'⟩
  obtain ⟨hsome1, hsup1, hinf1⟩ := supHi_infLo_sound B 1 sLo sHi hcov3 R.sv hmemsv
  obtain ⟨-, hsup2, hinf2⟩ := supHi_infLo_sound B 2 sLo sHi hcov3 R.sv hmemsv
  have hbΦv : tubeLo B 1 R.sv ≤ (R.x R.sv).Φ ∧ (R.x R.sv).Φ ≤ tubeHi B 1 R.sv :=
    tube_bounds_of_InTube B (xBP R) R.sv hInB hsome1 1
  have hbr : tubeLo B 2 R.sv ≤ (R.x R.sv).V / (R.x R.sv).Θ ∧
      (R.x R.sv).V / (R.x R.sv).Θ ≤ tubeHi B 2 R.sv :=
    tube_bounds_of_InTube B (xBP R) R.sv hInB hsome1 2
  have hΘsv : 0 < (R.x R.sv).Θ := hΘpos R.sv ⟨R.sv_pos.le, le_rfl⟩
  have hVsv : 0 < (R.x R.sv).V := hVpos R.sv ⟨R.sv_pos, le_rfl⟩
  have hsupr : ∀ s ∈ Icc (1 / 2 : ℝ) R.sv, (R.x s).V / (R.x s).Θ ≤ (hr6 : ℝ) / 2 ^ 60 := by
    intro s hs
    obtain ⟨hsome, hsup6, -⟩ :=
      supHi_infLo_sound B 2 (ONE / 2) sHi hBcov s (hmemB s hs.1 (hs.2.trans hhi'))
    have hb := tube_bounds_of_InTube B (xBP R) s (hTubeB s hs) hsome 2
    exact hb.2.trans (hsup6 hr6 hhr6)
  have hηv : |d.η R.sv (R.x R.sv).C| ≤ (Λb : ℝ) + (ηb : ℝ) := by
    have hC := (hbnd R.sv ⟨R.sv_pos.le, le_rfl⟩).1
    unfold Dressing.η
    calc |d.Λ R.sv * (R.x R.sv).C + d.ηadd R.sv| ≤ |d.Λ R.sv * (R.x R.sv).C| +
          |d.ηadd R.sv| := abs_add_le _ _
      _ = |d.Λ R.sv| * |(R.x R.sv).C| + |d.ηadd R.sv| := by rw [abs_mul]
      _ ≤ (Λb : ℝ) * 1 + (ηb : ℝ) := add_le_add (mul_le_mul (hΛb _) hC (abs_nonneg _) hΛ0) (hηb _)
      _ = (Λb : ℝ) + (ηb : ℝ) := by ring
  have hE := coast_energy_bound ⟨hIB, hΘ₀⟩ d hd (ε₁b : ℝ) (Λb : ℝ)
      (ηb : ℝ) hε₁ hΛb hηb heps hΛ hη R R.sv ⟨h1sv.le, le_rfl⟩
  have henergy := energy_at_sv R B hE hε₁0 hΛ0 hη0 (hTubeB 1 ⟨by norm_num, h1sv.le⟩) hcov4 hhΦ1
    hlC1 (hbnd 1 ⟨by norm_num, h1sv.le⟩).2.1 hCsv hhi'
  refine ⟨hlo'.le, hhi', h1sv, hCsv, (hinf1 lΦ hlΦ).trans hbΦv.1, hbΦv.2.trans (hsup1 hΦ hhΦ),
    (hinf2 lr hlr).trans hbr.1, hbr.2.trans (hsup2 hr hhr), hsupr, hΘsv, hVsv, hηv, henergy⟩

end BoussinesqBlowup.Num
