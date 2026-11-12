/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Num.Tube

public import BoussinesqBlowup.Original.Num.Check
import BoussinesqBlowup.Num.ExprJet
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Tubes for perturbed fields

The checker for the dressed windows, where the field carries perturbation functions that are
arbitrary within given bounds. A `PFieldData` has `nPert` extra formula variables after the
auxiliaries, and a box `Om` bounds them. `pLeafOK` is `leafOK` with one more evaluation: `evalD`
with the perturbation slots as the direction of differentiation encloses the change of the field
between no perturbation and any perturbation in `Om` (`evalD_slope_sound`), and the inflow margins
must survive that change.

`pCheckPiece_sound` and `pChainOK_sound` are the perturbed forms of `checkPiece_sound` and
`chainOK_sound`: every solution driven by any perturbation `ω u` in the box stays in the tube.
Chapter 06 of the book follows the error `ε₁` into these checks.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num

/-- A field with perturbations: a `FieldData` and the number `nPert` of perturbation variables,
which the formulas read after the unknowns, parameters and auxiliaries. -/
structure PFieldData extends FieldData where
  /-- The number of perturbation variables, which the formulas read after the unknowns, parameters
  and auxiliaries. -/
  nPert : ℕ

/-- The index of the first perturbation variable, `nState + nParam + nAux`. -/
@[expose] def PFieldData.pBase (F : PFieldData) : ℕ := F.nState + F.nParam + F.nAux

/-- The indices of the perturbation variables. -/
def PFieldData.pSlots (F : PFieldData) : List ℕ := (List.range F.nPert).map fun j ↦ F.pBase + j

/-- The real environment of a perturbed field: `S.env` with the perturbation values `ω` in the
perturbation slots. -/
@[expose] def penv {F : PFieldData} (S : FieldSem F.toFieldData) (u : ℝ) (x : Fin F.nState → ℝ)
    (p : Fin F.nParam → ℝ)
    (ω : Fin F.nPert → ℝ) : ℕ → ℝ := fun k ↦
  if h : F.pBase ≤ k ∧ k - F.pBase < F.nPert then ω ⟨k - F.pBase, h.2⟩ else S.env u x p k

/-- The real right-hand side of unknown `i` of a perturbed field, with perturbation values `ω`. -/
@[expose] def prhsR {F : PFieldData} (S : FieldSem F.toFieldData) (i : Fin F.nState) (u : ℝ)
    (x : Fin F.nState → ℝ)
    (p : Fin F.nParam → ℝ) (ω : Fin F.nPert → ℝ) : ℝ :=
  evalR (F.rhs i) (penv S u x p ω)

/-- The inflow test of `leafOK` on one leaf, uniform in the perturbation: for each wall, the
centred form `A + [-ρ, ρ] * B`, corrected by an enclosure of the change of the field caused by any
perturbation in `Om`, must have a positive lower end. -/
@[expose]
def pLeafOK (F : PFieldData) (Om P : Array FixedInterval) (pc : PieceCert) (t1 t2 : ℤ) : Bool :=
  let T : FixedInterval := ⟨t1, t2⟩
  let M : FixedInterval := ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩
  let R : FixedInterval := let r : ℤ := -((-(t2 - t1)) / 2); ⟨-r, r⟩
  let Uabs : FixedInterval := FixedInterval.add ⟨pc.u0, pc.u0⟩ T
  let MUabs : FixedInterval := FixedInterval.add ⟨pc.u0, pc.u0⟩ M
  match F.aux Uabs P, F.aux MUabs P with
  | some auxU, some auxM =>
    let n := F.nState
    let zero : FixedInterval := ⟨0, 0⟩
    let zenc : PEncl := ⟨zero, zero, zero, zero, zero⟩
    let loE : Array PEncl := (Array.ofFn fun i : Fin n ↦ (i : ℕ)).map fun j ↦
      (pc.lo.getD j []).encl T M R
    let hiE : Array PEncl := (Array.ofFn fun i : Fin n ↦ (i : ℕ)).map fun j ↦
      (pc.hi.getD j []).encl T M R
    let envD (i : ℕ) (onHi : Bool) : ℕ → FixedInterval × FixedInterval := fun k ↦
      if k < n then
        (if k =
            i then
            (if onHi then
              ((hiE.getD k zenc).r0, (hiE.getD k zenc).r1) else
               ((loE.getD k zenc).r0, (loE.getD k zenc).r1))
         else (FixedInterval.hull (loE.getD k zenc).r0 (hiE.getD k zenc).r0,
               FixedInterval.hull (loE.getD k zenc).r1 (hiE.getD k zenc).r1))
      else if k - n < F.nParam then (P.getD (k - n) zero, zero)
      else if k - n - F.nParam < F.nAux then auxU.getD (k - n - F.nParam) (zero, zero)
      else (zero, zero)
    let envM (i : ℕ) (onHi : Bool) : ℕ → FixedInterval := fun k ↦
      if k < n then
        (if k = i then (if onHi then (hiE.getD k zenc).e0 else (loE.getD k zenc).e0)
         else FixedInterval.hull (loE.getD k zenc).e0 (hiE.getD k zenc).e0)
      else if k - n < F.nParam then P.getD (k - n) zero
      else if k - n - F.nParam < F.nAux then (auxM.getD (k - n - F.nParam) (zero, zero)).1
      else zero
    let envU (i : ℕ) (onHi : Bool) : ℕ → FixedInterval := fun k ↦
      if k < n then
        (if k = i then (if onHi then (hiE.getD k zenc).r0 else (loE.getD k zenc).r0)
         else FixedInterval.hull (loE.getD k zenc).r0 (hiE.getD k zenc).r0)
      else if k - n < F.nParam then P.getD (k - n) zero
      else if k - n - F.nParam < F.nAux then (auxU.getD (k - n - F.nParam) (zero, zero)).1
      else if k - n - F.nParam - F.nAux <
            F.nPert then FixedInterval.hull (Om.getD (k - n - F.nParam - F.nAux) zero) zero
      else zero
    let envS (i : ℕ) (onHi : Bool) : ℕ → FixedInterval × FixedInterval := fun k ↦
      (envU i onHi k,
       if n + F.nParam + F.nAux ≤ k ∧ k - n - F.nParam - F.nAux <
         F.nPert then Om.getD (k - n - F.nParam - F.nAux) zero
       else zero)
    (List.finRange n).all fun i ↦
      match evalD (F.rhs i) (envD i true), evalI (F.rhs i) (envM i true),
            evalD (F.rhs i) (envD i false), evalI (F.rhs i) (envM i false),
            evalD (F.rhs i) (envS i true), evalD (F.rhs i) (envS i false) with
      | some (_, FdHi), some FvHi, some (_, FdLo), some FvLo, some (_, PertHi), some (_, PertLo) =>
        let hE := hiE.getD i.val zenc
        let lE := loE.getD i.val zenc
        let Ahi := FixedInterval.sub hE.e1 FvHi
        let Bhi := FixedInterval.sub hE.r2 FdHi
        let Alo := FixedInterval.sub FvLo lE.e1
        let Blo := FixedInterval.sub FdLo lE.r2
        decide (0 <
            (FixedInterval.sub (FixedInterval.add Ahi (FixedInterval.mul Bhi R)) PertHi).lo) &&
            decide (0 <
              (FixedInterval.add (FixedInterval.add Alo (FixedInterval.mul Blo R)) PertLo).lo)
      | _, _, _, _, _, _ => false
  | _, _ => false

/-- The check of one perturbed piece: sizes match (including `Om`), the length is positive, the cuts
run from `0` to `len` in increasing order, and `pLeafOK` holds on every leaf. -/
@[expose] def pCheckPiece (F : PFieldData) (Om P : Array FixedInterval) (pc : PieceCert) : Bool :=
  decide (pc.lo.size = F.nState ∧ pc.hi.size = F.nState ∧ P.size = F.nParam ∧
    Om.size = F.nPert ∧ 0 < pc.len) &&
  (match pc.cuts with
   | [] => false
   | c0 :: cs => decide (c0 = 0) && (go c0 cs))
where
  /-- Walks the cuts, checking that they increase, that `pLeafOK` holds between consecutive cuts and
  that the last cut is `len`. -/
  go : ℤ → List ℤ → Bool
  | c, [] => decide (c = pc.len)
  | c, c' :: cs => decide (c < c') && pLeafOK F Om P pc c c' && go c' cs

/-- Facts about `penv`: with zero perturbation it is `S.env`, outside the perturbation slots it
agrees with `S.env`, in slot `pBase + j` it is `ω j`, and the slots are distinct. -/
theorem penv_zero {F : PFieldData} (S : FieldSem F.toFieldData) (u : ℝ) (x : Fin F.nState → ℝ)
    (p : Fin F.nParam → ℝ)
    (ω : Fin F.nPert → ℝ) :
    (penv S u x p (fun _ ↦ 0) = S.env u x p) ∧
    (∀ k, k ∉ F.pSlots → penv S u x p ω k = S.env u x p k) ∧
    (∀ j : Fin F.nPert, penv S u x p ω (F.pBase + j) = ω j) ∧ F.pSlots.Nodup := by
  have hbase : F.pBase = F.nState + F.nParam + F.nAux := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k
    unfold penv
    split_ifs with hs
    · have c1 : ¬ k < F.nState := by omega
      have c2 : ¬ k - F.nState < F.nParam := by omega
      have c3 : ¬ k - F.nState - F.nParam < F.nAux := by omega
      simp only [FieldSem.env]
      rw [dite_eq_right c1, dite_eq_right c2, dite_eq_right c3]
    · rfl
  · intro k hk
    unfold penv
    rw [dite_eq_right]
    intro hs
    apply hk
    unfold PFieldData.pSlots
    rw [List.mem_map]
    exact ⟨k - F.pBase, List.mem_range.2 hs.2, by omega⟩
  · intro j
    unfold penv
    rw [dite_eq_left ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact j.isLt⟩]
    congr 1
    exact Fin.ext (Nat.add_sub_cancel_left _ _)
  · unfold PFieldData.pSlots
    exact (List.nodup_range (n := F.nPert)).map fun a b h ↦ by omega

/-- `evalD` read as a bound on differences: if `ρ₁`, `ρ₂` lie in the value intervals and `ρ₂ - ρ₁`
in the second intervals, then the formula's values at both lie in `V` and their difference lies in
`W`. -/
theorem evalD_slope_sound (e : Expr) {ρ₁ ρ₂ : ℕ → ℝ} {σ : ℕ → FixedInterval × FixedInterval}
    (hρ : ∀ k, FixedInterval.mem (ρ₁ k) (σ k).1 ∧ FixedInterval.mem (ρ₂ k) (σ k).1 ∧
      FixedInterval.mem (ρ₂ k - ρ₁ k) (σ k).2)
    {V W : FixedInterval} (h : evalD e σ = some (V, W)) :
    FixedInterval.mem (evalR e ρ₁) V ∧ FixedInterval.mem (evalR e ρ₂) V ∧
    FixedInterval.mem (evalR e ρ₂ - evalR e ρ₁) W := by
  simpa using evalD_div_sound (c := 1) e (fun k ↦ by simpa using hρ k) h

/-- The perturbation step of `pLeafOK_sound`: with the perturbation slots ranging over the hull of
`Om` and `0` and their differences over `Om`, the interval `Pert` from `evalD` contains the change
`prhsR - rhsR` of the field caused by `ω`. -/
private theorem pLeafOK_sound_aux_pert (F : PFieldData) (S : FieldSem F.toFieldData)
    (Om P : Array FixedInterval)
    (pc : PieceCert) (t1 t2 : ℤ)
    (p : Fin F.nParam → ℝ) (hp : S.pOK p)
    (hP : ∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0,0⟩))
    (u : ℝ) (hu : FixedInterval.mem (u - (pc.u0 : ℝ) / 2 ^ 60) ⟨t1, t2⟩)
    (x : Fin F.nState → ℝ) (hx : ∀ j : Fin F.nState, pc.loR j u ≤ x j ∧ x j ≤ pc.hiR j u)
    (ω : Fin F.nPert → ℝ) (hω : ∀ j : Fin F.nPert, FixedInterval.mem (ω j) (Om.getD j ⟨0,0⟩))
    (i : Fin F.nState) (onHi : Bool)
    (hface : x i = if onHi then pc.hiR i u else pc.loR i u)
    (T M R : FixedInterval) (hT : T = ⟨t1, t2⟩) (hM : M = ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩)
    (hRd : R = ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩)
    (auxU : Array (FixedInterval × FixedInterval))
    (hU : F.aux (FixedInterval.add ⟨pc.u0, pc.u0⟩ T) P = some auxU)
    (loE hiE : Array PEncl)
    (hloE : loE = (Array.range F.nState).map fun j ↦ (pc.lo.getD j []).encl T M R)
    (hhiE : hiE = (Array.range F.nState).map fun j ↦ (pc.hi.getD j []).encl T M R)
    (zenc : PEncl) (envU : ℕ → FixedInterval)
    (henvU : envU = fun k ↦
      if k < F.nState then
        (if k = (i : ℕ) then (if onHi then (hiE.getD k zenc).r0 else (loE.getD k zenc).r0)
         else FixedInterval.hull (loE.getD k zenc).r0 (hiE.getD k zenc).r0)
      else if k - F.nState < F.nParam then P.getD (k - F.nState) ⟨0, 0⟩
      else if k - F.nState - F.nParam <
            F.nAux then (auxU.getD (k - F.nState - F.nParam) (⟨0, 0⟩, ⟨0, 0⟩)).1
      else if k - F.nState - F.nParam - F.nAux <
            F.nPert then
              FixedInterval.hull (Om.getD (k - F.nState - F.nParam - F.nAux) ⟨0, 0⟩) ⟨0, 0⟩
      else ⟨0, 0⟩)
    (envS : ℕ → FixedInterval × FixedInterval)
    (henvS : envS = fun k ↦ (envU k,
      if F.nState + F.nParam + F.nAux ≤ k ∧ k - F.nState - F.nParam - F.nAux < F.nPert
      then Om.getD (k - F.nState - F.nParam - F.nAux) ⟨0, 0⟩ else ⟨0, 0⟩))
    (VU Pert : FixedInterval) (hPert : evalD (F.rhs i) envS = some (VU, Pert)) :
    FixedInterval.mem (prhsR S i u x p ω - S.rhsR i u x p) Pert := by
  subst hT hM hRd hloE hhiE
  obtain ⟨hpz, -, -, -⟩ := penv_zero S u x p ω
  have hR : (⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ : FixedInterval).lo
      = -(⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ : FixedInterval).hi := rfl
  obtain ⟨hτmM, hτmT, huR⟩ := leafOK_sound_aux_mid t1 t2 hu
  have hbase : F.pBase = F.nState + F.nParam + F.nAux := rfl
  have hmemU : ∀ (ω' : Fin F.nPert → ℝ),
      (∀ j : Fin F.nPert, FixedInterval.mem (ω' j) (FixedInterval.hull (Om.getD j ⟨0,0⟩) ⟨0, 0⟩)) →
      ∀ k, FixedInterval.mem (penv S u x p ω' k) (envU k) := by
    intro ω' hω' k
    rw [henvU]
    dsimp only
    by_cases hs : F.pBase ≤ k ∧ k - F.pBase < F.nPert
    · have hpk : penv S u x p ω' k = ω' ⟨k - F.pBase, hs.2⟩ := by
        unfold penv; rw [dite_eq_left hs]
      have c1 : ¬ k < F.nState := by omega
      have c2 : ¬ k - F.nState < F.nParam := by omega
      have c3 : ¬ k - F.nState - F.nParam < F.nAux := by omega
      have c4 : k - F.nState - F.nParam - F.nAux < F.nPert := by omega
      rw [hpk, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]
      have e : k - F.nState - F.nParam - F.nAux = k - F.pBase := by omega
      rw [e]
      exact hω' ⟨k - F.pBase, hs.2⟩
    · have hpk : penv S u x p ω' k = S.env u x p k := by
        unfold penv; rw [dite_eq_right hs]
      rw [hpk]
      by_cases hk : k < F.nState
      · have he : S.env u x p k = x ⟨k, hk⟩ := by simp [FieldSem.env, hk]
        rw [he, ite_eq_left hk]
        obtain ⟨-, -, hlo0, -, -⟩ := IPoly.encl_sound (pc.lo.getD k []) hu hτmT hτmM hR huR
        obtain ⟨-, -, hhi0, -, -⟩ := IPoly.encl_sound (pc.hi.getD k []) hu hτmT hτmM hR huR
        by_cases hki : k = (i : ℕ)
        · rw [ite_eq_left hki]
          have hkI : (⟨k, hk⟩ : Fin F.nState) = i := Fin.ext hki
          rw [hkI, hface]
          subst hki
          cases onHi
          · rw [ite_eq_right Bool.false_ne_true]
            rw [ite_eq_right Bool.false_ne_true]
            rw [leafOK_sound_aux_getD _ _ _ hk]
            exact hlo0
          · rw [ite_eq_left rfl]
            rw [ite_eq_left rfl]
            rw [leafOK_sound_aux_getD _ _ _ hk]
            exact hhi0
        · rw [ite_eq_right hki, leafOK_sound_aux_getD _ _ _ hk, leafOK_sound_aux_getD _ _ _ hk]
          obtain ⟨h1, h2⟩ := hx ⟨k, hk⟩
          have h1' : (pc.lo.getD k []).evalR (u - (pc.u0 : ℝ) / 2 ^ 60) ≤ x ⟨k, hk⟩ := h1
          have h2' : x ⟨k, hk⟩ ≤ (pc.hi.getD k []).evalR (u - (pc.u0 : ℝ) / 2 ^ 60) := h2
          exact FixedInterval.mem_hull_of_between hlo0 hhi0 ((min_le_left _ _).trans h1')
              (h2'.trans (le_max_right _ _))
      · rw [ite_eq_right hk]
        by_cases hk' : k - F.nState < F.nParam
        · have he : S.env u x p k = p ⟨k - F.nState, hk'⟩ := by simp [FieldSem.env, hk, hk']
          rw [he, ite_eq_left hk']
          exact hP ⟨k - F.nState, hk'⟩
        · rw [ite_eq_right hk']
          by_cases hk'' : k - F.nState - F.nParam < F.nAux
          · have he : S.env u x p k = S.auxR u p ⟨k - F.nState - F.nParam, hk''⟩ := by
              simp [FieldSem.env, hk, hk', hk'']
            rw [he, ite_eq_left hk'']
            have huU : FixedInterval.mem u (FixedInterval.add ⟨pc.u0, pc.u0⟩ ⟨t1, t2⟩) := by
              have h := FixedInterval.mem_add (FixedInterval.mem_exact pc.u0) hu
              simpa using h
            exact (S.aux_sound p P hp hP _ auxU hU u huU ⟨k - F.nState - F.nParam, hk''⟩).1
          · have he : S.env u x p k = 0 := by simp [FieldSem.env, hk, hk', hk'']
            have c4 : ¬ k - F.nState - F.nParam - F.nAux < F.nPert := by omega
            rw [he, ite_eq_right hk'', ite_eq_right c4]
            exact FixedInterval.mem_zero
  have h₁ : ∀ k, FixedInterval.mem (S.env u x p k) (envU k) := by
    have h := hmemU (fun _ ↦ 0) (fun j ↦ FixedInterval.mem_hull_right _ FixedInterval.mem_zero)
    rw [hpz] at h
    exact h
  have h₂ : ∀ k, FixedInterval.mem (penv S u x p ω k) (envU k) :=
    hmemU ω (fun j ↦ FixedInterval.mem_hull_left (hω j) _)
  have h₃ : ∀ k, FixedInterval.mem (penv S u x p ω k - S.env u x p k) (envS k).2 := by
    intro k
    rw [henvS]
    dsimp only
    by_cases hs : F.pBase ≤ k ∧ k - F.pBase < F.nPert
    · have hpk : penv S u x p ω k = ω ⟨k - F.pBase, hs.2⟩ := by
        unfold penv; rw [dite_eq_left hs]
      have hs2 : F.nState + F.nParam + F.nAux ≤ k ∧ k - F.nState - F.nParam - F.nAux <
          F.nPert := by omega
      have h0 : S.env u x p k = 0 := by
        have c1 : ¬ k < F.nState := by omega
        have c2 : ¬ k - F.nState < F.nParam := by omega
        have c3 : ¬ k - F.nState - F.nParam < F.nAux := by omega
        simp only [FieldSem.env]
        rw [dite_eq_right c1, dite_eq_right c2, dite_eq_right c3]
      rw [hpk, h0, sub_zero, ite_eq_left hs2]
      have e : k - F.nState - F.nParam - F.nAux = k - F.pBase := by omega
      rw [e]
      exact hω ⟨k - F.pBase, hs.2⟩
    · have hpk : penv S u x p ω k = S.env u x p k := by
        unfold penv; rw [dite_eq_right hs]
      have hs2 : ¬ (F.nState + F.nParam + F.nAux ≤ k ∧
          k - F.nState - F.nParam - F.nAux < F.nPert) := by omega
      rw [hpk, sub_self, ite_eq_right hs2]
      exact FixedInterval.mem_zero
  have hσ : ∀ k, FixedInterval.mem (S.env u x p k) (envS k).1 ∧
      FixedInterval.mem (penv S u x p ω k) (envS k).1 ∧
      FixedInterval.mem (penv S u x p ω k - S.env u x p k) (envS k).2 := by
    intro k
    have e1 : (envS k).1 = envU k := by rw [henvS]
    rw [e1]
    exact ⟨h₁ k, h₂ k, h₃ k⟩
  change FixedInterval.mem (evalR (F.rhs i) (penv S u x p ω) - evalR (F.rhs i) (S.env u x p)) _
  exact (evalD_slope_sound (F.rhs i) hσ hPert).2.2

/-- Soundness of `pLeafOK`. If it holds on `[t1, t2]`, then for every admissible parameter in `P`,
every perturbation `ω` in `Om`, every time in the leaf and every state in the closed tube, an
unknown on its upper wall moves strictly slower than the wall and one on its lower wall strictly
faster. -/
theorem pLeafOK_sound (F : PFieldData) (S : FieldSem F.toFieldData) (Om P : Array FixedInterval)
    (pc : PieceCert) (t1 t2 : ℤ)
    (h : pLeafOK F Om P pc t1 t2 = true) (p : Fin F.nParam → ℝ) (hp : S.pOK p)
    (hP : ∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0,0⟩))
    (u : ℝ) (hu : FixedInterval.mem (u - (pc.u0 : ℝ) / 2 ^ 60) ⟨t1, t2⟩)
    (x : Fin F.nState → ℝ) (hx : ∀ j : Fin F.nState, pc.loR j u ≤ x j ∧ x j ≤ pc.hiR j u)
    (ω : Fin F.nPert → ℝ) (hω : ∀ j : Fin F.nPert, FixedInterval.mem (ω j) (Om.getD j ⟨0,0⟩))
    (i : Fin F.nState) :
    (x i = pc.hiR i u → prhsR S i u x p ω < pc.hiR' i u) ∧
    (x i = pc.loR i u → pc.loR' i u < prhsR S i u x p ω) := by
  have hindices : (Array.ofFn fun i : Fin F.nState ↦ (i : ℕ)) = Array.range F.nState := by
    ext i hi <;> simp
  dsimp only [pLeafOK] at h
  rw [hindices] at h
  split at h
  · rename_i auxU auxM hU hMU
    have hall := List.all_eq_true.mp h i (List.mem_finRange i)
    clear h
    split at hall
    · rename_i v1 FdHi FvHi v2 FdLo FvLo vS1 PertHi vS2 PertLo hD1 hI1 hD2 hI2 hPertHi hPertLo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      obtain ⟨hhi, hlo⟩ := hall
      constructor
      · intro hf
        have hΔ := pLeafOK_sound_aux_pert F S Om P pc t1 t2 p hp hP u hu x hx ω hω i true
            (by simp [hf]) _ _ _ rfl rfl rfl auxU hU
          _ _ rfl rfl ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ _ rfl _ rfl vS1 PertHi hPertHi
        have key := leafOK_sound_aux_face F.toFieldData S P pc t1 t2 p hp hP u hu x hx i
            true (by simp [hf])
          _ _ _ rfl rfl rfl auxU auxM hU hMU _ _ rfl rfl ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ _
              _ rfl rfl _ _ _ hD1 hI1
        have hb := key.1 rfl
        have hpos := FixedInterval.pos_of_mem (FixedInterval.mem_sub hb hΔ) hhi
        change prhsR S i u x p ω < pc.hiR' i u
        linarith
      · intro hf
        have hΔ := pLeafOK_sound_aux_pert F S Om P pc t1 t2 p hp hP u hu x hx ω hω i false
            (by simp [hf]) _ _ _ rfl rfl rfl auxU hU
          _ _ rfl rfl ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ _ rfl _ rfl vS2 PertLo hPertLo
        have key := leafOK_sound_aux_face F.toFieldData S P pc t1 t2 p hp hP u hu x hx i
            false (by simp [hf])
          _ _ _ rfl rfl rfl auxU auxM hU hMU _ _ rfl rfl ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ _
              _ rfl rfl _ _ _ hD2 hI2
        have hb := key.2 rfl
        have hpos := FixedInterval.pos_of_mem (FixedInterval.mem_add hb hΔ) hlo
        change pc.loR' i u < prhsR S i u x p ω
        linarith
    · exact absurd hall (by simp)
  · exact absurd h (by simp)

/-- Every local time in `(c, len]` lies in some leaf on which `pLeafOK` holds, when `pCheckPiece.go`
accepts the cuts after `c`. -/
private theorem pCheckPiece_sound_go_aux (F : PFieldData) (Om P : Array FixedInterval)
    (pc : PieceCert) :
    ∀ (cs : List ℤ) (c : ℤ), pCheckPiece.go F Om P pc c cs = true →
      ∀ t : ℝ, (c : ℝ) < t * 2 ^ 60 → t * 2 ^ 60 ≤ (pc.len : ℝ) →
        ∃ t1 t2 : ℤ, pLeafOK F Om P pc t1 t2 = true ∧ FixedInterval.mem t ⟨t1, t2⟩ := by
  intro cs
  induction cs with
  | nil =>
    intro c hgo t h1 h2
    simp only [pCheckPiece.go, decide_eq_true_eq] at hgo
    rw [hgo] at h1
    exact absurd h2 (not_le.2 h1)
  | cons c' cs ih =>
    intro c hgo t h1 h2
    simp only [pCheckPiece.go, Bool.and_eq_true, decide_eq_true_eq] at hgo
    obtain ⟨⟨-, hleaf⟩, hgo'⟩ := hgo
    rcases le_or_gt (t * 2 ^ 60) (c' : ℝ) with hle | hlt
    · exact ⟨c, c', hleaf, And.intro h1.le hle⟩
    · exact ih c' hgo' t hlt h2

/-- Soundness of `pCheckPiece`. For an admissible parameter in `P` and any perturbation `ω u` that
stays in `Om`, a solution of the perturbed field that starts strictly inside the piece's walls stays
inside them up to any time `b ≤ u0 + len`. -/
theorem pCheckPiece_sound (F : PFieldData) (S : FieldSem F.toFieldData) (Om P : Array FixedInterval)
    (pc : PieceCert)
    (h : pCheckPiece F Om P pc = true) (p : Fin F.nParam → ℝ) (hp : S.pOK p)
    (hP : ∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0,0⟩))
    (ω : ℝ → Fin F.nPert → ℝ)
    (hω : ∀ u (j : Fin F.nPert), FixedInterval.mem (ω u j) (Om.getD j ⟨0,0⟩))
    (x : Fin F.nState → ℝ → ℝ) (b : ℝ) (hb : b ≤ ((pc.u0 + pc.len : ℤ) : ℝ) / 2 ^ 60)
    (hxc : ∀ i, ContinuousOn (x i) (Icc (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) b))
    (hxd : ∀ i, ∀ u ∈ Ioo (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) b,
      HasDerivAt (x i) (prhsR S i u (fun j ↦ x j u) p (ω u)) u)
    (hinit : ∀ i : Fin F.nState, pc.loR i (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) <
      x i (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) ∧
      x i (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) < pc.hiR i (((pc.u0 : ℤ) : ℝ) / 2 ^ 60)) :
    ∀ u ∈ Icc (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) b, ∀ i : Fin F.nState,
      pc.loR i u ≤ x i u ∧ x i u ≤ pc.hiR i u := by
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have h' := h
  simp only [pCheckPiece, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨hlo_sz, hhi_sz, hP_sz, -, -⟩, hcuts⟩ := h'
  have hgo : ∃ cs, pCheckPiece.go F Om P pc 0 cs = true := by
    rcases hc : pc.cuts with _ | ⟨c0, cs⟩
    · simp [hc] at hcuts
    · simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hcuts
      exact ⟨cs, hcuts.1 ▸ hcuts.2⟩
  obtain ⟨cs, hcs⟩ := hgo
  refine tube_invariant_piece (n := F.nState) (x := x)
    (v := fun i s ↦ prhsR S i s (fun j ↦ x j s) p (ω s))
    (lo := fun i ↦ pc.loR i) (hi := fun i ↦ pc.hiR i)
    (lo' := fun i ↦ pc.loR' i) (hi' := fun i ↦ pc.hiR' i) hxc hxd
    (fun i s _ ↦ (pc.hasDerivAt_bounds i s).1) (fun i s _ ↦ (pc.hasDerivAt_bounds i s).2) hinit ?_
  intro s hs hbox i
  have hs1 : (pc.u0 : ℝ) < s * 2 ^ 60 := (div_lt_iff₀ h2pos).1 hs.1
  have hs2 : s * 2 ^ 60 < (pc.u0 : ℝ) + pc.len := by
    have := (lt_div_iff₀ h2pos).1 (hs.2.trans_le hb)
    push_cast at this
    exact this
  have ht : (s - (pc.u0 : ℝ) / 2 ^ 60) * 2 ^ 60 = s * 2 ^ 60 - pc.u0 := by
    rw [sub_mul, div_mul_cancel₀ _ h2pos.ne']
  obtain ⟨t1, t2, hleaf, hmem⟩ := pCheckPiece_sound_go_aux F Om P pc cs 0 hcs
    (s - (pc.u0 : ℝ) / 2 ^ 60) (by rw [ht]; push_cast; linarith) (by rw [ht]; linarith)
  exact pLeafOK_sound F S Om P pc t1 t2 hleaf p hp hP s hmem
    (fun j ↦ x j s) hbox (ω s) (hω s) i

/-- `pCheckPiece_sound` for times `u ≤ b` inside one piece, with the strict start assumed only when
the piece starts before `b`. -/
private theorem pChainOK_sound_head_aux (F : PFieldData) (S : FieldSem F.toFieldData)
    (Om P : Array FixedInterval)
    (pc : PieceCert)
    (h : pCheckPiece F Om P pc = true) (p : Fin F.nParam → ℝ) (hp : S.pOK p)
    (hP : ∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0,0⟩))
    (ω : ℝ → Fin F.nPert → ℝ)
    (hω : ∀ u (j : Fin F.nPert), FixedInterval.mem (ω u j) (Om.getD j ⟨0,0⟩)) (b : ℝ)
    (x : Fin F.nState → ℝ → ℝ)
    (hxc : ∀ i, ContinuousOn (x i) (Icc (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) b))
    (hxd : ∀ i, ∀ u ∈ Ioo (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) b,
      HasDerivAt (x i) (prhsR S i u (fun j ↦ x j u) p (ω u)) u)
    (hinit : ((pc.u0 : ℤ) : ℝ) / 2 ^ 60 ≤ b → ∀ i : Fin F.nState,
      pc.loR i (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) < x i (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) ∧
      x i (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) < pc.hiR i (((pc.u0 : ℤ) : ℝ) / 2 ^ 60)) :
    ∀ u, u ≤ b → ((pc.u0 : ℤ) : ℝ) / 2 ^ 60 ≤ u → u ≤ ((pc.u0 + pc.len : ℤ) : ℝ) / 2 ^ 60 →
      ∀ i : Fin F.nState, pc.loR i u ≤ x i u ∧ x i u ≤ pc.hiR i u := by
  intro u hub hau hue i
  exact pCheckPiece_sound F S Om P pc h p hp hP ω hω x (min b (((pc.u0 + pc.len : ℤ) : ℝ) / 2 ^ 60))
    (min_le_right _ _) (fun i ↦ (hxc i).mono (Icc_subset_Icc_right (min_le_left _ _)))
    (fun i u hu ↦ hxd i u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩) (hinit (hau.trans hub))
    u ⟨hau, le_min hub hue⟩ i

/-- The induction behind `pChainOK_sound`: along a chain accepted by `chainOK.go`, each perturbed
piece starts strictly inside because the previous one ends inside its walls. -/
private theorem pChainOK_sound_chain_aux (F : PFieldData) (S : FieldSem F.toFieldData)
    (Om P : Array FixedInterval)
    (p : Fin F.nParam → ℝ) (hp : S.pOK p)
    (hP : ∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0,0⟩))
    (ω : ℝ → Fin F.nPert → ℝ)
    (hω : ∀ u (j : Fin F.nPert), FixedInterval.mem (ω u j) (Om.getD j ⟨0,0⟩))
    (b : ℝ) (x : Fin F.nState → ℝ → ℝ) :
    ∀ (rest : List PieceCert) (pc : PieceCert), chainOK.go F.toFieldData pc rest = true →
      (∀ pc' ∈ pc :: rest, pCheckPiece F Om P pc' = true) → 0 < pc.len →
      (∀ i, ContinuousOn (x i) (Icc (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) b)) →
      (∀ i, ∀ u ∈ Ioo (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) b,
        HasDerivAt (x i) (prhsR S i u (fun j ↦ x j u) p (ω u)) u) →
      (((pc.u0 : ℤ) : ℝ) / 2 ^ 60 ≤ b → ∀ i : Fin F.nState,
        pc.loR i (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) < x i (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) ∧
        x i (((pc.u0 : ℤ) : ℝ) / 2 ^ 60) < pc.hiR i (((pc.u0 : ℤ) : ℝ) / 2 ^ 60)) →
      ∀ u, u ≤ b → ∀ pc' ∈ pc :: rest, ((pc'.u0 : ℤ) : ℝ) / 2 ^ 60 ≤ u →
        u ≤ ((pc'.u0 + pc'.len : ℤ) : ℝ) / 2 ^ 60 →
        ∀ i : Fin F.nState, pc'.loR i u ≤ x i u ∧ x i u ≤ pc'.hiR i u := by
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  intro rest
  induction rest with
  | nil =>
    intro pc _ hpieces _ hxc hxd hinit u hub pc' hmem hlo hhi i
    rw [List.mem_singleton] at hmem
    rw [hmem] at hlo hhi ⊢
    exact pChainOK_sound_head_aux F S Om P pc (hpieces pc List.mem_cons_self) p hp hP
        ω hω b x hxc hxd
      hinit u hub hlo hhi i
  | cons pc₁ rest ih =>
    intro pc hgo hpieces hlen hxc hxd hinit u hub pc' hmem hlo hhi i
    simp only [chainOK.go, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, true_implies] at hgo
    obtain ⟨⟨⟨hu0, -, -, hlen1⟩, hnest⟩, hgo1⟩ := hgo
    have hhead := pChainOK_sound_head_aux F S Om P pc (hpieces pc List.mem_cons_self)
        p hp hP ω hω b x
      hxc hxd hinit
    rcases List.mem_cons.1 hmem with heq | hmem'
    · rw [heq] at hlo hhi ⊢
      exact hhead u hub hlo hhi i
    · have he : ((pc₁.u0 : ℤ) : ℝ) / 2 ^ 60 = ((pc.u0 + pc.len : ℤ) : ℝ) / 2 ^ 60 := by rw [hu0]
      have hlenR : (0 : ℝ) < (pc.len : ℝ) := by exact_mod_cast hlen
      have hae : ((pc.u0 : ℤ) : ℝ) / 2 ^ 60 ≤ ((pc₁.u0 : ℤ) : ℝ) / 2 ^ 60 := by
        rw [he, div_le_div_iff_of_pos_right h2pos]; push_cast; linarith
      refine ih pc₁ hgo1 (fun q hq ↦ hpieces q (List.mem_cons_of_mem _ hq)) hlen1
        (fun i ↦ (hxc i).mono (Icc_subset_Icc_left hae))
        (fun i v hv ↦ hxd i v ⟨hae.trans_lt hv.1, hv.2⟩) ?_ u hub pc' hmem' hlo hhi i
      intro hab₁ i
      have hbox := hhead (((pc₁.u0 : ℤ) : ℝ) / 2 ^ 60) hab₁ hae (le_of_eq he) i
      have hΔ : ((pc₁.u0 : ℤ) : ℝ) / 2 ^ 60 - ((pc.u0 : ℤ) : ℝ) / 2 ^ 60 =
          ((pc.len : ℤ) : ℝ) / 2 ^ 60 := by
        rw [hu0]; push_cast; ring
      have hendlo := chainOK_sound_end_aux (pc.lo.getD i.val []) pc.len
      have hendhi := chainOK_sound_end_aux (pc.hi.getD i.val []) pc.len
      have hn1 : (((pc₁.lo.getD i.val []).c0 : ℤ) : ℝ) <
          ((((pc.lo.getD i.val []).evalI ⟨pc.len, pc.len⟩).lo : ℤ) : ℝ) := by
        exact_mod_cast (hnest i).1
      have hn2 : ((((pc.hi.getD i.val []).evalI ⟨pc.len, pc.len⟩).hi : ℤ) : ℝ) <
          (((pc₁.hi.getD i.val []).c0 : ℤ) : ℝ) := by
        exact_mod_cast (hnest i).2
      simp only [PieceCert.loR, PieceCert.hiR, hΔ] at hbox
      simp only [PieceCert.loR, PieceCert.hiR, sub_self, chainOK_sound_c0_aux]
      constructor
      · rw [div_lt_iff₀ h2pos]; linarith
      · rw [lt_div_iff₀ h2pos]; linarith

/-- Soundness of a perturbed chain. If `chainOK` accepts the chain, every piece passes
`pCheckPiece`, and a solution of the perturbed field with perturbation in `Om` starts in `init`,
then it stays in the tube of the chain up to time `b`. -/
theorem pChainOK_sound (F : PFieldData) (S : FieldSem F.toFieldData) (Om P : Array FixedInterval)
    (init : Array FixedInterval) (pcs : List PieceCert)
    (hchain : chainOK F.toFieldData init pcs = true)
    (hpieces : ∀ pc ∈ pcs, pCheckPiece F Om P pc = true)
    (p : Fin F.nParam → ℝ) (hp : S.pOK p)
    (hP : ∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0,0⟩))
    (ω : ℝ → Fin F.nPert → ℝ)
    (hω : ∀ u (j : Fin F.nPert), FixedInterval.mem (ω u j) (Om.getD j ⟨0,0⟩))
    (s₀ : ℝ) (hs₀ : ∀ pc, pcs.head? = some pc → s₀ = ((pc.u0 : ℤ) : ℝ) / 2 ^ 60)
    (b : ℝ) (x : Fin F.nState → ℝ → ℝ)
    (hxc : ∀ i, ContinuousOn (x i) (Icc s₀ b))
    (hxd : ∀ i, ∀ u ∈ Ioo s₀ b, HasDerivAt (x i) (prhsR S i u (fun j ↦ x j u) p (ω u)) u)
    (hinit : ∀ i : Fin F.nState, FixedInterval.mem (x i s₀) (init.getD i.val ⟨0,0⟩)) :
    ∀ u ∈ Icc s₀ b, InTube F.nState pcs x u := by
  rcases pcs with _ | ⟨pc, rest⟩
  · simp [chainOK] at hchain
  · have hs := hs₀ pc rfl
    subst hs
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      true_implies] at hchain
    obtain ⟨⟨⟨-, -, -, hlen⟩, hbox0⟩, hgo⟩ := hchain
    have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
    intro u hu pc' hmem hlo hhi i
    refine pChainOK_sound_chain_aux F S Om P p hp hP ω hω b x rest pc hgo hpieces hlen
        hxc hxd ?_ u hu.2
      pc' hmem hlo hhi i
    intro _ i
    have hxi := hinit i
    simp only [FixedInterval.mem] at hxi
    have h1 : (((pc.lo.getD i.val []).c0 : ℤ) : ℝ) < (((init.getD i.val ⟨0,0⟩).lo : ℤ) : ℝ) := by
      exact_mod_cast (hbox0 i).1
    have h2 : (((init.getD i.val ⟨0,0⟩).hi : ℤ) : ℝ) < (((pc.hi.getD i.val []).c0 : ℤ) : ℝ) := by
      exact_mod_cast (hbox0 i).2
    simp only [PieceCert.loR, PieceCert.hiR, sub_self, chainOK_sound_c0_aux]
    constructor
    · rw [div_lt_iff₀ h2pos]; linarith [hxi.1]
    · rw [lt_div_iff₀ h2pos]; linarith [hxi.2]

end BoussinesqBlowup.Num
