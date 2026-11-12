/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.PreCrossingCert
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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

/-!
# Reading formulas off a tube

`slabRead` bounds any formula `e` over the part of a tube between two times: on every leaf that
meets `[a, b]` it evaluates `e` with `evalI` on the hull of the walls, the parameter box and the
auxiliaries, and keeps the largest upper end (or smallest lower end). A failed evaluation on any
leaf makes the whole reading `none`. `slabRead_sound_val` proves the bound for every state in
the tube.
The landing reading of `β - 1` (W9) and the chord bound of W8 use it.

The proofs need only the values of the auxiliaries, so they are stated for a `FieldValSem`, which
asks only that `aux` enclose them (`slabRead_sound_val`); a `FieldSem` gives one by forgetting the
derivatives (`FieldSem.toVal`). The W5 readings use the value-only form, because their auxiliaries
include clamped perturbations and second derivatives of the edges that are not differentiated
further.
-/

public section

open Real Set

namespace BoussinesqBlowup.Num

/-- The interval environment of a leaf: the hull of each unknown's walls over the leaf, the
parameter box, and the auxiliaries over the leaf. -/
@[expose]
def slabEnv (F : FieldData) (P : Array FixedInterval) (pc : PieceCert) (T M R : FixedInterval)
    (auxU : Array (FixedInterval × FixedInterval)) :
    ℕ → FixedInterval := fun k ↦
  if k < F.nState then
    FixedInterval.hull ((pc.lo.getD k []).encl T M R).r0 ((pc.hi.getD k []).encl T M R).r0
  else if k - F.nState < F.nParam then P.getD (k - F.nState) ⟨0, 0⟩
  else if k - F.nState - F.nParam <
        F.nAux then (auxU.getD (k - F.nState - F.nParam) (⟨0, 0⟩, ⟨0, 0⟩)).1
  else ⟨0, 0⟩

/-- Encloses a formula over one leaf `[t1, t2]` of a piece with `evalI` on `slabEnv`. -/
@[expose]
def leafExpr (F : FieldData) (P : Array FixedInterval) (e : Expr) (pc : PieceCert) (t1 t2 : ℤ) :
    Option FixedInterval :=
  let T : FixedInterval := ⟨t1, t2⟩
  let M : FixedInterval := ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩
  let R : FixedInterval := let r : ℤ := -((-(t2 - t1)) / 2); ⟨-r, r⟩
  match F.aux (FixedInterval.add ⟨pc.u0, pc.u0⟩ T) P with
  | none => none
  | some auxU => evalI e (slabEnv F P pc T M R auxU)

/-- The upper end of an interval when reading an upper bound, the lower end otherwise. -/
@[expose] def slabVal : Bool → FixedInterval → ℤ
  | true, I => I.hi
  | false, I => I.lo

/-- `max` when reading an upper bound, `min` otherwise. -/
@[expose] def slabComb : Bool → ℤ → ℤ → ℤ
  | true, w, v => max w v
  | false, w, v => min w v

/-- `≤` when reading an upper bound, `≥` otherwise. -/
def SlabLE : Bool → ℤ → ℤ → Prop
  | true, v, w => v ≤ w
  | false, v, w => w ≤ v

/-- Folds `leafExpr` over the leaves of one piece that meet the local time range `[a, b]`, combining
the ends with `slabComb` and recording a failure in the flag. -/
@[expose] def slabLeaves (F : FieldData) (P : Array FixedInterval) (e : Expr) (up : Bool)
    (pc : PieceCert) (a b : ℤ) :
    List ℤ → Option ℤ × Bool → Option ℤ × Bool
  | [], st => st
  | [_], st => st
  | c :: c' :: cs, st =>
    let t1 := max a c
    let t2 := min b c'
    let st' : Option ℤ × Bool :=
      if t1 ≤ t2 then
        match leafExpr F P e pc t1 t2 with
        | none => (st.1, true)
        | some I =>
            (some
              (match st.1 with | none => slabVal up I | some w => slabComb up w (slabVal up I)),
              st.2)
      else st
    slabLeaves F P e up pc a b (c' :: cs) st'

/-- A bound for a formula over the tube between times `a` and `b`, from every leaf of every piece
that meets the range, or `none` if some leaf failed or none met it. -/
@[expose]
def slabRead (F : FieldData) (P : Array FixedInterval) (pcs : List PieceCert) (e : Expr) (up : Bool)
    (a b : ℤ) : Option ℤ :=
  let st := pcs.foldl (fun st pc ↦
    slabLeaves F P e up pc (a - pc.u0) (b - pc.u0) pc.cuts st) (none, false)
  if st.2 then none else st.1

/-- An upper bound for a formula over the tube between `a` and `b`. -/
@[expose]
def slabSupExpr (F : FieldData) (P : Array FixedInterval) (pcs : List PieceCert) (e : Expr)
    (a b : ℤ) : Option ℤ :=
  slabRead F P pcs e true a b

/-- A lower bound for a formula over the tube between `a` and `b`. -/
@[expose]
def slabInfExpr (F : FieldData) (P : Array FixedInterval) (pcs : List PieceCert) (e : Expr)
    (a b : ℤ) : Option ℤ :=
  slabRead F P pcs e false a b

/-- `SlabLE` is reflexive and transitive, and `slabComb` dominates both arguments. -/
theorem slabLE_basic (up : Bool) :
    (∀ v, SlabLE up v v) ∧ (∀ a b c, SlabLE up a b → SlabLE up b c → SlabLE up a c) ∧
    (∀ w v, SlabLE up w (slabComb up w v)) ∧ (∀ w v, SlabLE up v (slabComb up w v)) := by
  cases up
  · exact ⟨fun v ↦ le_refl v, fun a b c h1 h2 ↦ le_trans h2 h1, fun w v ↦
        min_le_left w v, fun w v ↦ min_le_right w v⟩
  · exact ⟨fun v ↦ le_refl v, fun a b c h1 h2 ↦ le_trans h1 h2, fun w v ↦
        le_max_left w v, fun w v ↦ le_max_right w v⟩

/-- The value-only meaning of a `FieldData`: a parameter condition, the real auxiliaries, and the
proof that `aux` encloses them. No time derivatives are required. -/
structure FieldValSem (F : FieldData) where
  /-- The side condition on real parameter vectors under which the field is meant. -/
  pOK : (Fin F.nParam → ℝ) → Prop
  /-- The real auxiliary quantities as functions of time and parameters. -/
  auxR : ℝ → (Fin F.nParam → ℝ) → Fin F.nAux → ℝ
  /-- Whenever `aux` returns enclosures for a time interval and a parameter box, their first
  components contain the real auxiliaries at every time and admissible parameter in the box. -/
  aux_sound : ∀ p (P : Array FixedInterval), pOK p →
    (∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0, 0⟩)) →
    ∀ (U : FixedInterval) (arr : Array (FixedInterval × FixedInterval)), F.aux U P = some arr →
      ∀ u, FixedInterval.mem u U →
      ∀ k : Fin F.nAux, FixedInterval.mem (auxR u p k) (arr.getD k (⟨0, 0⟩, ⟨0, 0⟩)).1

/-- The real environment of a value-only field: unknowns, parameters, auxiliaries, then `0`. -/
@[expose] def FieldValSem.env {F : FieldData} (S : FieldValSem F) (u : ℝ) (x : Fin F.nState → ℝ)
    (p : Fin F.nParam → ℝ) : ℕ → ℝ :=
  fun i ↦ if h : i < F.nState then x ⟨i, h⟩
    else if h' : i - F.nState < F.nParam then p ⟨i - F.nState, h'⟩
    else if h'' : i - F.nState - F.nParam < F.nAux then S.auxR u p ⟨_, h''⟩ else 0

/-- A `FieldSem` gives a `FieldValSem` by forgetting the derivatives of the auxiliaries. Its
environment is the same, so every reading proved for value-only fields holds for `FieldSem`. -/
def FieldSem.toVal {F : FieldData} (S : FieldSem F) : FieldValSem F :=
  ⟨S.pOK, S.auxR, fun p P hp hP U arr h u hu k ↦ (S.aux_sound p P hp hP U arr h u hu k).1⟩

/-- For a value-only field, the real environment at a time of the leaf and a state in the piece's
walls lies in `slabEnv`. -/
theorem slabEnv_sound_val (F : FieldData) (S : FieldValSem F) (P : Array FixedInterval)
    (pc : PieceCert) (t1 t2 : ℤ)
    (p : Fin F.nParam → ℝ) (hp : S.pOK p)
    (hP : ∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0, 0⟩))
    (u : ℝ) (hu : FixedInterval.mem (u - (pc.u0 : ℝ) / 2 ^ 60) ⟨t1, t2⟩)
    (x : Fin F.nState → ℝ) (hx : ∀ j : Fin F.nState, pc.loR j u ≤ x j ∧ x j ≤ pc.hiR j u)
    (auxU : Array (FixedInterval × FixedInterval))
    (hU : F.aux (FixedInterval.add ⟨pc.u0, pc.u0⟩ ⟨t1, t2⟩) P = some auxU) :
    ∀ k, FixedInterval.mem (S.env u x p k)
      (slabEnv F P pc ⟨t1, t2⟩ ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩
        ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ auxU k) := by
  intro k
  have hR : (⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ : FixedInterval).lo
      = -(⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ : FixedInterval).hi := rfl
  obtain ⟨hτmM, hτmT, huR⟩ := leafOK_sound_aux_mid t1 t2 hu
  by_cases hk : k < F.nState
  · have he : S.env u x p k = x ⟨k, hk⟩ := by simp [FieldValSem.env, hk]
    rw [he]
    simp only [slabEnv, ite_eq_left hk]
    obtain ⟨-, -, hlo0, -, -⟩ := IPoly.encl_sound (pc.lo.getD k []) hu hτmT hτmM hR huR
    obtain ⟨-, -, hhi0, -, -⟩ := IPoly.encl_sound (pc.hi.getD k []) hu hτmT hτmM hR huR
    obtain ⟨h1, h2⟩ := hx ⟨k, hk⟩
    have h1' : (pc.lo.getD k []).evalR (u - (pc.u0 : ℝ) / 2 ^ 60) ≤ x ⟨k, hk⟩ := h1
    have h2' : x ⟨k, hk⟩ ≤ (pc.hi.getD k []).evalR (u - (pc.u0 : ℝ) / 2 ^ 60) := h2
    exact FixedInterval.mem_hull_of_between hlo0 hhi0 ((min_le_left _ _).trans h1')
        (h2'.trans (le_max_right _ _))
  · by_cases hk' : k - F.nState < F.nParam
    · have he : S.env u x p k = p ⟨k - F.nState, hk'⟩ := by simp [FieldValSem.env, hk, hk']
      rw [he]
      simp only [slabEnv, ite_eq_right hk, ite_eq_left hk']
      exact hP ⟨k - F.nState, hk'⟩
    · by_cases hk'' : k - F.nState - F.nParam < F.nAux
      · have he : S.env u x p k = S.auxR u p ⟨k - F.nState - F.nParam, hk''⟩ := by
          simp [FieldValSem.env, hk, hk', hk'']
        rw [he]
        simp only [slabEnv, ite_eq_right hk, ite_eq_right hk', ite_eq_left hk'']
        have huU : FixedInterval.mem u (FixedInterval.add ⟨pc.u0, pc.u0⟩ ⟨t1, t2⟩) := by
          have h := FixedInterval.mem_add (FixedInterval.mem_exact pc.u0) hu
          simpa using h
        exact S.aux_sound p P hp hP _ auxU hU u huU ⟨k - F.nState - F.nParam, hk''⟩
      · have he : S.env u x p k = 0 := by simp [FieldValSem.env, hk, hk', hk'']
        rw [he]
        simp only [slabEnv, ite_eq_right hk, ite_eq_right hk', ite_eq_right hk'']
        exact FixedInterval.mem_zero

/-- For a value-only field, `leafExpr` encloses the formula at every time of the leaf and every
state in the walls. -/
theorem leafExpr_sound_val (F : FieldData) (S : FieldValSem F) (P : Array FixedInterval)
    (pc : PieceCert) (t1 t2 : ℤ)
    (p : Fin F.nParam → ℝ) (hp : S.pOK p)
    (hP : ∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0, 0⟩))
    (u : ℝ) (hu : FixedInterval.mem (u - (pc.u0 : ℝ) / 2 ^ 60) ⟨t1, t2⟩)
    (x : Fin F.nState → ℝ) (hx : ∀ j : Fin F.nState, pc.loR j u ≤ x j ∧ x j ≤ pc.hiR j u)
    (e : Expr) (I : FixedInterval) (hI : leafExpr F P e pc t1 t2 = some I) :
    FixedInterval.mem (evalR e (S.env u x p)) I := by
  simp only [leafExpr] at hI
  split at hI
  · exact absurd hI (by simp)
  · rename_i auxU hU
    exact evalI_sound e (slabEnv_sound_val F S P pc t1 t2 p hp hP u hu x hx auxU hU) hI

/-- Once the failure flag of `slabLeaves` is set it stays set. -/
private theorem slabLeaves_mono_aux_bad (F : FieldData) (P : Array FixedInterval)
    (e : Expr) (up : Bool)
    (pc : PieceCert) (a b : ℤ) :
    ∀ (cs : List ℤ) (acc : Option ℤ) (bad : Bool), bad = true →
    (slabLeaves F P e up pc a b cs (acc, bad)).2 = true := by
  intro cs
  induction cs with
  | nil => intro acc bad h; rw [slabLeaves.eq_1]; exact h
  | cons c tl ih =>
    intro acc bad h
    cases tl with
    | nil => rw [slabLeaves.eq_2]; exact h
    | cons c' rest =>
      subst h
      rw [slabLeaves.eq_3]
      by_cases hle : max a c ≤ min b c'
      · simp only [ite_eq_left hle]
        rcases _ : leafExpr F P e pc (max a c) (min b c') with _ | I
        · simp only
          exact ih acc true rfl
        · simp only
          exact ih _ true rfl
      · simp only [ite_eq_right hle]
        exact ih acc true rfl

/-- `slabLeaves` only moves an existing accumulator in the reading's direction. -/
private theorem slabLeaves_mono_aux_val (F : FieldData) (P : Array FixedInterval)
    (e : Expr) (up : Bool)
    (pc : PieceCert) (a b : ℤ) :
    ∀ (cs : List ℤ) (acc : Option ℤ) (bad : Bool) (w0 : ℤ), acc = some w0 →
      ∃ w', (slabLeaves F P e up pc a b cs (acc, bad)).1 = some w' ∧ SlabLE up w0 w' := by
  obtain ⟨hrefl, htrans, hcombL, -⟩ := slabLE_basic up
  intro cs
  induction cs with
  | nil => intro acc bad w0 h; subst h; exact ⟨w0, by rw [slabLeaves.eq_1], hrefl w0⟩
  | cons c tl ih =>
    intro acc bad w0 h
    subst h
    cases tl with
    | nil => exact ⟨w0, by rw [slabLeaves.eq_2], hrefl w0⟩
    | cons c' rest =>
      rw [slabLeaves.eq_3]
      by_cases hle : max a c ≤ min b c'
      · simp only [ite_eq_left hle]
        rcases _ : leafExpr F P e pc (max a c) (min b c') with _ | I
        · simp only
          exact ih (some w0) true w0 rfl
        · simp only
          obtain ⟨w', h1, h2⟩ := ih _ bad (slabComb up w0 (slabVal up I)) rfl
          exact ⟨w', h1, htrans _ _ _ (hcombL w0 (slabVal up I)) h2⟩
      · simp only [ite_eq_right hle]
        exact ih (some w0) bad w0 rfl

/-- `slabLeaves` keeps the failure flag and moves the accumulator only in the reading's direction.
-/
theorem slabLeaves_mono (F : FieldData) (P : Array FixedInterval) (e : Expr) (up : Bool)
    (pc : PieceCert) (a b : ℤ) :
    ∀ (cs : List ℤ) (st : Option ℤ × Bool),
      (st.2 = true → (slabLeaves F P e up pc a b cs st).2 = true) ∧
      (∀ w0, st.1 = some w0 → ∃ w', (slabLeaves F P e up pc a b cs st).1 =
        some w' ∧ SlabLE up w0 w') := by
  intro cs st
  obtain ⟨acc, bad⟩ := st
  exact ⟨slabLeaves_mono_aux_bad F P e up pc a b cs acc bad,
      slabLeaves_mono_aux_val F P e up pc a b cs acc bad⟩

/-- If `slabLeaves` does not fail, its result bounds `leafExpr` on every leaf that meets `[a, b]`.
-/
theorem slabLeaves_leaf (F : FieldData) (P : Array FixedInterval) (e : Expr) (up : Bool)
    (pc : PieceCert)
    (a b c1 c2 : ℤ)
    (post : List ℤ) (hle : max a c1 ≤ min b c2) :
    ∀ (pre : List ℤ) (st : Option ℤ × Bool),
      (slabLeaves F P e up pc a b (pre ++ c1 :: c2 :: post) st).2 = false →
      ∃ I w', leafExpr F P e pc (max a c1) (min b c2) = some I ∧
        (slabLeaves F P e up pc a b (pre ++ c1 :: c2 :: post) st).1 = some w' ∧
        SlabLE up (slabVal up I) w' := by
  obtain ⟨_, htrans, -, hcombR⟩ := slabLE_basic up
  intro pre
  induction pre with
  | nil =>
    intro st
    obtain ⟨acc, bad⟩ := st
    rw [List.nil_append, slabLeaves.eq_3]
    simp only [ite_eq_left hle]
    rcases _ : leafExpr F P e pc (max a c1) (min b c2) with _ | I
    · simp only
      intro hgood
      have hb := slabLeaves_mono_aux_bad F P e up pc a b (c2 :: post) acc true rfl
      rw [hb] at hgood
      exact absurd hgood (by decide)
    · simp only
      intro _
      cases acc with
      | none =>
        obtain ⟨w', h1, h2⟩ := slabLeaves_mono_aux_val F P e up pc a b (c2 :: post) _ bad
            (slabVal up I) rfl
        exact ⟨I, w', rfl, h1, h2⟩
      | some w =>
        obtain ⟨w', h1, h2⟩ :=
          slabLeaves_mono_aux_val F P e up pc a b (c2 :: post) _ bad
            (slabComb up w (slabVal up I)) rfl
        exact ⟨I, w', rfl, h1, htrans _ _ _ (hcombR w (slabVal up I)) h2⟩
  | cons d pre' ih =>
    intro st
    cases pre' with
    | nil =>
      rw [List.cons_append, List.nil_append, slabLeaves.eq_3]
      intro hgood
      exact ih _ hgood
    | cons e pre'' =>
      rw [List.cons_append, List.cons_append, slabLeaves.eq_3]
      intro hgood
      exact ih _ hgood

/-- Folding `slabLeaves` over pieces keeps the failure flag and moves the accumulator only in the
reading's direction. -/
theorem slabFold_mono (F : FieldData) (P : Array FixedInterval) (e : Expr) (up : Bool) (a b : ℤ) :
    ∀ (l : List PieceCert) (st : Option ℤ × Bool),
      (st.2 = true →
        (l.foldl (fun st pc ↦ slabLeaves F P e up pc (a - pc.u0) (b - pc.u0) pc.cuts st)
          st).2 = true) ∧
      (∀ w0, st.1 = some w0 →
        ∃ w',
          (l.foldl (fun st pc ↦ slabLeaves F P e up pc (a - pc.u0) (b - pc.u0) pc.cuts st) st).1 =
          some w' ∧ SlabLE up w0 w') := by
  obtain ⟨hrefl, htrans, -, -⟩ := slabLE_basic up
  intro l
  induction l with
  | nil => intro st; exact ⟨fun h ↦ h, fun w0 h ↦ ⟨w0, h, hrefl w0⟩⟩
  | cons pc l ih =>
    intro st
    rw [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := ih (slabLeaves F P e up pc (a - pc.u0) (b - pc.u0) pc.cuts st)
    obtain ⟨m1, m2⟩ := slabLeaves_mono F P e up pc (a - pc.u0) (b - pc.u0) pc.cuts st
    refine ⟨fun h ↦ ih1 (m1 h), fun w0 h ↦ ?_⟩
    obtain ⟨w1, h1, h2⟩ := m2 w0 h
    obtain ⟨w', h3, h4⟩ := ih2 w1 h1
    exact ⟨w', h3, htrans _ _ _ h2 h4⟩

/-- Soundness of `slabRead` for a value-only field, with no differential field semantics. -/
theorem slabRead_sound_val (F : FieldData) (S : FieldValSem F) (P : Array FixedInterval)
    (pcs : List PieceCert)
    (e : Expr) (up : Bool)
    (a b : ℤ) (hcov : covers pcs a b = true) (p : Fin F.nParam → ℝ) (hp : S.pOK p)
    (hP : ∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0, 0⟩)) (u : ℝ)
    (hu : FixedInterval.mem u ⟨a, b⟩)
    (x : Fin F.nState → ℝ) (hx : ∀ k : Fin F.nState, tubeLo pcs k u ≤ x k ∧ x k ≤ tubeHi pcs k u)
    (v : ℤ) (hv : slabRead F P pcs e up a b = some v) :
    (up = true → evalR e (S.env u x p) ≤ (v : ℝ) / 2 ^ 60) ∧
    (up = false → (v : ℝ) / 2 ^ 60 ≤ evalR e (S.env u x p)) := by
  obtain ⟨hrefl, htrans, -, -⟩ := slabLE_basic up
  have h20 : (0 : ℝ) < 2 ^ 60 := by positivity
  obtain ⟨hsa, hsb⟩ := hu
  dsimp only at hsa hsb
  cases pcs with
  | nil => simp [covers] at hcov
  | cons pc0 rest =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hcov
    obtain ⟨⟨hu0a, hck0⟩, hgo⟩ := hcov
    have hu0 : ((pc0.u0 : ℤ) : ℝ) ≤ u * 2 ^ 60 := le_trans (by exact_mod_cast hu0a) hsa
    have hall := supHi_infLo_sound_aux_allcuts b rest pc0 hgo hck0
    obtain ⟨q, hq, hq1, hq2⟩ := supHi_infLo_sound_aux_exists b (u * 2 ^ 60) hsb rest pc0 hgo hu0
    have hsome : (pieceAt (pc0 :: rest) u).isSome := by
      unfold pieceAt
      rw [List.find?_isSome]
      refine ⟨q, hq, ?_⟩
      rw [decide_eq_true_eq]
      constructor
      · rw [div_le_iff₀ h20]; exact hq1
      · rw [le_div_iff₀ h20]; exact hq2
    obtain ⟨pcS, hpS⟩ := Option.isSome_iff_exists.1 hsome
    have hfind : (pc0 :: rest).find? (fun pc ↦ decide (((pc.u0 : ℤ) : ℝ) / 2 ^ 60 ≤ u ∧
        u ≤ ((pc.u0 + pc.len : ℤ) : ℝ) / 2 ^ 60)) = some pcS := hpS
    have hmemS := List.mem_of_find?_eq_some hfind
    have hpredS := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpredS
    obtain ⟨hS1, hS2⟩ := hpredS
    rw [div_le_iff₀ h20] at hS1
    rw [le_div_iff₀ h20] at hS2
    push_cast at hS2
    have hckS := hall pcS hmemS
    have hx' : ∀ j : Fin F.nState, pcS.loR j u ≤ x j ∧ x j ≤ pcS.hiR j u := by
      intro j
      have h := hx j
      simp only [tubeLo, tubeHi, hpS] at h
      exact h
    have et : (u - (pcS.u0 : ℝ) / 2 ^ 60) * 2 ^ 60 = u * 2 ^ 60 - (pcS.u0 : ℝ) := by field_simp
    simp only [cutsOK] at hckS
    split at hckS
    · exact absurd hckS (by simp)
    · rename_i c0 cs hcuts
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hckS
      obtain ⟨⟨hc0, hlen⟩, hgoS⟩ := hckS
      have hne : cs ≠ [] := by
        intro h; subst h
        simp only [cutsOK.go, decide_eq_true_eq] at hgoS
        omega
      have hlenR : u * 2 ^ 60 - (pcS.u0 : ℝ) ≤ (pcS.len : ℝ) := by linarith
      obtain ⟨pre, post, c1, c2, hsplit, hc1, hc2⟩ :=
        supHi_infLo_sound_aux_leaf pcS (u * 2 ^ 60 - (pcS.u0 : ℝ)) hlenR cs c0 hgoS
          (by rw [hc0]; push_cast; linarith) hne
      have ht1 : ((max (a - pcS.u0) c1 : ℤ) : ℝ) ≤ u * 2 ^ 60 - (pcS.u0 : ℝ) := by
        rw [Int.cast_max]; exact max_le (by push_cast; linarith) hc1
      have ht2 : u * 2 ^ 60 - (pcS.u0 : ℝ) ≤ ((min (b - pcS.u0) c2 : ℤ) : ℝ) := by
        rw [Int.cast_min]; exact le_min (by push_cast; linarith) hc2
      have hle : max (a - pcS.u0) c1 ≤ min (b - pcS.u0) c2 := by exact_mod_cast ht1.trans ht2
      have hτ : FixedInterval.mem (u - (pcS.u0 : ℝ) / 2 ^ 60)
          ⟨max (a - pcS.u0) c1, min (b - pcS.u0) c2⟩ := by
        refine ⟨?_, ?_⟩
        · dsimp only; rw [et]; exact ht1
        · dsimp only; rw [et]; exact ht2
      have hcutsS : pcS.cuts = pre ++ c1 :: c2 :: post := by rw [hcuts, hsplit]
      obtain ⟨ppre, ppost, hps⟩ := List.append_of_mem hmemS
      have hfold : (pc0 :: rest).foldl (fun st pc ↦
          slabLeaves F P e up pc (a - pc.u0) (b - pc.u0) pc.cuts st) (none, false) =
          ppost.foldl (fun st pc ↦ slabLeaves F P e up pc (a - pc.u0) (b - pc.u0) pc.cuts st)
            (slabLeaves F P e up pcS (a - pcS.u0) (b - pcS.u0) (pre ++ c1 :: c2 :: post)
              (ppre.foldl (fun st pc ↦ slabLeaves F P e up pc (a - pc.u0) (b - pc.u0) pc.cuts st)
                (none, false))) := by
        rw [hps, List.foldl_append, List.foldl_cons, hcutsS]
      simp only [slabRead] at hv
      rw [hfold] at hv
      generalize hst0 : ppre.foldl (fun st pc ↦
          slabLeaves F P e up pc (a - pc.u0) (b - pc.u0) pc.cuts st) (none, false) = st0 at hv
      split_ifs at hv with hbad
      · obtain ⟨fb, fm⟩ := slabFold_mono F P e up a b ppost
          (slabLeaves F P e up pcS (a - pcS.u0) (b - pcS.u0) (pre ++ c1 :: c2 :: post) st0)
        have hgood :
            (slabLeaves F P e up pcS (a - pcS.u0) (b - pcS.u0) (pre ++ c1 :: c2 :: post) st0).2 =
            false := by
          cases hst :
              (slabLeaves F P e up pcS (a - pcS.u0) (b - pcS.u0)
                (pre ++ c1 :: c2 :: post) st0).2 with
          | false => rfl
          | true => exact absurd (fb hst) hbad
        obtain ⟨I, w1, hI, hw1, hle1⟩ :=
          slabLeaves_leaf F P e up pcS (a - pcS.u0) (b - pcS.u0) c1 c2 post hle pre st0 hgood
        obtain ⟨w', hw', hle2⟩ := fm w1 hw1
        rw [hw'] at hv
        have hvw : w' = v := Option.some.inj hv
        subst hvw
        obtain ⟨hm1, hm2⟩ := leafExpr_sound_val F S P pcS _ _ p hp hP u hτ x hx' e I hI
        have hle3 := htrans _ _ _ hle1 hle2
        cases up
        · refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
          have hc' : w' ≤ I.lo := hle3
          have hc : (w' : ℝ) ≤ ((I.lo : ℤ) : ℝ) := by exact_mod_cast hc'
          rw [div_le_iff₀ h20]
          exact hc.trans hm1
        · refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
          have hc' : I.hi ≤ w' := hle3
          have hc : ((I.hi : ℤ) : ℝ) ≤ (w' : ℝ) := by exact_mod_cast hc'
          rw [le_div_iff₀ h20]
          exact hm2.trans hc

/-- `slabSupInfExpr_sound` for a value-only field. -/
theorem slabSupInfExpr_sound_val (F : FieldData) (S : FieldValSem F) (P : Array FixedInterval)
    (pcs : List PieceCert) (e : Expr)
    (a b : ℤ) (hcov : covers pcs a b = true) (p : Fin F.nParam → ℝ) (hp : S.pOK p)
    (hP : ∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0, 0⟩)) (u : ℝ)
    (hu : FixedInterval.mem u ⟨a, b⟩)
    (x : Fin F.nState → ℝ) (hx : ∀ k : Fin F.nState, tubeLo pcs k u ≤ x k ∧ x k ≤ tubeHi pcs k u) :
    (∀ v, slabSupExpr F P pcs e a b = some v → evalR e (S.env u x p) ≤ (v : ℝ) / 2 ^ 60) ∧
    (∀ v, slabInfExpr F P pcs e a b = some v → (v : ℝ) / 2 ^ 60 ≤ evalR e (S.env u x p)) := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · exact (slabRead_sound_val F S P pcs e true a b hcov p hp hP u hu x hx v hv).1 rfl
  · exact (slabRead_sound_val F S P pcs e false a b hcov p hp hP u hu x hx v hv).2 rfl

/-- Upper and lower readings of a formula under differential field semantics. -/
theorem slabSupInfExpr_sound (F : FieldData) (S : FieldSem F) (P : Array FixedInterval)
    (pcs : List PieceCert) (e : Expr)
    (a b : ℤ) (hcov : covers pcs a b = true) (p : Fin F.nParam → ℝ) (hp : S.pOK p)
    (hP : ∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0, 0⟩)) (u : ℝ)
    (hu : FixedInterval.mem u ⟨a, b⟩)
    (x : Fin F.nState → ℝ) (hx : ∀ k : Fin F.nState, tubeLo pcs k u ≤ x k ∧ x k ≤ tubeHi pcs k u) :
    (∀ v, slabSupExpr F P pcs e a b = some v → evalR e (S.env u x p) ≤ (v : ℝ) / 2 ^ 60) ∧
    (∀ v, slabInfExpr F P pcs e a b = some v → (v : ℝ) / 2 ^ 60 ≤ evalR e (S.env u x p)) :=
  slabSupInfExpr_sound_val F S.toVal P pcs e a b hcov p hp hP u hu x hx

end BoussinesqBlowup.Num
