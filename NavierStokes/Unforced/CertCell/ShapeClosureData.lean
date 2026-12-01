/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeSplineAgree
public import NavierStokes.Unforced.CertCell.ShapeSplineConj
public import NavierStokes.Unforced.CertCell.ShapeSplineReflect
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.GivenShape

/-!
# Key data given once per orbit extend to data closed under conjugation and flip

Valid data of a shape field have keys closed under `negKey` and `flipKey`, with amplitudes related
by conjugation and reflection, while a cell system gives the amplitude of one key per orbit.
`Breakdown.CertCell.GivenShape.closureDataValid` shows that the extension to all orbits is valid: if
`IsGivenKeyData S given`, then `closureData S given` satisfies `IsTimeFieldData`. When one of these
maps or their composition fixes a key, the conditions of `IsGivenKeyData` make the extended
amplitude independent of the choice, up to agreement of splines.
`Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` uses the theorem.

## Motivation

A field defined from shape data is real and commutes with the flip only if its keys come
in orbits: a key, its negative, its flip and the negative of its flip, with amplitudes
related by conjugation and reflection. A cell system gives the amplitude of one key per
orbit. This module proves that the data extended to all orbits are valid time field data.
It serves the given field of the cell layer (question `unforced`).

## The idea

On keys, `negKey` and `flipKey` are commuting involutions. On amplitudes they act by `conj`
(conjugate the coefficients of the four splines and the axis coefficient) and by `reflect`
(reflect each spline in the variable `x`, with a sign for the odd ones). `orbitMove a b`
applies the first if `a` holds and the second if `b` holds; `ampMove a b` does the same on
amplitudes. The closure of a set `S` of keys consists of all moves of keys of `S`, and
`closureAmp` gives a moved key the moved amplitude. Splines are compared by `SplineAgrees`
(same mesh, same pieces), an equivalence relation that is compatible with `conj` and
`reflect`; these two are involutions that commute up to agreement. A key can be fixed by a
move, for example a key of angular index zero by the flip. Then the conditions
`stream_odd`, `swirl_odd`, `self_conj` and `self_conj_flip` of `IsGivenKeyData` say that
the given amplitude agrees with its moved version, so the amplitude of the closure does
not depend on the move chosen. The join classes of the splines, the orders and the
vanishing at the chart origin are kept by both operations.

## Main results

* **all** `Breakdown.CertCell.GivenShape.closureDataValid`: the proposition
  `ClosureDataValid`. For every finite set `S` of keys and amplitudes `given` with
  `IsGivenKeyData S given`, the data `closureData S given` satisfy `IsTimeFieldData`.
* **all** `Breakdown.CertCell.GivenShape.closureDataValid_of_rules`: the same from
  `SplineAgreementRules`, `SplineReflection` and `SplineConjugation`.
* **definition** `Breakdown.CertCell.GivenShape.Internal.Closure.orbitMove`,
  `Breakdown.CertCell.GivenShape.Internal.Closure.ampMove`: the four moves on keys and on
  amplitudes, indexed by two Booleans.
* **definition** `Breakdown.CertCell.GivenShape.Internal.Closure.IsAmpRel`: a relation on
  amplitudes that is an equivalence, is kept by `conj` and `reflect`, and for which these
  are involutions that commute.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.Closure.mem_orbitClosure`,
  `Breakdown.CertCell.GivenShape.Internal.Closure.closureAmp_eq`: a key is in the closure
  of `S` if and only if some move of it is in `S`, and then its closure amplitude is the
  moved amplitude of that key for some such move.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.Closure.closureAmp_move_rel`: under the
  standing assumptions of its section, the closure amplitude of a moved key is related to
  the moved closure amplitude.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.Closure.joined_reflect_conj`: under
  `SplineReflection` and `SplineConjugation`, the conjugate, the reflection and the
  reflection of the conjugate of a joined spline of class `(p, q)` are joined splines of
  class `(p, q)`.

The other 41 public declarations are steps: the group rules for the moves, the equivalence
and compatibility rules for `SplineAgrees`, the two relations used for keys of nonzero and
of zero angular index, and the invariance of orders, join classes and origin values.

## Relations

`Breakdown.CertCell.GivenShape.IsGivenKeyData` is defined in
`NavierStokes.Unforced.CertCell.ShapeDefs`, the closure in
`NavierStokes.Unforced.CertCell.StatementDefs`, and the proposition in
`NavierStokes.Unforced.CertCell.ShapeStatements`. The module uses the spline rules of
`NavierStokes.Unforced.CertCell.ShapeSplineAgree`,
`NavierStokes.Unforced.CertCell.ShapeSplineConj` and
`NavierStokes.Unforced.CertCell.ShapeSplineReflect`. `closureDataValid` is used by
`NavierStokes.Unforced.CertCell.CellLayerJunctions`.

## What stays open

Nothing: the statement holds for all given key data. That the data of a cell system
satisfy `IsGivenKeyData` follows from its jet conditions in another module.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellCount atFirst)

namespace Internal

namespace Closure

theorem flipKey_negKey (κ : FieldKey) : κ.flipKey.negKey = κ.negKey.flipKey := by
  obtain ⟨⟨a, b⟩, p⟩ := κ
  show FieldKey.mk (-(-a, b - a)) (-p) = FieldKey.mk (-(-(a, b)).1, (-(a, b)).2 - (-(a, b)).1) (-p)
  congr 1
  ext
  · rfl
  · show -(b - a) = -b - -a
    ring

def orbitMove : Bool → Bool → FieldKey → FieldKey
  | false, false, κ => κ
  | true, false, κ => κ.negKey
  | false, true, κ => κ.flipKey
  | true, true, κ => κ.flipKey.negKey

def ampMove : Bool → Bool → KeyAmp → KeyAmp
  | false, false, A => A
  | true, false, A => A.conj
  | false, true, A => A.reflect
  | true, true, A => A.conj.reflect

theorem xor_xor_cancel (a c : Bool) : xor (xor a c) c = a := by
  cases a <;> cases c <;> rfl

theorem xor_xor_cancel_left (a c : Bool) : xor a (xor a c) = c := by
  cases a <;> cases c <;> rfl

theorem orbitMove_orbitMove (a b c d : Bool) (κ : FieldKey) :
    orbitMove a b (orbitMove c d κ) = orbitMove (xor a c) (xor b d) κ := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [orbitMove, negKey_negKey, flipKey_flipKey, flipKey_negKey]

theorem orbitMove_self (a b : Bool) (κ : FieldKey) : orbitMove a b (orbitMove a b κ) = κ := by
  cases a <;> cases b <;> simp [orbitMove, negKey_negKey, flipKey_flipKey, flipKey_negKey]

theorem orbitMove_shift (a b c d : Bool) (κ : FieldKey) :
    orbitMove (xor a c) (xor b d) (orbitMove c d κ) = orbitMove a b κ := by
  rw [orbitMove_orbitMove, xor_xor_cancel, xor_xor_cancel]

theorem fst_orbitMove_eq_zero (a b : Bool) (κ : FieldKey) :
    (orbitMove a b κ).label.1 = 0 ↔ κ.label.1 = 0 := by
  cases a <;> cases b <;> simp [orbitMove, FieldKey.negKey, FieldKey.flipKey, labelFlip]

theorem orbitMove_of_fst_eq_zero (a b : Bool) {κ : FieldKey} (h : κ.label.1 = 0) :
    orbitMove a b κ = orbitMove a false κ := by
  cases a <;> cases b <;> simp [orbitMove, flipKey_of_typeTwo h]

theorem mem_orbitClosure {S : Finset FieldKey} {κ : FieldKey} :
    κ ∈ orbitClosure S ↔ ∃ a b, orbitMove a b κ ∈ S := by
  have key : ∀ a b, (∃ ν ∈ S, orbitMove a b ν = κ) ↔ orbitMove a b κ ∈ S := by
    intro a b
    constructor
    · rintro ⟨ν, hν, rfl⟩
      rwa [orbitMove_self]
    · intro h
      exact ⟨_, h, orbitMove_self a b κ⟩
  unfold orbitClosure
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨false, false, h⟩
    · exact ⟨true, false, (key true false).1 h⟩
    · exact ⟨false, true, (key false true).1 h⟩
    · exact ⟨true, true, (key true true).1 h⟩
  · rintro ⟨a, b, h⟩
    cases a <;> cases b
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr ((key false true).2 h))
    · exact Or.inl (Or.inl (Or.inr ((key true false).2 h)))
    · exact Or.inr ((key true true).2 h)

theorem orbitMove_mem {S : Finset FieldKey} {κ : FieldKey} (c d : Bool) (h : κ ∈ orbitClosure S) :
    orbitMove c d κ ∈ orbitClosure S := by
  obtain ⟨a, b, hab⟩ := mem_orbitClosure.1 h
  exact mem_orbitClosure.2 ⟨xor a c, xor b d, by rw [orbitMove_shift]; exact hab⟩

theorem closureAmp_eq {S : Finset FieldKey} (given : FieldKey → KeyAmp) {κ : FieldKey}
    (hκ : κ ∈ orbitClosure S) :
    ∃ a b, orbitMove a b κ ∈ S ∧ closureAmp S given κ = ampMove a b (given (orbitMove a b κ)) := by
  unfold closureAmp
  split_ifs with h1 h2 h3
  · exact ⟨false, false, h1, rfl⟩
  · exact ⟨true, false, h2, rfl⟩
  · exact ⟨false, true, h3, rfl⟩
  · obtain ⟨a, b, h⟩ := mem_orbitClosure.1 hκ
    cases a <;> cases b
    · exact (h1 h).elim
    · exact (h3 h).elim
    · exact (h2 h).elim
    · exact ⟨true, true, h, rfl⟩

theorem orbitMove_eq_of_mem {S : Finset FieldKey} {given : FieldKey → KeyAmp} (hS : IsGivenKeyData S given)
    {ν : FieldKey} (hν : ν ∈ S) (a b : Bool) (h : orbitMove a b ν ∈ S) : orbitMove a b ν = ν := by
  cases a <;> cases b
  · rfl
  · exact hS.one_per_orbit ν hν _ h (Or.inr (Or.inl rfl))
  · exact hS.one_per_orbit ν hν _ h (Or.inl rfl)
  · exact hS.one_per_orbit ν hν _ h (Or.inr (Or.inr rfl))

/-- A relation `R` on amplitudes that is an equivalence and is kept by `conj` and `reflect`, which
are involutions that commute up to `R`. That is, `R A.conj.conj A`, `R A.reflect.reflect A` and
`R A.reflect.conj A.conj.reflect` for every amplitude `A`. -/
structure IsAmpRel (R : KeyAmp → KeyAmp → Prop) : Prop where
  refl : ∀ A : KeyAmp, R A A
  symm : ∀ {A B : KeyAmp}, R A B → R B A
  trans : ∀ {A B C : KeyAmp}, R A B → R B C → R A C
  conj : ∀ {A B : KeyAmp}, R A B → R A.conj B.conj
  reflect : ∀ {A B : KeyAmp}, R A B → R A.reflect B.reflect
  conj_conj : ∀ A : KeyAmp, R A.conj.conj A
  reflect_reflect : ∀ A : KeyAmp, R A.reflect.reflect A
  conj_reflect : ∀ A : KeyAmp, R A.reflect.conj A.conj.reflect

theorem ampMove_congr {R : KeyAmp → KeyAmp → Prop} (hR : IsAmpRel R) (a b : Bool) {A B : KeyAmp}
    (h : R A B) : R (ampMove a b A) (ampMove a b B) := by
  cases a <;> cases b
  · exact h
  · exact hR.reflect h
  · exact hR.conj h
  · exact hR.reflect (hR.conj h)

theorem ampMove_ampMove {R : KeyAmp → KeyAmp → Prop} (hR : IsAmpRel R) (a b c d : Bool) (A : KeyAmp) :
    R (ampMove a b (ampMove c d A)) (ampMove (xor a c) (xor b d) A) := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact hR.refl A
  · exact hR.refl A.reflect
  · exact hR.refl A.conj
  · exact hR.refl A.conj.reflect
  · exact hR.refl A.reflect
  · exact hR.reflect_reflect A
  · exact hR.refl A.conj.reflect
  · exact hR.reflect_reflect A.conj
  · exact hR.refl A.conj
  · exact hR.conj_reflect A
  · exact hR.conj_conj A
  · exact hR.trans (hR.conj_reflect A.conj) (hR.reflect (hR.conj_conj A))
  · exact hR.refl A.conj.reflect
  · exact hR.trans (hR.reflect (hR.conj_reflect A)) (hR.reflect_reflect A.conj)
  · exact hR.reflect (hR.conj_conj A)
  · exact hR.trans (hR.reflect (hR.conj_reflect A.conj)) (hR.trans (hR.reflect_reflect _) (hR.conj_conj A))

section Orbit

variable {R : KeyAmp → KeyAmp → Prop} {S : Finset FieldKey} {given : FieldKey → KeyAmp}
  (hR : IsAmpRel R) (hS : IsGivenKeyData S given) (T : FieldKey → Prop)
  (hT : ∀ a b κ, T (orbitMove a b κ) ↔ T κ)
  (hstab : ∀ ν ∈ S, T ν → ∀ a b, orbitMove a b ν = ν → R (given ν) (ampMove a b (given ν)))

include hR hS hT hstab

theorem closureAmp_rel {κ : FieldKey} (hκ : κ ∈ orbitClosure S) (hTκ : T κ) (a b : Bool)
    (hab : orbitMove a b κ ∈ S) : R (closureAmp S given κ) (ampMove a b (given (orbitMove a b κ))) := by
  obtain ⟨c, d, hcd, heq⟩ := closureAmp_eq given hκ
  rw [heq]
  have hmove : orbitMove a b κ = orbitMove (xor a c) (xor b d) (orbitMove c d κ) :=
    (orbitMove_shift a b c d κ).symm
  have hfix : orbitMove (xor a c) (xor b d) (orbitMove c d κ) = orbitMove c d κ :=
    orbitMove_eq_of_mem hS hcd _ _ (by rw [← hmove]; exact hab)
  have hst := hstab _ hcd ((hT c d κ).2 hTκ) _ _ hfix
  rw [hmove, hfix]
  have h2 := ampMove_ampMove hR a b (xor a c) (xor b d) (given (orbitMove c d κ))
  rw [xor_xor_cancel_left, xor_xor_cancel_left] at h2
  exact hR.symm (hR.trans (ampMove_congr hR a b hst) h2)

/-- The closure amplitude of a moved key is related by `R` to the moved closure amplitude. That is,
`R (closureAmp S given (orbitMove c d κ)) (ampMove c d (closureAmp S given κ))` for
`κ ∈ orbitClosure S` with `T κ` and all `c`, `d`. Here `IsAmpRel R`, `IsGivenKeyData S given`, the
property `T` is kept by every `orbitMove a b`, and `R (given ν) (ampMove a b (given ν))` for every
`ν ∈ S` with `T ν` and every move with `orbitMove a b ν = ν`. -/
theorem closureAmp_move_rel {κ : FieldKey} (hκ : κ ∈ orbitClosure S) (hTκ : T κ) (c d : Bool) :
    R (closureAmp S given (orbitMove c d κ)) (ampMove c d (closureAmp S given κ)) := by
  obtain ⟨a, b, hab⟩ := mem_orbitClosure.1 hκ
  have h1 := closureAmp_rel hR hS T hT hstab (orbitMove_mem c d hκ) ((hT c d κ).2 hTκ) (xor a c) (xor b d)
    (by rw [orbitMove_shift]; exact hab)
  rw [orbitMove_shift] at h1
  have h0 := closureAmp_rel hR hS T hT hstab hκ hTκ a b hab
  have h3 := ampMove_ampMove hR c d a b (given (orbitMove a b κ))
  rw [Bool.xor_comm c a, Bool.xor_comm d b] at h3
  exact hR.trans h1 (hR.symm (hR.trans (ampMove_congr hR c d h0) h3))

end Orbit

theorem ampMove_lowOrder (a b : Bool) (A : KeyAmp) : (ampMove a b A).lowOrder = A.lowOrder := by
  cases a <;> cases b <;> rfl

theorem ampMove_highOrder (a b : Bool) (A : KeyAmp) : (ampMove a b A).highOrder = A.highOrder := by
  cases a <;> cases b <;> rfl

section Rules

variable (hA : SplineAgreementRules)
include hA

theorem agrees_refl' (S : Spline) : SplineAgrees S S := (hA 0 0 false S S S).1

theorem agrees_symm' {S T : Spline} (h : SplineAgrees S T) : SplineAgrees T S := (hA 0 0 false S T S).2.1 h

theorem agrees_trans' {S T U : Spline} (h1 : SplineAgrees S T) (h2 : SplineAgrees T U) : SplineAgrees S U :=
  (hA 0 0 false S T U).2.2.1 h1 h2

theorem agrees_conj' {S T : Spline} (h : SplineAgrees S T) : SplineAgrees S.conj T.conj :=
  ((hA 0 0 false S T S).2.2.2.1 h).1

theorem agrees_reflect' (odd : Bool) {S T : Spline} (h : SplineAgrees S T) :
    SplineAgrees (reflectSpline odd S) (reflectSpline odd T) :=
  ((hA 0 0 odd S T S).2.2.2.1 h).2

theorem agrees_conj_conj' (S : Spline) : SplineAgrees S.conj.conj S := (hA 0 0 false S S S).2.2.2.2.1

theorem agrees_reflect_reflect' (odd : Bool) (S : Spline) :
    SplineAgrees (reflectSpline odd (reflectSpline odd S)) S := (hA 0 0 odd S S S).2.2.2.2.2.1

theorem agrees_reflect_conj' (odd : Bool) (S : Spline) :
    SplineAgrees (reflectSpline odd S).conj (reflectSpline odd S.conj) := (hA 0 0 odd S S S).2.2.2.2.2.2.1

theorem joined_of_agrees' {a b : ℕ} {S T : Spline} (h : SplineAgrees S T) (hS : IsJoinedSpline a b S) :
    IsJoinedSpline a b T := (hA a b false S T S).2.2.2.2.2.2.2.1 h hS

end Rules

abbrev TypeOneRel (A B : KeyAmp) : Prop :=
  SplineAgrees A.radial B.radial ∧ SplineAgrees A.polar B.polar ∧ A.lowOrder = B.lowOrder ∧
    A.highOrder = B.highOrder

abbrev TypeTwoRel (A B : KeyAmp) : Prop :=
  SplineAgrees A.stream B.stream ∧ SplineAgrees A.swirl B.swirl ∧ A.axisCoef = B.axisCoef ∧
    A.lowOrder = B.lowOrder ∧ A.highOrder = B.highOrder

theorem isAmpRel_typeOne (hA : SplineAgreementRules) : IsAmpRel TypeOneRel where
  refl _ := ⟨agrees_refl' hA _, agrees_refl' hA _, rfl, rfl⟩
  symm h := ⟨agrees_symm' hA h.1, agrees_symm' hA h.2.1, h.2.2.1.symm, h.2.2.2.symm⟩
  trans h1 h2 := ⟨agrees_trans' hA h1.1 h2.1, agrees_trans' hA h1.2.1 h2.2.1, h1.2.2.1.trans h2.2.2.1,
    h1.2.2.2.trans h2.2.2.2⟩
  conj h := ⟨agrees_conj' hA h.1, agrees_conj' hA h.2.1, h.2.2.1, h.2.2.2⟩
  reflect h := ⟨agrees_reflect' hA false h.1, agrees_reflect' hA true h.2.1, h.2.2.1, h.2.2.2⟩
  conj_conj _ := ⟨agrees_conj_conj' hA _, agrees_conj_conj' hA _, rfl, rfl⟩
  reflect_reflect _ := ⟨agrees_reflect_reflect' hA false _, agrees_reflect_reflect' hA true _, rfl, rfl⟩
  conj_reflect _ := ⟨agrees_reflect_conj' hA false _, agrees_reflect_conj' hA true _, rfl, rfl⟩

theorem isAmpRel_typeTwo (hA : SplineAgreementRules) : IsAmpRel TypeTwoRel where
  refl _ := ⟨agrees_refl' hA _, agrees_refl' hA _, rfl, rfl, rfl⟩
  symm h := ⟨agrees_symm' hA h.1, agrees_symm' hA h.2.1, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩
  trans h1 h2 := ⟨agrees_trans' hA h1.1 h2.1, agrees_trans' hA h1.2.1 h2.2.1, h1.2.2.1.trans h2.2.2.1,
    h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩
  conj h := ⟨agrees_conj' hA h.1, agrees_conj' hA h.2.1, congrArg (starRingEnd ℂ) h.2.2.1, h.2.2.2.1,
    h.2.2.2.2⟩
  reflect h := ⟨agrees_reflect' hA true h.1, agrees_reflect' hA true h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  conj_conj _ := ⟨agrees_conj_conj' hA _, agrees_conj_conj' hA _, Complex.conj_conj _, rfl, rfl⟩
  reflect_reflect _ := ⟨agrees_reflect_reflect' hA true _, agrees_reflect_reflect' hA true _, rfl, rfl, rfl⟩
  conj_reflect _ := ⟨agrees_reflect_conj' hA true _, agrees_reflect_conj' hA true _, rfl, rfl, rfl⟩

theorem stab_typeOne (hA : SplineAgreementRules) {S : Finset FieldKey} {given : FieldKey → KeyAmp}
    (hS : IsGivenKeyData S given) :
    ∀ ν ∈ S, ν.label.1 ≠ 0 → ∀ a b, orbitMove a b ν = ν → TypeOneRel (given ν) (ampMove a b (given ν)) := by
  intro ν hν h1 a b hfix
  cases a <;> cases b
  · exact (isAmpRel_typeOne hA).refl _
  · have h := congrArg (fun κ : FieldKey => κ.label.1) hfix
    change -ν.label.1 = ν.label.1 at h
    exact absurd (by omega) h1
  · have h := congrArg (fun κ : FieldKey => κ.label.1) hfix
    change -ν.label.1 = ν.label.1 at h
    exact absurd (by omega) h1
  · obtain ⟨hr, hp⟩ := hS.self_conj_flip ν hν h1 hfix
    exact ⟨hr, hp, rfl, rfl⟩

theorem stab_typeTwo (hA : SplineAgreementRules) {S : Finset FieldKey} {given : FieldKey → KeyAmp}
    (hS : IsGivenKeyData S given) :
    ∀ ν ∈ S, ν.label.1 = 0 → ∀ a b, orbitMove a b ν = ν → TypeTwoRel (given ν) (ampMove a b (given ν)) := by
  intro ν hν h0 a b hfix
  have hodd : TypeTwoRel (given ν) (given ν).reflect :=
    ⟨hS.stream_odd ν hν h0, hS.swirl_odd ν hν h0, rfl, rfl, rfl⟩
  have hconj : ν.negKey = ν → TypeTwoRel (given ν) (given ν).conj := by
    intro hn
    obtain ⟨hs, hw, ha⟩ := hS.self_conj ν hν hn
    exact ⟨hs, hw, ha.symm, rfl, rfl⟩
  cases a <;> cases b
  · exact (isAmpRel_typeTwo hA).refl _
  · exact hodd
  · exact hconj hfix
  · have hn : ν.negKey = ν := by
      change ν.flipKey.negKey = ν at hfix
      rwa [flipKey_of_typeTwo h0] at hfix
    exact (isAmpRel_typeTwo hA).trans hodd ((isAmpRel_typeTwo hA).reflect (hconj hn))

theorem fullMesh_cellCount_pos {M : CellCert.GivenFields.TensorMesh} (h : IsFullMesh M) :
    0 < cellCount M.tBreaks := by
  have h1 := h.t_first
  have h2 := h.t_last
  generalize M.tBreaks = l at h1 h2 ⊢
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h1
  · simp at h1 h2
    rw [h1] at h2
    norm_num at h2
  · simp only [cellCount, List.length_cons]
    omega

theorem atFirst_zero_map_conj (P : MvPolynomial (Fin 2) ℂ) :
    atFirst 0 (MvPolynomial.map (starRingEnd ℂ) P) = MvPolynomial.map (starRingEnd ℂ) (atFirst 0 P) := by
  unfold atFirst
  rw [MvPolynomial.map_bind₁]
  congr 2
  funext k
  split_ifs <;> simp

theorem origin_of_agrees {U V : Spline} (h : SplineAgrees U V) (hV : IsFullMesh V.mesh)
    (h0 : ∀ j < cellCount V.mesh.xBreaks, atFirst 0 (V.piece 0 j) = 0) :
    ∀ j < cellCount U.mesh.xBreaks, atFirst 0 (U.piece 0 j) = 0 := by
  intro j hj
  have hm := h.mesh_eq
  have ht : 0 < cellCount U.mesh.tBreaks := by
    rw [hm]
    exact fullMesh_cellCount_pos hV
  rw [h.piece_eq 0 ht j hj]
  exact h0 j (by rw [← hm]; exact hj)

theorem origin_conj {V : Spline} (h0 : ∀ j < cellCount V.mesh.xBreaks, atFirst 0 (V.piece 0 j) = 0) :
    ∀ j < cellCount V.conj.mesh.xBreaks, atFirst 0 (V.conj.piece 0 j) = 0 := by
  intro j hj
  change atFirst 0 (MvPolynomial.map (starRingEnd ℂ) (V.piece 0 j)) = 0
  rw [atFirst_zero_map_conj, h0 j hj, map_zero]

section Classes

variable (hR : SplineReflection) (hC : SplineConjugation)
include hR hC

/-- If `SplineReflection` and `SplineConjugation`, then conjugation and reflection keep the class of
a joined spline. That is, `IsJoinedSpline p q U` implies `IsJoinedSpline p q U.conj`,
`IsJoinedSpline p q (reflectSpline odd U)` and `IsJoinedSpline p q (reflectSpline odd U.conj)`. -/
theorem joined_reflect_conj {p q : ℕ} (odd : Bool) {U : Spline} (h : IsJoinedSpline p q U) :
    IsJoinedSpline p q U.conj ∧ IsJoinedSpline p q (reflectSpline odd U) ∧
      IsJoinedSpline p q (reflectSpline odd U.conj) :=
  ⟨(hC p q U h).1, (hR p q odd U h).1, (hR p q odd U.conj (hC p q U h).1).1⟩

theorem ampMove_radial {p q : ℕ} (a b : Bool) {A : KeyAmp} (h : IsJoinedSpline p q A.radial) :
    IsJoinedSpline p q (ampMove a b A).radial := by
  have := joined_reflect_conj hR hC false h
  cases a <;> cases b
  · exact h
  · exact this.2.1
  · exact this.1
  · exact this.2.2

theorem ampMove_polar {p q : ℕ} (a b : Bool) {A : KeyAmp} (h : IsJoinedSpline p q A.polar) :
    IsJoinedSpline p q (ampMove a b A).polar := by
  have := joined_reflect_conj hR hC true h
  cases a <;> cases b
  · exact h
  · exact this.2.1
  · exact this.1
  · exact this.2.2

theorem ampMove_stream {p q : ℕ} (a b : Bool) {A : KeyAmp} (h : IsJoinedSpline p q A.stream) :
    IsJoinedSpline p q (ampMove a b A).stream := by
  have := joined_reflect_conj hR hC true h
  cases a <;> cases b
  · exact h
  · exact this.2.1
  · exact this.1
  · exact this.2.2

theorem ampMove_swirl {p q : ℕ} (a b : Bool) {A : KeyAmp} (h : IsJoinedSpline p q A.swirl) :
    IsJoinedSpline p q (ampMove a b A).swirl := by
  have := joined_reflect_conj hR hC true h
  cases a <;> cases b
  · exact h
  · exact this.2.1
  · exact this.1
  · exact this.2.2

end Classes

end Closure

end Internal

open Internal.Closure in
/-- Under three rules on splines, key data given once per orbit extend to valid time field data. The
rules are `SplineAgreementRules`, `SplineReflection` and `SplineConjugation`, and the conclusion is
`ClosureDataValid`: `closureData S given` satisfies `IsTimeFieldData` whenever
`IsGivenKeyData S given`. The proof treats keys of nonzero and of zero angular index with the
relations `TypeOneRel` and `TypeTwoRel`: `closureAmp_move_rel` relates the closure amplitude of a
moved key to the moved closure amplitude, which gives the conditions on negation and flip, and
`closureAmp_rel` relates each closure amplitude to a moved given amplitude, which gives the join
classes, the orders and the values at the chart origin. -/
theorem closureDataValid_of_rules (hA : SplineAgreementRules) (hR : SplineReflection)
    (hC : SplineConjugation) : ClosureDataValid := by
  intro S given hS
  -- Both `TypeOneRel` and `TypeTwoRel` are equivalences compatible with the moves (`R1`, `R2`). A
  -- move keeps whether `κ.label.1` is zero (`T1`, `T2`).
  have R1 := isAmpRel_typeOne hA
  have R2 := isAmpRel_typeTwo hA
  have T1 : ∀ a b κ, (fun κ : FieldKey => κ.label.1 ≠ 0) (orbitMove a b κ) ↔ κ.label.1 ≠ 0 :=
    fun a b κ => not_congr (fst_orbitMove_eq_zero a b κ)
  have T2 : ∀ a b κ, (fun κ : FieldKey => κ.label.1 = 0) (orbitMove a b κ) ↔ κ.label.1 = 0 :=
    fun a b κ => fst_orbitMove_eq_zero a b κ
  have st1 := stab_typeOne hA hS
  have st2 := stab_typeTwo hA hS
  -- The closure amplitude of a moved key `orbitMove c d κ` is related to the moved amplitude
  -- `ampMove c d (closureAmp S given κ)` (`move1`, `move2`).
  have move1 : ∀ κ ∈ orbitClosure S, κ.label.1 ≠ 0 → ∀ c d,
      TypeOneRel (closureAmp S given (orbitMove c d κ)) (ampMove c d (closureAmp S given κ)) :=
    fun κ hκ h c d => closureAmp_move_rel R1 hS _ T1 st1 hκ h c d
  have move2 : ∀ κ ∈ orbitClosure S, κ.label.1 = 0 → ∀ c d,
      TypeTwoRel (closureAmp S given (orbitMove c d κ)) (ampMove c d (closureAmp S given κ)) :=
    fun κ hκ h c d => closureAmp_move_rel R2 hS _ T2 st2 hκ h c d
  -- Every key of `orbitClosure S` has a move into `S`, and its closure amplitude is related to the
  -- moved given amplitude of its image (`rep1`, `rep2`).
  have rep1 : ∀ κ ∈ orbitClosure S, κ.label.1 ≠ 0 → ∃ a b, orbitMove a b κ ∈ S ∧
      (orbitMove a b κ).label.1 ≠ 0 ∧
      TypeOneRel (closureAmp S given κ) (ampMove a b (given (orbitMove a b κ))) := by
    intro κ hκ h
    obtain ⟨a, b, hab⟩ := mem_orbitClosure.1 hκ
    exact ⟨a, b, hab, (T1 a b κ).2 h, closureAmp_rel R1 hS _ T1 st1 hκ h a b hab⟩
  have rep2 : ∀ κ ∈ orbitClosure S, κ.label.1 = 0 → ∃ a, orbitMove a false κ ∈ S ∧
      (orbitMove a false κ).label.1 = 0 ∧
      TypeTwoRel (closureAmp S given κ) (ampMove a false (given (orbitMove a false κ))) := by
    intro κ hκ h
    obtain ⟨a, b, hab⟩ := mem_orbitClosure.1 hκ
    rw [orbitMove_of_fst_eq_zero a b h] at hab
    exact ⟨a, hab, (T2 a false κ).2 h, closureAmp_rel R2 hS _ T2 st2 hκ h a false hab⟩
  -- The fields of the conclusion. The conditions on negation and on the flip are parts of `move1`
  -- and `move2` for the moves `true false` and `false true`.
  refine
    { keys_neg := fun κ => ⟨fun h => orbitMove_mem true false h, fun h => ?_⟩
      keys_flip := fun κ => ⟨fun h => orbitMove_mem false true h, fun h => ?_⟩
      neg_radial := fun κ hκ h => (move1 κ hκ h true false).1
      neg_polar := fun κ hκ h => (move1 κ hκ h true false).2.1
      neg_stream := fun κ hκ h => (move2 κ hκ h true false).1
      neg_swirl := fun κ hκ h => (move2 κ hκ h true false).2.1
      neg_axisCoef := fun κ hκ h => (move2 κ hκ h true false).2.2.1
      neg_orders := fun κ hκ => ?_
      flip_radial := fun κ hκ h => (move1 κ hκ h false true).1
      flip_polar := fun κ hκ h => (move1 κ hκ h false true).2.1
      flip_orders := fun κ hκ => ?_
      stream_odd := fun κ hκ h => ?_
      swirl_odd := fun κ hκ h => ?_
      radial_class := fun κ hκ h => ?_
      polar_class := fun κ hκ h => ?_
      lowOrder_ge := fun κ hκ h => ?_
      stream_class := fun κ hκ h => ?_
      swirl_class := fun κ hκ h => ?_
      stream_origin := fun κ hκ h => ?_
      swirl_origin := fun κ hκ h => ?_
      highOrder_pos := fun κ hκ => ?_ }
  -- The other direction of `keys_neg` and `keys_flip`: negation and the flip are involutions
  -- (`negKey_negKey`, `flipKey_flipKey`).
  · have := orbitMove_mem (S := S) true false h
    rwa [show orbitMove true false κ.negKey = κ from negKey_negKey κ] at this
  · have := orbitMove_mem (S := S) false true h
    rwa [show orbitMove false true κ.flipKey = κ from flipKey_flipKey κ] at this
  -- Fields `neg_orders` and `flip_orders`: the orders are kept, by `move2` if `κ.label.1 = 0` and
  -- by `move1` otherwise.
  · by_cases h : κ.label.1 = 0
    · exact ⟨(move2 κ hκ h true false).2.2.2.1, (move2 κ hκ h true false).2.2.2.2⟩
    · exact ⟨(move1 κ hκ h true false).2.2.1, (move1 κ hκ h true false).2.2.2⟩
  · by_cases h : κ.label.1 = 0
    · exact ⟨(move2 κ hκ h false true).2.2.2.1, (move2 κ hκ h false true).2.2.2.2⟩
    · exact ⟨(move1 κ hκ h false true).2.2.1, (move1 κ hκ h false true).2.2.2⟩
  -- Fields `stream_odd`, `swirl_odd`: the flip fixes keys with `κ.label.1 = 0`
  -- (`flipKey_of_typeTwo`), so `move2` relates the amplitude to its reflection.
  · have e := move2 κ hκ h false true
    rw [show orbitMove false true κ = κ from flipKey_of_typeTwo h] at e
    exact e.1
  · have e := move2 κ hκ h false true
    rw [show orbitMove false true κ = κ from flipKey_of_typeTwo h] at e
    exact e.2.1
  -- The other fields (join classes, orders, origin values) pass from the given amplitude of a key
  -- of `S` to the closure amplitude, by `rep1` and `rep2`.
  · obtain ⟨a, b, hab, hν, r⟩ := rep1 κ hκ h
    exact joined_of_agrees' hA (agrees_symm' hA r.1) (ampMove_radial hR hC a b (hS.radial_class _ hab hν))
  · obtain ⟨a, b, hab, hν, r⟩ := rep1 κ hκ h
    exact joined_of_agrees' hA (agrees_symm' hA r.2.1) (ampMove_polar hR hC a b (hS.polar_class _ hab hν))
  · obtain ⟨a, b, hab, hν, r⟩ := rep1 κ hκ h
    change 2 ≤ (closureAmp S given κ).lowOrder
    rw [r.2.2.1, ampMove_lowOrder]
    exact hS.lowOrder_ge _ hab hν
  · obtain ⟨a, hab, hν, r⟩ := rep2 κ hκ h
    exact joined_of_agrees' hA (agrees_symm' hA r.1) (ampMove_stream hR hC a false (hS.stream_class _ hab hν))
  · obtain ⟨a, hab, hν, r⟩ := rep2 κ hκ h
    exact joined_of_agrees' hA (agrees_symm' hA r.2.1) (ampMove_swirl hR hC a false (hS.swirl_class _ hab hν))
  · obtain ⟨a, hab, hν, r⟩ := rep2 κ hκ h
    refine origin_of_agrees r.1 ?_ ?_
    · cases a
      · exact (hS.stream_class _ hab hν).mesh
      · exact (hS.stream_class _ hab hν).mesh
    · cases a
      · exact hS.stream_origin _ hab hν
      · exact origin_conj (hS.stream_origin _ hab hν)
  · obtain ⟨a, hab, hν, r⟩ := rep2 κ hκ h
    refine origin_of_agrees r.2.1 ?_ ?_
    · cases a
      · exact (hS.swirl_class _ hab hν).mesh
      · exact (hS.swirl_class _ hab hν).mesh
    · cases a
      · exact hS.swirl_origin _ hab hν
      · exact origin_conj (hS.swirl_origin _ hab hν)
  · change 1 ≤ (closureAmp S given κ).highOrder
    by_cases h : κ.label.1 = 0
    · obtain ⟨a, hab, hν, r⟩ := rep2 κ hκ h
      rw [r.2.2.2.2, ampMove_highOrder]
      exact hS.highOrder_pos _ hab
    · obtain ⟨a, b, hab, hν, r⟩ := rep1 κ hκ h
      rw [r.2.2.2, ampMove_highOrder]
      exact hS.highOrder_pos _ hab

/-- Key data given once per orbit extend to valid time field data: `ClosureDataValid`. For every
finite set `S` of keys and amplitudes `given` with `IsGivenKeyData S given`, the data
`closureData S given` satisfy `IsTimeFieldData`. The proof is `closureDataValid_of_rules` applied to
`splineAgreementRules`, `splineReflection` and `splineConjugation`. -/
theorem closureDataValid : ClosureDataValid :=
  closureDataValid_of_rules splineAgreementRules splineReflection splineConjugation

end GivenShape

end CertCell

end Breakdown
