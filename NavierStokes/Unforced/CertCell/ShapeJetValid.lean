/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeJetEntry
public import NavierStokes.Unforced.CertCell.ShapeJetJoin
public import NavierStokes.Unforced.CertCell.ShapeJetReflect
public import NavierStokes.Unforced.CertCell.ShapeJetConjReflect
public import NavierStokes.Unforced.CertCell.ShapeJetStart
public import NavierStokes.Unforced.CertCell.ShapeSplineAgree

/-!
# Jet coefficients of the given amplitudes give valid spline data

The data of a cell system give each amplitude spline by finitely many jet coefficients, with
conditions on meshes and coefficients such as a sign rule under `x ↦ -x`.
`Breakdown.CertCell.GivenShape.givenJetDataValid` shows that these imply the conditions on the
splines: if `IsGivenJetData J`, the keys `J.keys` with the amplitudes `(J.data κ).toAmp` satisfy
`IsGivenKeyData`. The proof combines five facts on jet splines, among them `JetSplineJoined` and
`JetReflection`. `Breakdown.CertCell.GivenShape.jetParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` uses the theorem.

## Motivation

The cell layer takes the model profile as shape data: for each key, amplitudes that are
piecewise polynomials (splines) in the chart coordinates. The data of a cell system give each
spline by finitely many jet coefficients. Do conditions on the coefficients imply the conditions
on the splines that the shape lemmas use? This module proves that they do. It serves the shape
step of the cell layer (question `unforced`).

## The idea

A jet spline (`JetSpline`) lives on a tensor mesh in `(t, x)`. On each axis its degrees of
freedom are the derivatives up to a depth at the break points and some bubble functions inside
each cell; `JetSpline.toSpline` expands the coefficients into the polynomial pieces. The
conditions `IsGivenJetData` are conditions on meshes and coefficients: a depth of at least
`a + 1` and `b + 1` on the two axes, a mesh in `x` that is symmetric about `0`, a sign rule for
the coefficients under the reflection `x ↦ -x`, zero coefficients for the value at the node
`t = 0`, real coefficients. Five facts about jet splines turn them into the conditions
`IsGivenKeyData` on the splines. A jet spline of depths `a + 1`, `b + 1` has `a` matching
derivatives in `t` and `b` in `x` across the breaks. The sign rule makes the spline equal to
its even or odd reflection, with or without conjugation. Zero value coefficients at the first
node make the first row of pieces vanish at `t = 0`. Equality of splines on their meshes is
compatible with reflection and conjugation. For a key that equals its own negative, the
stream and swirl splines are odd and have real coefficients; so they equal the odd reflection
of their conjugate, and the rules give that they equal their conjugate.

## Main results

* **all** `Breakdown.CertCell.GivenShape.givenJetDataValid_of`: assume the five propositions
  `JetSplineJoined`, `JetReflection`, `JetConjReflection`, `JetStartVanish` and
  `SplineAgreementRules`. Then `GivenJetDataValid` holds: for all jet data `J` with
  `IsGivenJetData J`, the keys `J.keys` with the amplitudes `(J.data κ).toAmp` satisfy
  `IsGivenKeyData`.
* **all** `Breakdown.CertCell.GivenShape.givenJetDataValid`: `GivenJetDataValid`, without
  hypotheses.
* **all** `Breakdown.CertCell.GivenShape.Internal.joinedSpline_of_jetClass`: under
  `JetSplineJoined`, a jet spline with `IsJetClass a b` expands to a spline with
  `IsJoinedSpline a b`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.joinedSpline_mono_of_le`: a spline that
  is joined to the orders `(a, b)` is joined to all smaller orders `(a', b')`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.splineAgrees_conj_of_reflect_fixed`:
  under `SplineAgreementRules`, a spline that agrees with its reflection and with the reflection of
  its conjugate agrees with its conjugate.

Two further lemmas: real coefficients turn the reflection rule into the rule with conjugation
(`conjReflectFixed_of_realCoef`), and a key with `κ.negKey = κ` has `κ.label.1 = 0`
(`label_fst_eq_zero_of_negKey_eq`).

## Relations

The five propositions are defined in `NavierStokes.Unforced.CertCell.ShapeStatements` and
proved in `NavierStokes.Unforced.CertCell.ShapeJetJoin`,
`NavierStokes.Unforced.CertCell.ShapeJetReflect`,
`NavierStokes.Unforced.CertCell.ShapeJetConjReflect`,
`NavierStokes.Unforced.CertCell.ShapeJetStart` and
`NavierStokes.Unforced.CertCell.ShapeSplineAgree`.
`Breakdown.CertCell.GivenShape.GivenJetDataValid` is defined in
`NavierStokes.Unforced.CertCell.ShapeJetEntry`. The theorem `givenJetDataValid` is one of the
two parts of `Breakdown.CertCell.GivenShape.jetParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`. The modules
`NavierStokes.Unforced.CellReduction.PotPressureDecayProfile`,
`NavierStokes.Unforced.CellReduction.PotScalarDecay` and
`NavierStokes.Unforced.CellReduction.PotScalarOff` use `joinedSpline_of_jetClass`.

## What stays open

Nothing in this module: `givenJetDataValid` has no hypothesis. The conditions `IsGivenJetData`
on the coefficients are hypotheses of its statement. The cell layer derives them from the
scaled jet data of a cell system (`Breakdown.CertCell.GivenShape.givenJetEntry_of_scaled`).
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline)

namespace Internal

/-- A spline that is joined to the orders `(a, b)` is joined to all smaller orders `(a', b')`. -/
theorem joinedSpline_mono_of_le {a b a' b' : ℕ} {S : Spline} (h : IsJoinedSpline a b S) (ha : a' ≤ a) (hb : b' ≤ b) :
    IsJoinedSpline a' b' S :=
  ⟨h.mesh, fun i hi hi' j hj o ho => h.t_joins i hi hi' j hj o (ho.trans ha),
    fun j hj hj' i hi o ho => h.x_joins j hj hj' i hi o (ho.trans hb)⟩

/-- If `JetSplineJoined` holds, a jet spline `H` with `IsJetClass a b H` expands
(`JetSpline.toSpline`) to a spline with `IsJoinedSpline a b`. `JetSplineJoined` says that a jet
spline on valid axes, of depths `d` in `t` and `d'` in `x`, expands to a spline that is joined to
the orders `(d - 1, d' - 1)`. -/
theorem joinedSpline_of_jetClass (hJ : JetSplineJoined) {a b : ℕ} {H : JetSpline} (h : IsJetClass a b H) :
    IsJoinedSpline a b H.toSpline :=
  joinedSpline_mono_of_le (hJ H h.t_axis h.x_axis) (by have := h.t_depth; omega) (by have := h.x_depth; omega)

theorem conjReflectFixed_of_realCoef {odd : Bool} {H : JetSpline} (hr : H.HasRealCoef)
    (h : H.IsReflectFixed odd) : H.IsConjReflectFixed odd := fun d e he => by
  rw [h d e he, hr d e]

theorem label_fst_eq_zero_of_negKey_eq {κ : FieldKey} (h : κ.negKey = κ) : κ.label.1 = 0 := by
  have h1 := congrArg (fun κ : FieldKey => κ.label.1) h
  simp only [FieldKey.negKey, Prod.fst_neg] at h1
  omega

/-- If `SplineAgreementRules` holds, a spline that agrees with its reflection and with the
reflection of its conjugate agrees with its conjugate. In symbols,
`SplineAgrees S (reflectSpline odd S)` and `SplineAgrees S (reflectSpline odd S.conj)` give
`SplineAgrees S S.conj`. `SplineAgreementRules` collects the rules of `SplineAgrees`, among them
that it is an equivalence relation compatible with conjugation and reflection. -/
theorem splineAgrees_conj_of_reflect_fixed (hA : SplineAgreementRules) {odd : Bool} {S : Spline}
    (h1 : SplineAgrees S (reflectSpline odd S)) (h2 : SplineAgrees S (reflectSpline odd S.conj)) :
    SplineAgrees S S.conj := by
  have h3 : SplineAgrees (reflectSpline odd S) (reflectSpline odd (reflectSpline odd S.conj)) :=
    ((hA 0 0 odd S (reflectSpline odd S.conj) S).2.2.2.1 h2).2
  have h4 : SplineAgrees (reflectSpline odd (reflectSpline odd S.conj)) S.conj :=
    (hA 0 0 odd S.conj S S).2.2.2.2.2.1
  have h5 : SplineAgrees (reflectSpline odd S) S.conj :=
    (hA 0 0 odd (reflectSpline odd S) (reflectSpline odd (reflectSpline odd S.conj)) S.conj).2.2.1 h3 h4
  exact (hA 0 0 odd S (reflectSpline odd S) S.conj).2.2.1 h1 h5

end Internal

/-- If five propositions on jet splines hold, then `GivenJetDataValid` holds. It says that, for jet
data `J` with `IsGivenJetData J`, the keys of `J` with the amplitudes `(J.data κ).toAmp` satisfy
`IsGivenKeyData`. The five are `JetSplineJoined`, `JetReflection`, `JetConjReflection`,
`JetStartVanish` and `SplineAgreementRules`. -/
theorem givenJetDataValid_of (hJ : JetSplineJoined) (hR : JetReflection) (hC : JetConjReflection)
    (hS : JetStartVanish) (hA : SplineAgreementRules) : GivenJetDataValid := by
  intro J hJd
  exact
    { one_per_orbit := hJd.one_per_orbit
      radial_class := fun κ hκ h0 => Internal.joinedSpline_of_jetClass hJ (hJd.radial_class κ hκ h0)
      polar_class := fun κ hκ h0 => Internal.joinedSpline_of_jetClass hJ (hJd.polar_class κ hκ h0)
      lowOrder_ge := hJd.lowOrder_ge
      stream_class := fun κ hκ h0 => Internal.joinedSpline_of_jetClass hJ (hJd.stream_class κ hκ h0)
      swirl_class := fun κ hκ h0 => Internal.joinedSpline_of_jetClass hJ (hJd.swirl_class κ hκ h0)
      stream_origin := fun κ hκ h0 =>
        hS _ (hJd.stream_class κ hκ h0).t_axis (hJd.stream_class κ hκ h0).x_axis (hJd.typeTwo_start κ hκ h0).1
      swirl_origin := fun κ hκ h0 =>
        hS _ (hJd.swirl_class κ hκ h0).t_axis (hJd.swirl_class κ hκ h0).x_axis (hJd.typeTwo_start κ hκ h0).2
      highOrder_pos := hJd.highOrder_pos
      stream_odd := fun κ hκ h0 =>
        hR true _ (hJd.stream_class κ hκ h0).t_axis (hJd.stream_class κ hκ h0).x_axis
          (hJd.typeTwo_symmetric κ hκ h0).1 (hJd.typeTwo_odd κ hκ h0).1
      swirl_odd := fun κ hκ h0 =>
        hR true _ (hJd.swirl_class κ hκ h0).t_axis (hJd.swirl_class κ hκ h0).x_axis
          (hJd.typeTwo_symmetric κ hκ h0).2 (hJd.typeTwo_odd κ hκ h0).2
      self_conj := fun κ hκ hneg => by
        have h0 := Internal.label_fst_eq_zero_of_negKey_eq hneg
        obtain ⟨hrs, hrw, hax⟩ := hJd.self_conj κ hκ hneg
        obtain ⟨hss, hsw⟩ := hJd.typeTwo_symmetric κ hκ h0
        obtain ⟨hos, how⟩ := hJd.typeTwo_odd κ hκ h0
        have cs := hJd.stream_class κ hκ h0
        have cw := hJd.swirl_class κ hκ h0
        exact ⟨Internal.splineAgrees_conj_of_reflect_fixed hA (hR true _ cs.t_axis cs.x_axis hss hos)
            (hC true _ cs.t_axis cs.x_axis hss (Internal.conjReflectFixed_of_realCoef hrs hos)),
          Internal.splineAgrees_conj_of_reflect_fixed hA (hR true _ cw.t_axis cw.x_axis hsw how)
            (hC true _ cw.t_axis cw.x_axis hsw (Internal.conjReflectFixed_of_realCoef hrw how)), hax⟩
      self_conj_flip := fun κ hκ h0 hfn => by
        obtain ⟨hsr, hsp, hcr, hcp⟩ := hJd.self_conj_flip κ hκ h0 hfn
        have cr := hJd.radial_class κ hκ h0
        have cp := hJd.polar_class κ hκ h0
        exact ⟨hC false _ cr.t_axis cr.x_axis hsr hcr, hC true _ cp.t_axis cp.x_axis hsp hcp⟩ }

/-- The proposition `GivenJetDataValid`. For all jet data `J` with `IsGivenJetData J`, the keys of
`J` with the amplitudes `(J.data κ).toAmp` satisfy `IsGivenKeyData`. -/
theorem givenJetDataValid : GivenJetDataValid :=
  givenJetDataValid_of jetSplineJoined jetReflection (jetConjReflection_of_jetReflection jetReflection)
    jetStartVanish splineAgreementRules

end GivenShape

end CertCell

end Breakdown
