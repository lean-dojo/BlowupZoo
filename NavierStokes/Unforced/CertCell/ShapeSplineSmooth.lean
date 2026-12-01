/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeStatements
public import PDE.Analysis.Calculus.FDeriv
public import PDE.Analysis.Calculus.Gluing
public import PDE.Analysis.Scalar.Definitions
public import PDE.Analysis.Scalar.Discrete
public import PDE.Analysis.Topology.Continuity

/-!
# A joined spline is continuously differentiable to the order of its joins

The join conditions of a spline are identities between polynomials at the breaks of its mesh, and
here they become regularity of the spline as a function of `(t, x)`.
`Breakdown.CertCell.GivenShape.joinedSplineSmooth` shows that for a spline `S` joined to the orders
`(a, b)` the function `(t, x) ↦ S.evalHalf t x` on `ℝ²` is `min a b` times continuously
differentiable. The proof glues the pieces first in `t` and then in `x`, and inducts on the order.
Nine modules use the theorem, among them `NavierStokes.Unforced.CertCell.ShapeTypeOneOff` and
`NavierStokes.Unforced.CellReduction.PotScalarOff`.

## Motivation

The join conditions of a spline are identities between polynomials at the breaks of the mesh.
The shape lemmas need the analytic statement: the spline, as a function of `(t, x)`, is `n`
times continuously differentiable when its pieces match to the order `n` across the breaks in
both variables. This module proves it. It serves the shape step of the cell layer
(question `unforced`).

## The idea

Two functions on the plane that agree on a line `π = c`, glued along that line, give a
continuous function; if their derivatives agree on the line too, the glued function is
differentiable with the glued derivative. By induction on the list of breaks the same holds
for a function defined by a different expression on each strip between consecutive level
lines of `π` (`glue_continuous`, `glue_hasFDerivAt`). A spline on a tensor mesh is obtained by
gluing first in `t` and then in `x`. The join conditions of order zero give continuity; those
of order one give a derivative, whose two components are the splines made of the partial
derivatives of the pieces. These splines are joined to the orders `(a - 1, b)` and
`(a, b - 1)`: a derivative in `t` uses one order in `t`, and it keeps the orders in `x`,
because two polynomials that agree along a line `x = c` have the same derivative in `t` along
it. An induction on `n` gives the claim for `n ≤ min a b`.

## Main results

* **general lemma** `Breakdown.CertCell.GivenShape.joinedSplineSmooth`: the proposition
  `JoinedSplineSmooth`. For a spline `S` joined to the orders `(a, b)`, the function
  `(t, x) ↦ S.evalHalf t x` on `ℝ²` is `min a b` times continuously differentiable.
* **definition** `Breakdown.CertCell.GivenShape.Internal.JoinedSpline.Joins`: for lists of
  interior breaks and a family of polynomials, the values of the derivatives up to the order
  `a` in `t` (and `b` in `x`) of neighbouring pieces agree on the whole break line.
* **definition** `Breakdown.CertCell.GivenShape.Internal.JoinedSpline.spl`,
  `Breakdown.CertCell.GivenShape.Internal.JoinedSpline.evP`,
  `Breakdown.CertCell.GivenShape.Internal.JoinedSpline.dP`, `PDE.Analysis.belowCount` (in
  `PDE.Analysis.Scalar.Definitions`): the piecewise function of a family of polynomials, the
  value of a polynomial at a real point, its derivative as a linear map, and the number of breaks `≤
  u`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.JoinedSpline.spl_continuous`,
  `Breakdown.CertCell.GivenShape.Internal.JoinedSpline.spl_hasFDerivAt`,
  `Breakdown.CertCell.GivenShape.Internal.JoinedSpline.spl_contDiff`: under `Joins` the
  function `spl` is continuous; differentiable with the derivative `dP` of the local piece if
  `1 ≤ a` and `1 ≤ b`; and `n` times continuously differentiable if `n ≤ a` and `n ≤ b`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.JoinedSpline.joins_of_joined`: a joined
  spline satisfies `Joins` for its interior breaks.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.JoinedSpline.inner_facts`: the interior
  breaks of a sorted list from `lo` to `hi > lo` are sorted, their number plus one is the
  number of cells, and the `k`-th of them is the break `k + 1` of the list.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.JoinedSpline.join_t`,
  `Breakdown.CertCell.GivenShape.Internal.JoinedSpline.join_x`: an identity between two
  polynomials restricted to a line gives equal values at the points of the line.

And 17 further lemmas: on `belowCount`, the gluing of two functions, the derivative and the
continuity of `evP`, derivatives along a line, the commutation of partial derivatives, the
substitution of a constant for one variable, and the two steps `Joins.first` and
`Joins.second` that pass to the partial derivatives of the pieces.

## Relations

`Breakdown.CertCell.GivenShape.IsJoinedSpline` is defined in
`NavierStokes.Unforced.CertCell.StatementDefs`, and the proposition in
`NavierStokes.Unforced.CertCell.ShapeStatements`. The theorem is the field `spline_smooth` of
`Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`, and it is a hypothesis of the lemmas on
the key fields. Modules on potentials and on the pressure use it and the gluing lemmas, among
them `NavierStokes.Unforced.CellReduction.PotCell`,
`NavierStokes.Unforced.CellReduction.PotFluxPolar` and
`NavierStokes.Unforced.CellReduction.InstPressureRegular`.

The module uses the shared lemmas `PDE.Analysis.continuous_glue_belowCount` and
`PDE.Analysis.hasFDerivAt_glue_belowCount_of_eq` of `PDE.Analysis.Calculus.Gluing`.

## What stays open

Nothing: the statement is proved for all joined splines.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellCount atFirst atSecond tDeriv xDeriv)

namespace Internal

namespace JoinedSpline

def evP (P : MvPolynomial (Fin 2) ℂ) (q : ℝ × ℝ) : ℂ := MvPolynomial.eval ![(q.1 : ℂ), (q.2 : ℂ)] P

def dP (P : MvPolynomial (Fin 2) ℂ) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (evP (MvPolynomial.pderiv 0 P) q) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (evP (MvPolynomial.pderiv 1 P) q)

theorem dP_apply (P : MvPolynomial (Fin 2) ℂ) (q v : ℝ × ℝ) :
    dP P q v = (v.1 : ℂ) * evP (MvPolynomial.pderiv 0 P) q + (v.2 : ℂ) * evP (MvPolynomial.pderiv 1 P) q := by
  simp [dP, Complex.real_smul]

theorem evP_hasFDerivAt (P : MvPolynomial (Fin 2) ℂ) (q : ℝ × ℝ) : HasFDerivAt (evP P) (dP P q) q := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : evP (MvPolynomial.C a) = fun _ => a := by funext z; simp [evP]
    rw [e]
    refine (hasFDerivAt_const a q).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [dP_apply]
    simp [evP]
  | add p r hp hr =>
    have e : evP (p + r) = fun z => evP p z + evP r z := by funext z; simp [evP]
    rw [e]
    refine (hp.add hr).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [add_apply, dP_apply, dP_apply, dP_apply]
    simp [evP]
    ring
  | mul_X p i hp =>
    have hc : ∀ j : Fin 2, HasFDerivAt (fun z : ℝ × ℝ => (![(z.1 : ℂ), (z.2 : ℂ)] j))
        (![Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ),
          Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)] j) q := by
      intro j
      fin_cases j
      · exact Complex.ofRealCLM.hasFDerivAt.comp q (hasFDerivAt_fst)
      · exact Complex.ofRealCLM.hasFDerivAt.comp q (hasFDerivAt_snd)
    have e : evP (p * MvPolynomial.X i) = fun z => evP p z * ![(z.1 : ℂ), (z.2 : ℂ)] i := by
      funext z; simp [evP]
    rw [e]
    refine (hp.mul (hc i)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [dP_apply]
    fin_cases i <;> simp [dP_apply, evP, Derivation.leibniz, MvPolynomial.pderiv_X] <;> ring

theorem evP_continuous (P : MvPolynomial (Fin 2) ℂ) : Continuous (evP P) :=
  continuous_iff_continuousAt.2 fun q => (evP_hasFDerivAt P q).continuousAt

theorem evP_line_t {P Q : MvPolynomial (Fin 2) ℂ} {x0 : ℝ} (h : ∀ t, evP P (t, x0) = evP Q (t, x0))
    (t : ℝ) : evP (MvPolynomial.pderiv 0 P) (t, x0) = evP (MvPolynomial.pderiv 0 Q) (t, x0) := by
  have hl : HasDerivAt (fun s : ℝ => (s, x0)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x0)
  have h1 := (evP_hasFDerivAt P (t, x0)).comp_hasDerivAt t hl
  have h2 := (evP_hasFDerivAt Q (t, x0)).comp_hasDerivAt t hl
  have e : (evP P ∘ fun s : ℝ => (s, x0)) = (evP Q ∘ fun s : ℝ => (s, x0)) := funext fun s => h s
  rw [e] at h1
  have := h1.unique h2
  simpa [dP_apply] using this

theorem evP_line_x {P Q : MvPolynomial (Fin 2) ℂ} {t0 : ℝ} (h : ∀ x, evP P (t0, x) = evP Q (t0, x))
    (x : ℝ) : evP (MvPolynomial.pderiv 1 P) (t0, x) = evP (MvPolynomial.pderiv 1 Q) (t0, x) := by
  have hl : HasDerivAt (fun s : ℝ => (t0, s)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t0).prodMk (hasDerivAt_id x)
  have h1 := (evP_hasFDerivAt P (t0, x)).comp_hasDerivAt x hl
  have h2 := (evP_hasFDerivAt Q (t0, x)).comp_hasDerivAt x hl
  have e : (evP P ∘ fun s : ℝ => (t0, s)) = (evP Q ∘ fun s : ℝ => (t0, s)) := funext fun s => h s
  rw [e] at h1
  have := h1.unique h2
  simpa [dP_apply] using this

theorem evP_atFirst (c : ℝ) (Q : MvPolynomial (Fin 2) ℂ) (q : ℝ × ℝ) :
    evP (atFirst (c : ℂ) Q) q = evP Q (c, q.2) := by
  unfold evP atFirst
  rw [mvPolynomial_eval_bind₁]
  refine congrArg (fun v => MvPolynomial.eval v Q) (funext fun i => ?_)
  fin_cases i <;> simp

theorem evP_atSecond (c : ℝ) (Q : MvPolynomial (Fin 2) ℂ) (q : ℝ × ℝ) :
    evP (atSecond (c : ℂ) Q) q = evP Q (q.1, c) := by
  unfold evP atSecond
  rw [mvPolynomial_eval_bind₁]
  refine congrArg (fun v => MvPolynomial.eval v Q) (funext fun i => ?_)
  fin_cases i <;> simp

theorem join_t {Q R : MvPolynomial (Fin 2) ℂ} {c : ℝ} (h : atFirst (c : ℂ) Q = atFirst (c : ℂ) R) (x : ℝ) :
    evP Q (c, x) = evP R (c, x) := by
  have := congrArg (fun W => evP W (0, x)) h
  simpa [evP_atFirst] using this

theorem join_x {Q R : MvPolynomial (Fin 2) ℂ} {c : ℝ} (h : atSecond (c : ℂ) Q = atSecond (c : ℂ) R) (t : ℝ) :
    evP Q (t, c) = evP R (t, c) := by
  have := congrArg (fun W => evP W (t, 0)) h
  simpa [evP_atSecond] using this

/-- The pieces of a family `P` of polynomials agree to the order `a` across the breaks `lt` in `t`
and to the order `b` across the breaks `lx` in `x`. That is, `tDeriv o (P k j)` and
`tDeriv o (P (k + 1) j)` have the same value at `(lt[k], x)` for every `o ≤ a` and every `x`, and
`xDeriv o (P i k)` and `xDeriv o (P i (k + 1))` have the same value at `(t, lx[k])` for every
`o ≤ b` and every `t`. -/
structure Joins (lt lx : List ℝ) (a b : ℕ) (P : ℕ → ℕ → MvPolynomial (Fin 2) ℂ) : Prop where
  ht : ∀ k (hk : k < lt.length), ∀ j ≤ lx.length, ∀ o ≤ a, ∀ x,
    evP (tDeriv o (P k j)) (lt[k], x) = evP (tDeriv o (P (k + 1) j)) (lt[k], x)
  hx : ∀ k (hk : k < lx.length), ∀ i ≤ lt.length, ∀ o ≤ b, ∀ t,
    evP (xDeriv o (P i k)) (t, lx[k]) = evP (xDeriv o (P i (k + 1))) (t, lx[k])

theorem Joins.first {lt lx : List ℝ} {a b : ℕ} {P : ℕ → ℕ → MvPolynomial (Fin 2) ℂ}
    (J : Joins lt lx a b P) (ha : 1 ≤ a) :
    Joins lt lx (a - 1) b (fun i j => MvPolynomial.pderiv 0 (P i j)) := by
  refine ⟨fun k hk j hj o ho x => ?_, fun k hk i hi o ho t => ?_⟩
  · have h := J.ht k hk j hj (o + 1) (by omega) x
    simpa only [tDeriv, Function.iterate_succ_apply] using h
  · rw [CellCert.GivenFields.xDeriv_pderiv_zero, CellCert.GivenFields.xDeriv_pderiv_zero]
    exact evP_line_t (fun t' => J.hx k hk i hi o ho t') t

theorem Joins.second {lt lx : List ℝ} {a b : ℕ} {P : ℕ → ℕ → MvPolynomial (Fin 2) ℂ}
    (J : Joins lt lx a b P) (hb : 1 ≤ b) :
    Joins lt lx a (b - 1) (fun i j => MvPolynomial.pderiv 1 (P i j)) := by
  refine ⟨fun k hk j hj o ho x => ?_, fun k hk i hi o ho t => ?_⟩
  · rw [CellCert.GivenFields.tDeriv_pderiv_one, CellCert.GivenFields.tDeriv_pderiv_one]
    exact evP_line_x (fun x' => J.ht k hk j hj o ho x') x
  · have h := J.hx k hk i hi (o + 1) (by omega) t
    simpa only [xDeriv, Function.iterate_succ_apply] using h

def spl (lt lx : List ℝ) (P : ℕ → ℕ → MvPolynomial (Fin 2) ℂ) (q : ℝ × ℝ) : ℂ :=
  evP (P (belowCount lt q.1) (belowCount lx q.2)) q

theorem spl_continuous {lt lx : List ℝ} (hlt : lt.Pairwise (· < ·)) (hlx : lx.Pairwise (· < ·))
    {a b : ℕ} {P : ℕ → ℕ → MvPolynomial (Fin 2) ℂ} (J : Joins lt lx a b P) : Continuous (spl lt lx P) := by
  have hrow : ∀ j ≤ lx.length, Continuous (fun q : ℝ × ℝ => evP (P (belowCount lt q.1) j) q) := by
    intro j hj
    refine continuous_glue_belowCount Prod.fst continuous_fst lt hlt (fun k => evP (P k j)) (fun k => evP_continuous _)
      (fun k hk p hp => ?_)
    obtain ⟨t, x⟩ := p
    simp only at hp
    subst hp
    simpa [tDeriv] using J.ht k hk j hj 0 (Nat.zero_le _) x
  have h := continuous_glue_belowCount Prod.snd continuous_snd lx hlx
    (fun j q => evP (P (belowCount lt q.1) (min j lx.length)) q) (fun j => hrow _ (min_le_right _ _))
    (fun k hk p hp => by
      obtain ⟨t, x⟩ := p
      simp only at hp
      subst hp
      simp only
      rw [Nat.min_eq_left hk.le, Nat.min_eq_left hk]
      simpa [xDeriv] using J.hx k hk _ (belowCount_le_length lt t) 0 (Nat.zero_le _) t)
  have e : ∀ u, min (belowCount lx u) lx.length = belowCount lx u := fun u => Nat.min_eq_left (belowCount_le_length lx u)
  simp only [e] at h
  exact h

theorem spl_hasFDerivAt {lt lx : List ℝ} (hlt : lt.Pairwise (· < ·)) (hlx : lx.Pairwise (· < ·))
    {a b : ℕ} {P : ℕ → ℕ → MvPolynomial (Fin 2) ℂ} (J : Joins lt lx a b P) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (p : ℝ × ℝ) : HasFDerivAt (spl lt lx P) (dP (P (belowCount lt p.1) (belowCount lx p.2)) p) p := by
  have hrow : ∀ j ≤ lx.length, ∀ p : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => evP (P (belowCount lt q.1) j) q)
      (dP (P (belowCount lt p.1) j) p) p := by
    intro j hj
    refine hasFDerivAt_glue_belowCount_of_eq Prod.fst continuous_fst lt hlt (fun k => evP (P k j)) (fun k => dP (P k j))
      (fun k p => evP_hasFDerivAt _ p) (fun k hk p hp => ?_)
    obtain ⟨t, x⟩ := p
    simp only at hp
    subst hp
    have h0 : ∀ x', evP (P k j) (lt[k], x') = evP (P (k + 1) j) (lt[k], x') := fun x' => by
      simpa [tDeriv] using J.ht k hk j hj 0 (Nat.zero_le _) x'
    have h1 := J.ht k hk j hj 1 ha x
    simp only [tDeriv, Function.iterate_one] at h1
    refine ⟨h0 x, ContinuousLinearMap.ext fun v => ?_⟩
    rw [dP_apply, dP_apply, h1, evP_line_x h0 x]
  have h := hasFDerivAt_glue_belowCount_of_eq Prod.snd continuous_snd lx hlx
    (fun j q => evP (P (belowCount lt q.1) (min j lx.length)) q)
    (fun j q => dP (P (belowCount lt q.1) (min j lx.length)) q)
    (fun j p => hrow _ (min_le_right _ _) p) (fun k hk p hp => by
      obtain ⟨t, x⟩ := p
      simp only at hp
      subst hp
      simp only
      rw [Nat.min_eq_left hk.le, Nat.min_eq_left hk]
      have hi := belowCount_le_length lt t
      have h0 : ∀ t', evP (P (belowCount lt t) k) (t', lx[k]) = evP (P (belowCount lt t) (k + 1)) (t', lx[k]) :=
        fun t' => by simpa [xDeriv] using J.hx k hk _ hi 0 (Nat.zero_le _) t'
      have h1 := J.hx k hk _ hi 1 hb t
      simp only [xDeriv, Function.iterate_one] at h1
      refine ⟨h0 t, ContinuousLinearMap.ext fun v => ?_⟩
      rw [dP_apply, dP_apply, h1, evP_line_t h0 t]) p
  have e : ∀ u, min (belowCount lx u) lx.length = belowCount lx u := fun u => Nat.min_eq_left (belowCount_le_length lx u)
  simp only [e] at h
  exact h

theorem spl_contDiff {lt lx : List ℝ} (hlt : lt.Pairwise (· < ·)) (hlx : lx.Pairwise (· < ·)) :
    ∀ (n a b : ℕ) (P : ℕ → ℕ → MvPolynomial (Fin 2) ℂ), n ≤ a → n ≤ b → Joins lt lx a b P →
      ContDiff ℝ n (spl lt lx P)
  | 0, a, b, P, _, _, J => contDiff_zero.2 (spl_continuous hlt hlx J)
  | n + 1, a, b, P, ha, hb, J => by
    have cT := spl_contDiff hlt hlx n (a - 1) b (fun i j => MvPolynomial.pderiv 0 (P i j)) (by omega) (by omega)
      (J.first (by omega))
    have cX := spl_contDiff hlt hlx n a (b - 1) (fun i j => MvPolynomial.pderiv 1 (P i j)) (by omega) (by omega)
      (J.second (by omega))
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨fun p => dP (P (belowCount lt p.1) (belowCount lx p.2)) p, ?_,
      spl_hasFDerivAt hlt hlx J (by omega) (by omega)⟩
    exact (contDiff_const.smulRight cT).add (contDiff_const.smulRight cX)

/-- The interior breaks `(l.drop 1).dropLast` of a sorted list `l` from `lo` to `hi > lo` are
sorted, and their number plus one is `cellCount l`. The `k`-th of them is the break
`l.getD (k + 1) 0` of the list. -/
theorem inner_facts (l : List ℝ) {lo hi : ℝ} (hlh : lo < hi) (hs : l.Pairwise (· < ·))
    (h0 : l.head? = some lo) (h1 : l.getLast? = some hi) :
    ((l.drop 1).dropLast).Pairwise (· < ·) ∧ ((l.drop 1).dropLast).length + 1 = cellCount l ∧
      ∀ k (hk : k < ((l.drop 1).dropLast).length), ((l.drop 1).dropLast)[k] = l.getD (k + 1) 0 := by
  refine ⟨hs.sublist ((List.dropLast_sublist _).trans (List.drop_sublist _ _)), ?_, ?_⟩
  · have : 2 ≤ l.length := by
      match l, h0, h1 with
      | [], h0, _ => simp at h0
      | [a], h0, h1 => simp at h0 h1; linarith
      | a :: b :: r, _, _ => simp
    simp [cellCount]
    omega
  · intro k hk
    simp [List.getD_eq_getElem?_getD, List.getElem_dropLast]
    rw [List.getElem?_eq_getElem]
    · simp
    · simp at hk; omega

/-- A joined spline satisfies `Joins` for its interior breaks. -/
theorem joins_of_joined {a b : ℕ} {S : Spline} (hS : IsJoinedSpline a b S) :
    Joins ((S.mesh.tBreaks.drop 1).dropLast) ((S.mesh.xBreaks.drop 1).dropLast) a b S.piece := by
  obtain ⟨-, ct, gt⟩ := inner_facts _ zero_lt_one hS.mesh.t_sorted hS.mesh.t_first hS.mesh.t_last
  obtain ⟨-, cx, gx⟩ := inner_facts _ (by norm_num : (-1 : ℝ) < 1) hS.mesh.x_sorted hS.mesh.x_first
    hS.mesh.x_last
  refine ⟨fun k hk j hj o ho x => ?_, fun k hk i hi o ho t => ?_⟩
  · rw [gt k hk]
    have h := hS.t_joins (k + 1) (by omega) (by omega) j (by omega) o ho
    rw [Nat.add_sub_cancel] at h
    exact join_t h x
  · rw [gx k hk]
    have h := hS.x_joins (k + 1) (by omega) (by omega) i (by omega) o ho
    rw [Nat.add_sub_cancel] at h
    exact join_x h t

end JoinedSpline

end Internal

open Internal.JoinedSpline in
/-- A spline joined to the orders `(a, b)` is `min a b` times continuously differentiable on `ℝ²`.
This is `JoinedSplineSmooth`, for the function `(t, x) ↦ S.evalHalf t x` of every spline `S` with
`IsJoinedSpline a b S`. The proof identifies this function with `spl` on the interior breaks, which
are sorted by `inner_facts`, and applies `spl_contDiff` with `n = min a b` to the joins given by
`joins_of_joined`. -/
theorem joinedSplineSmooth : JoinedSplineSmooth := by
  intro a b S hS
  have st := (inner_facts _ zero_lt_one hS.mesh.t_sorted hS.mesh.t_first hS.mesh.t_last).1
  have sx := (inner_facts _ (by norm_num : (-1 : ℝ) < 1) hS.mesh.x_sorted hS.mesh.x_first hS.mesh.x_last).1
  have h := spl_contDiff st sx (min a b) a b S.piece (min_le_left _ _) (min_le_right _ _) (joins_of_joined hS)
  have e : (fun z : ℝ × ℝ => S.evalHalf z.1 z.2) =
      spl ((S.mesh.tBreaks.drop 1).dropLast) ((S.mesh.xBreaks.drop 1).dropLast) S.piece := by
    funext z
    rfl
  rw [e]
  exact_mod_cast h

end GivenShape

end CertCell

end Breakdown
