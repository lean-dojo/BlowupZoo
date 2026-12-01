/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.InputsBalls
public import DeGregorio.Stability.Refined.Canonical.DensityCells

/-!
# Balls for the refined derivative density on canonical cells

`derivativeDensityBalls` evaluates `derivativeDensityRange` on the input balls with the same
expression and encloses it (`derivativeDensityBalls_encloses`). `densityCellBallCheck i` decides
`DerivativeDensityCellCheck i` from balls of precision `128`
(`derivativeDensityCellCheck_of_ballCheck`).
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics IntervalBalls CAS.Continuum
open Nonlocal.Canonical.ReserveCells

/-- The balls of `derivativeDensityRange s` at precision `P`. -/
def derivativeDensityBalls (P : ℕ) (S : InputsBalls) : IntervalBalls :=
  let transport := (S.c.mul P S.x).add S.u
  let reaction := constMul (1 / 2) (S.c.add S.v)
  let profileTerm := constMul (1 / 2) (divPositiveOrZero P (transport.mul P S.p) S.f.neg)
  let originTerm := constMul (1 / 2) (divPositiveOrZero P transport S.x)
  let supportTerm := divPositiveOrZero P (transport.mul P S.x) (S.gap P)
  let hardyTerm := divPositiveOrZero P (constMul (1000 / 9) S.f.neg) (S.x.mul P (S.gap P))
  ((((reaction.add profileTerm).sub originTerm).sub supportTerm).add (const P (1 / 60))).add
    hardyTerm

/-- The denominators and the density bound of `DerivativeDensityCellCheck i`, decided on balls
of precision `128`. -/
def densityCellBallCheck (i : ℕ) : Bool :=
  let S := inputsBalls 128 i
  GridBall.posCertain S.x.lo && GridBall.posCertain S.f.neg.lo &&
    GridBall.posCertain (S.gap 128).lo && GridBall.posCertain (S.x.mul 128 (S.gap 128)).lo &&
    GridBall.leCertain (derivativeDensityBalls 128 S).hi (GridBall.ofRat 128 (-1 / 4))

private theorem derivativeDensityBalls_encloses {P : ℕ} {S : InputsBalls} {s : Inputs}
    (h : S.Encloses P s) : (derivativeDensityBalls P S).Encloses P (derivativeDensityRange s) := by
  have hT := add_encloses (mul_encloses h.2.2.2.2.2.2 h.1) h.2.2.2.2.1
  have hgap := InputsBalls.gap_encloses h
  exact add_encloses (add_encloses (sub_encloses (sub_encloses (add_encloses
    (constMul_encloses (add_encloses h.2.2.2.2.2.2 h.2.2.2.2.2.1) _)
    (constMul_encloses (divPositiveOrZero_encloses (mul_encloses hT h.2.2.1)
      (neg_encloses h.2.1)) _))
    (constMul_encloses (divPositiveOrZero_encloses hT h.1) _))
    (divPositiveOrZero_encloses (mul_encloses hT h.1) hgap)) (const_encloses _))
    (divPositiveOrZero_encloses (constMul_encloses (neg_encloses h.2.1) _)
      (mul_encloses h.1 hgap))

/-- A cell passing the ball check passes the canonical density check. -/
theorem derivativeDensityCellCheck_of_ballCheck {i : Fin 8000}
    (h : densityCellBallCheck i.val = true) : DerivativeDensityCellCheck i := by
  simp only [densityCellBallCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  have hin := inputsBalls_encloses 128 i
  exact ⟨lo_pos_of hin.1 h₁, lo_pos_of (neg_encloses hin.2.1) h₂,
    lo_pos_of (InputsBalls.gap_encloses hin) h₃,
    lo_pos_of (mul_encloses hin.1 (InputsBalls.gap_encloses hin)) h₄,
    hi_le_of (derivativeDensityBalls_encloses hin) h₅⟩

end DeGregorio.Stability.Refined.Canonical
