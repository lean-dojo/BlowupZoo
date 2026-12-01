/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Analysis.Approximation.Splines.HermiteRational
public import DeGregorio.Certificates.SlopeResidual.Data
public import CAS.Continuum.Interval.Rational.DyadicHull
public import CAS.Continuum.Interval.Rational.FiniteSum
public import CAS.Continuum.Interval.Rational.TranslatedLogPanel
public import CAS.Numerics.GridBall
public import CAS.Numerics.PairPolynomial

/-!
# Rational evaluation of candidate log-panel blocks

The frozen integer candidates determine rational Hermite coefficients and finite
outward-rounded log-panel sums. These definitions are shared by the finite checks
and the analytic soundness proofs in `Log` and `Blocks`.
-/

@[expose] public section

open CAS.Splines CAS.Continuum
open RationalInterval
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- The exact rational value, identified with the smoothing replay. -/
def candidateValueQ (i : Fin 8001) : ℚ :=
  (GlobalReplay.valueInteger i.val : ℚ) / GlobalReplay.denominator

/-- The exact rational slope of the candidate. -/
def candidateSlopeQ (i : Fin 8001) : ℚ :=
  (GlobalReplay.slopeInteger i.val : ℚ) / GlobalReplay.denominator

/-- The rational left endpoint of a paper panel. -/
def panelLeftQ (i : Fin 8000) : ℚ := (i.val : ℚ) / 800

/-- The rational right endpoint of a paper panel. -/
def panelRightQ (i : Fin 8000) : ℚ := (i.val + 1 : ℚ) / 800

/-- Executable coefficients of a candidate panel, centered at a rational point. -/
def candidatePanelCoefficients (i : Fin 8000) (x : ℚ) : Fin 4 → ℚ :=
  translatedHermiteCoefficients (panelLeftQ i) (1 / 800)
    (candidateValueQ i.castSucc) (candidateValueQ i.succ)
    (candidateSlopeQ i.castSucc) (candidateSlopeQ i.succ) x

/-- A finite absolute enclosure for one candidate jet-log panel.
Outward rounding limits the denominators used in subsequent global summation. -/
def candidatePanelInterval (bits terms k : ℕ) (i : Fin 8000) (x : ℚ) : RationalInterval :=
  dyadicHull bits (translatedLogPanelInterval terms
    (fun j ↦ const ((differentiateCubicCoefficients^[k] (candidatePanelCoefficients i x)) j))
    (panelLeftQ i) (panelRightQ i) x)

/-- The odd reflection of the candidate's order-`k` log panels. -/
def candidateOddLogInterval (bits terms k : ℕ) (x : ℚ) : RationalInterval :=
  sum Finset.univ fun i : Fin 8000 ↦
    (candidatePanelInterval bits terms k i x).sub
      (candidatePanelInterval bits terms k i (-x))

/-- The even reflection of the candidate's order-`k` log panels. -/
def candidateEvenLogInterval (bits terms k : ℕ) (x : ℚ) : RationalInterval :=
  sum Finset.univ fun i : Fin 8000 ↦
    (candidatePanelInterval bits terms k i x).add
      (candidatePanelInterval bits terms k i (-x))

/-- One block of 100 panel enclosures with odd or even reflection. -/
def candidateLogBlock (bits terms k : ℕ) (odd : Bool) (x : ℚ) (b : Fin 80) :
    RationalInterval :=
  sum Finset.univ fun j : Fin 100 ↦
    let i := finProdFinEquiv (b, j)
    if odd then
      (candidatePanelInterval bits terms k i x).sub
        (candidatePanelInterval bits terms k i (-x))
    else
      (candidatePanelInterval bits terms k i x).add
        (candidatePanelInterval bits terms k i (-x))

open CAS.Numerics in
/-- The quotient of a pair by a natural number is a signed fraction of natural numbers. -/
theorem pairValue_div_eq_signedFrac (a : ℕ × ℕ) (d : ℕ) :
    (pairValue a : ℚ) / d = signedFrac (Nat.blt a.1 a.2) (pairAbs a) d := by
  have habs : (pairAbs a : ℚ) = |(pairValue a : ℚ)| := by
    rw [← Int.cast_abs, ← cast_pairAbs, Int.cast_natCast]
  rcases le_or_gt a.2 a.1 with h | h
  · have hb : Nat.blt a.1 a.2 = false := by
      cases hc : Nat.blt a.1 a.2
      · rfl
      · rw [Nat.blt_eq] at hc; omega
    have hv : (0 : ℚ) ≤ pairValue a := by
      have : (0 : ℤ) ≤ pairValue a := by simp only [pairValue]; omega
      exact_mod_cast this
    rw [hb, signedFrac_false, habs, abs_of_nonneg hv]
  · have hb : Nat.blt a.1 a.2 = true := by rw [Nat.blt_eq]; exact h
    have hv : (pairValue a : ℚ) < 0 := by
      have : pairValue a < 0 := by simp only [pairValue]; omega
      exact_mod_cast this
    rw [hb, signedFrac_true, habs, abs_of_neg hv, neg_div, neg_neg]

end DeGregorio.Certificates.Residual
