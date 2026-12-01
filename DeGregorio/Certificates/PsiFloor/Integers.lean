/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.SlopeResidual.Data

/-!
# Integer Bernstein controls for the derivative-weight floor

We check the floor `ψ ≥ ψ₁` of (10.1) in the supplementary material of Chen, Hou and Huang
through a polynomial margin, panel by panel; `comparisonPsi_le_derivativeEnergyWeight_exactSlopes`
is the conclusion. On panel `i`, multiply the polynomial margin
`100*x*(100-x²) + 97*(100+x²)*f(x)` by `10*800³*2^66`.
Its six degree-five Bernstein controls are integer expressions in the stored
nodal numerators and the two slope numerators.

Lowering the left slope and raising the right slope by the certified residual
budget lowers the entire Hermite panel. The finite checks therefore include
the error between the stored candidate and the canonical exact slopes.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Lemma 10.1 of Section 10.1, the bound for `ψ` in (10.1).
-/

@[expose] public section

namespace DeGregorio.Profiles.PsiFloorCertificate

open GlobalReplay

/-- The six Bernstein controls of the polynomial obtained by clearing the
positive denominator in the derivative-weight comparison `ψ ≥ ψ₁` of supplementary (10.1).
The final argument is the common denominator of the four Hermite data. -/
def marginNumerator {R : Type*} [CommRing R] (i a b da db d : R) (k : Fin 6) : R :=
  let c := 1000 * i * (64000000 - i ^ 2)
  let e := 64000000 - 3 * i ^ 2
  let q := i ^ 2 + 64000000
  let r := i * (i + 1) + 64000000
  let s := (i + 1) ^ 2 + 64000000
  ![c * d + 776000 * q * a,
    (c + 200 * e) * d + 155200 * (3 * q + 2 * r) * a + 194 * q * da,
    (c + 400 * e - 300 * i) * d + 77600 * (6 * r + s) * a +
      232800 * q * b + 194 * r * da - 97 * q * db,
    (c + 600 * e - 900 * i - 100) * d + 232800 * s * a +
      77600 * (q + 6 * r) * b + 97 * s * da - 194 * r * db,
    (c + 800 * e - 1800 * i - 400) * d +
      155200 * (2 * r + 3 * s) * b - 194 * s * db,
    1000 * (i + 1) * (64000000 - (i + 1) ^ 2) * d + 776000 * s * b] k

/-- A lower panel uses the full certified slope-error budget at both ends. -/
def integerMarginLower (i : ℕ) (k : Fin 6) : ℤ :=
  marginNumerator i (valueInteger i) (valueInteger (i + 1))
    (slopeInteger i - residualBudget) (slopeInteger (i + 1) + residualBudget)
    denominator k

/-- All six lower Bernstein controls on a panel are nonnegative. -/
def PanelCheck (i : ℕ) : Prop :=
  ∀ k : Fin 6, 0 ≤ integerMarginLower i k

instance (i : ℕ) : Decidable (PanelCheck i) := by
  unfold PanelCheck
  infer_instance

end DeGregorio.Profiles.PsiFloorCertificate
