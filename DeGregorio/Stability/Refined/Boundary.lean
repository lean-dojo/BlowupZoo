/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.LinearAlgebra.WeightedGram
public import DeGregorio.LinearStability.VelocityMoments.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The six boundary vectors for refined Lemma 4.2

We define the six distinct numerators of the vectors `η₁, ..., η₆` in (8.23) of the
supplementary material of Chen, Hou and Huang; they differ from the six numerators of (4.26).
The constants are the parameter values of supplementary Section 8.2, written as exact
rationals. The profile product `A` denotes `ω̄xx ψ` and `AX` its interior right derivative.
The three pairs are `(g_c, R₁)`, `(g_c + g₀, R₂)`, `(g_c + g_L, R₃)`, with
weight `W = S₃ ϕ`. Dividing by `√W` gives the vectors in (8.23); their signed paired Gram
matrix is the matrix `X` defined after (8.27). The generic weighted moment bound yields
(8.24), in the form (8.25), from the identifications and a strict trace certificate.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8, equations (8.15) to (8.29).
-/

@[expose] public section

namespace DeGregorio.LinearStability.Refined

open Filter MeasureTheory Set PDE.Analysis VelocityMoments
open scoped NNReal

noncomputable section

/-- The left step indicator in (8.16), at the paper's `M₂ = 6.5`. -/
def stepLeft (x : ℝ) : ℝ := if x ≤ 13 / 2 then 1 else 0

/-- The complementary right step indicator in (8.18). -/
def stepRight (x : ℝ) : ℝ := 1 - stepLeft x

/-- The positive denominator `25 d₄ x⁻⁶ + 9 d₅ x⁻⁴` in (8.17). -/
def leftDenominator (x : ℝ) : ℝ := (225 / 2 : ℝ) / x ^ 6 + (9 / 20 : ℝ) / x ^ 4

/-- The remainder after subtracting `d₁/x - d₂x` in (8.15). -/
def hilbertRemainder (A : ℝ → ℝ) (x : ℝ) : ℝ :=
  A x - (11 / 100 : ℝ) / x + (13 / 10000 : ℝ) * x

/-- The first boundary numerator in (8.22), including the completed-square correction
`π d₃²/(4d₁) = 49π/4400`. -/
def r1 (L : ℝ) (A : ℝ → ℝ) (x : ℝ) : ℝ :=
  A x - (7 / 100 : ℝ) / x + (49 * Real.pi / 4400) * gc L x

/-- The left boundary numerator in (8.22). -/
def r2 (AX : ℝ → ℝ) (x : ℝ) : ℝ := x * AX x * stepLeft x

/-- The right boundary numerator in (8.22). -/
def r3 (L : ℝ) (AX : ℝ → ℝ) (x : ℝ) : ℝ := (x - L) * AX x * stepRight x

/-- `S₂ ϕ` in (8.22), before the boundary form is estimated. Writing the density
avoids imposing values of the singular weight at its endpoints. -/
def bulkDensity (L : ℝ) (A AX phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  (3 / 20 : ℝ) * phi x + 1 / 2500 + 625 * hilbertRemainder A x ^ 2 +
    2 / x ^ 4 + (1 / 20 : ℝ) / x ^ 2 +
    AX x ^ 2 * stepLeft x / leftDenominator x +
    (3 / 100 : ℝ) * (1 / (x - L) ^ 2 + 1 / (x + L) ^ 2) +
    (100 / 27 : ℝ) * ((x - L) ^ 2 * AX x * stepRight x) ^ 2

/-- The available boundary weight `S₃ ϕ = 7.5 ϕ - S₂ ϕ` from (8.29). -/
def boundaryWeight (L : ℝ) (A AX phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  (15 / 2 : ℝ) * phi x - bulkDensity L A AX phi x

/-- `S₁ ψ` from (8.22), with the exact error and Hardy coefficients. -/
def derivativeDensity (D2 psi : ℝ → ℝ) (x : ℝ) : ℝ :=
  (D2 x + 1 / 60) * psi x + (10 / 9 : ℝ) / x ^ 2

/-- The paired order in (8.23): `(g_c,R₁)`, `(g_c+g₀,R₂)`, `(g_c+g_L,R₃)`. -/
def numerators (L : ℝ) (A AX : ℝ → ℝ) (i : Fin 3 × Bool) (x : ℝ) : ℝ :=
  match i with
  | (0, false) => gc L x
  | (0, true) => r1 L A x
  | (1, false) => gc L x + g0 x
  | (1, true) => r2 AX x
  | (2, false) => gc L x + gL L x
  | (2, true) => r3 L AX x

/-- The boundary form `P(ω)` in (8.22). -/
def boundaryForm (L c u0 uL : ℝ) (A AX omega : ℝ → ℝ) : ℝ :=
  c * (∫ x in Ioo 0 L, r1 L A x * omega x) +
    (c + u0) * (∫ x in Ioo 0 L, r2 AX x * omega x) +
    (c + uL) * ∫ x in Ioo 0 L, r3 L AX x * omega x

/-- Positivity of the denominator in the left weighted Young inequality. -/
theorem leftDenominator_pos {x : ℝ} (hx : x ≠ 0) : 0 < leftDenominator x := by
  unfold leftDenominator
  positivity

/-- The moment pairing is the boundary form, using the proved endpoint PV
and logarithmic velocity identities. -/
private theorem sum_moments_eq_boundaryForm
    {L : ℝ} {A AX W omega u : ℝ → ℝ} {K : ℝ≥0}
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0)
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < W x)
    (hn : ∀ i, MemLp (fun x ↦ numerators L A AX i x / √(W x))
      2 (volume.restrict (Ioo 0 L)))
    (hw : MemLp (fun x ↦ omega x * √(W x)) 2 (volume.restrict (Ioo 0 L))) :
    (∑ i : Fin 3, (∫ x in Ioo 0 L, numerators L A AX (i, false) x * omega x) *
      (∫ x in Ioo 0 L, numerators L A AX (i, true) x * omega x)) =
        boundaryForm L (-u L / L) (hilbertPV omega 0) (hilbertPV omega L) A AX omega := by
  obtain ⟨h0, hmean, hLmoment⟩ := coefficient_moments_of_lipschitzWith
    hL homega hodd hsupport (fun _ ↦ rfl) hu hu0
  have hgc : IntegrableOn (fun x ↦ gc L x * omega x) (Ioo 0 L) :=
    integrable_mul_of_memLp_div_sqrt hW (hn (0, false)) hw
  have hg0 : IntegrableOn (fun x ↦ g0 x * omega x) (Ioo 0 L) := by
    apply ((integrable_mul_of_memLp_div_sqrt hW (hn (1, false)) hw).sub hgc).congr
    exact Eventually.of_forall fun x ↦ by dsimp [numerators]; ring
  have hgL : IntegrableOn (fun x ↦ gL L x * omega x) (Ioo 0 L) := by
    apply ((integrable_mul_of_memLp_div_sqrt hW (hn (2, false)) hw).sub hgc).congr
    exact Eventually.of_forall fun x ↦ by dsimp [numerators]; ring
  have hadd0 : (∫ x in Ioo 0 L, (gc L x + g0 x) * omega x) =
      -u L / L + hilbertPV omega 0 := by
    simp_rw [add_mul]
    rw [integral_add hgc hg0, hmean, h0]
  have haddL : (∫ x in Ioo 0 L, (gc L x + gL L x) * omega x) =
      -u L / L + hilbertPV omega L := by
    simp_rw [add_mul]
    rw [integral_add hgc hgL, hmean, hLmoment]
  simp only [Fin.sum_univ_three, numerators, boundaryForm, hmean, hadd0, haddL]

/-- The exact six-vector trace certificate yields the boundary estimate (8.25) in absolute value,
with a constant `C < 1`, uniformly for compact Lipschitz odd perturbations and their PV
velocity. -/
theorem exists_boundaryForm_bound_of_trace
    {L : ℝ} {A AX W : ℝ → ℝ} (hL : 0 < L)
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < W x)
    (hn : ∀ i, MemLp (fun x ↦ numerators L A AX i x / √(W x))
      2 (volume.restrict (Ioo 0 L)))
    (htrace : Matrix.trace
      (pairedMomentMatrix (volume.restrict (Ioo 0 L)) W
        (numerators L A AX) momentPairSwap ^ 4) < 16) :
    ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧ ∀ (omega u : ℝ → ℝ) (K : ℝ≥0),
      LipschitzWith K omega → HasCompactSupport omega → Function.Odd omega →
      (∀ y, L ≤ y → omega y = 0) →
      (∀ x, HasDerivAt u (hilbertPV omega x) x) → u 0 = 0 →
      MemLp (fun x ↦ omega x * √(W x)) 2 (volume.restrict (Ioo 0 L)) →
      |boundaryForm L (-u L / L) (hilbertPV omega 0) (hilbertPV omega L) A AX omega| ≤
        C * ∫ x in Ioo 0 L, omega x ^ 2 * W x := by
  obtain ⟨C, hC, hClt, hbound⟩ :=
    exists_abs_three_moment_products_le_of_trace_lt_sixteen hW hn htrace
  refine ⟨C, hC, hClt, ?_⟩
  intro omega u K homega _ hodd hsupport hu hu0 hw
  have h := hbound omega hw
  rwa [sum_moments_eq_boundaryForm hL homega hodd hsupport hu hu0 hW hn hw] at h

end

end DeGregorio.LinearStability.Refined
