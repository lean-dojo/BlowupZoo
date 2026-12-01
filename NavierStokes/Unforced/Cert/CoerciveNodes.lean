/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveStatement
public import NavierStokes.Unforced.Cert.ExtendedCoerciveDefs
public import NavierStokes.Unforced.Space.Coord

/-!
# The propositions of the coercive theorems, one for each lemma of the plan

The proof of the coercive theorems is cut into lemmas proved in separate modules, and each is stated
here as a proposition that other proofs can assume. One of the four ends is
`Breakdown.Coercive.MultiplierDensityHolds`: for admissible mode weights, every perturbation with a
right side has a multiplier field, with a bound of its norm and the inequality between `densityPos`
and `densityNeg`. `Breakdown.Coercive.multiplierDensityHolds_of_nodes` of
`NavierStokes.Unforced.Cert.CoerciveAssembly` composes the propositions.

## Motivation

The proof of the coercive theorems is cut into lemmas that are proved in separate modules. This
module states each lemma as a proposition, so that a proof module can take other lemmas as
hypotheses without importing their proofs. It also defines the quantities in which the lemmas
are stated. It serves the coercive estimate of a certificate (question `unforced`); the
certificate, coercive, cell and fractional chains reach it.

## The idea

For a perturbation `v` with right side `F`, the coercive theorems build a multiplier field
`M`: `-Δv` plus sums over the modes, weighted by `i epsW` on the curls and by `i muW` on the
velocities. They bound `⟨F, M⟩` from below by the integral of a density. The plan has four
groups of statements.

1. Tools for modes: the rotations about the axis are isometries with the group law
   (`AxialRotationHolds`); the Parseval identity on the torus of time and angle and for the
   modes of a field (`TorusSquareSumHolds`, `ModeSquareSumHolds`); the modes of weak
   derivatives and the rule under rotations (`ModeDerivativeHolds`, `ModeRotationHolds`); the
   divergence-free part of a square integrable periodic field (`SolenoidalModeHolds`).
2. Smooth perturbations: a smooth perturbation is a perturbation; the energy identity, in which
   the pairing of the linearized operator with `-Δv` is the integral of `|∇ω|² + ¼|ω|²` plus
   the stretch form, `ω` the curl; the split of `⟨F, M⟩` into that pairing, an `eps` pairing and
   a `mu` pairing; a lower bound for each of them; and their sum (`ModeDensitySmoothHolds`,
   `PieceDensitySmoothHolds`).
3. All perturbations: the multiplier field exists with a bound of its norm; the lower bound
   passes to the limit along a smooth approximation; and the absorption step turns the lower
   bound into the inequality between `densityPos` and `densityNeg`.
4. The four ends: `MultiplierDensityHolds`, `PieceMultiplierDensityHolds`,
   `ModeAzimuthalGainHolds`, `StretchMeanBoundHolds`.

A lower bound `X ≥ ∫ D` is written without subtraction of infinite quantities, as
`∫ D⁺ + X⁻ ≤ X⁺ + ∫ D⁻` (`IsDensityLowerBound`, and `IsSplitLowerBound` of the definitions of
the extended coercive theorem).

## Main results

Apart from the basic lemmas of its last section, the module has definitions only: more than thirty
propositions whose names end in `Holds`, and 24 other definitions.

* **definition** `Breakdown.Coercive.MultiplierDensityHolds`,
  `Breakdown.Coercive.PieceMultiplierDensityHolds`: the density inequality for mode weights and
  for piece weights, for every perturbation and right side.
* **definition** `Breakdown.Coercive.ModeAzimuthalGainHolds`,
  `Breakdown.Coercive.StretchMeanBoundHolds`: the gain of a mode with `|n| ≥ 2`, and the lower
  bound of the mean of the stretch form by the stretch charges.
* **definition** `Breakdown.Coercive.AxialRotationHolds`,
  `Breakdown.Coercive.TorusSquareSumHolds`, `Breakdown.Coercive.ModeSquareSumHolds`,
  `Breakdown.Coercive.ModeDerivativeHolds`, `Breakdown.Coercive.ModeRotationHolds`,
  `Breakdown.Coercive.SolenoidalModeHolds`: the tools for modes of group 1.
* **definition** `Breakdown.Coercive.smoothRight`: for a smooth `v`, the field
  `(1/P) ∂_σ v + ½ v + ½ (y·∇) v - Δv + (W·∇) v + (v·∇) W`.
* **definition** `Breakdown.Coercive.IsSolenoidalPartOf`: `Q` is measurable, of period one and
  square integrable over a period, is orthogonal to the gradients of periodic test potentials,
  and has the same pairings as `F` with divergence-free periodic test fields.
* **definition** `Breakdown.Coercive.epsPairing`, `Breakdown.Coercive.muPairing`: the sums over
  the modes of `∫₀¹∫ Re(i wt_ι ⟨curl v_ι, curl f_ι⟩)` and of `∫₀¹∫ Re(i wt_ι ⟨v_ι, Q_ι⟩)`.
* **definition** `Breakdown.Coercive.ModeDensitySmoothHolds`,
  `Breakdown.Coercive.PieceDensitySmoothHolds`, `Breakdown.Coercive.ModeFieldExistsHolds`,
  `Breakdown.Coercive.PieceFieldExistsHolds`, `Breakdown.Coercive.ModeDensityPassageHolds`,
  `Breakdown.Coercive.PieceDensityPassageHolds`, `Breakdown.Coercive.ModeAbsorbStepHolds`,
  `Breakdown.Coercive.PieceAbsorbStepHolds`: the lower bound for smooth perturbations, the
  existence of the multiplier field, the passage to the limit, and the absorption step.
* **definition** `Breakdown.Coercive.modePos`, `Breakdown.Coercive.modeRest`,
  `Breakdown.Coercive.reVec`, `Breakdown.Coercive.imVec`, `Breakdown.Coercive.reMat`,
  `Breakdown.Coercive.imMat`, `Breakdown.Coercive.rotC`, `Breakdown.Coercive.rotCMat`: the
  positive part and the rest of the density of one mode before absorption; the real and
  imaginary parts of a complex vector and matrix as a real vector and a linear map; the
  rotation acting on complex vectors and matrices.
* **general lemma** `Breakdown.Coercive.norm_axialRot`, `Breakdown.Coercive.imVec_apply`,
  `Breakdown.Coercive.reVec_apply`, `Breakdown.Coercive.rot_inv`,
  `Breakdown.Coercive.Internal.smoothRight_eq` and 10 more, in the last section of the file: basic
  facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveStatement` (the weights, the densities
and `MultiplierInequality`) and `NavierStokes.Unforced.Cert.ExtendedCoerciveDefs` (smooth
perturbations, smooth approximations, `IsSplitLowerBound`). Forty-three modules import it.
`NavierStokes.Unforced.Cert.CoerciveAssembly` composes the propositions, and
`NavierStokes.Unforced.Cert.CoerciveMain` and `NavierStokes.Unforced.Cert.ExtendedCoerciveMain`
supply the proofs.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here. Every name that ends in
`Holds` is a proposition, not a proof; the modules named under Relations prove them. -/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

def MultiplierDensityHolds : Prop :=
  ∀ {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ) {k : ℕ} (Γ : Set Symmetry) (W : ℝ → Space → Space)
    (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (_hm : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio) (_hb : b.IsValid m W)
    (_hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (_hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (_hwb : ∃ B, ∀ y, w y ≤ B)
    (_hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (_hactp : ∀ i, IsTimePeriodic (act i))
    (_hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤),
    ∀ v G H g, IsPerturbation Γ P v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide W act κ v G g F →
      ∃ M, m.IsMultiplierField v G H M ∧
        m.frequencySeminormSq P v < ⊤ ∧
        periodNorm M ≤ m.multiplierConstant w₀ epsSup epsGradSup ratio
          * Real.sqrt (m.c * weightedEnergy w G H + m.cμ * (m.frequencySeminormSq P v).toReal) ∧
        (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityPos P b w v G H W σ y)
            + ENNReal.ofReal (-m.multiplierGap P w act v G H κ F M)
          ≤ ENNReal.ofReal (m.multiplierGap P w act v G H κ F M)
            + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityNeg P b w v G H W σ y

def PieceMultiplierDensityHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ} (Γ : Set Symmetry) (W : ℝ → Space → Space)
    (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (_hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (_hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (_hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (_hwb : ∃ B, ∀ y, w y ≤ B)
    (_hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (_hactp : ∀ i, IsTimePeriodic (act i))
    (_hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤),
    ∀ v G H g, IsPerturbation Γ P v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide W act κ v G g F →
      ∃ M, m.IsMultiplierField v G H M ∧
        m.seminormSq P v < ⊤ ∧
        periodNorm M ≤ Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt w₀) ^ 2 / m.c + ratio / m.cμ)
          * Real.sqrt (m.c * weightedEnergy w G H + m.cμ * (m.seminormSq P v).toReal) ∧
        (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityPos P h w v G H W σ y)
            + ENNReal.ofReal (-m.multiplierGap P w act v G H κ F M)
          ≤ ENNReal.ofReal (m.multiplierGap P w act v G H κ F M)
            + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityNeg P h w v G H W σ y

def ModeAzimuthalGainHolds : Prop :=
  ∀ (P : ℝ) (Γ : Set Symmetry) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (g : ℝ → Space → Space) (_hv : IsPerturbation Γ P v G H g) (ι : ℤ × ℤ) (_hk : 2 ≤ |ι.2|),
    ∀ᵐ z : ℝ × Space,
      ((|ι.2| : ℝ) - 1) ^ 2 / cylRadius z.2 ^ 2 * cnormSq (modeVel ι v z.1 z.2)
          ≤ cnormSq (modeGrad ι G z.1 z.2) ∧
        ((|ι.2| : ℝ) - 2) ^ 2 / cylRadius z.2 ^ 2 * cnormSq (modeGrad ι G z.1 z.2)
          ≤ cnormSq (modeSecondDeriv ι H z.1 z.2)

def StretchMeanBoundHolds : Prop :=
  ∀ {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (Γ : Set Symmetry) (W : ℝ → Space → Space) (_hb : b.IsValid m W)
    (_hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (_hlen : ∀ y, 0 < m.len y) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (g : ℝ → Space → Space) (_hv : IsPerturbation Γ P v G H g),
    ∀ᵐ y : Space,
      ENNReal.ofReal (-∫ σ in Set.Icc (0 : ℝ) 1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          stretchForm W v G σ (axialRot φ y))
        ≤ ENNReal.ofReal (2 * Real.pi) * ∑' ι : ℤ × ℤ, ENNReal.ofReal (m.stretchCharge b v G ι 0 y)

def reVec (x : Fin 3 → ℂ) : Space := ∑ i : Fin 3, (x i).re • unitVector i

def imVec (x : Fin 3 → ℂ) : Space := ∑ i : Fin 3, (x i).im • unitVector i

def reMat (g : Fin 3 × Fin 3 → ℂ) : Space →L[ℝ] Space :=
  ∑ j : Fin 3, (innerSL ℝ (unitVector j)).smulRight (∑ i : Fin 3, (g (i, j)).re • unitVector i)

def imMat (g : Fin 3 × Fin 3 → ℂ) : Space →L[ℝ] Space :=
  ∑ j : Fin 3, (innerSL ℝ (unitVector j)).smulRight (∑ i : Fin 3, (g (i, j)).im • unitVector i)

def rotC (ψ : ℝ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => ∑ j : Fin 3, ((axialRot ψ (unitVector j) i : ℝ) : ℂ) * x j

def rotCMat (ψ : ℝ) (g : Fin 3 × Fin 3 → ℂ) : Fin 3 × Fin 3 → ℂ :=
  fun ij => ∑ a : Fin 3, ∑ c : Fin 3,
    ((axialRot ψ (unitVector a) ij.1 : ℝ) : ℂ) * g (a, c) * ((axialRot (-ψ) (unitVector ij.2) c : ℝ) : ℂ)

/-- For a smooth `v`, the field `(1/P) ∂_σ v + ½ v + ½ (y·∇) v - Δv + (W·∇) v + (v·∇) W`. -/
def smoothRight (P : ℝ) (W v : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space :=
  (1 / P) • deriv (fun s => v s y) σ + (1 / 2 : ℝ) • v σ y + (1 / 2 : ℝ) • fderiv ℝ (v σ) y y
    - secondDerivTrace (secondDerivField v σ y) + fderiv ℝ (v σ) y (W σ y) + fderiv ℝ (W σ) y (v σ y)

/-- The property that `Q` is the solenoidal part of `F`. That is, `Q` is measurable, of period one
in time and square integrable over a period, is orthogonal to the gradients of periodic test
potentials, and has the same pairings over a period as `F` with divergence-free periodic test
fields. -/
def IsSolenoidalPartOf (F Q : ℝ → Space → Space) : Prop :=
  AEStronglyMeasurable (fun z : ℝ × Space => Q z.1 z.2) volume ∧ IsTimePeriodic Q ∧
    periodLIntegral (fun σ y => ‖Q σ y‖ ^ 2) < ⊤ ∧
    (∀ q, IsPeriodicTestPotential q →
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (Q σ y) (gradientAt (q σ) y) = 0) ∧
    ∀ ψ, IsPeriodicTestField ψ →
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (Q σ y) (ψ σ y) =
        ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (F σ y) (ψ σ y)

def AxialRotationHolds : Prop :=
  (∀ φ, ∃ R : Space ≃ₗᵢ[ℝ] Space, ∀ y, R y = axialRot φ y) ∧
    (∀ φ ψ y, axialRot (φ + ψ) y = axialRot φ (axialRot ψ y)) ∧
    (∀ y, axialRot 0 y = y) ∧
    (∀ φ y, axialRot (φ + 2 * Real.pi) y = axialRot φ y) ∧
    ∀ φ y, cylRadius (axialRot φ y) = cylRadius y ∧ axialRot φ y 2 = y 2

def TorusSquareSumHolds : Prop :=
  ∀ g : ℝ → ℝ → ℝ,
    AEStronglyMeasurable (fun z : ℝ × ℝ => g z.1 z.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)))) →
    (∫⁻ τ in Set.Icc (0 : ℝ) 1, ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g τ φ ^ 2)) < ⊤ →
    ∑' ι : ℤ × ℤ, ENNReal.ofReal (‖modeAverage ι (fun τ φ (_ : Unit) => g τ φ) ()‖ ^ 2) =
      ENNReal.ofReal (1 / (2 * Real.pi)) *
        ∫⁻ τ in Set.Icc (0 : ℝ) 1, ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g τ φ ^ 2)

def ModeSquareSumHolds : Prop :=
  (∀ X : ℝ → Space → Space, AEStronglyMeasurable (fun z : ℝ × Space => X z.1 z.2) volume →
      IsTimePeriodic X → periodLIntegral (fun σ y => ‖X σ y‖ ^ 2) < ⊤ →
      periodLIntegral (fun σ y => ‖X σ y‖ ^ 2) =
        ∑' ι : ℤ × ℤ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι X σ y))) ∧
    (∀ G : ℝ → Space → (Space →L[ℝ] Space), AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume →
      IsTimePeriodic G → periodLIntegral (fun σ y => matSq (G σ y)) < ⊤ →
      periodLIntegral (fun σ y => matSq (G σ y)) =
        ∑' ι : ℤ × ℤ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeGrad ι G σ y))) ∧
    (∀ H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space),
      AEStronglyMeasurable (fun z : ℝ × Space => H z.1 z.2) volume →
      IsTimePeriodic H → periodLIntegral (fun σ y => secondDerivSq (H σ y)) < ⊤ →
      periodLIntegral (fun σ y => secondDerivSq (H σ y)) =
        ∑' ι : ℤ × ℤ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeSecondDeriv ι H σ y))) ∧
    ∀ X Y : ℝ → Space → Space, AEStronglyMeasurable (fun z : ℝ × Space => X z.1 z.2) volume →
      AEStronglyMeasurable (fun z : ℝ × Space => Y z.1 z.2) volume →
      IsTimePeriodic X → IsTimePeriodic Y →
      periodLIntegral (fun σ y => ‖X σ y‖ ^ 2) < ⊤ → periodLIntegral (fun σ y => ‖Y σ y‖ ^ 2) < ⊤ →
      HasSum (fun ι : ℤ × ℤ => ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (cdot (modeVel ι X σ y) (modeVel ι Y σ y)).re)
        (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (X σ y) (Y σ y))

def ModeDerivativeHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) v G H g, IsPerturbation Γ P v G H g → ∀ ι : ℤ × ℤ,
    (∀ᵐ σ, IsWeakGradient (fun y => reVec (modeVel ι v σ y)) (fun y => reMat (modeGrad ι G σ y)) ∧
      IsWeakGradient (fun y => imVec (modeVel ι v σ y)) (fun y => imMat (modeGrad ι G σ y))) ∧
    (∀ᵐ σ, ∀ l : Fin 3,
      IsWeakGradient (fun y => reVec (fun i => modeGrad ι G σ y (i, l)))
          (fun y => reMat (fun ij => modeSecondDeriv ι H σ y (ij.1, ij.2, l))) ∧
        IsWeakGradient (fun y => imVec (fun i => modeGrad ι G σ y (i, l)))
          (fun y => imMat (fun ij => modeSecondDeriv ι H σ y (ij.1, ij.2, l)))) ∧
    ∀ᵐ z : ℝ × Space, ∑ i : Fin 3, modeGrad ι G z.1 z.2 (i, i) = 0

def ModeRotationHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) v G H g, IsPerturbation Γ P v G H g → ∀ (ι : ℤ × ℤ) (ψ : ℝ),
    (∀ᵐ z : ℝ × Space, modeVel ι v z.1 (axialRot ψ z.2) =
      fun i => Complex.exp (((ι.2 * ψ : ℝ) : ℂ) * Complex.I) * rotC ψ (modeVel ι v z.1 z.2) i) ∧
    ∀ᵐ z : ℝ × Space, modeGrad ι G z.1 (axialRot ψ z.2) =
      fun ij => Complex.exp (((ι.2 * ψ : ℝ) : ℂ) * Complex.I) * rotCMat ψ (modeGrad ι G z.1 z.2) ij

def SolenoidalModeHolds : Prop :=
  ∀ F : ℝ → Space → Space, AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume →
    IsTimePeriodic F → periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
    ∃ Q, IsSolenoidalPartOf F Q ∧ periodNorm Q ≤ periodNorm F ∧
      periodNorm (fun σ y => (2 : ℝ) • Q σ y - F σ y) = periodNorm F ∧
      (∀ Q', IsSolenoidalPartOf F Q' → ∀ᵐ z : ℝ × Space, Q' z.1 z.2 = Q z.1 z.2) ∧
      ∀ τ φ, IsSolenoidalPartOf (fun σ y => axialRot (-φ) (F (σ + τ) (axialRot φ y)))
        (fun σ y => axialRot (-φ) (Q (σ + τ) (axialRot φ y)))

def CurlWeightIdentityHolds : Prop :=
  ∀ (φ : Space → ℝ) (u : Space → Space), ContDiff ℝ 2 φ → ContDiff ℝ ∞ u → HasCompactSupport u →
    (∀ y, divergenceAt u y = 0) →
    ∫ y, φ y * ‖curlVec (fderiv ℝ u y)‖ ^ 2 =
      (∫ y, φ y * matSq (fderiv ℝ u y)) - ∫ y, ∑ i : Fin 3, ∑ j : Fin 3,
        fderiv ℝ (fun x => fderiv ℝ φ x) y (unitVector i) (unitVector j) * u y i * u y j

def modeValues (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  f (Real.sqrt (cnormSq (modeSecondDeriv ι (secondDerivField v) σ y)))
    (Real.sqrt (cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι (secondDerivField v) σ y))))
    (Real.sqrt (cnormSq (modeGrad ι (gradField v) σ y)))
    (Real.sqrt (cnormSq (curlOfGrad (modeGrad ι (gradField v) σ y))))
    (Real.sqrt (cnormSq (modeVel ι v σ y)))

def IsDensityLowerBound (X : ℝ) (D : ℝ → Space → ℤ × ℤ → ℝ) : Prop :=
  (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (D σ y ι)) + ENNReal.ofReal (-X)
    ≤ ENNReal.ofReal X + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (-D σ y ι)

def epsPairing (wt : ℤ × ℤ → Space → ℝ) (v f : ℝ → Space → Space) : ℝ :=
  ∑' ι : ℤ × ℤ, ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
    (Complex.I * (wt ι y : ℂ) * cdot (curlOfGrad (modeGrad ι (gradField v) σ y))
      (curlOfGrad (modeGrad ι (gradField f) σ y))).re

def muPairing (wt : ℤ × ℤ → Space → ℝ) (v Q : ℝ → Space → Space) : ℝ :=
  ∑' ι : ℤ × ℤ, ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
    (Complex.I * (wt ι y : ℂ) * cdot (modeVel ι v σ y) (modeVel ι Q σ y)).re

def vorticityEnergy (v : ℝ → Space → Space) : ℝ :=
  ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y)
    + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v σ) y)‖ ^ 2)

def modeEpsDensity {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (ι : ℤ × ℤ) (y : Space)
    (xc xo x1 x0 : ℝ) : ℝ :=
  -m.shareHat ι y * xc ^ 2 + (m.coefA P b ι y - 1 / 4) * xo ^ 2
    - (Real.sqrt 2 * m.eps ι y * b.meanVort y + m.epsNb ι y * (b.wave1 y + (1 / 2) * b.waveVort y)) * x1 ^ 2
    - (1 / 2) * m.epsNb ι y * b.wave2 y / m.len2 y * x0 ^ 2
    - Real.sqrt 2 * m.eps ι y * b.meanVortGrad y * x1 * x0

def modeMuDensity {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (ι : ℤ × ℤ) (y : Space)
    (x1 x0 : ℝ) : ℝ :=
  -m.share4 y * ModeWeights.ind (0 < m.muNb ι y) * x1 ^ 2
    + (m.coefB P b ι y + ModeWeights.secondDerivNorm (m.convZ (m.classOf ι)) y
      + (1 / 2) * m.epsNb ι y * b.wave2 y / m.len2 y) * x0 ^ 2
    - (m.mu ι y * b.perpSpeed (m.classOf ι) y + m.muGrad ι y) * x1 * x0

open Classical in
def pieceEpsDensity {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (β : Fin nE) (ι : ℤ × ℤ) (y : Space) (xc xo x1 x0 : ℝ) : ℝ :=
  -((m.epsP β).share1 y * ModeWeights.ind (PieceWeights.inPiece (m.epsP β).modes ι)
      * ModeWeights.ind (0 < (m.epsP β).wt y + PieceWeights.wtGrad (m.epsP β).wt y)
    + (m.epsP β).share2 y * ModeWeights.ind (0 < (m.epsP β).wt y)
      * PieceWeights.outward h (m.epsP β).modes h.ampW ι y / (m.epsP β).scale y) * xc ^ 2
  + (ModeWeights.ind (PieceWeights.inPiece (m.epsP β).modes ι) *
      ((m.epsP β).wt y * |PieceWeights.frameFreq P (m.epsP β).frame ι|
        - ((m.epsP β).wt y * (m.epsP β).speed y + PieceWeights.wtGrad (m.epsP β).wt y) ^ 2
          / (4 * (m.epsP β).share1 y)
        - (m.epsP β).wt y ^ 2 * (m.epsP β).scale y * PieceWeights.inward h (m.epsP β).modes h.ampW ι y
            / (4 * (m.epsP β).share2 y)
        - (m.epsP β).wt y * (|(m.epsP β).frame| + (1 / 2) * (1 + (m.epsP β).t0 y) * h.supVort y
          + (1 / 2) * (m.epsP β).len y * h.supGradVort y
          + (1 / 2) * (m.epsP β).t1 y * PieceWeights.inward h (m.epsP β).modes h.ampGradW ι y
          + (1 / 2) * (m.epsP β).t2 y * PieceWeights.inward h (m.epsP β).modes h.ampGradVort ι y
          + (1 / 2) * (m.epsP β).t3 y * PieceWeights.inward h (m.epsP β).modes h.ampVort ι y))
    - (m.epsP β).wt y * PieceWeights.outward h (m.epsP β).modes h.ampGradW ι y / (2 * (m.epsP β).t1 y)) * xo ^ 2
  - (m.epsP β).wt y * (ModeWeights.ind (PieceWeights.inPiece (m.epsP β).modes ι) * h.supVort y
      / (2 * (m.epsP β).t0 y) + PieceWeights.outward h (m.epsP β).modes h.ampVort ι y / (2 * (m.epsP β).t3 y))
    * x1 ^ 2
  - (m.epsP β).wt y * (ModeWeights.ind (PieceWeights.inPiece (m.epsP β).modes ι) * h.supGradVort y
      / (2 * (m.epsP β).len y)
      + PieceWeights.outward h (m.epsP β).modes h.ampGradVort ι y / (2 * (m.epsP β).t2 y)) * x0 ^ 2

open Classical in
def pieceMuDensity {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (β : Fin nM) (ι : ℤ × ℤ) (y : Space) (x1 x0 : ℝ) : ℝ :=
  -(ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
        * ModeWeights.ind (0 < (m.muP β).wt y + PieceWeights.wtGrad (m.muP β).wt y) * (m.muP β).share y
      + (m.muP β).wt y * PieceWeights.outward h (m.muP β).modes h.ampW ι y / (2 * (m.muP β).t4 y)) * x1 ^ 2
  + (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) *
        ((1 - m.cμ) * (m.muP β).wt y * |PieceWeights.frameFreq P (m.muP β).frame ι|
          - ((m.muP β).wt y * (m.muP β).speed y + PieceWeights.wtGrad (m.muP β).wt y) ^ 2
            / (4 * (m.muP β).share y)
          - (m.muP β).wt y * |(m.muP β).frame|
          - (1 / 2) * (m.muP β).t4 y * (m.muP β).wt y * PieceWeights.inward h (m.muP β).modes h.ampW ι y
          - (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2
          - PieceWeights.harmonicSum h y * (PieceWeights.harmonicSum h y
              - PieceWeights.inward h (m.muP β).modes h.ampGradW ι y) / (2 * (m.muP β).eta))
      - PieceWeights.harmonicSum h y * PieceWeights.outward h (m.muP β).modes h.ampGradW ι y
          / (2 * (m.muP β).eta)) * x0 ^ 2

def pieceSeminormPart {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (β : Fin nM)
    (v : ℝ → Space → Space) : ℝ≥0∞ :=
  ∑' ι : ℤ × ℤ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
    ENNReal.ofReal (|PieceWeights.sgn (m.muP β).modes ι| * |PieceWeights.frameFreq P (m.muP β).frame ι|
      * (m.muP β).wt y * cnormSq (modeVel ι v σ y))

def modeEpsPos {C : Type} (m : ModeWeights C) (P : ℝ) (G : ℝ → Space → (Space →L[ℝ] Space))
    (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  m.eps ι y * |m.dop P ι y| * vortAmp G ι σ y ^ 2

def modeEpsRest {C : Type} (m : ModeWeights C) (W v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  -((m.eps ι y * ‖relativeVelocity W (m.rate (m.classOf ι)) y‖ + m.epsGrad ι y)
      * vortGradAmp H ι σ y * vortAmp G ι σ y)
    - m.eps ι y * ((1 / 2) * ‖curlVec (fderiv ℝ (meanField W) y)‖ + |m.rate (m.classOf ι) y|)
      * vortAmp G ι σ y ^ 2
    - m.eps ι y * ‖fderiv ℝ (fun x => curlVec (fderiv ℝ (meanField W) x)) y‖ * velAmp v ι σ y
      * vortAmp G ι σ y
    - m.eps ι y * ‖curlVec (fderiv ℝ (meanField W) y)‖ * gradAmp G ι σ y * vortAmp G ι σ y
    - m.eps ι y * vortAmp G ι σ y * ∑ α ∈ m.waves,
      (velAmp W α σ y * vortGradAmp H (ι - α) σ y + gradAmp (gradField W) α σ y * vortAmp G (ι - α) σ y
        + vortGradAmp (secondDerivField W) α σ y * velAmp v (ι - α) σ y
        + vortAmp (gradField W) α σ y * gradAmp G (ι - α) σ y)

def modeMuPos {C : Type} (m : ModeWeights C) (P : ℝ) (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ)
    (y : Space) : ℝ :=
  (1 - m.cμ) * m.mu ι y * |m.dop P ι y| * velAmp v ι σ y ^ 2

def modeMuRest {C : Type} (m : ModeWeights C) (W v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  -((m.mu ι y * ‖relativeVelocity W (m.rate (m.classOf ι)) y‖ + m.muGrad ι y)
      * gradAmp G ι σ y * velAmp v ι σ y)
    - m.mu ι y * |m.rate (m.classOf ι) y| * velAmp v ι σ y ^ 2
    - m.mu ι y * velAmp v ι σ y * ∑ α ∈ m.waves, velAmp W α σ y * gradAmp G (ι - α) σ y
    - ModeWeights.ind (∃ x, m.muW (m.classOf ι) x ≠ 0)
      * ((‖fderiv ℝ (meanField W) y‖ ^ 2 * velAmp v ι σ y ^ 2
          + (∑ α ∈ m.waves, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2) / m.eta (m.classOf ι)
        + (1 / 2) * m.eta (m.classOf ι) * m.mu ι y ^ 2 * velAmp v ι σ y ^ 2)

def modePos {C : Type} (m : ModeWeights C) (P : ℝ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  modeEpsPos m P G ι σ y + modeMuPos m P v ι σ y

def modeRest {C : Type} (m : ModeWeights C) (w : Space → ℝ) (W v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  modeVals v G H ι σ y (baseDensity m.convD m.convZ (m.classOf ι) m.c w y)
    + modeEpsRest m W v G H ι σ y + modeMuRest m W v G ι σ y

def ModeFieldExistsHolds : Prop :=
  ∀ {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ) (Γ : Set Symmetry)
    {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P b w w₀ epsSup epsGradSup ratio → (∃ B, ∀ y, w y ≤ B) →
    ∀ v G H g, IsPerturbation Γ P v G H g →
      m.frequencySeminormSq P v < ⊤ ∧ ∃ M, m.IsMultiplierField v G H M ∧
        periodNorm M ≤ m.multiplierConstant w₀ epsSup epsGradSup ratio
          * Real.sqrt (m.c * weightedEnergy w G H + m.cμ * (m.frequencySeminormSq P v).toReal)

def ModeDensityOfFieldHolds : Prop :=
  ∀ {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ) {k : ℕ} (Γ : Set Symmetry)
    (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P b w w₀ epsSup epsGradSup ratio → b.IsValid m W →
    ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → IsTimePeriodic W →
    (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    (∃ B, ∀ y, w y ≤ B) →
    (∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume) →
    (∀ i, IsTimePeriodic (act i)) →
    (∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤) →
    ∀ v G H g, IsPerturbation Γ P v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide W act κ v G g F →
      ∀ M, m.IsMultiplierField v G H M →
      IsSplitLowerBound (m.multiplierGap P w act v G H κ F M)
        (fun σ y ι => modePos m P v G ι σ y) (fun σ y ι => modeRest m w W v G H ι σ y) (fun _ _ => 0)
        (stretchForm W v G)

def PieceFieldExistsHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
    (Γ : Set Symmetry) (W : ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio → (∃ B, ∀ y, w y ≤ B) →
    ∀ v G H g, IsPerturbation Γ P v G H g →
      m.seminormSq P v < ⊤ ∧ ∃ M, m.IsMultiplierField v G H M ∧
        periodNorm M ≤ Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt w₀) ^ 2 / m.c + ratio / m.cμ)
          * Real.sqrt (m.c * weightedEnergy w G H + m.cμ * (m.seminormSq P v).toReal)

def PieceDensityOfFieldHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ} (Γ : Set Symmetry)
    (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio →
    ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → IsTimePeriodic W →
    (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    (∃ B, ∀ y, w y ≤ B) →
    (∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume) →
    (∀ i, IsTimePeriodic (act i)) →
    (∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤) →
    ∀ v G H g, IsPerturbation Γ P v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide W act κ v G g F →
      ∀ M, m.IsMultiplierField v G H M →
      IsSplitLowerBound (m.multiplierGap P w act v G H κ F M)
        (fun σ y ι => piecePos m P v G ι σ y) (fun σ y ι => pieceRest m h w W v G H ι σ y)
        (fun σ y => pieceBlock m W v G H σ y) (stretchForm W v G)

def ModeAbsorbStepHolds : Prop :=
  ∀ {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ) (Γ : Set Symmetry)
    (W : ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P b w w₀ epsSup epsGradSup ratio → b.IsValid m W →
    ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → IsTimePeriodic W →
    (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    (∃ B, ∀ y, w y ≤ B) →
    ∀ v G H g, IsPerturbation Γ P v G H g → ∀ X : ℝ,
      IsSplitLowerBound X (fun σ y ι => modePos m P v G ι σ y) (fun σ y ι => modeRest m w W v G H ι σ y)
        (fun _ _ => 0) (stretchForm W v G) →
      (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityPos P b w v G H W σ y) + ENNReal.ofReal (-X)
        ≤ ENNReal.ofReal X + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityNeg P b w v G H W σ y

def PieceAbsorbStepHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
    (Γ : Set Symmetry) (W : ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio →
    ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → IsTimePeriodic W →
    (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    (∃ B, ∀ y, w y ≤ B) →
    ∀ v G H g, IsPerturbation Γ P v G H g → ∀ X : ℝ,
      IsSplitLowerBound X (fun σ y ι => piecePos m P v G ι σ y) (fun σ y ι => pieceRest m h w W v G H ι σ y)
        (fun σ y => pieceBlock m W v G H σ y) (stretchForm W v G) →
      (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityPos P h w v G H W σ y) + ENNReal.ofReal (-X)
        ≤ ENNReal.ofReal X + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityNeg P h w v G H W σ y

def SmoothPerturbationIsPerturbationHolds : Prop :=
  ∀ (P : ℝ) (v : ℝ → Space → Space), IsSmoothPerturbation P v →
    IsPerturbation ∅ P v (gradField v) (secondDerivField v) (transportPart P v)

def EnergyIdentitySmoothHolds : Prop :=
  ∀ (P : ℝ) (W v : ℝ → Space → Space), 0 < P → ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) →
    IsTimePeriodic W → (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    IsSmoothPerturbation P v →
    ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (smoothRight P W v σ y) (-secondDerivTrace (secondDerivField v σ y)) =
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y)
        + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v σ) y)‖ ^ 2 + stretchForm W v (gradField v) σ y)

def CurlWeightIdentityDecayHolds : Prop :=
  ∀ (φ : Space → ℝ) (u : Space → Space), ContDiff ℝ 2 φ →
    (∃ B, ∀ y, ∀ j ≤ 2, (1 + ‖y‖) ^ j * ‖iteratedFDeriv ℝ j φ y‖ ≤ B) →
    ContDiff ℝ 2 u → (∀ y, divergenceAt u y = 0) →
    (∫⁻ y, ENNReal.ofReal (matSq (fderiv ℝ u y))) < ⊤ →
    (∫⁻ y, ENNReal.ofReal (‖u y‖ ^ 2 / (1 + ‖y‖) ^ 2)) < ⊤ →
    ∫ y, φ y * ‖curlVec (fderiv ℝ u y)‖ ^ 2 =
      (∫ y, φ y * matSq (fderiv ℝ u y)) - ∫ y, ∑ i : Fin 3, ∑ j : Fin 3,
        fderiv ℝ (fun x => fderiv ℝ φ x) y (unitVector i) (unitVector j) * u y i * u y j

def WeightedSumSecondPartialsPairingHolds : Prop :=
  ∀ (a : Space → ℝ) (K : NNReal) (p q : Space → Space), LipschitzWith K a → ContDiff ℝ 2 p → ContDiff ℝ 2 q →
    Integrable (fun y => a y * (inner ℝ (secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ p x) y)) (q y)
      - inner ℝ (secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ q x) y)) (p y))) →
    Integrable (fun y => ‖fderiv ℝ a y‖ * (‖fderiv ℝ p y‖ * ‖q y‖ + ‖fderiv ℝ q y‖ * ‖p y‖)) →
    Integrable (fun y => |a y| * (‖fderiv ℝ p y‖ * ‖q y‖ + ‖fderiv ℝ q y‖ * ‖p y‖) / (1 + ‖y‖)) →
    ∫ y, a y * (inner ℝ (secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ p x) y)) (q y)
      - inner ℝ (secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ q x) y)) (p y)) =
      -∫ y, ∑ l : Fin 3, fderiv ℝ a y (unitVector l)
        * (inner ℝ (fderiv ℝ p y (unitVector l)) (q y) - inner ℝ (fderiv ℝ q y (unitVector l)) (p y))

def BaseDensitySmoothHolds : Prop :=
  ∀ {C : Type} (P : ℝ) (cl : ℤ × ℤ → C) (convD convZ : C → Space → ℝ) (c : ℝ) (w : Space → ℝ) (w₀ : ℝ),
    Finite C → 0 < w₀ → (∀ y, w₀ ≤ w y) → (∃ B, ∀ y, w y ≤ B) → Measurable w → IsAxisymmetric w →
    (∀ d, ContDiff ℝ 2 (convD d)) → (∀ d, ContDiff ℝ 2 (convZ d)) →
    (∀ d, IsAxisymmetric (convD d)) → (∀ d, IsAxisymmetric (convZ d)) →
    (∃ B, ∀ d y, ∀ j ≤ 2, ‖y‖ ^ j * ‖iteratedFDeriv ℝ j (convD d) y‖ ≤ B) →
    (∃ B, ∀ d y, ∀ j ≤ 2, (1 + ‖y‖) ^ j * ‖iteratedFDeriv ℝ j (convZ d) y‖ ≤ B) →
    ∀ v, IsSmoothPerturbation P v →
      IsDensityLowerBound (vorticityEnergy v - c * weightedEnergy w (gradField v) (secondDerivField v))
        (fun σ y ι => modeValues v ι σ y (baseDensity convD convZ (cl ι) c w y))

def ModePairingSplitSmoothHolds : Prop :=
  ∀ {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ) (W : ℝ → Space → Space)
    {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P b w w₀ epsSup epsGradSup ratio → b.IsValid m W →
    ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → IsTimePeriodic W →
    (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    (∃ B, ∀ y, w y ≤ B) →
    ∀ v, IsSmoothPerturbation P v → ∀ M Q, m.IsMultiplierField v (gradField v) (secondDerivField v) M →
      IsSolenoidalPartOf (smoothRight P W v) Q →
      periodPairing (smoothRight P W v) M =
        (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (smoothRight P W v σ y) (-secondDerivTrace (secondDerivField v σ y)))
          + epsPairing (fun ι y => m.epsW (m.classOf ι) y) v (smoothRight P W v)
          + muPairing (fun ι y => m.muW (m.classOf ι) y) v Q

def ModeEpsEstimateSmoothHolds : Prop :=
  ∀ {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ) (W : ℝ → Space → Space)
    {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P b w w₀ epsSup epsGradSup ratio → b.IsValid m W →
    ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → IsTimePeriodic W →
    (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    (∃ B, ∀ y, w y ≤ B) →
    ∀ v, IsSmoothPerturbation P v →
      IsSplitLowerBound (epsPairing (fun ι y => m.epsW (m.classOf ι) y) v (smoothRight P W v))
        (fun σ y ι => modeEpsPos m P (gradField v) ι σ y)
        (fun σ y ι => modeEpsRest m W v (gradField v) (secondDerivField v) ι σ y) (fun _ _ => 0) (fun _ _ => 0)

def ModeMuEstimateSmoothHolds : Prop :=
  ∀ {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ) (W : ℝ → Space → Space)
    {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P b w w₀ epsSup epsGradSup ratio → b.IsValid m W →
    ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → IsTimePeriodic W →
    (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    (∃ B, ∀ y, w y ≤ B) →
    ∀ v, IsSmoothPerturbation P v → ∀ Q, IsSolenoidalPartOf (smoothRight P W v) Q →
      IsSplitLowerBound (muPairing (fun ι y => m.muW (m.classOf ι) y) v Q
          - m.cμ * (m.frequencySeminormSq P v).toReal)
        (fun σ y ι => modeMuPos m P v ι σ y)
        (fun σ y ι => modeMuRest m W v (gradField v) ι σ y) (fun _ _ => 0) (fun _ _ => 0)

def PiecePairingSplitSmoothHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
    (W : ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio →
    ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → IsTimePeriodic W →
    (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    (∃ B, ∀ y, w y ≤ B) →
    ∀ v, IsSmoothPerturbation P v → ∀ M Q, m.IsMultiplierField v (gradField v) (secondDerivField v) M →
      IsSolenoidalPartOf (smoothRight P W v) Q →
      periodPairing (smoothRight P W v) M =
        (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (smoothRight P W v σ y) (-secondDerivTrace (secondDerivField v σ y)))
          + ∑ β : Fin nE, epsPairing (fun ι y => PieceWeights.sgn (m.epsP β).modes ι * (m.epsP β).wt y) v
              (smoothRight P W v)
          + ∑ β : Fin nM, muPairing (fun ι y => PieceWeights.sgn (m.muP β).modes ι * (m.muP β).wt y) v Q

def PieceEpsEstimateSmoothHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
    (W : ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio →
    ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → IsTimePeriodic W →
    (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    (∃ B, ∀ y, w y ≤ B) →
    ∀ v, IsSmoothPerturbation P v → ∀ β : Fin nE,
      IsSplitLowerBound
        (epsPairing (fun ι y => PieceWeights.sgn (m.epsP β).modes ι * (m.epsP β).wt y) v (smoothRight P W v))
        (fun σ y ι => pieceEpsPos m P (gradField v) β ι σ y)
        (fun σ y ι => pieceEpsRestMode m h W v (gradField v) (secondDerivField v) β ι σ y)
        (fun σ y => pieceEpsBlock m W v (gradField v) (secondDerivField v) β σ y) (fun _ _ => 0)

def PieceMuEstimateSmoothHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
    (W : ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio →
    ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → IsTimePeriodic W →
    (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    (∃ B, ∀ y, w y ≤ B) →
    ∀ v, IsSmoothPerturbation P v → ∀ Q, IsSolenoidalPartOf (smoothRight P W v) Q → ∀ β : Fin nM,
      IsSplitLowerBound
        (muPairing (fun ι y => PieceWeights.sgn (m.muP β).modes ι * (m.muP β).wt y) v Q
          - m.cμ * (pieceSeminormPart m P β v).toReal)
        (fun σ y ι => pieceMuPos m P v β ι σ y)
        (fun σ y ι => pieceMuRestMode m h W v (gradField v) β ι σ y)
        (fun σ y => pieceMuBlock m W v (gradField v) β σ y) (fun _ _ => 0)

def ModeDensitySmoothHolds : Prop :=
  ∀ {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ) {k : ℕ}
    (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P b w w₀ epsSup epsGradSup ratio → b.IsValid m W →
    ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → IsTimePeriodic W →
    (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    (∃ B, ∀ y, w y ≤ B) →
    (∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume) →
    (∀ i, IsTimePeriodic (act i)) →
    (∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤) →
    ∀ v, IsSmoothPerturbation P v → ∀ (κ : Fin k → ℝ) M,
      m.IsMultiplierField v (gradField v) (secondDerivField v) M →
      IsSplitLowerBound (m.multiplierGap P w act v (gradField v) (secondDerivField v) κ (fun σ y => smoothRight P W v σ y + ∑ i, κ i • act i σ y) M)
        (fun σ y ι => modePos m P v (gradField v) ι σ y)
        (fun σ y ι => modeRest m w W v (gradField v) (secondDerivField v) ι σ y) (fun _ _ => 0)
        (stretchForm W v (gradField v))

def PieceDensitySmoothHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio →
    ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → IsTimePeriodic W →
    (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    (∃ B, ∀ y, w y ≤ B) →
    (∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume) →
    (∀ i, IsTimePeriodic (act i)) →
    (∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤) →
    ∀ v, IsSmoothPerturbation P v → ∀ (κ : Fin k → ℝ) M,
      m.IsMultiplierField v (gradField v) (secondDerivField v) M →
      IsSplitLowerBound (m.multiplierGap P w act v (gradField v) (secondDerivField v) κ (fun σ y => smoothRight P W v σ y + ∑ i, κ i • act i σ y) M)
        (fun σ y ι => piecePos m P v (gradField v) ι σ y)
        (fun σ y ι => pieceRest m h w W v (gradField v) (secondDerivField v) ι σ y)
        (fun σ y => pieceBlock m W v (gradField v) (secondDerivField v) σ y) (stretchForm W v (gradField v))

def ModeDensityPassageHolds : Prop :=
  ∀ {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ) {k : ℕ} (Γ : Set Symmetry)
    (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P b w w₀ epsSup epsGradSup ratio → b.IsValid m W →
    ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → IsTimePeriodic W →
    (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    (∃ B, ∀ y, w y ≤ B) →
    (∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume) →
    (∀ i, IsTimePeriodic (act i)) →
    (∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤) →
    ∀ v G H g, IsPerturbation Γ P v G H g →
    ∀ u : ℕ → ℝ → Space → Space, IsSmoothApproximation P v G H g u →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide W act κ v G g F →
      ∀ M, m.IsMultiplierField v G H M →
      IsSplitLowerBound (m.multiplierGap P w act v G H κ F M)
        (fun σ y ι => modePos m P v G ι σ y) (fun σ y ι => modeRest m w W v G H ι σ y) (fun _ _ => 0)
        (stretchForm W v G)

def PieceDensityPassageHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ} (Γ : Set Symmetry)
    (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ},
    m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio →
    ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → IsTimePeriodic W →
    (∀ σ y, divergenceAt (W σ) y = 0) →
    (∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) →
    (∃ B, ∀ y, w y ≤ B) →
    (∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume) →
    (∀ i, IsTimePeriodic (act i)) →
    (∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤) →
    ∀ v G H g, IsPerturbation Γ P v G H g →
    ∀ u : ℕ → ℝ → Space → Space, IsSmoothApproximation P v G H g u →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide W act κ v G g F →
      ∀ M, m.IsMultiplierField v G H M →
      IsSplitLowerBound (m.multiplierGap P w act v G H κ F M)
        (fun σ y ι => piecePos m P v G ι σ y) (fun σ y ι => pieceRest m h w W v G H ι σ y)
        (fun σ y => pieceBlock m W v G H σ y) (stretchForm W v G)

end Coercive

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Coercive

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- If `W` has period one in time (`IsTimePeriodic W`) and `v` is a smooth perturbation
(`IsSmoothPerturbation P v`), then `smoothRight P W v` has period one in time. The time
derivative of `v` has period one in time because `v` does. -/
theorem periodic_smoothRight (P : ℝ) (W : ℝ → Space → Space) (v : ℝ → Space → Space) (hWp : IsTimePeriodic W) (hv : IsSmoothPerturbation P v) :
    IsTimePeriodic (smoothRight P W v) := by
  intro σ y
  have pv : v (σ + 1) = v σ := funext (hv.periodic σ)
  have pW : W (σ + 1) = W σ := funext (hWp σ)
  have pd : deriv (fun s => v s y) (σ + 1) = deriv (fun s => v s y) σ := by
    rw [← deriv_comp_add_const]
    congr 1
    funext s
    exact hv.periodic s y
  simp only [smoothRight, secondDerivField]
  rw [pd, pv, pW]

/-- For `g : Fin 3 × Fin 3 → ℂ` and indices `j`, `l`, the coordinate `l` of `reMat g (unitVector j)`
is the real part of `g (l, j)`. -/
theorem reMat_apply (g : Fin 3 × Fin 3 → ℂ) (j l : Fin 3) : reMat g (unitVector j) l = (g (l, j)).re := by
  fin_cases j <;> fin_cases l <;> simp [reMat, unitVector, Fin.sum_univ_three, EuclideanSpace.inner_single_left]

/-- For `g : Fin 3 × Fin 3 → ℂ` and indices `j`, `l`, the coordinate `l` of `imMat g (unitVector j)`
is the imaginary part of `g (l, j)`. -/
theorem imMat_apply (g : Fin 3 × Fin 3 → ℂ) (j l : Fin 3) : imMat g (unitVector j) l = (g (l, j)).im := by
  fin_cases j <;> fin_cases l <;> simp [imMat, unitVector, Fin.sum_univ_three, EuclideanSpace.inner_single_left]

end

section

open MeasureTheory
open scoped ENNReal

/-- Under `AxialRotationHolds`, `axialRot ψ (axialRot (-ψ) x) = x` for every angle `ψ` and every `x`
in `ℝ³`. The clauses used are `axialRot (φ + ψ) y = axialRot φ (axialRot ψ y)` and
`axialRot 0 y = y`. -/
theorem axialRot_cancel (hRot : AxialRotationHolds) (ψ : ℝ) (x : Space) :
    axialRot ψ (axialRot (-ψ) x) = x := by
  rw [← hRot.2.1, add_neg_cancel, hRot.2.2.1]

/-- For `m : Fin 3 → ℂ` and every index `i`, the coordinate `i` of the vector `reVec m` of `ℝ³` is
the real part of `m i`. -/
theorem reVec_apply (m : Fin 3 → ℂ) (i : Fin 3) : reVec m i = (m i).re := by
  simp [reVec, unitVector, Pi.single_apply]

/-- For `m : Fin 3 → ℂ` and every index `i`, the coordinate `i` of the vector `imVec m` of `ℝ³` is
the imaginary part of `m i`. -/
theorem imVec_apply (m : Fin 3 → ℂ) (i : Fin 3) : imVec m i = (m i).im := by
  simp [imVec, unitVector, Pi.single_apply]

end

section

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology

/-- Under `AxialRotationHolds`, `axialRot (-s) (axialRot s y) = y` for every angle `s` and every `y`
in `ℝ³`. The clauses used are `axialRot (φ + ψ) y = axialRot φ (axialRot ψ y)` and
`axialRot 0 y = y`. -/
theorem rot_inv (hRot : AxialRotationHolds) (s : ℝ) (y : Space) :
    axialRot (-s) (axialRot s y) = y := by
  rw [← hRot.2.1, neg_add_cancel, hRot.2.2.1]

/-- For `g : Fin 3 × Fin 3 → ℂ` and indices `i`, `j`, `reMat g (unitVector j) i = (g (i, j)).re`:
the entry in row `i` and column `j` of the linear map `reMat g` is the real part of `g (i, j)`. -/
theorem reMat_coord (g : Fin 3 × Fin 3 → ℂ) (i j : Fin 3) : reMat g (unitVector j) i = (g (i, j)).re := by
  fin_cases i <;> fin_cases j <;> simp [reMat, unitVector, Fin.sum_univ_three, EuclideanSpace.inner_single_left]

/-- For `g : Fin 3 × Fin 3 → ℂ` and indices `i`, `j`, `imMat g (unitVector j) i = (g (i, j)).im`:
the entry in row `i` and column `j` of the linear map `imMat g` is the imaginary part of
`g (i, j)`. -/
theorem imMat_coord (g : Fin 3 × Fin 3 → ℂ) (i j : Fin 3) : imMat g (unitVector j) i = (g (i, j)).im := by
  fin_cases i <;> fin_cases j <;> simp [imMat, unitVector, Fin.sum_univ_three, EuclideanSpace.inner_single_left]

end

end Breakdown.Coercive

namespace Breakdown.Coercive.Internal

open MeasureTheory Filter in
open scoped ContDiff ENNReal in
/-- By definition, `smoothRight P W v σ y` is `transportPart P v σ y` minus
`secondDerivTrace (secondDerivField v σ y)`, the trace of the second derivative of `v σ` at `y`,
plus `fderiv ℝ (v σ) y (W σ y)` plus `fderiv ℝ (W σ) y (v σ y)`. -/
theorem smoothRight_eq (P : ℝ) (W v : ℝ → Space → Space) (σ : ℝ) (y : Space) :
    smoothRight P W v σ y = transportPart P v σ y - secondDerivTrace (secondDerivField v σ y)
      + fderiv ℝ (v σ) y (W σ y) + fderiv ℝ (W σ) y (v σ y) := rfl

end Breakdown.Coercive.Internal

namespace Breakdown.Coercive

open MeasureTheory in
open scoped ENNReal in
/-- If `g : Fin 3 × Fin 3 → ℂ` satisfies `reMat g = 0` and `imMat g = 0`, then `g = 0`. Each entry
`g (i, j)` has real part and imaginary part zero. -/
theorem entries_zero {g : Fin 3 × Fin 3 → ℂ} (hr : reMat g = 0) (hi : imMat g = 0) : g = 0 := by
  funext ij
  have a := reMat_coord g ij.1 ij.2
  have c := imMat_coord g ij.1 ij.2
  rw [hr] at a
  rw [hi] at c
  simp only [zero_apply, PiLp.zero_apply] at a c
  exact Complex.ext a.symm c.symm

open MeasureTheory Set in
open scoped ENNReal in
/-- For every `x : Fin 3 → ℂ`, `cnormSq x = ‖reVec x‖ ^ 2 + ‖imVec x‖ ^ 2`: the sum of the squared
moduli of the entries is the squared norm of the real part plus that of the imaginary part. -/
theorem cnormSq_re_im (x : Fin 3 → ℂ) : cnormSq x = ‖reVec x‖ ^ 2 + ‖imVec x‖ ^ 2 := by
  rw [norm_sq_three, norm_sq_three]
  simp only [reVec_apply, imVec_apply, cnormSq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  ring

section

open MeasureTheory Set
open scoped ENNReal

/-- For every `x : Fin 3 → ℂ`, `‖reVec x‖ ^ 2 ≤ cnormSq x`, because
`cnormSq x = ‖reVec x‖ ^ 2 + ‖imVec x‖ ^ 2`. -/
theorem reVec_le (x : Fin 3 → ℂ) : ‖reVec x‖ ^ 2 ≤ cnormSq x := by
  rw [cnormSq_re_im]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- For every `x : Fin 3 → ℂ`, `‖imVec x‖ ^ 2 ≤ cnormSq x`, because
`cnormSq x = ‖reVec x‖ ^ 2 + ‖imVec x‖ ^ 2`. -/
theorem imVec_le (x : Fin 3 → ℂ) : ‖imVec x‖ ^ 2 ≤ cnormSq x := by
  rw [cnormSq_re_im]
  exact le_add_of_nonneg_left (sq_nonneg _)

end

end Breakdown.Coercive

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Coercive

open MeasureTheory in
open scoped ENNReal in
/-- If `AxialRotationHolds`, the rotation `axialRot φ` about the third axis preserves the norm:
`‖axialRot φ y‖ = ‖y‖` for every angle `φ` and every `y` in `ℝ³`. The hypothesis gives a linear
isometry that agrees with `axialRot φ`. -/
theorem norm_axialRot (hRot : AxialRotationHolds) (φ : ℝ) (y : Space) : ‖axialRot φ y‖ = ‖y‖ := by
  obtain ⟨R, hR⟩ := hRot.1 φ
  rw [← hR, R.norm_map]

end Breakdown.Coercive
