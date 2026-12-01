/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstanceStatements
public import NavierStokes.Unforced.CertCell.CellCalculusStatements
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# Statements for the pair shares: actuators and pins against a perturbation, cell by cell

We state the propositions that bound the pair shares of the cells by the pairings of the actuators
with the multiplier field and the pin values. The main one is
`Breakdown.CertCell.InstancePair.PairSharesFromSurrogateProfiles`: for a pair surrogate with errors
of sum at most `e`, the shares sum to at most `(∑ κ_i multiplierRight_i + 2 ∑ ζ_i pinValue_i)/(4π) +
e ∑ κ_i²` plus the strain slacks. `NavierStokes.Unforced.CertCell.InstancePairSurrogate` derives it
from `ActuatorGradientModes`, `HalfPlanePairing`, `ActuatorPairingByParts` and
`CellMatFieldRegular`, and `NavierStokes.Unforced.CertCell.CellLayerStatements` takes it as a part
of the cell layer.

## Motivation

The rest inequality of the coercive theorem contains the pairings of the actuators with the
multiplier field and the pin values of the perturbation. The cell layer bounds the sum of
the pair shares of the cells by these terms. This module states the propositions of that
step. It serves the pair surrogate of the cell layer (question `unforced`).

## The idea

A cell calculus entry records, for each cell, each actuator or pin and each label, a pair
profile: a matrix of functions on the rectangle of the cell. The pair share of a cell is
the integral, with the weight `r`, of the modes of the gradient of the perturbation against
the conjugate profiles, with the coefficients `κ_i` for the actuators and `2ζ_i` for the
pins. An exact entry (`IsPairEntry`) has the modes of the gradients of the actuators and of
the pins as profiles. The two main propositions say that the sum of the shares is at most
`(∑ κ_i multiplierRight_i + 2 ∑ ζ_i pinValue_i)/(4π)` plus an error `e ∑ κ_i²`, and for
surrogate profiles plus the strain slack of the cells. The three other propositions are the
steps: integration by parts for an actuator, the modes of the gradient of an actuator, and
the pairing of two gradient fields on the half plane.

## Main results

The module has only definitions.

* **definition** `Breakdown.CertCell.InstancePair.IsPairEntry`: the pair labels contain the
  labels of the actuators and of the pins with their negatives, and the pair profiles are
  the modes `gradAt` of the gradient of each actuator and of each pin on each rectangle.
* **definition** `Breakdown.CertCell.InstancePair.ActuatorSupportInCells`: where an actuator
  is not zero, the point `(√(y₁² + y₂²), |y₃|)` is in the rectangle of some cell.
* **definition** `Breakdown.CertCell.InstancePair.PairSharesFromExactProfiles`: for an exact
  entry and `e ≥ 0`, for every parameter, every perturbation and all `κ`, `ζ`, the sum of
  the pair shares is at most `(∑ κ_i multiplierRight_i + 2 ∑ ζ_i pinValue_i)/(4π) + e ∑ κ_i²`.
* **definition** `Breakdown.CertCell.InstancePair.PairSharesFromSurrogateProfiles`: for a
  pair surrogate `IsPairSurrogate D R S ePair` with `∑_K ePair K ≤ e`, the same bound plus
  the sum over the cells of `pairStrainSlack`.
* **definition** `Breakdown.CertCell.InstancePair.ActuatorPairingByParts`: for an actuator
  instance and actuators of the prescribed shape, `multiplierRight` of an actuator equals
  `∫₀¹ ∫ matInner G (gradField actuator)` for every perturbation.
* **definition** `Breakdown.CertCell.InstancePair.ActuatorGradientModes`: for an actuator
  shape with labels `S`, the mode `ξ` of the gradient vanishes at almost every point of
  `halfPlane` (the set `r > 0`, `z > 0`) at time zero, if `ξ` is not, up to sign, the
  harmonic of a label in `S`.
* **definition** `Breakdown.CertCell.InstancePair.HalfPlanePairing`: the pairing of the
  gradient of a perturbation with a field `B` that has modes only on given labels and is
  supported over a set `cells` is `4π` times the sum over the labels of the mode integrals
  over `cells ∩ halfPlane`.

## Relations

The module imports `NavierStokes.Unforced.CertCell.InstanceStatements`,
`NavierStokes.Unforced.CertCell.CellCalculusStatements` (for
`Breakdown.CertCell.CellCalculus.pairShare` and
`Breakdown.CertCell.CellCalculus.pairStrainSlack`) and
`NavierStokes.Unforced.CertCell.StatementDefs` (for
`Breakdown.CertCell.InstancePair.IsPairSurrogate`). The propositions are proved in the
modules `NavierStokes.Unforced.CertCell.InstancePairShares`,
`NavierStokes.Unforced.CertCell.InstancePairSurrogate`,
`NavierStokes.Unforced.CertCell.InstancePairByParts`,
`NavierStokes.Unforced.CertCell.InstancePairGradModes` and
`NavierStokes.Unforced.CertCell.InstancePairHalfPlane`. `PairSharesFromSurrogateProfiles` is a
part of the cell layer in `NavierStokes.Unforced.CertCell.CellLayerStatements`.

## What stays open

The module proves nothing. The two main propositions quantify over all perturbations of the
linearized equation; they are inequalities between integrals of a given perturbation, not
conditions that a certificate has to check.
-/

@[expose] public section

open scoped ENNReal ComplexOrder
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace InstancePair

open Instance

/-- The pair entry `R` is exact: its labels and profiles are those of the actuators and the pins of
`D`. `R.pairLabels` contains every label of `S i` and of `(D.pinValues i).labels K` together with
its negative. On the rectangle of each cell `K`, `R.pairProfile K (.inl i) ι` is
`gradAt D.azimuthOrder ι (gradField (D.cert.actuator i))` and `R.pairProfile K (.inr i) ι` is
`gradAt D.azimuthOrder ι (D.cert.pin i)`. -/
structure IsPairEntry {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (R : CellCalculus.CellCalculusEntry D) (S : Fin k → Finset (ℤ × ℤ)) : Prop where
  actuator_labels : ∀ i, ∀ ι ∈ S i, ι ∈ R.pairLabels ∧ -ι ∈ R.pairLabels
  pin_labels : ∀ i K, ∀ ι ∈ (D.pinValues i).labels K, ι ∈ R.pairLabels ∧ -ι ∈ R.pairLabels
  actuator_profile : ∀ K i ι, ∀ p ∈ (D.mesh.box K).rect, ∀ a b,
    R.pairProfile K (.inl i) ι p a b = CellCalculus.gradAt D.azimuthOrder ι (gradField (D.cert.actuator i)) a b p
  pin_profile : ∀ K i ι, ∀ p ∈ (D.mesh.box K).rect, ∀ a b,
    R.pairProfile K (.inr i) ι p a b = CellCalculus.gradAt D.azimuthOrder ι (D.cert.pin i) a b p

/-- Where an actuator is not zero, the point `(Real.sqrt (y 0 ^ 2 + y 1 ^ 2), |y 2|)` is in the
rectangle of some cell. That is, `D.cert.actuator i σ y ≠ 0` implies that this point is in
`(D.mesh.box K).rect` for some `K`. -/
def ActuatorSupportInCells {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) : Prop :=
  ∀ i σ y, D.cert.actuator i σ y ≠ 0 → ∃ K, (Real.sqrt (y 0 ^ 2 + y 1 ^ 2), |y 2|) ∈ (D.mesh.box K).rect

/-- The proposition that with exact pair profiles the pair shares sum to at most the actuator and
pin terms. For `q ∈ D.cert.params`, a perturbation `(v, G, H, g)` and all `κ`, `ζ`, `∑ K, pairShare
D K R.pairLabels (R.pairProfile K) κ ζ G ≤ (∑ i, κ i * multiplierRight (D.pieces q) v G H
(D.cert.actuator i) + 2 * ∑ i, ζ i * pinValue (D.cert.pin i) G) / (4 * Real.pi) + e * ∑ i, κ i ^ 2`.
The hypotheses are a mode class, actuator and pin instances, actuators of the prescribed shape
supported over the cells, `IsPairEntry D R S` and `0 ≤ e`. -/
def PairSharesFromExactProfiles : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (S : Fin k → Finset (ℤ × ℤ)) (jmax : ℕ) (e : ℝ),
    Bridge.IsModeClass D.cert.symmetries D.azimuthOrder →
    IsActuatorInstance D S jmax → (∀ i, ActuatorShapeFacts D.azimuthOrder (S i) (D.cert.actuator i)) →
    ActuatorSupportInCells D → IsPinInstance D → IsPairEntry D R S → 0 ≤ e →
    ∀ q ∈ D.cert.params, ∀ v G H g, IsPerturbation D.cert.symmetries (D.cert.period q) v G H g →
      ∀ κ ζ : Fin k → ℝ,
        ∑ K, CellCalculus.pairShare D K R.pairLabels (R.pairProfile K) κ ζ G
          ≤ (∑ i, κ i * multiplierRight (D.pieces q) v G H (D.cert.actuator i)
              + 2 * ∑ i, ζ i * pinValue (D.cert.pin i) G) / (4 * Real.pi) + e * ∑ i, κ i ^ 2

/-- The proposition that, with surrogate pair profiles, the pair shares sum to at most the actuator
and pin terms plus the strain slack of the cells. For `IsPairSurrogate D R S ePair` with
`∑ K, ePair K ≤ e`, `∑ K, pairShare D K R.pairLabels (R.pairProfile K) κ ζ G ≤ (∑ i, κ i *
multiplierRight (D.pieces q) v G H (D.cert.actuator i) + 2 * ∑ i, ζ i * pinValue (D.cert.pin i) G) /
(4 * Real.pi) + e * ∑ i, κ i ^ 2 + ∑ K, pairStrainSlack D K (R.pairSlackLabels K) (R.pairSlackWeight
K) G`. The other hypotheses and the quantifiers are those of `PairSharesFromExactProfiles`. -/
def PairSharesFromSurrogateProfiles : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (S : Fin k → Finset (ℤ × ℤ)) (jmax : ℕ) (ePair : Fin D.mesh.count → ℝ) (e : ℝ),
    Bridge.IsModeClass D.cert.symmetries D.azimuthOrder →
    IsActuatorInstance D S jmax → (∀ i, ActuatorShapeFacts D.azimuthOrder (S i) (D.cert.actuator i)) →
    ActuatorSupportInCells D → IsPinInstance D → IsPairSurrogate D R S ePair → ∑ K, ePair K ≤ e →
    ∀ q ∈ D.cert.params, ∀ v G H g, IsPerturbation D.cert.symmetries (D.cert.period q) v G H g →
      ∀ κ ζ : Fin k → ℝ,
        ∑ K, CellCalculus.pairShare D K R.pairLabels (R.pairProfile K) κ ζ G
          ≤ (∑ i, κ i * multiplierRight (D.pieces q) v G H (D.cert.actuator i)
              + 2 * ∑ i, ζ i * pinValue (D.cert.pin i) G) / (4 * Real.pi) + e * ∑ i, κ i ^ 2
            + ∑ K, CellCalculus.pairStrainSlack D K (R.pairSlackLabels K) (R.pairSlackWeight K) G

/-- The proposition that `multiplierRight` of an actuator is the pairing of the gradient `G` of a
perturbation with the gradient of the actuator. For an actuator instance, actuators of the
prescribed shape, `q ∈ D.cert.params` and a perturbation `(v, G, H, g)`, `multiplierRight (D.pieces
q) v G H (D.cert.actuator i) = ∫ σ in Set.Icc 0 1, ∫ y, matInner (G σ y) (gradField (D.cert.actuator
i) σ y)` for every `i`. -/
def ActuatorPairingByParts : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (S : Fin k → Finset (ℤ × ℤ)) (jmax : ℕ),
    IsActuatorInstance D S jmax → (∀ i, ActuatorShapeFacts D.azimuthOrder (S i) (D.cert.actuator i)) →
    ∀ q ∈ D.cert.params, ∀ v G H g, IsPerturbation D.cert.symmetries (D.cert.period q) v G H g → ∀ i,
      multiplierRight (D.pieces q) v G H (D.cert.actuator i) =
        ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, matInner (G σ y) (gradField (D.cert.actuator i) σ y)

/-- The proposition that the gradient of a field of actuator shape has modes only on the harmonics
of its labels, up to sign. For `0 < m` and `ActuatorShapeFacts m S b`, if `labelHarmonic m ι ≠ ξ`
and `labelHarmonic m ι ≠ -ξ` for every `ι ∈ S`, then `modeGrad ξ (gradField b) 0 (planePoint p) = 0`
for almost every `p` in `halfPlane`. Here `halfPlane` is the set of `p` with `p.1 > 0` and
`p.2 > 0`. -/
def ActuatorGradientModes : Prop :=
  ∀ (m : ℕ) (S : Finset (ℤ × ℤ)) (b : ℝ → Space → Space), 0 < m → ActuatorShapeFacts m S b →
    ∀ ξ : ℤ × ℤ, (∀ ι ∈ S, labelHarmonic m ι ≠ ξ ∧ labelHarmonic m ι ≠ -ξ) →
      ∀ᵐ p : ℝ × ℝ, p ∈ halfPlane → modeGrad ξ (gradField b) 0 (planePoint p) = 0

/-- The proposition that the pairing of the gradient `G` of a perturbation with a field `B` is `4π`
times a sum of mode integrals over the half plane. For a mode class, and `B` measurable, periodic,
square integrable over a period, compatible with `flipPoint`, with modes only on `labels` and
support over `cells`, `∫ σ in Set.Icc 0 1, ∫ y, matInner (G σ y) (B σ y)` equals `4 * Real.pi * ∑ ι
∈ labels, (∫ p in cells ∩ halfPlane, p.1 * ∑ a, ∑ b, gradAt m ι G a b p * starRingEnd ℂ (gradAt m ι
B a b p)).re`. -/
def HalfPlanePairing : Prop :=
  ∀ (m : ℕ) (Γ : Set Symmetry) (P : ℝ) (labels : Finset (ℤ × ℤ)) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (g : ℝ → Space → Space) (B : ℝ → Space → (Space →L[ℝ] Space)) (cells : Set (ℝ × ℝ)),
    Bridge.IsModeClass Γ m → IsPerturbation Γ P v G H g →
    AEStronglyMeasurable (fun z : ℝ × Space => B z.1 z.2) volume → IsTimePeriodic B →
    periodLIntegral (fun σ y => matSq (B σ y)) < ⊤ →
    (∀ᵐ z : ℝ × Space, ∀ u : Space, B z.1 (flipPoint z.2) u = flipPoint (B z.1 z.2 (flipPoint u))) →
    (∀ ξ : ℤ × ℤ, (∀ ι ∈ labels, labelHarmonic m ι ≠ ξ) →
      ∀ᵐ p : ℝ × ℝ, p ∈ halfPlane → modeGrad ξ B 0 (planePoint p) = 0) →
    (∀ σ y, B σ y ≠ 0 → (Real.sqrt (y 0 ^ 2 + y 1 ^ 2), |y 2|) ∈ cells) →
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, matInner (G σ y) (B σ y) =
        4 * Real.pi * ∑ ι ∈ labels, (∫ p in cells ∩ halfPlane, (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
          CellCalculus.gradAt m ι G a b p * starRingEnd ℂ (CellCalculus.gradAt m ι B a b p)).re

end InstancePair

end CertCell

end Breakdown
