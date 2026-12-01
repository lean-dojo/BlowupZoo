/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.RowSharesInstance
public import NavierStokes.Unforced.CertCell.PlaneDataFlipLinks
public import NavierStokes.Unforced.Cert.ExtendedInvariance

/-!
# The flip average of a right side is a right side

The cell calculus uses the flip `(y₀, y₁, y₂) ↦ (y₀, -y₁, -y₂)`, but the right side `F` of the
linearized equation need not have this symmetry. The main result is
`Breakdown.CertCell.Assembly.flipAverage_rightSide`: for a perturbation whose symmetry set contains
the flip, if the profile and the actuators commute with it and `F` is a right side, then so is
`flipAverage F`. `Breakdown.CertCell.pressureRecovery_closed` uses it through
`Breakdown.CertCell.Assembly.flipAverageRightSide_holds`, and
`NavierStokes.Unforced.CertCell.AssemblyPressureFlip` reuses the lemmas on the flip.

## Motivation

The cell calculus works in a half plane and uses the symmetry under the flip
`(y₀, y₁, y₂) ↦ (y₀, -y₁, -y₂)`. A perturbation has this symmetry, but the right side `F` of
its linearized equation need not. This module shows that `F` can be replaced by its flip
average. It serves the cell layer (question `unforced`), in the recovery of a pressure.

## The idea

The flip average of `F` is `(F(σ, y) + ρ F(σ, ρ y))/2`, with the flip `ρ`. A right side is
defined weakly, by pairing with divergence-free test fields `φ`. The pairing of the flip
average with `φ` is the mean of the pairings of `F` with `φ` and with the conjugate test
field `ρ φ(σ, ρ y)`, which is again a test field. If the perturbation, the profile and the
actuators commute with the flip, the right side of the weak equation takes the same value at
both test fields: the integrand at the conjugate field is the integrand at `φ` composed with
the flip, and the flip keeps the measure. For the term with the time derivative this uses the
transport identity of a perturbation.

## Main results

* **all** `Breakdown.CertCell.Assembly.flipAverage_rightSide`: let `(v, G, H, g)` be a
  perturbation for a symmetry set that contains the flip with time shift zero, let the profile
  `W` commute with the flip everywhere and the fields `b i` almost everywhere, and let `F` be
  measurable, periodic and square integrable over a period. If `F` is a right side
  (`IsRightSide W b κ v G g F`), then so is `flipAverage F`.
* **all** `Breakdown.CertCell.Assembly.flipAverageRightSide_holds`: the proposition
  `FlipAverageRightSideHolds`. For cell layer data with `PressureFacts` and every admissible
  tuple `x`, the field `flipAverage x.F` is measurable, periodic, square integrable over a
  period and a right side for the given field and the actuators.
* **definition** `Breakdown.CertCell.flipConj` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`),
  `Breakdown.CertCell.Assembly.Internal.FlipAverageRight.flipPair`: the conjugate `ρ φ(σ, ρ y)` of a
  field and the map `(σ, y) ↦ (σ, ρ y)`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.FlipAverageRight.integral_flip`: the
  integral over time and space does not change under `(σ, y) ↦ (σ, ρ y)`.
* **all** `Breakdown.CertCell.Assembly.Internal.FlipAverageRight.derivative_pairing_flip`:
  for a perturbation whose velocity commutes with the flip, the pairing of `g` with a test
  field equals its pairing with the conjugate test field.
* **all** `Breakdown.CertCell.Assembly.Internal.FlipAverageRight.average_pairing`: the pairing
  of `flipAverage F` with a test field `φ` is half the pairing of `F` with `φ` plus half the
  pairing of `F` with the conjugate of `φ`.

The other 15 declarations are the linearity of the flip, its action on derivatives, and the
steps `rest_flip` and `rhs_flip` for the remaining terms of the weak equation.

## Relations

The definition `Breakdown.CertCell.flipAverage` is in
`NavierStokes.Unforced.CertCell.TopStatements`, the proposition
`Breakdown.CertCell.Assembly.FlipAverageRightSideHolds` in
`NavierStokes.Unforced.CertCell.AssemblyStatements`. The module imports the flip lemmas of
`NavierStokes.Unforced.CertCell.RowSharesInstance` and
`NavierStokes.Unforced.CertCell.PlaneDataFlipLinks`.
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` passes
`Breakdown.CertCell.Assembly.flipAverageRightSide_holds` to
`Breakdown.CertCell.Assembly.pressureRecoveryHolds_of_pressureParts`, and
`NavierStokes.Unforced.CertCell.AssemblyPressureFlip` uses the lemmas on the flip.

## What stays open

That the symmetry set contains the flip, and that the given field and the actuators commute
with it, are hypotheses (`PressureFacts`); they come from the shape of the data of a cell
system.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal.FlipAverageRight

open Bridge.Internal.ModeTermFlip (flipIsometryEquiv)
open Bridge.Internal.ModeFlip (flipPoint_unitVector)
open CertCell.Internal.RowShares (inner_flipPoint flipPoint_add)

def flipPair (z : ℝ × Space) : ℝ × Space := (z.1, flipPoint z.2)

theorem flipPoint_sub (a b : Space) : flipPoint (a - b) = flipPoint a - flipPoint b :=
  map_sub flipIsometryEquiv a b

theorem flipPoint_sum {k : ℕ} (f : Fin k → Space) : flipPoint (∑ i, f i) = ∑ i, flipPoint (f i) :=
  map_sum flipIsometryEquiv f _

/-- The integral over time and space does not change under `(σ, y) ↦ (σ, flipPoint y)`, the flip
`(y₀, y₁, y₂) ↦ (y₀, -y₁, -y₂)` in space. That is, `∫ z, f (flipPair z) = ∫ z, f z` for every `f`.
-/
theorem integral_flip (f : ℝ × Space → ℝ) : ∫ z, f (flipPair z) = ∫ z, f z :=
  Breakdown.Cert.Internal.ExtendedInvariance.integral_rot f flipIsometryEquiv

theorem integrable_flip_iff (f : ℝ × Space → ℝ) : Integrable (fun z => f (flipPair z)) ↔ Integrable f :=
  (Breakdown.Cert.Internal.ExtendedInvariance.measurePreserving_rot flipIsometryEquiv).integrable_comp_emb
    ((MeasurableEquiv.refl ℝ).prodCongr flipIsometryEquiv.toHomeomorph.toMeasurableEquiv).measurableEmbedding

theorem flipConj_test {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    IsSpaceTimeTestField (flipConj φ) :=
  Breakdown.Cert.Internal.ExtendedInvarianceTest.isSpaceTimeTestField_rot hφ flipIsometryEquiv

theorem fderiv_conj (f : Space → Space) (y a : Space) :
    fderiv ℝ (fun x => flipPoint (f (flipPoint x))) y a = flipPoint (fderiv ℝ f (flipPoint y) (flipPoint a)) := by
  let L := flipIsometryEquiv.toContinuousLinearEquiv
  have e : (fun x => flipPoint (f (flipPoint x))) = L ∘ (f ∘ L) := rfl
  rw [e, L.comp_fderiv, L.comp_right_fderiv]
  rfl

theorem deriv_conj (f : ℝ → Space) (σ : ℝ) : deriv (fun s => flipPoint (f s)) σ = flipPoint (deriv f σ) := by
  let L := flipIsometryEquiv.toContinuousLinearEquiv
  have e : (fun s => flipPoint (f s)) = L ∘ f := rfl
  rw [e, ← fderiv_apply_one_eq_deriv, L.comp_fderiv, ← fderiv_apply_one_eq_deriv]
  rfl

theorem fderiv_field_flip {W : Space → Space} (hW : ∀ y, W (flipPoint y) = flipPoint (W y)) (y a : Space) :
    fderiv ℝ W (flipPoint y) (flipPoint a) = flipPoint (fderiv ℝ W y a) := by
  have e : W = fun x => flipPoint (W (flipPoint x)) := by
    funext x
    rw [hW, flipPoint_flipPoint]
  have h := fderiv_conj W y a
  rw [← e] at h
  rw [h, flipPoint_flipPoint]

theorem matInner_conj (A B : Space →L[ℝ] Space) (A' B' : Space →L[ℝ] Space)
    (hA : ∀ u, A' u = flipPoint (A (flipPoint u))) (hB : ∀ u, B' u = flipPoint (B (flipPoint u))) :
    matInner A B' = matInner A' B := by
  unfold matInner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA, hB, flipPoint_unitVector, map_smul, map_smul, flipPoint_smul, flipPoint_smul, real_inner_smul_left,
    real_inner_smul_right, inner_flipPoint]

def transportTest (P : ℝ) (φ : ℝ → Space → Space) (z : ℝ × Space) : Space :=
  -(1 / P) • deriv (fun s => φ s z.2) z.1 - φ z.1 z.2 - (1 / 2 : ℝ) • fderiv ℝ (φ z.1) z.2 z.2

theorem transportTest_conj (P : ℝ) (φ : ℝ → Space → Space) (z : ℝ × Space) :
    transportTest P (flipConj φ) z = flipPoint (transportTest P φ (flipPair z)) := by
  unfold transportTest flipConj flipPair
  simp only
  rw [deriv_conj (fun s => φ s (flipPoint z.2)), fderiv_conj (φ z.1) z.2 z.2, flipPoint_sub, flipPoint_sub,
    flipPoint_smul, flipPoint_smul]

/-- For a perturbation `(v, G, H, g)` whose `v` commutes with the flip, the pairing of `g` with a
test field equals its pairing with the conjugate test field. The velocity commutes with the flip
`flipPoint` almost everywhere, the test field `φ` is smooth, compactly supported and divergence free
on space-time, and its conjugate is `flipConj φ`, that is `flipPoint (φ σ (flipPoint y))`. -/
theorem derivative_pairing_flip {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hp : IsPerturbation Γ P v G H g)
    (hv : ∀ᵐ z : ℝ × Space, v z.1 (flipPoint z.2) = flipPoint (v z.1 z.2))
    {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    ∫ z : ℝ × Space, inner ℝ (g z.1 z.2) (flipConj φ z.1 z.2) = ∫ z : ℝ × Space, inner ℝ (g z.1 z.2) (φ z.1 z.2) := by
  have hψ := flipConj_test hφ
  have t1 := hp.transport (flipConj φ) ⟨hψ.1, hψ.2.1⟩
  have t2 := hp.transport φ ⟨hφ.1, hφ.2.1⟩
  rw [← t1, ← t2]
  have e : (fun z : ℝ × Space => inner ℝ (v z.1 z.2) (transportTest P (flipConj φ) z))
      =ᵐ[volume] fun z => inner ℝ (v (flipPair z).1 (flipPair z).2) (transportTest P φ (flipPair z)) := by
    filter_upwards [hv] with z hz
    rw [transportTest_conj, ← inner_flipPoint, ← hz]
    rfl
  have h1 := integral_congr_ae e
  have h2 := integral_flip (fun z => inner ℝ (v z.1 z.2) (transportTest P φ z))
  exact h1.trans h2

def restIntegrand {k : ℕ} (W : ℝ → Space → Space) (b : Fin k → ℝ → Space → Space) (κ : Fin k → ℝ)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (φ : ℝ → Space → Space) (z : ℝ × Space) : ℝ :=
  inner ℝ (G z.1 z.2 (W z.1 z.2) + fderiv ℝ (W z.1) z.2 (v z.1 z.2) + ∑ i, κ i • b i z.1 z.2) (φ z.1 z.2)
    + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)

theorem integrand_split {k : ℕ} (W : ℝ → Space → Space) (b : Fin k → ℝ → Space → Space) (κ : Fin k → ℝ)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (g φ : ℝ → Space → Space) (z : ℝ × Space) :
    inner ℝ (g z.1 z.2 + G z.1 z.2 (W z.1 z.2) + fderiv ℝ (W z.1) z.2 (v z.1 z.2)
        + ∑ i, κ i • b i z.1 z.2) (φ z.1 z.2) + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)
      = inner ℝ (g z.1 z.2) (φ z.1 z.2) + restIntegrand W b κ v G φ z := by
  unfold restIntegrand
  simp only [inner_add_left]
  ring

theorem rest_flip {k : ℕ} {W : ℝ → Space → Space} {b : Fin k → ℝ → Space → Space} (κ : Fin k → ℝ)
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)} (φ : ℝ → Space → Space)
    (hW : ∀ σ y, W σ (flipPoint y) = flipPoint (W σ y))
    (hae : ∀ᵐ z : ℝ × Space, v z.1 (flipPoint z.2) = flipPoint (v z.1 z.2)
      ∧ (∀ u, G z.1 (flipPoint z.2) u = flipPoint (G z.1 z.2 (flipPoint u)))
      ∧ ∀ i, b i z.1 (flipPoint z.2) = flipPoint (b i z.1 z.2)) :
    restIntegrand W b κ v G (flipConj φ) =ᵐ[volume] fun z => restIntegrand W b κ v G φ (flipPair z) := by
  filter_upwards [hae] with z hz
  obtain ⟨hv, hG, hb⟩ := hz
  unfold restIntegrand flipPair
  simp only
  have hX : G z.1 (flipPoint z.2) (W z.1 (flipPoint z.2)) + fderiv ℝ (W z.1) (flipPoint z.2) (v z.1 (flipPoint z.2))
      + ∑ i, κ i • b i z.1 (flipPoint z.2)
      = flipPoint (G z.1 z.2 (W z.1 z.2) + fderiv ℝ (W z.1) z.2 (v z.1 z.2) + ∑ i, κ i • b i z.1 z.2) := by
    rw [hW, hG, flipPoint_flipPoint, hv, fderiv_field_flip (hW z.1), flipPoint_add, flipPoint_add, flipPoint_sum]
    simp only [hb, flipPoint_smul]
  rw [hX, inner_flipPoint]
  congr 1
  have hD : ∀ u, fderiv ℝ (flipConj φ z.1) z.2 u = flipPoint (fderiv ℝ (φ z.1) (flipPoint z.2) (flipPoint u)) :=
    fun u => fderiv_conj (φ z.1) z.2 u
  exact matInner_conj (G z.1 z.2) (fderiv ℝ (φ z.1) (flipPoint z.2)) _ _ hG hD

theorem rhs_flip {k : ℕ} {W : ℝ → Space → Space} {b : Fin k → ℝ → Space → Space} (κ : Fin k → ℝ)
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (φ : ℝ → Space → Space)
    (hW : ∀ σ y, W σ (flipPoint y) = flipPoint (W σ y))
    (hae : ∀ᵐ z : ℝ × Space, v z.1 (flipPoint z.2) = flipPoint (v z.1 z.2)
      ∧ (∀ u, G z.1 (flipPoint z.2) u = flipPoint (G z.1 z.2 (flipPoint u)))
      ∧ ∀ i, b i z.1 (flipPoint z.2) = flipPoint (b i z.1 z.2))
    (hg : ∫ z : ℝ × Space, inner ℝ (g z.1 z.2) (flipConj φ z.1 z.2)
      = ∫ z : ℝ × Space, inner ℝ (g z.1 z.2) (φ z.1 z.2))
    (hg1 : Integrable (fun z : ℝ × Space => inner ℝ (g z.1 z.2) (φ z.1 z.2)))
    (hg2 : Integrable (fun z : ℝ × Space => inner ℝ (g z.1 z.2) (flipConj φ z.1 z.2))) :
    (∫ z : ℝ × Space, (inner ℝ (g z.1 z.2 + G z.1 z.2 (W z.1 z.2) + fderiv ℝ (W z.1) z.2 (v z.1 z.2)
        + ∑ i, κ i • b i z.1 z.2) (flipConj φ z.1 z.2) + matInner (G z.1 z.2) (fderiv ℝ (flipConj φ z.1) z.2)))
      = ∫ z : ℝ × Space, (inner ℝ (g z.1 z.2 + G z.1 z.2 (W z.1 z.2) + fderiv ℝ (W z.1) z.2 (v z.1 z.2)
        + ∑ i, κ i • b i z.1 z.2) (φ z.1 z.2) + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) := by
  simp only [integrand_split W b κ v G g]
  have hr := rest_flip (b := b) κ (v := v) (G := G) φ hW hae
  have hiff : Integrable (restIntegrand W b κ v G (flipConj φ)) ↔ Integrable (restIntegrand W b κ v G φ) :=
    (integrable_congr hr).trans (integrable_flip_iff _)
  by_cases hi : Integrable (restIntegrand W b κ v G φ)
  · have hi' := hiff.2 hi
    rw [integral_add hg2 hi', integral_add hg1 hi, hg, integral_congr_ae hr,
      integral_flip (restIntegrand W b κ v G φ)]
  · have hn1 : ¬ Integrable (fun z => inner ℝ (g z.1 z.2) (φ z.1 z.2) + restIntegrand W b κ v G φ z) := by
      intro h
      exact hi ((h.sub hg1).congr (Eventually.of_forall fun z => by simp))
    have hn2 : ¬ Integrable (fun z => inner ℝ (g z.1 z.2) (flipConj φ z.1 z.2)
        + restIntegrand W b κ v G (flipConj φ) z) := by
      intro h
      exact hi (hiff.1 ((h.sub hg2).congr (Eventually.of_forall fun z => by simp)))
    rw [integral_undef hn1, integral_undef hn2]

theorem pairing_integrable {F : ℝ → Space → Space} (hF : Breakdown.Cert.IsPeriodicField F)
    {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    Integrable (fun z : ℝ × Space => inner ℝ (F z.1 z.2) (φ z.1 z.2)) := by
  obtain ⟨R, -, hR⟩ := Breakdown.Cert.Internal.TestPairing.exists_bound hφ.2.1
  exact Breakdown.Cert.Internal.TestPairing.integrable_pairing hF hφ.1 hφ.2.1 hR

/-- For `F` with `IsPeriodicField`, the pairing of `flipAverage F` with a test field `φ` is half
that of `F` with `φ` plus half that of `F` with `flipConj φ`. The pairings are integrals over
`ℝ × ℝ³`, the test field is divergence free, and `flipConj φ` is the conjugate
`flipPoint (φ σ (flipPoint y))` of `φ` under the flip. -/
theorem average_pairing {F : ℝ → Space → Space} (hF : Breakdown.Cert.IsPeriodicField F)
    {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    ∫ z : ℝ × Space, inner ℝ (flipAverage F z.1 z.2) (φ z.1 z.2)
      = (1 / 2 : ℝ) * (∫ z : ℝ × Space, inner ℝ (F z.1 z.2) (φ z.1 z.2))
        + (1 / 2 : ℝ) * ∫ z : ℝ × Space, inner ℝ (F z.1 z.2) (flipConj φ z.1 z.2) := by
  have ha := pairing_integrable hF hφ
  have hc := pairing_integrable hF (flipConj_test hφ)
  have hc' := (integrable_flip_iff (fun z : ℝ × Space => inner ℝ (F z.1 z.2) (flipConj φ z.1 z.2))).2 hc
  have e : (fun z : ℝ × Space => inner ℝ (flipAverage F z.1 z.2) (φ z.1 z.2))
      = fun z => (1 / 2 : ℝ) * inner ℝ (F z.1 z.2) (φ z.1 z.2)
        + (1 / 2 : ℝ) * inner ℝ (F (flipPair z).1 (flipPair z).2) (flipConj φ (flipPair z).1 (flipPair z).2) := by
    funext z
    unfold flipAverage flipConj flipPair
    simp only
    rw [flipPoint_flipPoint, real_inner_smul_left, inner_add_left, inner_flipPoint]
    ring
  rw [e, integral_add (ha.const_mul _) (hc'.const_mul _), integral_const_mul, integral_const_mul,
    integral_flip (fun z : ℝ × Space => inner ℝ (F z.1 z.2) (flipConj φ z.1 z.2))]

end Internal.FlipAverageRight

open Internal.FlipAverageRight in
/-- The flip average of a right side is again a right side. Here `(v, G, H, g)` is a perturbation
whose symmetry set contains the flip with time shift zero, the profile `W` commutes with the flip
everywhere and the fields `b i` almost everywhere, and `F` is measurable, periodic and square
integrable over a period. The proof writes the pairing of `flipAverage F` with a test field `φ` as
the mean of the pairings of `F` with `φ` and with its flip conjugate
(`Breakdown.CertCell.Assembly.Internal.FlipAverageRight.average_pairing`), and
`Breakdown.CertCell.Assembly.Internal.FlipAverageRight.rhs_flip` shows that the right side of the
weak equation has the same value at both test fields. -/
theorem flipAverage_rightSide {k : ℕ} {Γ : Set Symmetry} {P : ℝ} {W : ℝ → Space → Space}
    {b : Fin k → ℝ → Space → Space} {κ : Fin k → ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g F : ℝ → Space → Space} (hp : IsPerturbation Γ P v G H g)
    (hflip : ∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0)
    (hW : ∀ σ y, W σ (flipPoint y) = flipPoint (W σ y))
    (hb : ∀ i, ∀ᵐ z : ℝ × Space, b i z.1 (flipPoint z.2) = flipPoint (b i z.1 z.2))
    (hF : Breakdown.Cert.IsPeriodicField F) (hR : IsRightSide W b κ v G g F) :
    IsRightSide W b κ v G g (flipAverage F) := by
  intro φ hφ
  have hvG := Bridge.Internal.PlaneDataFlip.ae_field_flip hp hflip
  have hae : ∀ᵐ z : ℝ × Space, v z.1 (flipPoint z.2) = flipPoint (v z.1 z.2)
      ∧ (∀ u, G z.1 (flipPoint z.2) u = flipPoint (G z.1 z.2 (flipPoint u)))
      ∧ ∀ i, b i z.1 (flipPoint z.2) = flipPoint (b i z.1 z.2) := by
    filter_upwards [hvG, ae_all_iff.2 hb] with z h1 h2
    exact ⟨h1.1, h1.2.1, h2⟩
  have hg : Breakdown.Cert.IsPeriodicField g :=
    ⟨hp.measurable_derivative, hp.periodic_derivative, hp.derivative_finite⟩
  have hψ := flipConj_test hφ
  rw [average_pairing hF hφ, hR φ hφ, hR _ hψ,
    rhs_flip κ φ hW hae (derivative_pairing_flip hp (hvG.mono fun z hz => hz.1) hφ)
      (pairing_integrable hg hφ) (pairing_integrable hg hψ)]
  ring

/-- The flip average of the right side of an admissible tuple is again a right side. This is
`Breakdown.CertCell.Assembly.FlipAverageRightSideHolds`: for cell layer data with
`Breakdown.CertCell.Assembly.PressureFacts` and every admissible tuple `x`, the field
`flipAverage x.F` is measurable, periodic, square integrable over a period and a right side for the
given field and the actuators. The proof applies
`Breakdown.CertCell.Assembly.flipAverage_rightSide`, with the flip symmetries of the given field and
of the actuators taken from `PressureFacts`. -/
theorem flipAverageRightSide_holds : FlipAverageRightSideHolds := by
  intro k C nE nM D hD q hq x
  have hF : Breakdown.Cert.IsPeriodicField x.F := ⟨x.right_measurable, x.right_periodic, x.right_finite⟩
  have hR := x.right_side
  rw [hD.model_eq q hq] at hR
  refine ⟨CertCell.Internal.RowShares.flipAverage_measurable x.right_measurable,
    flipAverage_periodic x.right_periodic,
    CertCell.Internal.RowShares.flipAverage_finite x.right_measurable x.right_finite, ?_⟩
  refine flipAverage_rightSide x.perturbation hD.mode_class.flip hD.flip_model.field_flip (fun i => ?_) hF hR
  obtain ⟨S, hS⟩ := hD.actuators i
  exact hS.invariant.mono fun z hz => hz.2

end Assembly

end CertCell

end Breakdown
