/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.TailPointwise
public import NavierStokes.Unforced.CertCell.TailAngularPlane
public import NavierStokes.Unforced.CertCell.TailCoefficients
import PDE.Analysis.MeasureTheory.AlmostEverywhere

/-!
# The unresolved modes of a cell contribute nothing negative

In a cell only finitely many modes are resolved by variables, and every other mode keeps, after it
has paid its charges, a density on the cell that must be nonnegative.
`Breakdown.CertCell.Assembly.offModesVanishHolds` proves it from a finite cover of each cell by
regions with pointwise conditions: `offNeg = 0` for every parameter, every perturbation and every
cell. The data are regular, with admissible weights, a valid mesh and an off-mode cover
`IsOffModeCover D R O`, and the soundness of the conditions is
`Breakdown.CertCell.Assembly.offModeConditionSound_holds`.
`NavierStokes.Unforced.CertCell.CellLayerPartStages` uses both.

## Motivation

In a cell only finitely many modes are resolved by variables. Every other mode keeps, after
it has paid its charges, a density on the cell that must be nonnegative, or the bound of the
cell form would lose it. This module proves that from a finite cover of each cell by regions
with pointwise conditions. It serves the cell layer (question `unforced`), in the bound of
the half plane form by the cell forms.

## The idea

The off-mode density of a mode is its quadratic form in the second derivative, the gradient
and the velocity of the mode, with the coefficients lowered by the charges of the cell and of
the entry. An off-mode condition on a region is a condition on the weights and the charges
under which this density is nonnegative almost everywhere on the region, for all modes of
the condition (soundness, `OffModeConditionSound`). The cover assigns to each cell and each
unresolved mode finitely many conditions whose regions cover the cell and whose charges are
at least the entry charges of the cell. The density decreases when the charges grow. So the
density with the entry charges is nonnegative almost everywhere on the cell, and the integral
of its negative part, `offNeg`, is zero.

## Main results

* **all** `Breakdown.CertCell.Assembly.offModesVanishHolds`: the proposition
  `OffModesVanishHolds`. For regular cell layer data with admissible weights, a valid mesh
  and an off-mode cover (`IsOffModeCover D R O`): `OffModesVanish D R`, that is, for every
  parameter, every perturbation and every cell, `offNeg = 0`.
* **all** `Breakdown.CertCell.Assembly.offModeConditionSound_holds`: the proposition
  `TailBand.OffModeConditionSound`: under an off-mode condition, the off-mode density of each
  of its modes is nonnegative almost everywhere on its region, for every perturbation.
* **all** `Breakdown.CertCell.Assembly.offModesVanish_of_sound`: the soundness of the
  off-mode conditions gives `OffModesVanishHolds`.
* **all** `Breakdown.CertCell.Assembly.Internal.OffModeCover.offModesVanish_of_sound_of_dominates`:
  the same with the comparison of the two densities as an explicit hypothesis.
* **all** `Breakdown.CertCell.Assembly.Internal.OffModeCover.offModeDensity_antitone`: if two
  sets of entry charges have the same stretch constant and the first has smaller curl,
  gradient and velocity charges at a point, the off-mode density with the second is at most
  the density with the first.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.OffModeCover.quad_withStretch_antitone`,
  `PDE.Analysis.ae_snd_ne_zero` (in `PDE.Analysis.MeasureTheory.AlmostEverywhere`): the same monotonicity for the
  quadratic form of a point, and `z ≠ 0` almost everywhere in the plane.

## Relations

The soundness is composed from `Breakdown.CertCell.TailBand.offModeConditionSound_of` with
`Breakdown.CertCell.TailBand.angularModeBounds`,
`Breakdown.CertCell.TailBand.pointwiseQuadraticTest` and
`Breakdown.CertCell.TailBand.uniformCoefficientBounds`, of the modules
`NavierStokes.Unforced.CertCell.TailAngularPlane`,
`NavierStokes.Unforced.CertCell.TailPointwise` and
`NavierStokes.Unforced.CertCell.TailCoefficients`.
`NavierStokes.Unforced.CertCell.CellLayerPartStages` uses
`Breakdown.CertCell.Assembly.offModeConditionSound_holds` and
`Breakdown.CertCell.Assembly.offModesVanishHolds` for the parts of the cell layer. The
vanishing is a hypothesis of `Breakdown.CertCell.Assembly.initialStateBound_of_split`.

## What stays open

The cover (`IsOffModeCover`) is a hypothesis: the regions, the validity of each condition and
the comparison of the charges are conditions of a cell system.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCalculus


namespace Internal.OffModeCover

variable {k : ℕ} {C : Type} {nE nM : ℕ}

theorem quad_withStretch_antitone (a : TailBand.PointCoef)
    (s sa mg wg len c₁ c₂ g₁ g₂ u₁ u₂ x2 xc x1 xo x0 : ℝ) (hc : c₁ ≤ c₂) (hg : g₁ ≤ g₂) (hu : u₁ ≤ u₂) :
    (a.withStretch s sa mg wg len c₂ g₂ u₂).quad x2 xc x1 xo x0
      ≤ (a.withStretch s sa mg wg len c₁ g₁ u₁).quad x2 xc x1 xo x0 := by
  simp only [TailBand.PointCoef.quad, TailBand.PointCoef.withStretch]
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg xo), mul_le_mul_of_nonneg_right hg (sq_nonneg x1),
    mul_le_mul_of_nonneg_right hu (sq_nonneg x0)]

/-- The off-mode density at a point does not increase when the entry charges grow:
`TailBand.offModeDensity` with `e₂` is at most that with `e₁`. The hypotheses are
`e₁.stretchConst = e₂.stretchConst` and `e₁.curlCharge p ≤ e₂.curlCharge p`, with the same
inequality for `gradCharge` and `velCharge`. -/
theorem offModeDensity_antitone {m : PieceWeights C nE nM} {P : ℝ} {h : HarmonicBounds} {w : Space → ℝ}
    {mc : ModeCharges} {e₁ e₂ : TailBand.EntryCharges} {mm : ℕ} {ι : ℤ × ℤ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {p : ℝ × ℝ}
    (hs : e₁.stretchConst = e₂.stretchConst) (hc : e₁.curlCharge p ≤ e₂.curlCharge p)
    (hg : e₁.gradCharge p ≤ e₂.gradCharge p) (hu : e₁.velCharge p ≤ e₂.velCharge p) :
    TailBand.offModeDensity m P h w mc e₂ mm ι v G H p ≤ TailBand.offModeDensity m P h w mc e₁ mm ι v G H p := by
  unfold TailBand.offModeDensity TailBand.labelQuad
  rw [hs]
  exact quad_withStretch_antitone _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hg hu

/-- If `TailBand.OffModeConditionSound` holds, admissible weights, a valid mesh, an off-mode cover
`O` and a comparison of densities give `OffModesVanish D R`. The comparison is an explicit
hypothesis: for an unresolved mode `ι` of a cell `K` and a condition `j` in `O.choose K ι`, on the
cell and the region of `j` the off-mode density with the charges of `j` is at most the density with
`R.entryCharges K ι`. `OffModesVanish D R` says that `offNeg = 0` for every parameter, every
perturbation and every cell. -/
theorem offModesVanish_of_sound_of_dominates (hS : TailBand.OffModeConditionSound)
    (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (O : OffModeCover D)
    (hadm : ∃ e₁ e₂ e₃ : ℝ, ∀ q ∈ D.cert.params, CoerciveWeak.IsAdmissibleWeak (D.pieces q) (D.cert.period q)
      (D.bounds q) D.cert.weightFn D.given D.givenHess D.cert.weight e₁ e₂ e₃)
    (hmesh : IsCellMesh D.mesh) (hO : IsOffModeCover D R O)
    (hdom : ∀ q ∈ D.cert.params, ∀ v G H, ∀ K, ∀ ι ∉ D.mesh.resolved K, ∀ j ∈ O.choose K ι,
      ∀ p ∈ (D.mesh.box K).rect ∩ (O.conditions j).region,
        TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn (D.charges (some K))
          (O.conditions j).charges D.azimuthOrder ι v G H p
        ≤ TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn (D.charges (some K))
          (R.entryCharges K ι) D.azimuthOrder ι v G H p) :
    OffModesVanish D R := by
  intro q hq v G H g hv K
  obtain ⟨e₁, e₂, e₃, he⟩ := hadm
  unfold CellCalculus.offNeg
  refine tsum_eq_zero_iff.mpr fun ι => ?_
  split_ifs with hι
  · rfl
  have mrect : MeasurableSet (D.mesh.box K).rect := measurableSet_Icc.prod measurableSet_Icc
  have hchk : ∀ j ∈ O.choose K ι, ∀ᵐ p ∂volume, p ∈ (O.conditions j).region →
      0 ≤ TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn (D.charges (some K))
        (O.conditions j).charges D.azimuthOrder ι v G H p := by
    intro j hj
    have hval := hO.valid q hq K ι hι j hj
    exact (ae_restrict_iff' hval.region_measurable).1
      (hS (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn D.given D.givenHess D.cert.weight
        e₁ e₂ e₃ (he q hq) D.azimuthOrder (O.conditions j) (D.charges (some K)) hval D.cert.symmetries v G H g hv ι
        (hO.mode_mem K ι hι j hj))
  have hall := (Filter.eventually_all_finset (O.choose K ι)).2 hchk
  have hae : ∀ᵐ p ∂volume, p ∈ (D.mesh.box K).rect → p ∈ halfPlane →
      0 ≤ TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn (D.charges (some K))
        (R.entryCharges K ι) D.azimuthOrder ι v G H p := by
    filter_upwards [hall] with p hp hpr hph
    obtain ⟨j, hj, hpj⟩ := Set.mem_iUnion₂.1 (hO.region_sup K ι hι ⟨hpr, hph⟩)
    exact (hp j hj hpj).trans (hdom q hq v G H K ι hι j hj p ⟨hpr, hpj⟩)
  have hbox := hmesh.box_valid K
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem mrect, ae_restrict_of_ae ae_snd_ne_zero]
    with p hp hpr hp2
  have hr : 0 ≤ p.1 := le_trans hbox.r_order.1 hpr.1.1
  have hz : 0 ≤ p.2 := le_trans hbox.z_order.1 hpr.2.1
  rcases hr.eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hd := hp hpr ⟨hpos, lt_of_le_of_ne hz (Ne.symm hp2)⟩
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (mul_nonneg hd hpos.le))

end Internal.OffModeCover

open Internal.OffModeCover in
/-- `TailBand.OffModeConditionSound` implies `OffModesVanishHolds`. The first says that under an
off-mode condition the off-mode density of each of its modes is nonnegative almost everywhere on its
region, for admissible weights and every perturbation. The second says that `offNeg = 0` for every
parameter, perturbation and cell, for regular cell layer data with admissible weights, a valid mesh
and an off-mode cover. -/
theorem offModesVanish_of_sound (hS : TailBand.OffModeConditionSound) : OffModesVanishHolds := by
  intro k C nE nM D R O _ _ hadm hmesh hO
  refine offModesVanish_of_sound_of_dominates hS D R O hadm hmesh hO ?_
  intro q _ v G H K ι hι j hj p hp
  obtain ⟨h1, h2, h3, h4⟩ := hO.charges_le K ι hι j hj p hp
  exact offModeDensity_antitone (e₁ := R.entryCharges K ι) (e₂ := (O.conditions j).charges) h4 h1 h2 h3

/-- The proposition `TailBand.OffModeConditionSound`. For admissible weights
(`CoerciveWeak.IsAdmissibleWeak`) and an off-mode condition `E` (`IsOffModeCondition`), the off-mode
density of each mode of `E` is nonnegative almost everywhere on the region of `E`, for every
perturbation. -/
theorem offModeConditionSound_holds : TailBand.OffModeConditionSound :=
  TailBand.offModeConditionSound_of TailBand.angularModeBounds TailBand.pointwiseQuadraticTest
    TailBand.uniformCoefficientBounds

/-- The proposition `OffModesVanishHolds`. For regular cell layer data with admissible weights, a
valid mesh and an off-mode cover (`IsOffModeCover D R O`): `OffModesVanish D R`, that is, for every
parameter, every perturbation and every cell, `offNeg = 0`. -/
theorem offModesVanishHolds : OffModesVanishHolds :=
  offModesVanish_of_sound offModeConditionSound_holds

end Assembly

end CertCell

end Breakdown
