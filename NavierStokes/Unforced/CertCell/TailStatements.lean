/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.Defs
public import NavierStokes.Unforced.FracCell.StExterior
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# Statements for the modes outside the resolved band and for the exterior of the mesh

Modes that a cell does not resolve, and all modes outside the mesh, are controlled by conditions on
the coefficients of a quadratic form in five norms of a mode. We state what these conditions must
imply and prove `Breakdown.CertCell.TailBand.offModeConditionSound_of`: `AngularModeBounds`,
`PointwiseQuadraticTest` and `UniformCoefficientBounds` give `OffModeConditionSound`. That
proposition says that, for admissible piece weights, an off mode condition makes `offModeDensity` of
each of its modes nonnegative almost everywhere on its region, for every perturbation.
`NavierStokes.Unforced.CertCell.AssemblyOffModes` applies the theorem.

## Motivation

A cell of the mesh resolves finitely many modes. The other modes, and all modes outside the
mesh, are controlled by conditions at each point on coefficients. What do these conditions
have to imply? This module states the propositions of this part of the plan, the tail band,
and proves one of them from three others. It serves the cell layer, which derives the coercive
clause of an extended certificate from a cell system (question `unforced`).

## The idea

At a point `p = (r, z)` of the half plane the density of one mode is a quadratic form in five
nonnegative numbers: the norms `x2` of the mode of the second derivative, `xc` of the gradient
of its curl, `x1` of the gradient, `xo` of the curl and `x0` of the velocity. The form is
`hess·x2² + curlGrad·xc² + curl·xo² + grad·x1² + vel·x0² - cross·x1·x0`. For a mode of
azimuthal order `k` the five numbers satisfy `xo² ≤ 2 x1²`, `(k - 1)⁺ x0 ≤ r x1`,
`(k - 2)⁺ x1 ≤ r x2` and `(k - 1)⁺ xo ≤ r xc`. A test on the coefficients that makes the form
nonnegative under these relations gives a nonnegative density at each point. This is the case
of a mode that a cell does not resolve. On an exterior region the density may be negative, and
one compares integrals: the term `|v_ι|²/ρ²` is bounded by the gradient through an inequality
of Hardy type on a region bounded by rays or on the exterior of a square.

## Main results

* **definition** `Breakdown.CertCell.TailBand.PointCoef.quad`,
  `Breakdown.CertCell.TailBand.PointCoef.Dominates`,
  `Breakdown.CertCell.TailBand.AngularRelations`: the quadratic form, the order between two
  sets of coefficients, and the relations between the five numbers stated above.
* **definition** `Breakdown.CertCell.TailBand.modeCoef`,
  `Breakdown.CertCell.TailBand.labelQuad`, `Breakdown.CertCell.TailBand.offModeDensity`: the
  coefficients of a mode from piece weights, the form at the mode amplitudes of a
  perturbation, and the same after subtraction of the stretch charges.
* **all** `Breakdown.CertCell.TailBand.modeTerm_eq_labelQuad`: the mode term of the piece
  weights at a point of the plane equals `labelQuad` with the coefficients `modeCoef`.
* **definition** `Breakdown.CertCell.TailBand.AngularModeBounds`,
  `Breakdown.CertCell.TailBand.PointwiseQuadraticTest`,
  `Breakdown.CertCell.TailBand.UniformCoefficientBounds`,
  `Breakdown.CertCell.TailBand.LabelGradFinite`: the relations hold for the modes of every
  perturbation almost everywhere; coefficients that dominate coefficients passing the test
  give a nonnegative form; the coefficients of a mode dominate the lower coefficients of a
  valid set of bounds; the gradient modes are square integrable with the weight `r`.
* **definition** `Breakdown.CertCell.TailBand.OffModeConditionSound`,
  `Breakdown.CertCell.TailBand.ExteriorConditionSound`: an off mode condition makes
  `offModeDensity` nonnegative almost everywhere on its region, for every perturbation; an
  exterior condition makes the integral of the negative part of `offModeDensity · r` at most
  the integral of the positive part.
* **definition** `Breakdown.CertCell.TailBand.ModeRayInverseSquare`,
  `Breakdown.CertCell.TailBand.ModeSquareInverseSquare`,
  `Breakdown.CertCell.TailBand.IsFlipEven`, `Breakdown.CertCell.TailBand.LabelFlipEvenHolds`:
  the two inverse square inequalities for modes, with the constants `1/4 + ((k - 1)⁺)²` and
  `2`; the evenness of a mode under `z ↦ -z`, which the second inequality asks for; and the
  statement that every mode is even when the flip is a symmetry of the perturbation.
* **definition** `Breakdown.CertCell.TailBand.TailAbsorption`,
  `Breakdown.CertCell.TailBand.TailBudget.remainder`: a scalar inequality for the tail
  quantities of a cell under a tail budget.
* **all** `Breakdown.CertCell.TailBand.offModeConditionSound_of`: `AngularModeBounds`,
  `PointwiseQuadraticTest` and `UniformCoefficientBounds` imply `OffModeConditionSound`.

There is 1 further definition, `PointCoef.ofMode`.

## Relations

The structures `PointCoef`, `TailBudget`, `OffModeCondition`, `ExteriorCondition` and the
regions are defined in `NavierStokes.Unforced.CertCell.StatementDefs`. The propositions are
proved in `NavierStokes.Unforced.CertCell.TailPointwise`,
`NavierStokes.Unforced.CertCell.TailAngularPlane`,
`NavierStokes.Unforced.CertCell.TailCoefficients`,
`NavierStokes.Unforced.CertCell.TailGradFinite`, `NavierStokes.Unforced.CertCell.TailFlipDecay`,
`NavierStokes.Unforced.CertCell.TailRayModes`, `NavierStokes.Unforced.CertCell.TailSquareModes`
and `NavierStokes.Unforced.CertCell.TailExteriorLinks`. The theorem `offModeConditionSound_of`
is used in `NavierStokes.Unforced.CertCell.AssemblyOffModes`, and `offModeDensity` in thirteen
other modules.

## What stays open

Apart from `offModeConditionSound_of` and one identity, the module only states propositions.
That given data form an off mode condition or an exterior condition (`IsOffModeCondition`,
`IsExteriorCondition`) is a hypothesis of the two soundness statements. The conditions of a
cell system supply it.
-/

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace TailBand

open CellCert.CellAnalysis (CellBox radialEigen heightEigen)
open PieceWeights

namespace TailBudget

variable (b : TailBudget) (K : CellBox) (Q : ℕ) (k : ℝ)

def remainder (hessTail curlGradTail gradTail curlTail velTail : ℝ) : ℝ :=
  b.hessFloor * hessTail + b.curlGradFloor * curlGradTail
    - (b.curlAbsorb * curlTail + b.gradAbsorb * gradTail + b.velAbsorb * velTail)
    - (b.gradPotential + b.gradLeak + b.globalLeak) * gradTail - (b.velPotential + b.velLeak) * velTail

end TailBudget

def TailAbsorption : Prop :=
  ∀ (b : TailBudget) (K : CellBox) (Q : ℕ) (k hessTail curlGradTail gradTail curlTail velTail lowTop : ℝ),
    b.Holds K Q k → 0 ≤ b.hessFloor → 0 ≤ b.curlGradFloor →
    0 ≤ gradTail → 0 ≤ curlTail → 0 ≤ velTail → curlTail ≤ 2 * gradTail →
    hessTailGain K Q k * gradTail ≤ hessTail → curlTailGain K Q k * curlTail ≤ curlGradTail →
    velTail ≤ lowTop + gradTail / velTailGain K Q →
    -(b.velCharge * lowTop) ≤ b.remainder hessTail curlGradTail gradTail curlTail velTail

namespace PointCoef

variable (a : PointCoef)

def quad (x2 xc x1 xo x0 : ℝ) : ℝ :=
  a.hess * x2 ^ 2 + a.curlGrad * xc ^ 2 + a.curl * xo ^ 2 + a.grad * x1 ^ 2 + a.vel * x0 ^ 2
    - a.cross * x1 * x0

def Dominates (lo : PointCoef) : Prop :=
  lo.hess ≤ a.hess ∧ lo.curlGrad ≤ a.curlGrad ∧ lo.curl ≤ a.curl ∧ lo.grad ≤ a.grad ∧ lo.vel ≤ a.vel ∧
    a.cross ≤ lo.cross

end PointCoef

def AngularRelations (k r x2 xc x1 xo x0 : ℝ) : Prop :=
  0 ≤ x2 ∧ 0 ≤ xc ∧ 0 ≤ x1 ∧ 0 ≤ xo ∧ 0 ≤ x0 ∧ xo ^ 2 ≤ 2 * x1 ^ 2 ∧
    max (k - 1) 0 * x0 ≤ r * x1 ∧ max (k - 2) 0 * x1 ≤ r * x2 ∧ max (k - 1) 0 * xo ≤ r * xc

def PointwiseQuadraticTest : Prop :=
  ∀ (lo a : PointCoef) (kLow k r shift x2 xc x1 xo x0 : ℝ), 0 < r → kLow ≤ k → 0 ≤ a.curlGrad → a.Dominates lo →
    lo.PassesTest kLow r shift → AngularRelations k r x2 xc x1 xo x0 → 0 ≤ a.quad x2 xc x1 xo x0

def PointCoef.ofMode (a : ModeCoefficients) : PointCoef where
  hess := a.hess
  curlGrad := a.curlHess
  curl := a.curl
  grad := a.strain
  vel := a.velocity
  cross := 0

def modeCoef {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (w : Space → ℝ) (mm : ℕ) (ι : ℤ × ℤ) (p : ℝ × ℝ) : PointCoef :=
  PointCoef.ofMode (ModeCoefficients.ofPieces m P h w mm ι p)

def labelQuad (a : PointCoef) (mm : ℕ) (ι : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (p : ℝ × ℝ) : ℝ :=
  a.quad (Real.sqrt (cnormSq (labelHess mm ι H p))) (Real.sqrt (cnormSq (curlGradOfSecondDeriv (labelHess mm ι H p))))
    (Real.sqrt (cnormSq (labelGrad mm ι G p))) (Real.sqrt (cnormSq (curlOfGrad (labelGrad mm ι G p))))
    (Real.sqrt (cnormSq (labelVel mm ι v p)))

def offModeDensity {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (w : Space → ℝ) (mc : ModeCharges) (ec : EntryCharges) (mm : ℕ) (ι : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (p : ℝ × ℝ) : ℝ :=
  labelQuad ((modeCoef m P h w mm ι p).withStretch ec.stretchConst (mc.curl ι p) (mc.product ι p)
    (mc.gradient ι p) (mc.length ι p) (ec.curlCharge p) (ec.gradCharge p) (ec.velCharge p)) mm ι v G H p

/-- The mode term of the piece weights at a point of the plane equals `labelQuad` with the
coefficients `modeCoef`. That is, `m.modeTerm P h w v G H (labelHarmonic mm ι) 0 (planePoint p) =
labelQuad (modeCoef m P h w mm ι p) mm ι v G H p`. -/
theorem modeTerm_eq_labelQuad {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ)
    (h : HarmonicBounds) (w : Space → ℝ) (mm : ℕ) (ι : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (p : ℝ × ℝ) :
    m.modeTerm P h w v G H (labelHarmonic mm ι) 0 (planePoint p)
      = labelQuad (modeCoef m P h w mm ι p) mm ι v G H p := by
  simp only [modeTerm, modeDensity, labelQuad, PointCoef.quad, modeCoef, PointCoef.ofMode,
    ModeCoefficients.ofPieces, labelHess, labelGrad, labelVel]
  ring

def AngularModeBounds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) v G H g, IsPerturbation Γ P v G H g → 0 < P → ∀ (mm : ℕ) (ι : ℤ × ℤ),
    ∀ᵐ p ∂(volume.restrict halfPlane), AngularRelations |(labelAzimuth mm ι : ℝ)| p.1
      (Real.sqrt (cnormSq (labelHess mm ι H p))) (Real.sqrt (cnormSq (curlGradOfSecondDeriv (labelHess mm ι H p))))
      (Real.sqrt (cnormSq (labelGrad mm ι G p))) (Real.sqrt (cnormSq (curlOfGrad (labelGrad mm ι G p))))
      (Real.sqrt (cnormSq (labelVel mm ι v p)))

def LabelGradFinite : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) v G H g, IsPerturbation Γ P v G H g → 0 < P → ∀ (mm : ℕ) (ι : ℤ × ℤ),
    ∫⁻ p in halfPlane, ENNReal.ofReal (cnormSq (labelGrad mm ι G p) * p.1) < ⊤

namespace SetPieceBounds

variable {C : Type} {nE nM : ℕ} (B : SetPieceBounds C nE nM) (m : PieceWeights C nE nM) (P : ℝ)
  (h : HarmonicBounds) (w : Space → ℝ)

end SetPieceBounds

def UniformCoefficientBounds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
    (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (w₀ epsSup epsGradSup ratio : ℝ),
    CoerciveWeak.IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio →
    ∀ (B : SetPieceBounds C nE nM) (mm : ℕ) (I : Set (ℤ × ℤ)) (Z : Set (ℝ × ℝ)), B.IsValidOn m P h mm I Z →
      ∀ ι ∈ I, ∀ p ∈ Z, (modeCoef m P h w mm ι p).Dominates (B.lowCoef m h w p)

def OffModeConditionSound : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
    (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (w₀ epsSup epsGradSup ratio : ℝ),
    CoerciveWeak.IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio →
    ∀ (mm : ℕ) (E : OffModeCondition C nE nM), ∀ mc : ModeCharges, IsOffModeCondition m P h w mc mm E →
    ∀ (Γ : Set Symmetry) v G H g, IsPerturbation Γ P v G H g → ∀ ι ∈ E.modes,
      ∀ᵐ p ∂(volume.restrict E.region), 0 ≤ offModeDensity m P h w mc E.charges mm ι v G H p

def IsFlipEven (mm : ℕ) (ι : ℤ × ℤ) (v : ℝ → Space → Space) : Prop :=
  ∀ᵐ p ∂(volume.restrict halfPlane),
    labelVel mm ι v (p.1, -p.2) = fun a => (frameSign a : ℂ) * labelVel mm (labelFlip ι) v p a

def LabelFlipEvenHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) v G H g, IsPerturbation Γ P v G H g → 0 < P →
    (∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) → ∀ (mm : ℕ) (ι : ℤ × ℤ), IsFlipEven mm ι v

def ModeRayInverseSquare : Prop :=
  ∀ (R : ℝ × ℝ → ℝ) (R₀ R₁ : ℝ), IsDirectionRadius R R₀ R₁ →
    ∀ (Γ : Set Symmetry) (P : ℝ) v G H g, IsPerturbation Γ P v G H g → 0 < P → ∀ (mm : ℕ) (ι : ℤ × ℤ),
      ENNReal.ofReal (rayInverseSquareConst |(labelAzimuth mm ι : ℝ)|)
          * ∫⁻ p in planeRayRegion R, ENNReal.ofReal (cnormSq (labelVel mm ι v p) / planeRadius p ^ 2 * p.1)
        ≤ ∫⁻ p in planeRayRegion R, ENNReal.ofReal (cnormSq (labelGrad mm ι G p) * p.1)

def ModeSquareInverseSquare : Prop :=
  ∀ (R : ℝ), 0 < R → ∀ (Γ : Set Symmetry) (P : ℝ) v G H g, IsPerturbation Γ P v G H g → 0 < P →
    ∀ (mm : ℕ) (ι : ℤ × ℤ), labelAzimuth mm ι = 0 → IsFlipEven mm ι v →
      ENNReal.ofReal 2
          * ∫⁻ p in planeSquareExterior R, ENNReal.ofReal (cnormSq (labelVel mm ι v p) / planeRadius p ^ 2 * p.1)
        ≤ ∫⁻ p in planeSquareExterior R, ENNReal.ofReal (cnormSq (labelGrad mm ι G p) * p.1)

def ExteriorConditionSound : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
    (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (w₀ epsSup epsGradSup ratio : ℝ),
    CoerciveWeak.IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio →
    ∀ (mm : ℕ) (E : ExteriorCondition C nE nM), ∀ mc : ModeCharges, IsExteriorCondition m P h w mc mm E →
    ∀ (Γ : Set Symmetry) v G H g, IsPerturbation Γ P v G H g → ∀ ι ∈ E.modes,
      (∀ R : ℝ, E.region = planeSquareExterior R → labelAzimuth mm ι = 0 → IsFlipEven mm ι v) →
      ∫⁻ p in E.region, ENNReal.ofReal (-(offModeDensity m P h w mc E.charges mm ι v G H p * p.1))
        ≤ ∫⁻ p in E.region, ENNReal.ofReal (offModeDensity m P h w mc E.charges mm ι v G H p * p.1)

/-- `AngularModeBounds`, `PointwiseQuadraticTest` and `UniformCoefficientBounds` imply
`OffModeConditionSound`. The conclusion says that, for admissible piece weights, an off mode
condition makes `offModeDensity` of each of its modes nonnegative almost everywhere on its region,
for every perturbation. The hypotheses say that the angular relations hold for the modes of every
perturbation almost everywhere, that coefficients dominating coefficients that pass the test give a
nonnegative form, and that the coefficients of a mode dominate the lower coefficients of a valid set
of bounds. -/
theorem offModeConditionSound_of (hA : AngularModeBounds) (hQ : PointwiseQuadraticTest)
    (hU : UniformCoefficientBounds) : OffModeConditionSound := by
  intro C nE nM m P h w W HW w₀ epsSup epsGradSup ratio hm mm E mc hE Γ v G H g hv ι hι
  have hang := ae_restrict_of_ae_restrict_of_subset hE.region_sub (hA Γ P v G H g hv hm.period_pos mm ι)
  filter_upwards [hang, ae_restrict_mem hE.region_measurable] with p hp hpZ
  have hr : 0 < p.1 := (Set.mem_prod.mp (hE.region_sub hpZ)).1
  obtain ⟨hs, hcov⟩ := hE.charges_cover
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcov ι hι p hpZ
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ :=
    hU m P h w W HW w₀ epsSup epsGradSup ratio hm E.pieces mm E.modes E.region hE.pieces_valid ι hι p hpZ
  have hcg : 0 ≤ (modeCoef m P h w mm ι p).curlGrad := by
    have := hm.conv_le (labelHarmonic mm ι) (planePoint p)
    simp only [modeCoef, PointCoef.ofMode, ModeCoefficients.ofPieces]
    linarith
  have hs2 : 0 ≤ E.charges.stretchConst / 2 := by positivity
  have hdom : ((modeCoef m P h w mm ι p).withStretch E.charges.stretchConst (mc.curl ι p) (mc.product ι p)
      (mc.gradient ι p) (mc.length ι p) (E.charges.curlCharge p) (E.charges.gradCharge p)
      (E.charges.velCharge p)).Dominates ((E.pieces.lowCoef m h w p).charged E.charges p) := by
    simp only [PointCoef.Dominates, PointCoef.charged, PointCoef.withStretch]
    rw [h4]
    refine ⟨d1, d2, by linarith, ?_, ?_, ?_⟩
    · have : E.charges.stretchConst / 2 * mc.gradient ι p * E.charges.length p
          ≤ E.charges.stretchConst / 2 * E.charges.waveGrad p * E.charges.length p := by gcongr
      linarith
    · have : E.charges.stretchConst / 2 * mc.gradient ι p / E.charges.length p
          ≤ E.charges.stretchConst / 2 * E.charges.waveGrad p / E.charges.length p := by gcongr
      linarith
    · have : E.charges.stretchConst * mc.product ι p ≤ E.charges.stretchConst * E.charges.meanGrad p := by
        gcongr
      linarith
  unfold offModeDensity labelQuad
  exact hQ _ _ _ _ p.1 (E.shift p) _ _ _ _ _ hr (hE.pieces_valid.azimuth_ge ι hι) hcg hdom (hE.test p hpZ) hp

end TailBand

end CertCell

end Breakdown
