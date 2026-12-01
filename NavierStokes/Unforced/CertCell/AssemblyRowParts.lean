/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements

/-!
# Statements: the row identity, its five pieces and their bounds

The row moment expansion is proved from nine statements, and here we define the objects in them and
the nine propositions, with no proofs. The first is `Breakdown.CertCell.Assembly.RowIdentityHolds`:
for every cell tuple, `rowMoment - rowVector - tailRow = freqPiece + errorPiece + longPiece +
deactPiece + actuatorPiece`, under the conditions on the entries. The others bound the five pieces
by allowances, split the deactivated piece and the allowances, and in
`Breakdown.CertCell.Assembly.RowCombineHolds` deduce `RowMomentExpansion`.
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLink` composes the proofs.

## Motivation

The row moment expansion is proved from nine statements. This module defines the objects that
occur in them and the nine propositions, so that each proof module can import the statements
without the other proofs. It serves the cell calculus of the chain from a cell system
(question `unforced`): the row stage of the assembly of the form of one cell.

## The idea

For a row with label `ℓ` and a source mode `ι'`, the test `crossTest W Ω φ` is the adjoint of
the coupling of a profile with a velocity `W` and a vorticity `Ω`, tested with the row test
`φ`. The five pieces are vectors indexed by the rows of a cell. `freqPiece` carries the
difference `1/P - periodInverse` between the period of the certificate and the period of the
model. `errorPiece` pairs the source modes with `given - model - long`, `longPiece` with the
long part. `deactPiece` pairs the modes that are neither resolved nor in the band with the
model, and `deactGroupPiece j` is its part for the group `j`. `actuatorPiece` carries the
difference between the actuators and their models. Each bound compares the inverse weighted
square of a piece, for the Gram matrix of the tests scaled by a cost, with an allowance: a
weighted integral of the squared curl and velocity of the modes.

## Main results

* **definition** `Breakdown.CertCell.Assembly.RowIdentity`,
  `Breakdown.CertCell.Assembly.RowIdentityHolds`: for every cell tuple,
  `rowMoment - rowVector - tailRow = freqPiece + errorPiece + longPiece + deactPiece +
  actuatorPiece`; the second proposition states it for all data under the conditions on the
  entries.
* **definition** `Breakdown.CertCell.Assembly.freqPiece`,
  `Breakdown.CertCell.Assembly.errorPiece`, `Breakdown.CertCell.Assembly.longPiece`,
  `Breakdown.CertCell.Assembly.deactPiece`, `Breakdown.CertCell.Assembly.deactGroupPiece`,
  `Breakdown.CertCell.Assembly.actuatorPiece`: the pieces described above.
* **definition** `Breakdown.CertCell.Assembly.FreqPieceBoundHolds`,
  `Breakdown.CertCell.Assembly.ErrorPieceBoundHolds`,
  `Breakdown.CertCell.Assembly.LongPieceBoundHolds`,
  `Breakdown.CertCell.Assembly.DeactPieceBoundHolds`,
  `Breakdown.CertCell.Assembly.ActuatorPieceBoundHolds`: the five bounds, each for all data
  under `CellStatesIn`, `AssemblyRegular`, `TrueFieldRegular`, `RowConditions` and
  `RowFunctionalConditions`; the bound of the deactivated pieces also assumes
  `PotentialConditions`, and the bound of the error piece assumes that the model velocity and
  vorticity vanish outside their labels.
* **definition** `Breakdown.CertCell.Assembly.DeactSplitHolds`: the deactivated piece is the
  sum of the group pieces.
* **definition** `Breakdown.CertCell.Assembly.AllowanceSplitHolds`: the allowances are covered
  by `boxAmount`, `bandAllowance` and `rowLeakAmount`.
* **definition** `Breakdown.CertCell.Assembly.RowCombineHolds`: the row identity, the five
  bounds and the two splits imply `RowMomentExpansion`.
* **definition** `Breakdown.CertCell.Assembly.freqAllowance`,
  `Breakdown.CertCell.Assembly.errorAllowance`, `Breakdown.CertCell.Assembly.longAllowance`,
  `Breakdown.CertCell.Assembly.deactAllowance`: the four allowances.
* **definition** `Breakdown.CertCell.Assembly.rowTestValue`,
  `Breakdown.CertCell.Assembly.trueVelocity`, `Breakdown.CertCell.Assembly.trueVorticity`,
  `Breakdown.CertCell.Assembly.longVelocity`, `Breakdown.CertCell.Assembly.longVorticity`:
  the values of a row test, and the modes of the given profile, of its vorticity and of the
  long part.

The module has only definitions: 32 in all, among them the propositions without `Holds` for
fixed data.

## Relations

The module imports `NavierStokes.Unforced.CertCell.AssemblyStatements`, which states
`Breakdown.CertCell.Assembly.RowMomentExpansion`. The proofs are in the modules
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow` (identity),
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRest`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestError`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLongPiece`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionActuator` (bounds),
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionDeactSplit`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionAllowance` (splits) and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansion` (combination);
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLink` composes them.

## What stays open

The module states propositions and proves nothing. All of them keep the conditions
`RowConditions`, `RowFunctionalConditions` and, where needed, `PotentialConditions` on the
entries of a cell system as hypotheses.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

section RowParts

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

def trueVelocity (α : ℤ × ℤ) (p : ℝ × ℝ) : Fin 3 → ℂ := fun a => labelVel D.azimuthOrder α D.given p a

def trueVorticity (α : ℤ × ℤ) (p : ℝ × ℝ) : Fin 3 → ℂ :=
  fun a => labelVel D.azimuthOrder α (vorticityOf D.given) p a

def longVelocity (K : Fin D.mesh.count) (α : ℤ × ℤ) (p : ℝ × ℝ) : Fin 3 → ℂ :=
  fun a => labelVel D.azimuthOrder α (R.long K).velocity p a

def longVorticity (K : Fin D.mesh.count) (α : ℤ × ℤ) (p : ℝ × ℝ) : Fin 3 → ℂ :=
  fun a => labelVel D.azimuthOrder α (R.long K).vorticity p a

def rowTestValue {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (i : Fin B.rowCount) (p : ℝ × ℝ) : Fin 3 → ℂ :=
  fun c => (rowTestPoly D K B i c).eval (D.mesh.box K) p

def freqPiece {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (P : ℝ) (v : ℝ → Space → Space) :
    Fin B.rowCount → ℂ :=
  fun i => ((2 * Real.pi * (labelTime (B.rowLabel i) : ℝ) * (1 / P - D.model.periodInverse) : ℝ) : ℂ) * Complex.I *
    ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) * ∑ a : Fin 3,
      velAt D.azimuthOrder (B.rowLabel i) v a p * (starRingEnd ℂ) (rowTestValue D K B i p a)

def errorPiece {V W : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (P : PotentialData W) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) : Fin B.rowCount → ℂ :=
  fun i => ∑ ι' ∈ D.mesh.resolved K ∪ D.mesh.band K ∪ deactSources D K P, ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) * ∑ j,
    bandProfile D ι' v G p j * (starRingEnd ℂ) (crossTest
      (fun a => trueVelocity D (B.rowLabel i - ι') p a - modelVelocity D K (B.rowLabel i - ι') p a
        - longVelocity D R K (B.rowLabel i - ι') p a)
      (fun a => trueVorticity D (B.rowLabel i - ι') p a - modelVorticity D K (B.rowLabel i - ι') p a
        - longVorticity D R K (B.rowLabel i - ι') p a)
      (rowTestValue D K B i p) j)

def longPiece {V W : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (P : PotentialData W) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) : Fin B.rowCount → ℂ :=
  fun i => ∑ ι' ∈ D.mesh.resolved K ∪ D.mesh.band K ∪ deactSources D K P, ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) * ∑ j,
    bandProfile D ι' v G p j * (starRingEnd ℂ) (crossTest
      (longVelocity D R K (B.rowLabel i - ι') p) (longVorticity D R K (B.rowLabel i - ι') p)
      (rowTestValue D K B i p) j)

open Classical in
def deactGroupPiece {V W : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (P : PotentialData W)
    (j : Fin P.groupCount) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) :
    Fin B.rowCount → ℂ :=
  fun i => ∑ ι' ∈ P.rowPartners j, if B.rowLabel i - ι' ∈ P.groupHarmonics j then
    ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) * ∑ c, bandProfile D ι' v G p c * (starRingEnd ℂ)
      (crossTest (modelVelocity D K (B.rowLabel i - ι') p) (modelVorticity D K (B.rowLabel i - ι') p)
        (rowTestValue D K B i p) c) else 0

open Classical in
def deactPiece {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (H : Finset (ℤ × ℤ)) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) : Fin B.rowCount → ℂ :=
  fun i => ∑ α ∈ H, if B.rowLabel i - α ∉ D.mesh.resolved K ∧ B.rowLabel i - α ∉ D.mesh.band K then ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) * ∑ j,
    bandProfile D (B.rowLabel i - α) v G p j * (starRingEnd ℂ)
      (crossTest (modelVelocity D K α p) (modelVorticity D K α p) (rowTestValue D K B i p) j) else 0

def actuatorPiece {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (κ : Fin k → ℝ) : Fin B.rowCount → ℂ :=
  fun i => ∑ l, (κ l : ℂ) * (actuatorRow D K (B.rowLabel i) (rowTestPoly D K B i) (D.cert.actuator l)
    - actuatorRow D K (B.rowLabel i) (rowTestPoly D K B i) (B.actuatorModel (l : ℕ)))

def RowIdentity (A : AssemblyEntry D R) (P : CouplingEntries D R) : Prop :=
  ∀ K q v G H g κ F Pg, IsCellTuple D K q v G H g κ F Pg → ∀ ζ : Fin k → ℝ, ∀ η : Fin (R.portCount K) → ℂ,
    rowMoment D K (A.blocks K) F
        - rowVector D K (A.blocks K) (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) (fun ι => bandProfile D ι v G)
        - tailRow D R K (A.blocks K) v G
      = freqPiece D K (A.blocks K) (D.cert.period q) v + errorPiece D R K (A.blocks K) (P.potential K) v G
        + longPiece D R K (A.blocks K) (P.potential K) v G + deactPiece D K (A.blocks K) (P.potential K).harmonicLabels v G
        + actuatorPiece D K (A.blocks K) κ

def freqAllowance {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (v : ℝ → Space → Space) : ℝ :=
  ∑ ι ∈ D.mesh.tested K, B.freqCost ι
    * (2 * Real.pi * (labelTime ι : ℝ) * (D.modelErrors K).periodInverse) ^ 2
    * ∫ p in (D.mesh.box K).rect, p.1 * modeVelSq D ι v p

def errorAllowance {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (S : Finset (ℤ × ℤ)) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) : ℝ :=
  ∑ ι ∈ S, 2 * B.errorCost * ∫ p in (D.mesh.box K).rect, p.1 *
    (((D.modelErrors K).velocity + (D.modelErrors K).velocityHigh) ^ 2 * modeCurlSq D ι G p
      + ((D.modelErrors K).vorticity + (D.modelErrors K).vorticityHigh) ^ 2 * modeVelSq D ι v p)

def longAllowance {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (S : Finset (ℤ × ℤ)) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) : ℝ :=
  ∑ ι ∈ S, 2 * longSourceCost D R K B ι * ∫ p in (D.mesh.box K).rect, p.1 *
    ((R.long K).errVelocity ^ 2 * modeCurlSq D ι G p + (R.long K).errVorticity ^ 2 * modeVelSq D ι v p)

def FreqPieceBound (A : AssemblyEntry D R) : Prop :=
  ∀ K q v G H g κ F Pg, IsCellTuple D K q v G H g κ F Pg →
    Coupling.inverseWeightedSq (scaledRowGram D K (A.blocks K) (A.blocks K).freqCost)
        (freqPiece D K (A.blocks K) (D.cert.period q) v)
      ≤ freqAllowance D K (A.blocks K) v

def ErrorPieceBound (A : AssemblyEntry D R) (P : CouplingEntries D R) : Prop :=
  ∀ K q v G H g κ F Pg, IsCellTuple D K q v G H g κ F Pg →
    Coupling.inverseWeightedSq (scaledRowGram D K (A.blocks K) (fun _ => (A.blocks K).errorCost))
        (errorPiece D R K (A.blocks K) (P.potential K) v G)
      ≤ errorAllowance D K (A.blocks K) (D.mesh.resolved K) v G + errorAllowance D K (A.blocks K) (D.mesh.band K) v G
        + errorAllowance D K (A.blocks K) (deactSources D K (P.potential K)) v G

def deactAllowance {V W : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (P : PotentialData W)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) : ℝ :=
  ∑ ι ∈ B.leakModes, ∫ p in (D.mesh.box K).rect, p.1 * (2 * B.deactCost *
    ((∑ j, if ι ∈ P.rowPartners j then P.groupVel j ^ 2 else 0) * modeCurlSq D ι G p
      + (∑ j, if ι ∈ P.rowPartners j then P.groupCurl j ^ 2 else 0) * modeVelSq D ι v p))

def LongPieceBound (A : AssemblyEntry D R) (P : CouplingEntries D R) : Prop :=
  ∀ K q v G H g κ F Pg, IsCellTuple D K q v G H g κ F Pg →
    Coupling.inverseWeightedSq (scaledRowGram D K (A.blocks K) (longRowCost D R K (A.blocks K)))
        (longPiece D R K (A.blocks K) (P.potential K) v G)
      ≤ longAllowance D R K (A.blocks K) (D.mesh.resolved K) v G + longAllowance D R K (A.blocks K) (D.mesh.band K) v G
        + longAllowance D R K (A.blocks K) (deactSources D K (P.potential K)) v G

def DeactPieceBound (A : AssemblyEntry D R) (P : CouplingEntries D R) : Prop :=
  ∀ K q v G H g κ F Pg, IsCellTuple D K q v G H g κ F Pg →
    (A.blocks K).deactCost * ∑ j, Coupling.inverseWeightedSq (rowGram D K (A.blocks K))
        (deactGroupPiece D K (A.blocks K) (P.potential K) j v G)
      ≤ deactAllowance D K (A.blocks K) (P.potential K) v G

def DeactSplit (A : AssemblyEntry D R) (P : CouplingEntries D R) : Prop :=
  ∀ K q v G H g κ F Pg, IsCellTuple D K q v G H g κ F Pg → ∀ i,
    deactPiece D K (A.blocks K) (P.potential K).harmonicLabels v G i
      = ∑ j, deactGroupPiece D K (A.blocks K) (P.potential K) j v G i

def ActuatorPieceBound (A : AssemblyEntry D R) : Prop :=
  ∀ K q v G H g κ F Pg, IsCellTuple D K q v G H g κ F Pg →
    Coupling.inverseWeightedSq (scaledRowGram D K (A.blocks K) (fun _ => (A.blocks K).actuatorCost))
        (actuatorPiece D K (A.blocks K) κ)
      ≤ (A.blocks K).actuatorCost * (A.blocks K).actuatorErr * ∑ l, κ l ^ 2

def AllowanceSplit (A : AssemblyEntry D R) (P : CouplingEntries D R) : Prop :=
  ∀ K q v G H g κ F Pg, IsCellTuple D K q v G H g κ F Pg →
    freqAllowance D K (A.blocks K) v + errorAllowance D K (A.blocks K) (D.mesh.resolved K) v G
        + longAllowance D R K (A.blocks K) (D.mesh.resolved K) v G
        + pairSlackAmount D R K (D.mesh.resolved K) G ≤ boxAmount D R K v G ∧
    errorAllowance D K (A.blocks K) (D.mesh.band K) v G + longAllowance D R K (A.blocks K) (D.mesh.band K) v G
      ≤ bandAllowance D K (A.blocks K).bandCurlAllowance (A.blocks K).bandVelAllowance v G ∧
    errorAllowance D K (A.blocks K) (deactSources D K (P.potential K)) v G
        + longAllowance D R K (A.blocks K) (deactSources D K (P.potential K)) v G
        + deactAllowance D K (A.blocks K) (P.potential K) v G
      ≤ rowLeakAmount D K (A.blocks K) v G

def RowIdentityHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R)
    (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop), CellStatesIn D R S → AssemblyRegular D R → TrueFieldRegular D →
    ∀ tauMax : ℝ, Instance.IsRowValues D.mesh D.rows D.azimuthOrder tauMax →
    (∀ i, ∃ S : Finset (ℤ × ℤ), Instance.ActuatorShapeFacts D.azimuthOrder S (D.cert.actuator i)) →
    Bridge.IsModeClass D.cert.symmetries D.azimuthOrder → PotentialConditions D R A P S → RowConditions D R A → RowFunctionalConditions D R A P S → RowIdentity D R A P

def FreqPieceBoundHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R)
    (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop), CellStatesIn D R S → AssemblyRegular D R → TrueFieldRegular D →
    RowConditions D R A → RowFunctionalConditions D R A P S → FreqPieceBound D R A

def ErrorPieceBoundHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R)
    (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop), CellStatesIn D R S → AssemblyRegular D R → TrueFieldRegular D →
    (∀ K α, α ∉ D.model.velocity.labels K → ∀ p ∈ (D.mesh.box K).rect, ∀ a,
      D.model.velocity.planeValue D.mesh.box K α a p = 0) →
    (∀ K α, α ∉ D.model.vorticity.labels K → ∀ p ∈ (D.mesh.box K).rect, ∀ a,
      D.model.vorticity.planeValue D.mesh.box K α a p = 0) →
    RowConditions D R A → RowFunctionalConditions D R A P S → ErrorPieceBound D R A P

def LongPieceBoundHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R)
    (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop), CellStatesIn D R S → AssemblyRegular D R → TrueFieldRegular D →
    RowConditions D R A → RowFunctionalConditions D R A P S → LongPieceBound D R A P

/-- The proposition that the deactivated piece is the sum of the group pieces: `DeactSplit D R A P`,
for all data. That is, for every cell tuple, `deactPiece` equals the sum over the groups `j` of
`deactGroupPiece j`, row by row. The hypotheses are `CellStatesIn`, `AssemblyRegular`,
`TrueFieldRegular`, `PotentialConditions`, `RowConditions` and `RowFunctionalConditions`. -/
def DeactSplitHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R)
    (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop), CellStatesIn D R S → AssemblyRegular D R → TrueFieldRegular D → PotentialConditions D R A P S →
    RowConditions D R A → RowFunctionalConditions D R A P S → DeactSplit D R A P

def DeactPieceBoundHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R)
    (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop), CellStatesIn D R S → AssemblyRegular D R → TrueFieldRegular D → PotentialConditions D R A P S →
    RowConditions D R A → RowFunctionalConditions D R A P S → DeactPieceBound D R A P

/-- The proposition that the allowances are covered by `boxAmount`, `bandAllowance` and
`rowLeakAmount`: `AllowanceSplit D R A P`, for all data. For every cell tuple, the frequency
allowance and the error and long allowances of the resolved modes, with `pairSlackAmount`, are at
most `boxAmount`, the error and long allowances of the band are at most `bandAllowance`, and those
of the deactivated sources with `deactAllowance` are at most `rowLeakAmount`. The hypotheses are
`CellStatesIn`, `AssemblyRegular`, `TrueFieldRegular`, `CellCalculusConditions`,
`PotentialConditions`, `RowConditions` and `RowFunctionalConditions`. -/
def AllowanceSplitHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R)
    (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop), CellStatesIn D R S → AssemblyRegular D R → TrueFieldRegular D → CellCalculusConditions D R → PotentialConditions D R A P S →
    RowConditions D R A → RowFunctionalConditions D R A P S → AllowanceSplit D R A P

def ActuatorPieceBoundHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R)
    (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop), CellStatesIn D R S → AssemblyRegular D R → TrueFieldRegular D →
    RowConditions D R A → RowFunctionalConditions D R A P S → ActuatorPieceBound D R A

/-- The proposition that, for fixed data, the row identity, the five bounds and the two splits imply
`RowMomentExpansion D R A`. The eight hypotheses are `RowIdentity`, `FreqPieceBound`,
`ErrorPieceBound`, `LongPieceBound`, `DeactPieceBound`, `ActuatorPieceBound`, `DeactSplit` and
`AllowanceSplit`. The data also satisfy `CellStatesIn`, `RowConditions` and
`RowFunctionalConditions`. -/
def RowCombineHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R)
    (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop), CellStatesIn D R S → RowConditions D R A → RowFunctionalConditions D R A P S →
    RowIdentity D R A P → FreqPieceBound D R A → ErrorPieceBound D R A P → LongPieceBound D R A P →
    DeactSplit D R A P → DeactPieceBound D R A P → ActuatorPieceBound D R A → AllowanceSplit D R A P →
    RowMomentExpansion D R A

end RowParts

end Assembly

end CertCell

end Breakdown
