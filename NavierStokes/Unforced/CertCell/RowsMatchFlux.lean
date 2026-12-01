/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Assembly
import PDE.Analysis.Order.MinMax
import PDE.Analysis.Scalar.Sums

/-!
# Flux rows: the mean normal velocity on a segment from the stream values at its ends

For the mode of angular index zero, zero divergence gives the moment of degree zero of the normal
velocity on a segment as a difference of stream values at its ends.
`Breakdown.CertCell.Assembly.fluxRow_fields` shows that a flux row gives the shifted datum at `d`
once the rows of lower rank do, under `KeyFluxHolds D`, `SideVelocityKeyMatch D R T` and conditions
on the entries. `Breakdown.CertCell.Assembly.tileFlux_fields` treats the flux tiles of a split row.
`NavierStokes.Unforced.CertCell.RowsMatchKinds` uses both theorems.

## Motivation

For the axisymmetric mode the moment of degree zero of the normal velocity on a segment is
the flux through a ring or a cylinder, and the divergence-free condition gives it as a
difference of stream values at the two ends of the segment. A flux row of the tree entry
encodes this. This module states the flux rule for key values and proves that flux rows,
and the flux tiles of split rows, give the right datum. It serves the proof that the rows
match the fields, for the tree certificate of the cell layer (question `unforced`).

## The idea

The stream value at a point `(r, z)` is `ψ(r, z) = ∫₀ʳ s v_z(s, z) ds` for the mode of
angular index zero. Since `∂ᵣ(r vᵣ) + r ∂_z v_z = 0`, one has `r vᵣ = -∂_z ψ`. On a side
`r = lev` the moment of `vᵣ` against the constant test function `t₀₀` is
`-(t₀₀/lev)(ψ(lev, hi) - ψ(lev, lo))`. On a side `z = lev` the test function of degree one
is `t₁₀ + t₁₁ r`, so the moment `M₁` of `v_z` of degree one is
`(t₁₀/t₀₀) M₀ + t₁₁ (ψ(hi, lev) - ψ(lo, lev))`, which gives `M₀` when `t₁₀ ≠ 0`.
`KeyFluxHolds D` states both rules for the key values of the cosine and sine harmonics of
the fields. The stream keys and the velocity keys are not shifted by the gauge, and the
stream key on the axis is zero. A flux row is the corresponding combination of the real and
imaginary parts of the global stream variables, with a conjugation when it reads the
opposite label, so its value is the side velocity datum.

## Main results

* **definition** `Breakdown.CertCell.Assembly.KeyFluxHolds`: for all fields with
  `GaugeKey.fieldHyp`, every layout of the azimuthal order of `D` and the cosine or sine
  tuple `x` of a frequency: for `0 < lev`, `0 ≤ lo < hi` the key value of the radial velocity
  of degree zero on `r = lev` is `-(t 0 0 / lev)` times the difference of the stream keys at
  `(lev, hi)` and `(lev, lo)`; for `0 ≤ lo < hi` and `t 1 0 ≠ 0` the key values `M₀`, `M₁` of
  the axial velocity of degrees zero and one on `z = lev` satisfy
  `M₀ = (t 0 0 / t 1 0) (M₁ - t 1 1 (ψ(hi, lev) - ψ(lo, lev)))`, with `ψ` the stream keys.
* **definition** `Breakdown.CertCell.Assembly.SideVelocityKeyMatch`: for all such fields,
  the head datum of a side velocity of a cell equals the key value of its key in the key
  layout of the tree.
* **all** `Breakdown.CertCell.Assembly.fluxRow_fields`: under `KeyFluxHolds D`,
  `SideVelocityKeyMatch D R T`, `T.FieldKeyConjHolds`, `T.FieldGaugeHolds`, the cell calculus
  conditions and the order of the key layout, for a flux row `W.FluxRow K d w` and fields
  with `GaugeKey.fieldHyp`, if the rows of lower rank in the cell equal the shifted data,
  the row value at `d` equals the shifted datum at `d`.
* **all** `Breakdown.CertCell.Assembly.tileFlux_fields`: under the same conditions, for a
  split row and a tile `j` with `w.flux j = true`, the vector `RowEntry.tileFlux` applied to
  the global data gives the key value of degree zero on the tile.

The other 23 public declarations, in the namespace
`Breakdown.CertCell.Assembly.Internal.FluxRows`, are steps: the two rules for `keyHarmonic`,
the vanishing of the gauge directions on stream and velocity keys, the stream key on the
axis, and the value of a pair of global variables on the global data.

## Relations

The module imports `NavierStokes.Unforced.CertCell.AssemblyStatements`.
`Breakdown.CertCell.Assembly.keyFluxHolds_of_lift` in
`NavierStokes.Unforced.CertCell.RowsMatchKeyFlux` proves `KeyFluxHolds`, and
`Breakdown.CertCell.Assembly.sideVelocityKeyMatch_holds` in
`NavierStokes.Unforced.CertCell.RowsMatchKeyData` proves `SideVelocityKeyMatch`. The two
theorems are used by `Breakdown.CertCell.Assembly.fluxRowsMatchHolds_of` and
`Breakdown.CertCell.Assembly.splitRowsMatchHolds_of` in
`NavierStokes.Unforced.CertCell.RowsMatchKinds`.

## What stays open

`KeyFluxHolds` and `SideVelocityKeyMatch` are hypotheses here, proved in the modules named
above. The conditions on the tree entry are hypotheses, which a cell system supplies.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus CellCert.CellCoordinates

variable {k : ℕ} {C : Type} {nE nM : ℕ}

section Flux

/-- The flux relations between the key values of the velocity of angular index zero and the stream
keys, as a proposition on the cell layer data `D`. For all fields with `GaugeKey.fieldHyp`, every
layout `L` with `L.order = D.azimuthOrder` and the cosine or sine tuple `x` of a frequency: for
`0 < lev`, `0 ≤ lo < hi` the key value of the radial velocity of degree zero on `r = lev` is
`-(t 0 0 / lev)` times the difference of the stream keys at `(lev, hi)` and `(lev, lo)`. For
`0 ≤ lo < hi` and `t 1 0 ≠ 0` the key values `M₀`, `M₁` of the axial velocity of degrees zero and
one on `z = lev` satisfy `M₀ = (t 0 0 / t 1 0) (M₁ - t 1 1 (ψ(hi, lev) - ψ(lo, lev)))`, with `ψ` the
stream keys. -/
def KeyFluxHolds (D : CellLayerData k C nE nM) : Prop :=
  ∀ (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g Pg : ℝ → Space → Space),
    GaugeKey.fieldHyp D q v G H g Pg → ∀ L : CellLayout, L.order = D.azimuthOrder →
    ∀ (ν : ℤ) (x : CellCert.Assembly.FieldTuple 0), (x = cosTuple ν v G H Pg ∨ x = sinTuple ν v G H Pg) →
      (∀ (lev lo hi : ℝ) (t : ℕ → ℕ → ℝ), 0 < lev → 0 ≤ lo → lo < hi →
        keyValue L x (.velocity 0 true lev lo hi t 0 0)
          = -((t 0 0 / lev : ℝ) : ℂ) * (keyValue L x (.stream (lev, hi)) - keyValue L x (.stream (lev, lo)))) ∧
      (∀ (lev lo hi : ℝ) (t : ℕ → ℕ → ℝ), 0 ≤ lo → lo < hi → t 1 0 ≠ 0 →
        keyValue L x (.velocity 0 false lev lo hi t 2 0)
          = ((t 0 0 / t 1 0 : ℝ) : ℂ) * (keyValue L x (.velocity 0 false lev lo hi t 2 1)
              - (t 1 1 : ℂ) * (keyValue L x (.stream (hi, lev)) - keyValue L x (.stream (lo, lev)))))

/-- The proposition that the head datum of a side velocity of a cell is the key value of its key in
the key layout of the tree `T`. For all fields with `GaugeKey.fieldHyp`, every cell `K`, resolved
label `ι` and side velocity datum `d = CellDatum.sideVelocity n s a i` of the layout
`L = (R.layouts K).layout ι`, `headHarmonic L (labelTime ι) v G H Pg d = keyHarmonic T.keyLayout
(labelTime ι) v G H Pg (keyOf L d)`. -/
def SideVelocityKeyMatch (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (T : TreeEntry D R) : Prop :=
  ∀ (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g Pg : ℝ → Space → Space),
    GaugeKey.fieldHyp D q v G H g Pg → ∀ (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
      (n : ((R.layouts K).layout ι.1).modes) (s : Fin ((R.layouts K).layout ι.1).segCount) (a : Fin 3)
      (i : Fin (((R.layouts K).layout ι.1).degSide + 2)),
      headHarmonic ((R.layouts K).layout ι.1) (labelTime ι.1) v G H Pg (CellDatum.sideVelocity n s a i)
        = keyHarmonic T.keyLayout (labelTime ι.1) v G H Pg
            (keyOf ((R.layouts K).layout ι.1) (CellDatum.sideVelocity n s a i))

namespace Internal.FluxRows

theorem radial_harmonic {D : CellLayerData k C nE nM} (hF : KeyFluxHolds D) {q : Fin k → ℝ}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g Pg : ℝ → Space → Space}
    (hfh : GaugeKey.fieldHyp D q v G H g Pg) {L : CellLayout} (hL : L.order = D.azimuthOrder) (ν : ℤ)
    {lev lo hi : ℝ} (t : ℕ → ℕ → ℝ) (hlev : 0 < lev) (hlo : 0 ≤ lo) (hlh : lo < hi) :
    keyHarmonic L ν v G H Pg (.velocity 0 true lev lo hi t 0 0)
      = -((t 0 0 / lev : ℝ) : ℂ) *
          (keyHarmonic L ν v G H Pg (.stream (lev, hi)) - keyHarmonic L ν v G H Pg (.stream (lev, lo))) := by
  have hc := (hF q v G H g Pg hfh L hL ν _ (Or.inl rfl)).1 lev lo hi t hlev hlo hlh
  have hs := (hF q v G H g Pg hfh L hL ν _ (Or.inr rfl)).1 lev lo hi t hlev hlo hlh
  simp only [keyHarmonic]
  rw [hc, hs]
  ring

theorem height_harmonic {D : CellLayerData k C nE nM} (hF : KeyFluxHolds D) {q : Fin k → ℝ}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g Pg : ℝ → Space → Space}
    (hfh : GaugeKey.fieldHyp D q v G H g Pg) {L : CellLayout} (hL : L.order = D.azimuthOrder) (ν : ℤ)
    {lev lo hi : ℝ} (t : ℕ → ℕ → ℝ) (hlo : 0 ≤ lo) (hlh : lo < hi) (h10 : t 1 0 ≠ 0) :
    keyHarmonic L ν v G H Pg (.velocity 0 false lev lo hi t 2 0)
      = ((t 0 0 / t 1 0 : ℝ) : ℂ) * (keyHarmonic L ν v G H Pg (.velocity 0 false lev lo hi t 2 1)
          - (t 1 1 : ℂ) * (keyHarmonic L ν v G H Pg (.stream (hi, lev))
            - keyHarmonic L ν v G H Pg (.stream (lo, lev)))) := by
  have hc := (hF q v G H g Pg hfh L hL ν _ (Or.inl rfl)).2 lev lo hi t hlo hlh h10
  have hs := (hF q v G H g Pg hfh L hL ν _ (Or.inr rfl)).2 lev lo hi t hlo hlh h10
  simp only [keyHarmonic]
  rw [hc, hs]
  ring

theorem dir_stream (Γ : GaugeKey.GaugeKeyValues) (c : Fin Γ.count) (ι : ℤ × ℤ) (p : ℝ × ℝ) :
    Γ.dir c ι (.stream p) = 0 := by
  simp [GaugeKey.GaugeKeyValues.dir, GaugeKey.GaugeKeyValues.dirReal]

theorem dir_velocity (Γ : GaugeKey.GaugeKeyValues) (c : Fin Γ.count) (ι : ℤ × ℤ) (n : ℤ) (rad : Bool)
    (lev lo hi : ℝ) (t : ℕ → ℕ → ℝ) (a : Fin 3) (i : ℕ) :
    Γ.dir c ι (.velocity n rad lev lo hi t a i) = 0 := by
  simp [GaugeKey.GaugeKeyValues.dir, GaugeKey.GaugeKeyValues.dirReal]

theorem keyHarmonic_axis (L : CellLayout) (ν : ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (z : ℝ) :
    keyHarmonic L ν v G H Pg (.stream (0, z)) = 0 := by
  simp only [keyHarmonic, keyValue, Breakdown.CellCert.CellFormula.Internal.RelStream.strip_point, mul_zero, add_zero]

end Internal.FluxRows


namespace Internal.FluxRows

theorem fieldData_keyVar {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (κ : Fin k → ℝ)
    {ι : ℤ × ℤ} {key : SkeletonKey} {imag : Bool} {a : T.Slaved} (h : IsKeyVar T ι key imag a) :
    T.fieldData v G H Pg κ a = GaugeKey.keyPart imag (T.fieldKey v G H Pg ι key) := by
  obtain ⟨hc, hk, hs, hi⟩ := h
  simp only [TreeEntry.fieldData, hc, hk, hs, hi, GaugeKey.keyPart]

theorem fieldKey_axis {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (ι : ℤ × ℤ) (z : ℝ) :
    T.fieldKey v G H Pg ι (.stream (0, z)) = 0 := by
  simp only [TreeEntry.fieldKey, keyHarmonic_axis, dir_stream, mul_zero, Finset.sum_const_zero, add_zero]

theorem fieldKey_stream {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (ι : ℤ × ℤ) (p : ℝ × ℝ) :
    T.fieldKey v G H Pg ι (.stream p) = keyHarmonic T.keyLayout (labelTime ι) v G H Pg (.stream p) := by
  simp only [TreeEntry.fieldKey, dir_stream, mul_zero, Finset.sum_const_zero, add_zero]

theorem part_elim {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (hG : T.FieldGaugeHolds) {q : Fin k → ℝ} {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g Pg : ℝ → Space → Space}
    (hfh : GaugeKey.fieldHyp D q v G H g Pg) (κ : Fin k → ℝ) {ι : ℤ × ℤ} {key : SkeletonKey} {imag : Bool}
    {o : Option T.Slaved} (h : PartBound T ι key imag o) :
    o.elim 0 (fun a => ((T.fieldData v G H Pg κ a : ℝ) : ℂ))
      = ((GaugeKey.keyPart imag (T.fieldKey v G H Pg ι key) : ℝ) : ℂ) := by
  cases o with
  | some a =>
    simp only [Option.elim]
    rw [fieldData_keyVar T v G H Pg κ h]
  | none =>
    simp only [Option.elim]
    rcases h with h | ⟨p, rfl, hp⟩
    · rw [hG.omitted q v G H g Pg hfh ι key imag h, Complex.ofReal_zero]
    · obtain ⟨p1, p2⟩ := p
      simp only at hp
      subst hp
      rw [fieldKey_axis]
      cases imag <;> simp [GaugeKey.keyPart]

theorem partVec_fieldData {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    [Fintype T.Slaved] (hG : T.FieldGaugeHolds) {q : Fin k → ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g Pg : ℝ → Space → Space} (hfh : GaugeKey.fieldHyp D q v G H g Pg) (κ : Fin k → ℝ) {ι : ℤ × ℤ}
    {key : SkeletonKey} {re im : Option T.Slaved} (conj : Bool) (hre : PartBound T ι key false re)
    (him : PartBound T ι key true im) :
    ∑ a, partVec re im conj a * ((T.fieldData v G H Pg κ a : ℝ) : ℂ)
      = if conj then (starRingEnd ℂ) (T.fieldKey v G H Pg ι key) else T.fieldKey v G H Pg ι key := by
  rw [sum_partVec, part_elim T hG hfh κ hre, part_elim T hG hfh κ him]
  simp only [GaugeKey.keyPart, Bool.false_eq_true, ite_false, ite_true]
  cases conj
  · simp only [Bool.false_eq_true, ite_false]
    rw [mul_comm]
    exact Complex.re_add_im _
  · simp only [ite_true]
    apply Complex.ext <;> simp

theorem partVec_stream {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    [Fintype T.Slaved] (hG : T.FieldGaugeHolds) (hK : T.FieldKeyConjHolds) {q : Fin k → ℝ}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g Pg : ℝ → Space → Space}
    (hfh : GaugeKey.fieldHyp D q v G H g Pg) (κ : Fin k → ℝ) (ι : ℤ × ℤ) (rd : KeyEvaluation)
    (hrd : (rd.label = ι ∧ rd.conj = false) ∨ (rd.label = -ι ∧ rd.conj = true)) (p : ℝ × ℝ)
    {re im : Option T.Slaved} (hre : PartBound T rd.label (.stream p) false re)
    (him : PartBound T rd.label (.stream p) true im) :
    ∑ a, partVec re im rd.conj a * ((T.fieldData v G H Pg κ a : ℝ) : ℂ)
      = keyHarmonic T.keyLayout (labelTime ι) v G H Pg (.stream p) := by
  rw [partVec_fieldData T hG hfh κ rd.conj hre him, fieldKey_stream]
  rcases hrd with ⟨hl, hc⟩ | ⟨hl, hc⟩
  · rw [hc, hl]
    rfl
  · rw [hc, hl, labelTime_neg, hK (labelTime ι) v G H Pg (.stream p) rfl]
    simp

end Internal.FluxRows

namespace Internal.FluxRows

theorem fieldShifted_side {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (hM : SideVelocityKeyMatch D R T) {q : Fin k → ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g Pg : ℝ → Space → Space} (hfh : GaugeKey.fieldHyp D q v G H g Pg) (κ : Fin k → ℝ)
    (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (n : ((R.layouts K).layout ι.1).modes)
    (s : Fin ((R.layouts K).layout ι.1).segCount) (a : Fin 3) (i : Fin (((R.layouts K).layout ι.1).degSide + 2)) :
    T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl ⟨ι, CellDatum.sideVelocity n s a i⟩))
      = keyHarmonic T.keyLayout (labelTime ι.1) v G H Pg
          (.velocity (n : ℤ) (((R.layouts K).layout ι.1).segment s).radial (((R.layouts K).layout ι.1).segment s).level
            (((R.layouts K).layout ι.1).segment s).lo (((R.layouts K).layout ι.1).segment s).hi
            (((R.layouts K).layout ι.1).segment s).testCoef a i) := by
  have h := hM q v G H g Pg hfh K ι n s a i
  change headHarmonic ((R.layouts K).layout ι.1) (labelTime ι.1) v G H Pg (CellDatum.sideVelocity n s a i)
      + ∑ c, T.fieldGauge c v G H Pg * T.gauge.dir c ι.1
          (.velocity (n : ℤ) (((R.layouts K).layout ι.1).segment s).radial (((R.layouts K).layout ι.1).segment s).level
            (((R.layouts K).layout ι.1).segment s).lo (((R.layouts K).layout ι.1).segment s).hi
            (((R.layouts K).layout ι.1).segment s).testCoef a i) = _
  rw [h]
  simp only [dir_velocity, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

end Internal.FluxRows

open Internal.FluxRows in
/-- If `KeyFluxHolds D` and three further propositions hold, a flux row gives the shifted datum of
its variable when the rows of lower rank do. Precisely, under `CellCalculusConditions D R` and
`T.keyLayout.order = D.azimuthOrder`, for a flux row `W.FluxRow K d w` and fields with
`GaugeKey.fieldHyp`, `W.rowValue K d (T.fieldData v G H Pg κ) = T.fieldShifted K v G H Pg κ (Sum.inl
(Sum.inl d))` if the same equality holds for every `d'` of lower rank in the cell whose reason is
not unused. The further propositions are `SideVelocityKeyMatch D R T`, `T.FieldKeyConjHolds` and
`T.FieldGaugeHolds`. -/
theorem fluxRow_fields {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
    (W : RowEntry D R T) (hF : KeyFluxHolds D) (hM : SideVelocityKeyMatch D R T) (hK : T.FieldKeyConjHolds)
    (hG : T.FieldGaugeHolds) (hcc : CellCalculusConditions D R) (horder : T.keyLayout.order = D.azimuthOrder)
    {q : Fin k → ℝ} {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g Pg : ℝ → Space → Space}
    (hfh : GaugeKey.fieldHyp D q v G H g Pg) (κ : Fin k → ℝ) (K : Fin D.mesh.count)
    (d : CellVar D.mesh K (R.layouts K)) (w : FluxChoice T) (hw : W.FluxRow K d w)
    (hprev : ∀ d' : CellVar D.mesh K (R.layouts K), W.rank K d' < W.rank K d → ¬ (W.reason K d').IsUnused →
      W.rowValue K d' (T.fieldData v G H Pg κ) = T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d'))) :
    W.rowValue K d (T.fieldData v G H Pg κ) = T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d)) := by
  let _ := T.slavedFintype
  obtain ⟨hrd, -, n, s, hn, hends, hcase⟩ := hw
  have hval : ∀ e : Fin 2, ∑ a, partVec (w.endRe e) (w.endIm e) w.evaluation.conj a
        * ((T.fieldData v G H Pg κ a : ℝ) : ℂ)
      = keyHarmonic T.keyLayout (labelTime d.1.1) v G H Pg
          (.stream (streamEnds (((R.layouts K).layout d.1.1).segment s) e)) :=
    fun e => partVec_stream T hG hK hfh κ d.1.1 w.evaluation hrd _ (hends e).1 (hends e).2
  obtain ⟨c, S', -, -, hcl⟩ := (hcc.layouts_valid K).layout_valid d.1.1 d.1.2
  have hbox := hcl.box_valid
  have hseg := hcl.segment_valid s
  rcases hcase with ⟨hrad, hd, hlev, hrow⟩ | ⟨hrad, hd, h10, hrank, hnu, hrow⟩
  · have e : T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d))
        = T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl ⟨d.1, CellDatum.sideVelocity n s 0 ⟨0, by omega⟩⟩)) := by
      rw [← hd]
    have hlo : 0 ≤ (((R.layouts K).layout d.1.1).segment s).lo := by
      rcases hcl.segment_on_side s with ⟨-, -, hz, -, -⟩ | ⟨hr, -⟩
      · exact le_trans hbox.z_order.1 hz
      · exact absurd hrad hr
    rw [e, rowValue_sum, hrow, sum_smul_sub_apply_mul, hval 1, hval 0, fieldShifted_side T hM hfh κ K d.1 n s 0 ⟨0, by omega⟩,
      hn, hrad, radial_harmonic hF hfh horder _ _ hlev hlo hseg.lo_lt_hi]
    simp only [streamEnds, hrad, ite_true, Fin.isValue, one_ne_zero, ite_false]
    push_cast
    ring
  · have e : T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d))
        = T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl ⟨d.1, CellDatum.sideVelocity n s 2 ⟨0, by omega⟩⟩)) := by
      rw [← hd]
    have hlo : 0 ≤ (((R.layouts K).layout d.1.1).segment s).lo := by
      rcases hcl.segment_on_side s with ⟨hr, -⟩ | ⟨-, -, hr, -⟩
      · exact absurd hr (by simp [hrad])
      · exact le_trans hbox.r_order.1 hr
    have h1 := hprev _ hrank hnu
    rw [rowValue_sum] at h1
    rw [e, rowValue_sum, hrow, sum_smul_sub_smul_sub_apply_mul, h1, hval 1, hval 0,
      fieldShifted_side T hM hfh κ K d.1 n s 2 ⟨1, by omega⟩, fieldShifted_side T hM hfh κ K d.1 n s 2 ⟨0, by omega⟩,
      hn, hrad, height_harmonic hF hfh horder _ _ hlo hseg.lo_lt_hi h10]
    simp only [streamEnds, hrad, Bool.false_eq_true, ite_false, Fin.isValue, one_ne_zero, ite_true]

namespace Internal.FluxRows

theorem partVec_modeZero {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    [Fintype T.Slaved] (hG : T.FieldGaugeHolds) (hK : T.FieldKeyConjHolds) {q : Fin k → ℝ}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g Pg : ℝ → Space → Space}
    (hfh : GaugeKey.fieldHyp D q v G H g Pg) (κ : Fin k → ℝ) (ι : ℤ × ℤ) (rd : KeyEvaluation)
    (hrd : (rd.label = ι ∧ rd.conj = false) ∨ (rd.label = -ι ∧ rd.conj = true)) (key : SkeletonKey)
    (hmode : GaugeKey.keyMode key = some 0) (hdir : ∀ c ι', T.gauge.dir c ι' key = 0)
    {re im : Option T.Slaved} (hre : PartBound T rd.label key false re) (him : PartBound T rd.label key true im) :
    ∑ a, partVec re im rd.conj a * ((T.fieldData v G H Pg κ a : ℝ) : ℂ)
      = keyHarmonic T.keyLayout (labelTime ι) v G H Pg key := by
  have hfk : ∀ ι', T.fieldKey v G H Pg ι' key = keyHarmonic T.keyLayout (labelTime ι') v G H Pg key := by
    intro ι'
    simp only [TreeEntry.fieldKey, hdir, mul_zero, Finset.sum_const_zero, add_zero]
  rw [partVec_fieldData T hG hfh κ rd.conj hre him, hfk]
  rcases hrd with ⟨hl, hc⟩ | ⟨hl, hc⟩
  · rw [hc, hl]
    rfl
  · rw [hc, hl, labelTime_neg, hK (labelTime ι) v G H Pg key hmode]
    simp

theorem side_geometry {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (hcc : CellCalculusConditions D R)
    (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (dd : ((R.layouts K).layout ι.1).Datum) {rad : Bool}
    {lev lo hi : ℝ} {t : ℕ → ℕ → ℝ} {deg : ℕ} (hvn : keyVelNormal (keyOf ((R.layouts K).layout ι.1) dd))
    (hgeom : sideKeyGeom (keyOf ((R.layouts K).layout ι.1) dd) = some (rad, lev, lo, hi, t, deg)) :
    0 ≤ lo ∧ (rad = true → 0 ≤ lev) ∧ ι.1.1 = 0 ∧
      keyOf ((R.layouts K).layout ι.1) dd = .velocity 0 rad lev lo hi t (if rad then 0 else 2) deg := by
  obtain ⟨c, S', -, hres, hcl⟩ := (hcc.layouts_valid K).layout_valid ι.1 ι.2
  have hbox := hcl.box_valid
  rcases dd with x | x | x | x | x | x | x | x
  · exact absurd hvn (by simp [keyOf, keyVelNormal])
  · exact absurd hvn (by simp [keyOf, keyVelNormal])
  · obtain ⟨n, s, a, i⟩ := x
    change keyVelNormal (.velocity (n : ℤ) (((R.layouts K).layout ι.1).segment s).radial
      (((R.layouts K).layout ι.1).segment s).level (((R.layouts K).layout ι.1).segment s).lo
      (((R.layouts K).layout ι.1).segment s).hi (((R.layouts K).layout ι.1).segment s).testCoef a i) at hvn
    change some ((((R.layouts K).layout ι.1).segment s).radial, (((R.layouts K).layout ι.1).segment s).level,
      (((R.layouts K).layout ι.1).segment s).lo, (((R.layouts K).layout ι.1).segment s).hi,
      (((R.layouts K).layout ι.1).segment s).testCoef, (i : ℕ)) = some (rad, lev, lo, hi, t, deg) at hgeom
    simp only [Option.some.injEq, Prod.mk.injEq] at hgeom
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hgeom
    obtain ⟨hn, ha⟩ := hvn
    have hmem : (n : ℤ) ∈ ({ι.1.1} : Finset ℤ) := by
      rw [← hres, ← hcl.modes_eq]
      exact n.2
    have hι : ι.1.1 = 0 := by
      rw [Finset.mem_singleton] at hmem
      rw [← hmem, hn]
    refine ⟨?_, ?_, hι, ?_⟩
    · rw [← h3]
      rcases hcl.segment_on_side s with ⟨-, -, hz, -, -⟩ | ⟨-, -, hr, -⟩
      · exact le_trans hbox.z_order.1 hz
      · exact le_trans hbox.r_order.1 hr
    · intro hr
      rw [← h2]
      rcases hcl.segment_on_side s with ⟨-, hl, -, -, -⟩ | ⟨hr', -⟩
      · rcases hl with hl | hl <;> rw [hl] <;> linarith [hbox.r_order.1, hbox.r_order.2]
      · exact absurd (h1.trans hr) hr'
    · change SkeletonKey.velocity (n : ℤ) (((R.layouts K).layout ι.1).segment s).radial
        (((R.layouts K).layout ι.1).segment s).level (((R.layouts K).layout ι.1).segment s).lo
        (((R.layouts K).layout ι.1).segment s).hi (((R.layouts K).layout ι.1).segment s).testCoef a i = _
      rw [hn, ha, h1, h2, h3, h4, h5, h6]
  · exact absurd hvn (by simp [keyOf, keyVelNormal])
  · exact absurd hvn (by simp [keyOf, keyVelNormal])
  · exact absurd hvn (by simp [keyOf, keyVelNormal])
  · exact absurd hvn (by simp [keyOf, keyVelNormal])
  · exact absurd hvn (by simp [keyOf, keyVelNormal])

end Internal.FluxRows

open Internal.FluxRows in
/-- If `KeyFluxHolds D`, `T.FieldKeyConjHolds` and `T.FieldGaugeHolds` hold, the tile flux of a
split row gives the key value of degree zero on the tile. Precisely, under
`CellCalculusConditions D R` and `T.keyLayout.order = D.azimuthOrder`, for fields with
`GaugeKey.fieldHyp`, a split row `W.SplitRow K d w` whose key has a side geometry (`sideKeyGeom`)
and a tile `j` with `w.flux j = true`, the sum over `a` of `RowEntry.tileFlux rad lev w j a` times
`T.fieldData v G H Pg κ a` equals `keyHarmonic T.keyLayout (labelTime d.1.1) v G H Pg` at the key
`retileKey (w.tlo j) (w.thi j) (w.ttest j) 0` of the key of `d`. -/
theorem tileFlux_fields {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
    (W : RowEntry D R T) (hF : KeyFluxHolds D) (hK : T.FieldKeyConjHolds) (hG : T.FieldGaugeHolds)
    (hcc : CellCalculusConditions D R) (horder : T.keyLayout.order = D.azimuthOrder)
    {q : Fin k → ℝ} {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g Pg : ℝ → Space → Space}
    (hfh : GaugeKey.fieldHyp D q v G H g Pg) (κ : Fin k → ℝ) (K : Fin D.mesh.count)
    (d : CellVar D.mesh K (R.layouts K)) (w : SplitChoice T) {rad : Bool} {lev lo hi : ℝ} {t : ℕ → ℕ → ℝ}
    {deg : ℕ} (hgeom : sideKeyGeom (keyOf ((R.layouts K).layout d.1.1) d.2) = some (rad, lev, lo, hi, t, deg))
    (hw : W.SplitRow K d w) (j : Fin w.tiles) (hj : w.flux j = true) :
    (haveI := T.slavedFintype; ∑ a, RowEntry.tileFlux rad lev w j a * ((T.fieldData v G H Pg κ a : ℝ) : ℂ))
      = keyHarmonic T.keyLayout (labelTime d.1.1) v G H Pg
          (retileKey (w.tlo j) (w.thi j) (w.ttest j) 0 (keyOf ((R.layouts K).layout d.1.1) d.2)) := by
  let _ := T.slavedFintype
  simp only [RowEntry.SplitRow, hgeom] at hw
  obtain ⟨-, -, -, -, hlt, hnext, hfirst, -, -, -, hflux, -⟩ := hw
  obtain ⟨hvn, -, hrd, hends, hradlev, hheight⟩ := hflux j hj
  obtain ⟨hlo, hlev0, hι, hkey⟩ := side_geometry hcc K d.1 d.2 hvn hgeom
  have htlo : 0 ≤ w.tlo j := le_trans hlo (le_left_endpoint_of_adjacent w.tlo w.thi lo hlt hnext hfirst j)
  have hval : ∀ e : Fin 2, ∑ a, partVec (w.fre j e) (w.fim j e) w.evaluation.conj a
        * ((T.fieldData v G H Pg κ a : ℝ) : ℂ)
      = keyHarmonic T.keyLayout (labelTime d.1.1) v G H Pg (.stream (streamEnds (RowEntry.tileSeg rad lev w j) e)) :=
    fun e => partVec_modeZero T hG hK hfh κ d.1.1 w.evaluation hrd _ rfl (fun c ι' => dir_stream _ c ι' _)
      (hends e).1 (hends e).2
  rw [hkey]
  cases rad with
  | true =>
    have hlev : 0 < lev := lt_of_le_of_ne (hlev0 rfl) (Ne.symm (hradlev rfl))
    simp only [RowEntry.tileFlux, ite_true]
    rw [sum_smul_sub_apply_mul, hval 1, hval 0]
    simp only [retileKey]
    rw [radial_harmonic hF hfh horder _ _ hlev htlo (hlt j)]
    simp only [streamEnds, RowEntry.tileSeg, keySeg, ite_true, Fin.isValue, one_ne_zero, ite_false]
    push_cast
    ring
  | false =>
    obtain ⟨h10, hre1, him1⟩ := hheight rfl
    rw [hkey] at hre1 him1
    have hlab : w.evaluation.label.1 = 0 := by
      rcases hrd with ⟨hl, -⟩ | ⟨hl, -⟩
      · rw [hl, hι]
      · rw [hl, Prod.fst_neg, hι, neg_zero]
    simp only [retileKey, keyWithMode, hlab, Bool.false_eq_true, ite_false] at hre1 him1
    have h1 := partVec_modeZero T hG hK hfh κ d.1.1 w.evaluation hrd _ rfl (fun c ι' => dir_velocity _ c ι' _ _ _ _ _ _ _ _)
      hre1 him1
    simp only [RowEntry.tileFlux, Bool.false_eq_true, ite_false]
    rw [sum_smul_sub_smul_sub_apply_mul, h1, hval 1, hval 0]
    simp only [retileKey]
    rw [height_harmonic hF hfh horder _ _ htlo (hlt j) h10]
    simp only [streamEnds, RowEntry.tileSeg, keySeg, Bool.false_eq_true, ite_false, Fin.isValue, one_ne_zero, ite_true]

end Flux

end Assembly

end CertCell

end Breakdown
