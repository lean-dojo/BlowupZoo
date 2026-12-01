/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowsMatchKeyFlipParts
import PDE.Analysis.Complex.Numbers
import PDE.Analysis.Scalar.Discrete

/-!
# Key values on the plane `z = 0` under the flip: the five kinds of keys

The rule `KeyPlaneFlip` says that a key value on the plane `z = 0` at angular index `n` is a sign
times the value at index `-n`. The main result is `Breakdown.CertCell.Assembly.keyPlaneFlip_of`:
from `PlanePairInternal.PlaneTraceFacts`, `L.order = D.azimuthOrder` and `OddStreamKeyZero D L` it
derives `KeyPlaneFlip D L`, treating the five kinds of keys one by one. The sign is `frameSign a`
for velocity and corner keys, `-frameSign a` for gradient keys and `1` for pressure keys, and stream
keys vanish on the plane. `NavierStokes.Unforced.CertCell.RowsMatchKeyFlip` proves the stream
hypothesis and applies it.

## Motivation

The rule `KeyPlaneFlip` says that a key value on the plane `z = 0` at angular index `n` is a
sign times the value at index `-n`. This module proves it for each kind of key, from the
flip rules for strip data, corner data and pressure moments, with the stream keys of odd
frequency left as a hypothesis. It serves the key rows in the proof that the rows match the
fields, for the tree certificate of the cell layer (question `unforced`).

## The idea

The flip `y ↦ (y₀, -y₁, -y₂)` is one of the symmetries of a perturbation, with zero time
shift. In the cylindrical frame it keeps the radial component and reverses the angular and
the axial one; this is the sign `frameSign a`. It maps the harmonic of angular index `n` to
that of index `-n`. A velocity key on the plane is a strip moment of a velocity mode: the
index `-n` gives `frameSign a` times the index `n`. A gradient key takes one more derivative
in `z`, so its sign is `-frameSign a`. A corner key behaves like a velocity key. A pressure
key keeps its value. A stream key belongs to the axial component of index zero, whose sign
is `-1`, so it is zero on the plane: for even frequency by the flip rule, for odd frequency
by the hypothesis `OddStreamKeyZero`. The signs square to one, so each rule can be read in
both directions.

## Main results

* **definition** `Breakdown.CertCell.Assembly.OddStreamKeyZero`: for fields with
  `GaugeKey.fieldHyp`, odd `ν` and `0 ≤ r`, the value
  `keyHarmonic L ν v G H Pg (.stream (r, 0))` is zero.
* **all** `Breakdown.CertCell.Assembly.keyPlaneFlip_of`: from
  `PlanePairInternal.PlaneTraceFacts`, `L.order = D.azimuthOrder` and `OddStreamKeyZero D L`,
  the statement `KeyPlaneFlip D L`.
* **all** `Breakdown.CertCell.KeyFlip.Internal.stripVel_flip`,
  `Breakdown.CertCell.KeyFlip.Internal.stripGrad_flip`,
  `Breakdown.CertCell.KeyFlip.Internal.cornerVal_flip`: for a perturbation whose symmetries
  contain the flip with zero time shift and `n + ν` even, under `StripDataFlipAxisHolds`
  (`CornerDataFlipAxisHolds`), `HarmonicLiftStatement` and `PeriodicSecondOrderHolds`:
  `stripVel` and `cornerVal` at `-n` are `frameSign a` times their values at `n`, and
  `stripGrad` at `-n` is `-frameSign a` times its value at `n`.
* **all** `Breakdown.CertCell.KeyFlip.Internal.presKey_flip`: under `PressureStripFlipHolds`,
  for a layout with `1 ≤ L.order` and a tuple `x` whose pressure gradient has the potential
  `headPotential`, satisfies `IsSquareIntegrableNear` and commutes with the flip almost
  everywhere, the pressure keys on the plane with `0 ≤ lo` and angular indices `-n` and `n`
  have the same `keyValue`.

## Relations

The module uses the strip and corner quantities of
`NavierStokes.Unforced.CertCell.RowsMatchKeyFlipParts` and the flip statements of
`NavierStokes.Unforced.CertCell.GaugePlaneFlipFacts` and
`NavierStokes.Unforced.CertCell.GaugePlanePair`. The statement
`Breakdown.CertCell.Assembly.KeyPlaneFlip` is defined in
`NavierStokes.Unforced.CertCell.RowsMatchKeyFlipStatement`. `keyPlaneFlip_of` is used by
`NavierStokes.Unforced.CertCell.RowsMatchKeyFlip`.

The module uses the shared lemmas `PDE.Analysis.eq_sign_mul_of_eq_sign_mul` of
`PDE.Analysis.Complex.Numbers`.

## What stays open

`OddStreamKeyZero` is a hypothesis of `keyPlaneFlip_of`; the importing module proves it. The
facts on traces on the plane (`Breakdown.CertCell.PlanePairInternal.PlaneTraceFacts`) are a
hypothesis; `NavierStokes.Unforced.CertCell.CellLayerClosed` supplies them.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace KeyFlip.Internal

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.CellEnergy
open CellCert.CellCoordinates CellCalculus LocalField PlaneFlipFacts PlaneOdd.Internal

variable {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
  {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}

theorem stripVel_flip (hS : StripDataFlipAxisHolds) (hL : HarmonicLiftStatement) (hP : PeriodicSecondOrderHolds)
    (hp : IsPerturbation Γ P v G H g) (hf : ∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) (m : ℕ) {ν n : ℤ}
    (hn : Even (n + ν)) (a : Fin 3) {lo hi h : ℝ} (hlo : 0 ≤ lo) (hh : 0 < h) {wt t : ℝ → ℝ}
    (hwt : Continuous wt) (ht : Continuous t) :
    stripVel m ν (-n) v G a lo hi h wt t = (frameSign a : ℂ) * stripVel m ν n v G a lo hi h wt t := by
  by_cases hlh : lo < hi
  swap
  · simp only [stripVel, strip_null _ _ _ _ _ _ _ _ hlh, mul_zero, add_zero]
  have hv := hP Γ P v G H g hp
  rw [stripVel_as_plane hL hv m (even_neg_add_of_even_add hn) a hlo hwt ht, stripVel_as_plane hL hv m hn a hlo hwt ht,
    label_flip m hn]
  exact (hS Γ P v G H g hp hf _ a lo hi h h wt t hlo hlh hh hh hwt ht).1

theorem stripGrad_flip (hS : StripDataFlipAxisHolds) (hL : HarmonicLiftStatement) (hP : PeriodicSecondOrderHolds)
    (hp : IsPerturbation Γ P v G H g) (hf : ∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) (m : ℕ) {ν n : ℤ}
    (hn : Even (n + ν)) (a : Fin 3) {lo hi h : ℝ} (hlo : 0 ≤ lo) (hh : 0 < h) {t : ℝ → ℝ} (ht : Continuous t) :
    stripGrad m ν (-n) G H a lo hi h t = ((-frameSign a : ℝ) : ℂ) * stripGrad m ν n G H a lo hi h t := by
  by_cases hlh : lo < hi
  swap
  · simp only [stripGrad, strip_null _ _ _ _ _ _ _ _ hlh, mul_zero, add_zero]
  have hv := hP Γ P v G H g hp
  rw [stripGrad_as_plane hL hv m (even_neg_add_of_even_add hn) a hlo hlh hh ht, stripGrad_as_plane hL hv m hn a hlo hlh hh ht,
    label_flip m hn]
  rw [(hS Γ P v G H g hp hf _ a lo hi h h (fun r => r) t hlo hlh hh hh continuous_id ht).2 (PlaneFlipFacts.axis_admissible hlo ht)]
  push_cast
  ring

theorem cornerVal_flip (hC : CornerDataFlipAxisHolds) (hL : HarmonicLiftStatement) (hP : PeriodicSecondOrderHolds)
    (hp : IsPerturbation Γ P v G H g) (hf : ∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) (m : ℕ) {ν n : ℤ}
    (hn : Even (n + ν)) (a : Fin 3) {cr h : ℝ} (hcr : 0 < cr) (hh : 0 < h) :
    cornerVal m ν (-n) v G H a cr h = (frameSign a : ℂ) * cornerVal m ν n v G H a cr h := by
  have hv := hP Γ P v G H g hp
  rw [cornerVal_as_plane hL hv m (even_neg_add_of_even_add hn) a hcr hh, cornerVal_as_plane hL hv m hn a hcr hh, label_flip m hn]
  exact hC Γ P v G H g hp hf _ a cr (cr + 1) h h hcr (by linarith) (ne_of_lt (lt_add_one cr)) hh hh

/-- If `PressureStripFlipHolds`, then the pressure keys on the plane `z = 0` with angular indices
`-n` and `n` have the same value. That is, `keyValue L x (SkeletonKey.pressure (-n) false 0 lo hi t
d) = keyValue L x (SkeletonKey.pressure n false 0 lo hi t d)` for `0 ≤ lo` and a layout with
`1 ≤ L.order`. The pressure gradient `x.2.2.2.2` has the potential `headPotential x.2.2.2.2`,
satisfies `IsSquareIntegrableNear` and commutes with `flipPoint` almost everywhere. -/
theorem presKey_flip (hPS : PressureStripFlipHolds) (L : CellLayout) (hm : 1 ≤ L.order) (x : Assembly.FieldTuple 0)
    (hpot : IsPotentialOf x.2.2.2.2 (headPotential x.2.2.2.2)) (hsq : IsSquareIntegrableNear x.2.2.2.2)
    (hfl : ∀ᵐ y, x.2.2.2.2 (flipPoint y) = flipPoint (x.2.2.2.2 y)) (n : ℤ) {lo : ℝ} (hi : ℝ) (t : ℕ → ℕ → ℝ)
    (d : ℕ) (hlo : 0 ≤ lo) :
    keyValue L x (SkeletonKey.pressure (-n) false 0 lo hi t d) = keyValue L x (SkeletonKey.pressure n false 0 lo hi t d) := by
  rw [PlanePairInternal.keyValue_pressure_plane L x (-n) lo hi t d, PlanePairInternal.keyValue_pressure_plane L x n lo hi t d]
  have hS := CellCert.CellFormula.test_continuous (keySeg false 0 lo hi t) d
  rcases lt_or_ge lo hi with hlh | hlh
  · exact hPS L.order x.2.2.2.2 (headPotential x.2.2.2.2) hm hpot hsq hfl n lo hi 1 1 (fun r => r) _
      (PlaneFlipFacts.axis_admissible hlo hS) hlh one_pos one_pos continuous_id hS
  · rw [strip_null _ _ _ _ _ _ _ _ (not_lt.2 hlh), strip_null _ _ _ _ _ _ _ _ (not_lt.2 hlh)]

end KeyFlip.Internal

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus CellCert.CellCoordinates PlaneFlipFacts
  PlaneOdd.Internal KeyFlip.Internal

variable {k : ℕ} {C : Type} {nE nM : ℕ}

/-- The proposition that the stream keys on the plane `z = 0` vanish at odd frequencies. For fields
with `GaugeKey.fieldHyp D q v G H g Pg`, odd `ν` and `0 ≤ r`,
`keyHarmonic L ν v G H Pg (SkeletonKey.stream (r, 0)) = 0`. -/
def OddStreamKeyZero (D : CellLayerData k C nE nM) (L : CellLayout) : Prop :=
  ∀ (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g Pg : ℝ → Space → Space),
    GaugeKey.fieldHyp D q v G H g Pg → ∀ ν : ℤ, Odd ν → ∀ r : ℝ, 0 ≤ r →
      keyHarmonic L ν v G H Pg (SkeletonKey.stream (r, 0)) = 0

/-- A key value on the plane `z = 0` at angular index `n` is a sign times the value at index `-n`.
If `PlanePairInternal.PlaneTraceFacts` holds, `L.order = D.azimuthOrder` and `OddStreamKeyZero D L`
holds, then `KeyPlaneFlip D L` holds: for fields with `GaugeKey.fieldHyp` and a key on the plane in
the closed half plane, `keyHarmonic` of the key is `keyFlipSign key` times `keyHarmonic` of the key
with the index `-ι.1`. The proof goes through the kinds of keys: `stripVel_flip` for velocity keys,
`stripGrad_flip` for gradient keys, `presKey_flip` for pressure keys, `cornerVal_flip` for corner
keys, and a stream key is zero, by `strip_velocity_zero` for even `labelTime ι` and by the
hypothesis otherwise. -/
theorem keyPlaneFlip_of (hF : PlanePairInternal.PlaneTraceFacts) {D : CellLayerData k C nE nM} (L : CellLayout)
    (hL : L.order = D.azimuthOrder) (hodd : OddStreamKeyZero D L) : KeyPlaneFlip D L := by
  intro q v G H g Pg hyp ι key hpriv hmode hgeo hplane
  obtain ⟨hq, hmc, hpert, hPP, hPf⟩ := hyp
  have hf := hmc.flip
  have hm1 : 1 ≤ L.order := hL ▸ hmc.order_pos
  have hn : Even (ι.1 + labelTime ι) := ⟨ι.2, by simp only [labelTime]; ring⟩
  cases key with
  | velocity n rad lev lo hi t a d =>
    obtain ⟨hr, hl⟩ := hplane
    subst hr hl
    have hnι : n = ι.1 := by
      rcases hmode with h | ⟨p, h⟩
      · simpa [GaugeKey.keyMode] using h
      · cases h
    subst hnι
    have hlo : 0 ≤ lo := by simpa [GaugeKey.KeyInHalfPlane] using hgeo
    have e := stripVel_flip hF.strip hF.lift hF.second hpert hf L.order hn a (hi := hi) hlo (h := 0 + 1) (by norm_num)
      (wt := fun _ => 1) continuous_const (CellCert.CellFormula.test_continuous (keySeg false 0 lo hi t) d)
    exact eq_sign_mul_of_eq_sign_mul (frameSign_mul_self a) e
  | gradient n rad lev lo hi t a d =>
    obtain ⟨hr, hl⟩ := hplane
    subst hr hl
    have hnι : n = ι.1 := by
      rcases hmode with h | ⟨p, h⟩
      · simpa [GaugeKey.keyMode] using h
      · cases h
    subst hnι
    have hlo : 0 ≤ lo := by simpa [GaugeKey.KeyInHalfPlane] using hgeo
    have e := stripGrad_flip hF.strip hF.lift hF.second hpert hf L.order hn a (hi := hi) hlo (h := 0 + 1) (by norm_num)
      (CellCert.CellFormula.test_continuous (keySeg false 0 lo hi t) d)
    exact eq_sign_mul_of_eq_sign_mul (by show (-frameSign a) * (-frameSign a) = 1; rw [neg_mul_neg]; exact frameSign_mul_self a) e
  | pressure n rad lev lo hi t d =>
    obtain ⟨hr, hl⟩ := hplane
    subst hr hl
    have hnι : n = ι.1 := by
      rcases hmode with h | ⟨p, h⟩
      · simpa [GaugeKey.keyMode] using h
      · cases h
    subst hnι
    have hlo : 0 ≤ lo := by simpa [GaugeKey.KeyInHalfPlane] using hgeo
    have hc := presKey_flip hF.pressure L hm1 (cosTuple (labelTime ι) v G H Pg)
      (hF.shift _ _ _ (MeshGaugeLinearPotential.potentialOf_spec _ (hPP.harmonic_gradient (labelTime ι)).1))
      (hF.square Pg hPP (labelTime ι)).1 (hF.flip Pg hPP hPf (labelTime ι)).1 ι.1 hi t d hlo
    have hs := presKey_flip hF.pressure L hm1 (sinTuple (labelTime ι) v G H Pg)
      (hF.shift _ _ _ (MeshGaugeLinearPotential.potentialOf_spec _ (hPP.harmonic_gradient (labelTime ι)).2))
      (hF.square Pg hPP (labelTime ι)).2 (hF.flip Pg hPP hPf (labelTime ι)).2 ι.1 hi t d hlo
    show keyHarmonic L (labelTime ι) v G H Pg (SkeletonKey.pressure ι.1 false 0 lo hi t d)
      = ((1 : ℝ) : ℂ) * keyHarmonic L (labelTime ι) v G H Pg (SkeletonKey.pressure (-ι.1) false 0 lo hi t d)
    simp only [keyHarmonic, hc, hs, Complex.ofReal_one, one_mul]
  | corner n p a =>
    obtain ⟨r, z⟩ := p
    have hz : z = 0 := hplane
    subst hz
    have hnι : n = ι.1 := by
      rcases hmode with h | ⟨p, h⟩
      · simpa [GaugeKey.keyMode] using h
      · cases h
    subst hnι
    have hr : 0 < r := hgeo
    have e := cornerVal_flip hF.corner hF.lift hF.second hpert hf L.order hn a hr (h := 0 + 1) (by norm_num)
    exact eq_sign_mul_of_eq_sign_mul (frameSign_mul_self a) e
  | stream p =>
    obtain ⟨r, z⟩ := p
    have hz : z = 0 := hplane
    subst hz
    have hr : 0 ≤ r := hgeo
    have h0 : keyHarmonic L (labelTime ι) v G H Pg (SkeletonKey.stream (r, 0)) = 0 := by
      rcases Int.even_or_odd (labelTime ι) with hν | hν
      · exact strip_velocity_zero hF.strip hF.lift hF.second hpert hf L.order hν 2 (by simp [frameSign]) le_rfl
          (h := 0 + 1) (by norm_num) (wt := fun r => r) continuous_id (t := fun _ => 1) continuous_const
      · exact hodd q v G H g Pg ⟨hq, hmc, hpert, hPP, hPf⟩ _ hν r hr
    show keyHarmonic L (labelTime ι) v G H Pg (SkeletonKey.stream (r, 0))
      = (keyFlipSign (SkeletonKey.stream (r, 0)) : ℂ) * keyHarmonic L (labelTime ι) v G H Pg (SkeletonKey.stream (r, 0))
    rw [h0, mul_zero]
  | private_ => exact absurd rfl hpriv

end Assembly

end CertCell

end Breakdown
