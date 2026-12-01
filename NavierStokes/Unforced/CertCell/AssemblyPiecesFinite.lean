/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.FormNegativeFinite
import PDE.Analysis.ENNReal.Basic
import PDE.Analysis.MeasureTheory.Lintegral
import PDE.Analysis.Scalar.Inequalities

/-!
# The parts of the form on a cell are finite

Before we can subtract the positive and negative parts of a cell form, which take values in
`[0, ∞]`, we need them finite. The main result is
`Breakdown.CertCell.Assembly.cellPiecesFiniteHolds`: given `FormNegFinite` and regular entry
charges, `cellNeg`, `offPos` and `offNeg` are finite for every cell tuple. The finiteness is a
hypothesis of `Breakdown.CertCell.Assembly.PotentialStageHolds` and
`Breakdown.CertCell.Assembly.AllocationSplitHolds`, and
`Breakdown.CertCell.cellResidualFromConditions_of` uses the result.

## Motivation

The bound of a cell form is stated between positive and negative parts with values in
`[0, ∞]`. To subtract them and work with real numbers, the proof needs that these parts are
finite. This module shows it for the negative part of the form on a cell and for both parts
of the sum over the unresolved modes. It serves the cell layer (question `unforced`), in the
assembly of the form of one cell.

## The idea

A cell lies in the half plane up to a null set, so `cellNeg ≤ formNeg`, which is finite by
hypothesis. The off-mode density of a mode differs from its density by the charges. If the
charges on the cell are bounded by `c` and the length lies between `1/c` and `c`, then at each
point `|density - off-mode density| r ≤ M (3 |∇u_ι|² r + R² |u_ι|²/(r² + z²) r)`, with
`M = 2c + c³ + c²` and `R² = r₂² + z₂²` for the corner of the box. The right side is the
function `chargeMajorant`. For a perturbation, the sum over the modes of its integrals over
the half plane is finite. So `offPos ≤ cellPos + majorant` and `offNeg ≤ cellNeg + majorant`
are finite; that `cellPos` is finite is part of the definition of a cell tuple.

## Main results

* **all** `Breakdown.CertCell.Assembly.cellPiecesFiniteHolds`: the proposition
  `CellPiecesFiniteHolds`. For regular data with a valid mesh, `CellCalculusConditions`,
  `CoefficientLowerBounds`, `FormNegFinite`, coercivity of the pieces equal to
  `D.coercivity` and regular entry charges, `CellPiecesFinite D R`: for every cell tuple,
  `cellNeg`, `offPos` and `offNeg` are finite. The proof uses neither
  `CellCalculusConditions` nor `CoefficientLowerBounds`.
* **all** `Breakdown.CertCell.Assembly.cellPiecesFinite_of_azimuth`: the same conclusion from
  `1 ≤ D.azimuthOrder`, a valid mesh, `FormNegFinite`, the equality of the coercivities and
  `EntryChargesRegular`.
* **all** `Breakdown.CertCell.Assembly.Internal.PiecesFinite.cellNeg_le_formNeg`: for a valid
  mesh, `cellNeg D K ≤ D.formNeg`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.PiecesFinite.quad_gap_le`: if the charges
  are bounded by `c` and `1/c ≤ ℓ ≤ c`, the quadratic form of a point and the form with the
  stretch charges differ by at most `(2c + c³ + c²) (x_o² + x₁² + x₀²)`.
* **definition** `Breakdown.CertCell.Assembly.Internal.PiecesFinite.chargeMajorant`: the
  majorant `M (3 |∇u_ι|² r + R² |u_ι|²/(r² + z²) r)` with values in `[0, ∞]`.
* **all** `Breakdown.CertCell.Assembly.Internal.PiecesFinite.tsum_chargeMajorant_lt_top`: for
  a perturbation and azimuthal order `m ≥ 1`, the sum over the modes of the integrals of the
  majorant over the half plane is finite.
* **general lemma** `Breakdown.CertCell.rect_ae_le_halfPlane` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`), `PDE.Analysis.setLIntegral_le_add` (in
  `PDE.Analysis.MeasureTheory.Lintegral`): the rectangle of a valid box lies in the half plane up to a
  null set; a pointwise bound `f ≤ h + w` on `s` gives `∫_s f ≤ ∫_s h + ∫_t w` when `s` lies in `t`
  up to a null set.

There are 7 further lemmas and definitions, among them `gradAmount`, `velAmount`, `vel_le`
and `ofReal_split`.

## Relations

The proposition `Breakdown.CertCell.Assembly.CellPiecesFiniteHolds` is stated in
`NavierStokes.Unforced.CertCell.AssemblyStatements`. The module imports
`NavierStokes.Unforced.CertCell.FormNegativeFinite`.
`NavierStokes.Unforced.CertCell.CellLayerResidualClosed` uses
`Breakdown.CertCell.Assembly.cellPiecesFiniteHolds`; the finiteness is a hypothesis of the
potential stage (`Breakdown.CertCell.Assembly.PotentialStageHolds`) and of the allocation
split (`Breakdown.CertCell.Assembly.AllocationSplitHolds`).

## What stays open

That the negative part of the form on the half plane is finite (`FormNegFinite`) and that the
entry charges are bounded on each cell (`EntryChargesRegular`) are hypotheses here.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

namespace Internal.PiecesFinite

/-- For a valid mesh, the negative part of the form on the cell `K` is at most its negative part on
the half plane: `cellNeg D K q v G H ≤ D.formNeg q v G H`. -/
theorem cellNeg_le_formNeg {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (hM : IsCellMesh D.mesh) (K : Fin D.mesh.count) (q : Fin k → ℝ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    cellNeg D K q v G H ≤ D.formNeg q v G H := by
  have h := rect_ae_le_halfPlane (hM.box_valid K)
  unfold cellNeg CellLayerData.formNeg
  exact add_le_add (tsum_le_tsum fun ι => lintegral_mono_set' h) (lintegral_mono_set' h)

/-- A bound for the change of the quadratic form of a point when the stretch charges are added, if
the charges are bounded by `c` and `1/c ≤ len ≤ c`. The form `a.quad x2 xc x1 xo x0` and the same
form of `a.withStretch s st mg wg len cc gc vc` differ by at most
`(2c + c³ + c²) (xo² + x1² + x0²)`, for `x1, x0 ≥ 0`. The seven charges `s`, `st`, `mg`, `wg`, `cc`,
`gc`, `vc` are at most `c` in absolute value. -/
theorem quad_gap_le (a : TailBand.PointCoef) (s st mg wg len cc gc vc c x2 xc x1 xo x0 : ℝ)
    (h1 : 0 ≤ x1) (h0 : 0 ≤ x0) (hs : |s| ≤ c) (hst : |st| ≤ c) (hmg : |mg| ≤ c) (hwg : |wg| ≤ c)
    (hcc : |cc| ≤ c) (hgc : |gc| ≤ c) (hvc : |vc| ≤ c) (hl1 : c⁻¹ ≤ len) (hl2 : len ≤ c) :
    |a.quad x2 xc x1 xo x0 - (a.withStretch s st mg wg len cc gc vc).quad x2 xc x1 xo x0|
      ≤ (2 * c + c ^ 3 + c ^ 2) * (xo ^ 2 + x1 ^ 2 + x0 ^ 2) := by
  have c0 : 0 ≤ c := (abs_nonneg s).trans hs
  have l0 : 0 ≤ len := (inv_nonneg.2 c0).trans hl1
  have li : len⁻¹ ≤ c := by
    rcases c0.lt_or_eq with h | h
    · have := inv_anti₀ (inv_pos.2 h) hl1
      rwa [inv_inv] at this
    · have : len = 0 := le_antisymm (hl2.trans h.ge) l0
      rw [this, inv_zero]
      exact c0
  have e : a.quad x2 xc x1 xo x0 - (a.withStretch s st mg wg len cc gc vc).quad x2 xc x1 xo x0
      = (st + cc) * xo ^ 2 + (s * wg * len / 2 + gc) * x1 ^ 2 + (s * wg * len⁻¹ / 2 + vc) * x0 ^ 2
        + s * mg * (x1 * x0) := by
    simp only [TailBand.PointCoef.quad, TailBand.PointCoef.withStretch]
    ring
  have swg : |s * wg| ≤ c * c := by
    rw [abs_mul]
    exact mul_le_mul hs hwg (abs_nonneg _) c0
  have k1 : |st + cc| ≤ 2 * c := (abs_add_le _ _).trans (by linarith)
  have k2 : |s * wg * len / 2 + gc| ≤ c ^ 3 / 2 + c := by
    have h3 : |s * wg * len| ≤ c * c * c := by
      rw [abs_mul, abs_of_nonneg l0]
      exact mul_le_mul swg hl2 l0 (by positivity)
    have e3 : c * c * c = c ^ 3 := by ring
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    linarith
  have k3 : |s * wg * len⁻¹ / 2 + vc| ≤ c ^ 3 / 2 + c := by
    have h3 : |s * wg * len⁻¹| ≤ c * c * c := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 l0)]
      exact mul_le_mul swg li (inv_nonneg.2 l0) (by positivity)
    have e3 : c * c * c = c ^ 3 := by ring
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    linarith
  have k4 : |s * mg| ≤ c * c := by
    rw [abs_mul]
    exact mul_le_mul hs hmg (abs_nonneg _) c0
  have p10 : 0 ≤ x1 * x0 := mul_nonneg h1 h0
  have t1 : |(st + cc) * xo ^ 2| ≤ 2 * c * xo ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg xo)]
    exact mul_le_mul_of_nonneg_right k1 (sq_nonneg _)
  have t2 : |(s * wg * len / 2 + gc) * x1 ^ 2| ≤ (c ^ 3 / 2 + c) * x1 ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x1)]
    exact mul_le_mul_of_nonneg_right k2 (sq_nonneg _)
  have t3 : |(s * wg * len⁻¹ / 2 + vc) * x0 ^ 2| ≤ (c ^ 3 / 2 + c) * x0 ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x0)]
    exact mul_le_mul_of_nonneg_right k3 (sq_nonneg _)
  have t4 : |s * mg * (x1 * x0)| ≤ c * c * (x1 * x0) := by
    rw [abs_mul, abs_of_nonneg p10]
    exact mul_le_mul_of_nonneg_right k4 p10
  rw [e]
  have a1 := abs_add_le ((st + cc) * xo ^ 2 + (s * wg * len / 2 + gc) * x1 ^ 2
    + (s * wg * len⁻¹ / 2 + vc) * x0 ^ 2) (s * mg * (x1 * x0))
  have a2 := abs_add_le ((st + cc) * xo ^ 2 + (s * wg * len / 2 + gc) * x1 ^ 2)
    ((s * wg * len⁻¹ / 2 + vc) * x0 ^ 2)
  have a3 := abs_add_le ((st + cc) * xo ^ 2) ((s * wg * len / 2 + gc) * x1 ^ 2)
  have q1 : 0 ≤ c * c * (x1 - x0) ^ 2 := by positivity
  have q2 : 0 ≤ c ^ 3 * x1 ^ 2 := by positivity
  have q3 : 0 ≤ c ^ 3 * x0 ^ 2 := by positivity
  have q4 : 0 ≤ c * x1 ^ 2 := by positivity
  have q5 : 0 ≤ c * x0 ^ 2 := by positivity
  have q6 : 0 ≤ c ^ 2 * xo ^ 2 := by positivity
  have q7 : 0 ≤ c ^ 3 * xo ^ 2 := by positivity
  nlinarith [t1, t2, t3, t4, a1, a2, a3]

def gradAmount (m : ℕ) (G : ℝ → Space → (Space →L[ℝ] Space)) (ι : ℤ × ℤ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (cnormSq (labelGrad m ι G p) * p.1)

def velAmount (m : ℕ) (v : ℝ → Space → Space) (ι : ℤ × ℤ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (cnormSq (labelVel m ι v p) / (p.1 ^ 2 + p.2 ^ 2) * p.1)

/-- The majorant `M (3 |∇u_ι|² r + R² |u_ι|²/(r² + z²) r)` with values in `[0, ∞]`. Here `u_ι` is
the mode `ι` of `(v, G)` at the point `p = (r, z)`, and the parameter `R2` stands for `R²`. -/
def chargeMajorant (M R2 : ℝ) (m : ℕ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (ι : ℤ × ℤ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal M * (3 * gradAmount m G ι p + ENNReal.ofReal R2 * velAmount m v ι p)

theorem aemeasurable_chargeMajorant {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) (M R2 : ℝ) (m : ℕ) (ι : ℤ × ℤ) :
    AEMeasurable (chargeMajorant M R2 m v G ι) (volume.restrict halfPlane) := by
  have hG : AEMeasurable (gradAmount m G ι) (volume.restrict halfPlane) :=
    ((Breakdown.Coercive.Internal.FieldModes.continuous_cnormSq.comp_aestronglyMeasurable
      (TailBand.aestronglyMeasurable_labelFields hv m ι).2.1).aemeasurable.mul
      measurable_fst.aemeasurable).ennreal_ofReal
  have hV : AEMeasurable (velAmount m v ι) (volume.restrict halfPlane) :=
    (((Breakdown.Coercive.Internal.FieldModes.continuous_cnormSq.comp_aestronglyMeasurable
      (TailBand.aestronglyMeasurable_labelFields hv m ι).1).aemeasurable.div
      ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).aemeasurable).mul
      measurable_fst.aemeasurable).ennreal_ofReal
  exact ((hG.const_mul 3).add (hV.const_mul _)).const_mul _

/-- For a perturbation and azimuthal order `m ≥ 1`, the sum over the modes `ι` of the integrals of
`chargeMajorant M R2 m v G ι` over the half plane is finite. -/
theorem tsum_chargeMajorant_lt_top {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) (M R2 : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∑' ι : ℤ × ℤ, ∫⁻ p in halfPlane, chargeMajorant M R2 m v G ι p < ⊤ := by
  have hG : ∀ ι, AEMeasurable (fun p => 3 * gradAmount m G ι p) (volume.restrict halfPlane) := fun ι =>
    (((Breakdown.Coercive.Internal.FieldModes.continuous_cnormSq.comp_aestronglyMeasurable
      (TailBand.aestronglyMeasurable_labelFields hv m ι).2.1).aemeasurable.mul
      measurable_fst.aemeasurable).ennreal_ofReal).const_mul 3
  have e : ∀ ι, ∫⁻ p in halfPlane, chargeMajorant M R2 m v G ι p
      = ENNReal.ofReal M * (3 * (∫⁻ p in halfPlane, gradAmount m G ι p)
        + ENNReal.ofReal R2 * ∫⁻ p in halfPlane, velAmount m v ι p) := by
    intro ι
    unfold chargeMajorant
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (hG ι),
      lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [tsum_congr e, ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (by simp) (Internal.FormNegative.gradient_sum_lt_top m hm hv),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Internal.FormNegative.velocity_inverse_sum_lt_top m hm hv)⟩)

end Internal.PiecesFinite

open Internal.PiecesFinite in
/-- For every cell tuple the quantities `cellNeg`, `offPos` and `offNeg` are finite. The hypotheses
are `1 ≤ D.azimuthOrder`, a valid mesh, `FormNegFinite D D.coercivity`, pieces with the coercivity
constant of `D`, and `EntryChargesRegular D R`. The proof bounds `cellNeg` by `formNeg` with
`Breakdown.CertCell.Assembly.Internal.PiecesFinite.cellNeg_le_formNeg`, and bounds the difference
between the density of a mode and its off-mode density by
`Breakdown.CertCell.Assembly.Internal.PiecesFinite.chargeMajorant`, whose integrals over the half
plane have a finite sum over the modes, so `offPos ≤ cellPos + majorant` and
`offNeg ≤ cellNeg + majorant`. -/
theorem cellPiecesFinite_of_azimuth {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (R : CellCalculusEntry D) (hm : 1 ≤ D.azimuthOrder) (hM : IsCellMesh D.mesh)
    (hN : FormNegFinite D D.coercivity) (hc : ∀ q ∈ D.cert.params, (D.pieces q).c = D.coercivity)
    (hreg : EntryChargesRegular D R) : CellPiecesFinite D R := by
  intro K q v G H g κ F Pg ht
  have hv := ht.perturbation
  have hB := hM.box_valid K
  have hae := rect_ae_le_halfPlane hB
  have hrect := CellCert.CellAnalysis.rect_meas (D.mesh.box K)
  -- Let `c` bound the charges on the rectangle of the cell (`hreg.bounded`). Put
  -- `Mc = 2 * c + c ^ 3 + c ^ 2` and `R2 = r₂ ^ 2 + z₂ ^ 2` for its box.
  obtain ⟨c, hcb⟩ := hreg.bounded K
  have hp0 : ((D.mesh.box K).r₁, (D.mesh.box K).z₁) ∈ (D.mesh.box K).rect :=
    ⟨⟨le_rfl, hB.r_order.2.le⟩, ⟨le_rfl, hB.z_order.2.le⟩⟩
  have c0 : 0 ≤ c := (abs_nonneg _).trans (hcb (0, 0) _ hp0).1
  obtain ⟨Mc, hMc⟩ : ∃ Mc : ℝ, Mc = 2 * c + c ^ 3 + c ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ Mc := by rw [hMc]; positivity
  obtain ⟨R2, hR2⟩ : ∃ R2 : ℝ, R2 = (D.mesh.box K).r₂ ^ 2 + (D.mesh.box K).z₂ ^ 2 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R2 := by rw [hR2]; positivity
  -- On the rectangle, `p.1` times the gap between a mode density and its off-mode density is at
  -- most the real form of `chargeMajorant` (`hpt`).
  have hpt : ∀ ι, ∀ p ∈ (D.mesh.box K).rect,
      |D.labelDensity q v G H ι p - TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q)
          D.cert.weightFn (D.charges (some K)) (R.entryCharges K ι) D.azimuthOrder ι v G H p| * p.1
        ≤ Mc * (3 * (cnormSq (labelGrad D.azimuthOrder ι G p) * p.1)
          + R2 * (cnormSq (labelVel D.azimuthOrder ι v p) / (p.1 ^ 2 + p.2 ^ 2) * p.1)) ∧
      0 ≤ p.1 := by
    intro ι p hp
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hcb ι p hp
    have hp1 : 0 ≤ p.1 := hB.r_order.1.trans hp.1.1
    have hp2 : 0 ≤ p.2 := hB.z_order.1.trans hp.2.1
    have eD : D.labelDensity q v G H ι p = TailBand.labelQuad (TailBand.modeCoef (D.pieces q) (D.cert.period q)
        (D.bounds q) D.cert.weightFn D.azimuthOrder ι p) D.azimuthOrder ι v G H p :=
      TailBand.modeTerm_eq_labelQuad _ _ _ _ _ _ _ _ _ _
    -- By `quad_gap_le` the gap is at most `Mc` times the sum of `cnormSq` of the curl of the
    -- gradient, of the gradient and of the velocity of the mode.
    have hg := quad_gap_le (TailBand.modeCoef (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn
        D.azimuthOrder ι p) (R.entryCharges K ι).stretchConst ((D.charges (some K)).curl ι p)
      ((D.charges (some K)).product ι p) ((D.charges (some K)).gradient ι p) ((D.charges (some K)).length ι p)
      ((R.entryCharges K ι).curlCharge p) ((R.entryCharges K ι).gradCharge p) ((R.entryCharges K ι).velCharge p) c
      (Real.sqrt (cnormSq (labelHess D.azimuthOrder ι H p)))
      (Real.sqrt (cnormSq (curlGradOfSecondDeriv (labelHess D.azimuthOrder ι H p))))
      (Real.sqrt (cnormSq (labelGrad D.azimuthOrder ι G p)))
      (Real.sqrt (cnormSq (curlOfGrad (labelGrad D.azimuthOrder ι G p))))
      (Real.sqrt (cnormSq (labelVel D.azimuthOrder ι v p)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) b4 b5 b6 b7 b1 b2 b3 b8 b9
    rw [Real.sq_sqrt (cnorm_nonneg _),
      Real.sq_sqrt (cnorm_nonneg _),
      Real.sq_sqrt (cnorm_nonneg _), ← hMc] at hg
    have q2 : cnormSq (curlOfGrad (labelGrad D.azimuthOrder ι G p)) ≤ 2 * cnormSq (labelGrad D.azimuthOrder ι G p) :=
      Coercive.Internal.FieldModes.cnormSq_curlOfGrad_le _
    have hvel := mul_fst_le_sq_add_sq_mul p (cnormSq (labelVel D.azimuthOrder ι v p)) _ _
      (cnorm_nonneg _) hp1 hp2 hp.1.2 hp.2.2
    rw [← hR2] at hvel
    refine ⟨?_, hp1⟩
    rw [eD]
    have hG0 := cnorm_nonneg (labelGrad D.azimuthOrder ι G p)
    have hV0 := cnorm_nonneg (labelVel D.azimuthOrder ι v p)
    have s1 := mul_le_mul_of_nonneg_right hg hp1
    have s2 : (cnormSq (curlOfGrad (labelGrad D.azimuthOrder ι G p)) + cnormSq (labelGrad D.azimuthOrder ι G p)
        + cnormSq (labelVel D.azimuthOrder ι v p)) * p.1
        ≤ 3 * (cnormSq (labelGrad D.azimuthOrder ι G p) * p.1)
          + R2 * (cnormSq (labelVel D.azimuthOrder ι v p) / (p.1 ^ 2 + p.2 ^ 2) * p.1) := by
      nlinarith [mul_le_mul_of_nonneg_right q2 hp1]
    have s3 := mul_le_mul_of_nonneg_left s2 hM0
    unfold TailBand.offModeDensity
    unfold TailBand.labelQuad at s1 ⊢
    calc _ ≤ _ := s1
      _ = Mc * ((cnormSq (curlOfGrad (labelGrad D.azimuthOrder ι G p)) + cnormSq (labelGrad D.azimuthOrder ι G p)
        + cnormSq (labelVel D.azimuthOrder ι v p)) * p.1) := by ring
      _ ≤ _ := s3
  -- So the negative and positive parts of the off-mode density times `p.1` are at most those of the
  -- mode density plus `chargeMajorant` (`hneg`, `hpos`).
  have hneg : ∀ ι, ∀ p ∈ (D.mesh.box K).rect,
      ENNReal.ofReal (-(TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn
          (D.charges (some K)) (R.entryCharges K ι) D.azimuthOrder ι v G H p * p.1))
        ≤ ENNReal.ofReal (-(D.labelDensity q v G H ι p * p.1)) + chargeMajorant Mc R2 D.azimuthOrder v G ι p := by
    intro ι p hp
    obtain ⟨h1, hp1⟩ := hpt ι p hp
    have hl := mul_le_mul_of_nonneg_right
      (le_abs_self (D.labelDensity q v G H ι p - TailBand.offModeDensity (D.pieces q) (D.cert.period q)
        (D.bounds q) D.cert.weightFn (D.charges (some K)) (R.entryCharges K ι) D.azimuthOrder ι v G H p)) hp1
    exact ofReal_le_ofReal_add_mul_of_le _ _ _ _ _ _ hM0 hR0 (mul_nonneg (cnorm_nonneg _) hp1)
      (mul_nonneg (div_nonneg (cnorm_nonneg _) (by positivity)) hp1)
      (by nlinarith [h1, hl])
  have hpos : ∀ ι, ∀ p ∈ (D.mesh.box K).rect,
      ENNReal.ofReal (TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn
          (D.charges (some K)) (R.entryCharges K ι) D.azimuthOrder ι v G H p * p.1)
        ≤ ENNReal.ofReal (D.labelDensity q v G H ι p * p.1) + chargeMajorant Mc R2 D.azimuthOrder v G ι p := by
    intro ι p hp
    obtain ⟨h1, hp1⟩ := hpt ι p hp
    have hl := mul_le_mul_of_nonneg_right
      (neg_abs_le (D.labelDensity q v G H ι p - TailBand.offModeDensity (D.pieces q) (D.cert.period q)
        (D.bounds q) D.cert.weightFn (D.charges (some K)) (R.entryCharges K ι) D.azimuthOrder ι v G H p)) hp1
    exact ofReal_le_ofReal_add_mul_of_le _ _ _ _ _ _ hM0 hR0 (mul_nonneg (cnorm_nonneg _) hp1)
      (mul_nonneg (div_nonneg (cnorm_nonneg _) (by positivity)) hp1)
      (by nlinarith [h1, hl])
  -- The integrals of `chargeMajorant` over the half plane have a finite sum over the modes (`hW`),
  -- since `1 ≤ D.azimuthOrder`.
  have hW := tsum_chargeMajorant_lt_top hv Mc R2 D.azimuthOrder hm
  have hWm := aemeasurable_chargeMajorant hv Mc R2 D.azimuthOrder
  refine ⟨?_, ?_, ?_⟩
  -- First part, `cellNeg` is finite: it is at most the same quantity on the half plane
  -- (`cellNeg_le_formNeg`), which is finite by the hypothesis `hN`.
  · refine (cellNeg_le_formNeg D hM K q v G H).trans_lt ?_
    rw [← formNeg_withCoercivity D q (hc q ht.param)]
    exact hN q ht.param v G H g hv
  -- Second part, `offPos` is finite: by `hpos` it is at most the mode sum of `cellPos`, finite for
  -- a cell tuple, plus the sum of `hW`.
  · have hP := ht.pos_finite
    unfold cellPos at hP
    unfold offPos
    calc _ ≤ ∑' ι : ℤ × ℤ, ((∫⁻ p in (D.mesh.box K).rect, ENNReal.ofReal (D.labelDensity q v G H ι p * p.1))
          + ∫⁻ p in halfPlane, chargeMajorant Mc R2 D.azimuthOrder v G ι p) :=
          tsum_le_tsum fun ι => by
            split_ifs
            · exact zero_le
            · exact setLIntegral_le_add hrect hae (hWm ι) (hpos ι)
      _ = _ := tsum_add
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt le_self_add hP, hW⟩
  -- Third part, `offNeg` is finite: the same with `hneg` and the mode sum of `cellNeg`.
  · have hNf : cellNeg D K q v G H < ⊤ := by
      refine (cellNeg_le_formNeg D hM K q v G H).trans_lt ?_
      rw [← formNeg_withCoercivity D q (hc q ht.param)]
      exact hN q ht.param v G H g hv
    unfold cellNeg at hNf
    unfold offNeg
    calc _ ≤ ∑' ι : ℤ × ℤ, ((∫⁻ p in (D.mesh.box K).rect, ENNReal.ofReal (-(D.labelDensity q v G H ι p * p.1)))
          + ∫⁻ p in halfPlane, chargeMajorant Mc R2 D.azimuthOrder v G ι p) :=
          tsum_le_tsum fun ι => by
            split_ifs
            · exact zero_le
            · exact setLIntegral_le_add hrect hae (hWm ι) (hneg ι)
      _ = _ := tsum_add
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt le_self_add hNf, hW⟩

/-- The negative part of a cell form and both parts of its off-mode sum are finite. This is
`Breakdown.CertCell.Assembly.CellPiecesFiniteHolds`: for regular data with a valid mesh,
`FormNegFinite`, pieces with the coercivity constant of the data and regular entry charges,
`cellNeg`, `offPos` and `offNeg` are finite for every cell tuple. The proof is
`Breakdown.CertCell.Assembly.cellPiecesFinite_of_azimuth`, with `1 ≤ D.azimuthOrder` taken from
`AssemblyRegular D R`, and it does not use the hypotheses `CellCalculusConditions` and
`CoefficientLowerBounds` of the proposition. -/
theorem cellPiecesFiniteHolds : CellPiecesFiniteHolds :=
  fun D R hA _ hM _ _ hN hc hreg => cellPiecesFinite_of_azimuth D R hA.field.azimuth_pos hM hN hc hreg

end Assembly

end CertCell

end Breakdown
