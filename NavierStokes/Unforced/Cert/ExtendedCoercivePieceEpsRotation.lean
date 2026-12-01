/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsSumSecondPartials
public import NavierStokes.Unforced.Cert.CoerciveField
public import NavierStokes.Unforced.Cert.CoerciveCurlEnergy
public import NavierStokes.Unforced.Cert.CoerciveStretch

/-!
# The rotation term of the vorticity estimate

In the frame rotating with the rate `a` of a vorticity piece, the vorticity equation has the term
`a ω^⊥` with `ω^⊥ = (-ω₂, ω₁, 0)`. From two node propositions,
`Breakdown.CoerciveWeak.Internal.ExtendedPieceEps.RotationPart.rotation_bound_of` bounds its pairing
with the vorticity modes of the piece: at almost every `(σ, y)`, minus the sum is at most
`wt(y) |a|` times their squared norm. It assumes admissible piece weights and a smooth perturbation,
and it does not use the model profile. `NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps` uses it
as one of its five rest terms.

## Motivation

In the frame that rotates with the rate `a` of a vorticity piece, the vorticity equation has
the term `a ω^⊥`, where `ω^⊥ = (-ω₂, ω₁, 0)`. Its pairing with the vorticity modes is one of
the five rest terms of the vorticity estimate. This module bounds it. It serves the
vorticity estimate in the coercive estimate of an extended certificate (question
`unforced`).

## The idea

Rotation about the axis commutes with the map `ω ↦ ω^⊥`, so the mode `ι` of `a ω^⊥` is
`a (ω_ι)^⊥`, without mixing of modes. The pairing of a vector `x` with `a x^⊥`, multiplied by
`i c`, has real part at most `|c| |a| |x|²`. Summing over the modes of the piece with the
weight of the piece gives the bound by the weight times `|a|` times the squared norm of the
vorticity modes of the piece. The sum converges at almost every point because the squared
vorticity amplitudes are summable there.

## Main results

* **all** `Breakdown.CoerciveWeak.Internal.ExtendedPieceEps.RotationPart.rotation_bound_of`:
  for admissible piece weights, a smooth perturbation `v` and a vorticity piece `β` with
  weight `wt` and rate `a`, for almost every `(σ, y)` the pairing terms of the rotation part
  are summable over the modes, and minus their sum is at most `wt(y) |a|` times the squared
  norm of the vorticity modes of the piece. It assumes `ModeSquareSumHolds` and
  `SmoothPerturbationIsPerturbationHolds`.
* **all** `Breakdown.CoerciveWeak.Internal.ExtendedPieceEps.RotationPart.modeVel_rotationPart`:
  the mode `ι` of `a ω^⊥` has the components `-a ω_ι,₂`, `a ω_ι,₁` and `0`.
* **all** `Breakdown.CoerciveWeak.Internal.ExtendedPieceEps.RotationPart.curlMode_eq_modeVel`:
  for a field that is continuously differentiable in `(σ, y)`, the curl of the modes of its
  gradient is the mode of its curl.
* **definition** `Breakdown.CoerciveWeak.Internal.ExtendedPieceEps.rotationPartWith`,
  `Breakdown.CoerciveWeak.Internal.ExtendedPieceEps.perpVec` and `Breakdown.vortField` (in
  `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`): the field `a ω^⊥`, the map `x ↦ x^⊥` and
  the vorticity of a field.
* **definition** `Breakdown.CoerciveWeak.Internal.ExtendedPieceEps.modePart`: the pairing term
  of the mode `ι`: the real part of `i` times the signed weight times the product of the
  vorticity mode of `v` with the mode of a field `Z`.

And 10 further lemmas on coordinates of rotations.

## Relations

The module uses `NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsSumSecondPartials`,
`NavierStokes.Unforced.Cert.CoerciveField`, `NavierStokes.Unforced.Cert.CoerciveCurlEnergy`
and `NavierStokes.Unforced.Cert.CoerciveStretch`. Its definitions and its bound are used by
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps`, where the rotation term is one of five.

The module uses the shared lemma `Breakdown.rotation_term_le` of
`NavierStokes.Unforced.Cert.CoerciveStatementLemmas`.

## What stays open

Nothing beyond the hypotheses: the bound does not use the model profile, only the weights
and the smooth perturbation.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace Internal.ExtendedPieceEps

open Coercive Coercive.Internal.SmoothPieceEpsCore Coercive.Internal.PieceAbsorb

def perpVec (x : Space) : Space := -(x 1) • unitVector 0 + x 0 • unitVector 1

def rotationPartWith (a : ℝ) (v : ℝ → Space → Space) : ℝ → Space → Space := fun s x =>
  a • perpVec (vortField v s x)

/-- The pairing term of the mode `ι`: the real part of `i` times the signed weight times the product
of the vorticity mode of `v` with the mode of a field `Z`. -/
def modePart (T : Set (ℤ × ℤ)) (wt : Space → ℝ) (v Z : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  (Complex.I * ((PieceWeights.sgn T ι * wt y : ℝ) : ℂ) * cdot (curlOfGrad (modeGrad ι (gradField v) σ y))
    (modeVel ι Z σ y)).re

namespace RotationPart

/-- For a field that is continuously differentiable in `(σ, y)`, the curl of the modes of its
gradient is the mode of its curl. -/
theorem curlMode_eq_modeVel {F : ℝ → Space → Space} (hF : ContDiff ℝ 1 (fun z : ℝ × Space => F z.1 z.2))
    (ι : ℤ × ℤ) (σ : ℝ) (y : Space) :
    curlOfGrad (modeGrad ι (gradField F) σ y) = modeVel ι (vortField F) σ y := by
  have hc : Continuous (fun p : ℝ × ℝ => gradField F (σ + p.1) (axialRot p.2 y)) :=
    (continuous_slice_fderiv hF).comp ((continuous_const.add continuous_fst).prodMk
      (continuous_axialRot_of continuous_snd continuous_const))
  exact Coercive.Internal.CurlEnergy.curlOfGrad_modeGrad_eq (z := (σ, y)) ι
    (Coercive.Internal.ModeRotation.integrable_box_of_continuous hc)

theorem perp_coord0 (u : Space) : perpVec u 0 = -u 1 := by simp [perpVec, unitVector]

theorem perp_coord1 (u : Space) : perpVec u 1 = u 0 := by simp [perpVec, unitVector]

theorem perp_coord2 (u : Space) : perpVec u 2 = 0 := by simp [perpVec, unitVector]

theorem rot_perp (ψ : ℝ) (a : ℝ) (w : Space) :
    axialRot ψ (a • perpVec w) 0 = (-a) * axialRot ψ w 1 ∧ axialRot ψ (a • perpVec w) 1 = a * axialRot ψ w 0 ∧
      axialRot ψ (a • perpVec w) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rot_coord0, rot_coord1]
    simp only [PiLp.smul_apply, smul_eq_mul, perp_coord0, perp_coord1]
    ring
  · rw [rot_coord1, rot_coord0]
    simp only [PiLp.smul_apply, smul_eq_mul, perp_coord0, perp_coord1]
    ring
  · rw [rot_coord2]
    simp only [PiLp.smul_apply, smul_eq_mul, perp_coord2, mul_zero]

/-- The mode `ι` of `a ω^⊥`, with `ω` the vorticity of `v` and `ω^⊥ = (-ω₂, ω₁, 0)`, has the
components `-a ω_ι,₂`, `a ω_ι,₁` and `0`. Here `ω_ι` is the mode `ι` of `ω`, and `a ω^⊥` is
`rotationPartWith a v`. -/
theorem modeVel_rotationPart (a : ℝ) (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) :
    modeVel ι (rotationPartWith a v) σ y 0 = ((-a : ℝ) : ℂ) * modeVel ι (vortField v) σ y 1 ∧
      modeVel ι (rotationPartWith a v) σ y 1 = (a : ℂ) * modeVel ι (vortField v) σ y 0 ∧
      modeVel ι (rotationPartWith a v) σ y 2 = 0 := by
  unfold modeVel rotationPartWith
  refine ⟨modeAverage_congr_mul ι _ _ 0 1 (-a) fun τ φ => (rot_perp _ _ _).1,
    modeAverage_congr_mul ι _ _ 1 0 a fun τ φ => (rot_perp _ _ _).2.1, ?_⟩
  have := modeAverage_congr_mul ι (fun τ φ i => axialRot (-φ) (a • perpVec (vortField v (σ + τ) (axialRot φ y))) i)
    (fun τ φ i => axialRot (-φ) (vortField v (σ + τ) (axialRot φ y)) i) 2 2 0 fun τ φ => by
      rw [(rot_perp _ _ _).2.2, zero_mul]
  rw [this, Complex.ofReal_zero, zero_mul]


/-- If `ModeSquareSumHolds` and `SmoothPerturbationIsPerturbationHolds` hold, the rotation part of a
vorticity piece is bounded at almost every `(σ, y)`. For admissible piece weights, a smooth
perturbation `v` and a vorticity piece `β` with weight `wt` and rate `a`, the pairing terms
`modePart` of the rotation part `rotationPartWith a v` are summable over the modes. Minus their sum
is at most `wt(y) |a|` times the squared norm of the vorticity modes of the piece. -/
theorem rotation_bound_of {C : Type} {nE nM : ℕ} {m : PieceWeights C nE nM} {P : ℝ} {h : HarmonicBounds}
    {w : Space → ℝ} {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {w₀ epsSup epsGradSup ratio : ℝ} {v : ℝ → Space → Space}
    (hPars : ModeSquareSumHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio) (hv : IsSmoothPerturbation P v) (β : Fin nE) :
    ∀ᵐ z ∂slabMeasure,
      Summable (fun ι => modePart (m.epsP β).modes (m.epsP β).wt v (rotationPartWith (m.epsP β).frame v) ι z.1 z.2) ∧
      -(∑' ι, modePart (m.epsP β).modes (m.epsP β).wt v (rotationPartWith (m.epsP β).frame v) ι z.1 z.2)
        ≤ (m.epsP β).wt z.2 * |(m.epsP β).frame|
            * pieceNorm (m.epsP β).modes (fun κ => vortAmp (gradField v) κ z.1 z.2) ^ 2 := by
  have hp := hSP P v hv
  have hG := hp.measurable_gradient
  have hv1 : ContDiff ℝ 1 (fun z : ℝ × Space => v z.1 z.2) := contDiff_infty.mp hv.smooth 1
  have hAm : AEMeasurable (fun z : ℝ × Space =>
      ∑' ι : ℤ × ℤ, ENNReal.ofReal (vortAmp (gradField v) ι z.1 z.2 ^ 2)) slabMeasure :=
    Coercive.Internal.PieceAbsorb.aem_slab
      (AEMeasurable.tsum fun ι => ((Coercive.aem_vortAmp hG ι).pow_const 2).ennreal_ofReal)
  have hfin : ∫⁻ z, ∑' ι : ℤ × ℤ, ENNReal.ofReal (vortAmp (gradField v) ι z.1 z.2 ^ 2) ∂slabMeasure < ⊤ := by
    refine lt_of_le_of_lt (lintegral_prod_le _) (lt_of_le_of_lt
      (lintegral_mono fun σ => lintegral_mono fun y => ?_)
      (Internal.SmoothPieceEps.amplitudeSeries_finite hPars hSP P v hv))
    exact le_trans (le_trans le_self_add le_self_add) le_self_add
  filter_upwards [ae_lt_top' hAm hfin.ne] with z hz
  have hwt0 : 0 ≤ (m.epsP β).wt z.2 := hm.eps_wt_nonneg β z.2
  have hq0 : ∀ ι, 0 ≤ vortAmp (gradField v) ι z.1 z.2 ^ 2 := fun ι => sq_nonneg _
  have hq : Summable (fun ι => vortAmp (gradField v) ι z.1 z.2 ^ 2) := by
    have := ENNReal.summable_toReal hz.ne
    simpa only [ENNReal.toReal_ofReal (hq0 _)] using this
  have hi0 : ∀ ι, 0 ≤ ModeWeights.ind (PieceWeights.inPiece (m.epsP β).modes ι) := fun ι => by
    unfold ModeWeights.ind; split_ifs <;> norm_num
  have hi1 : ∀ ι, ModeWeights.ind (PieceWeights.inPiece (m.epsP β).modes ι) ≤ 1 := fun ι => by
    unfold ModeWeights.ind; split_ifs <;> norm_num
  have hiq : Summable (fun ι => ModeWeights.ind (PieceWeights.inPiece (m.epsP β).modes ι)
      * vortAmp (gradField v) ι z.1 z.2 ^ 2) :=
    hq.of_nonneg_of_le (fun ι => mul_nonneg (hi0 ι) (hq0 ι))
      (fun ι => mul_le_of_le_one_left (hq0 ι) (hi1 ι))
  have hsum := hiq.mul_left ((m.epsP β).wt z.2 * |(m.epsP β).frame|)
  have hbd : ∀ ι, |modePart (m.epsP β).modes (m.epsP β).wt v (rotationPartWith (m.epsP β).frame v) ι z.1 z.2|
      ≤ (m.epsP β).wt z.2 * |(m.epsP β).frame| * (ModeWeights.ind (PieceWeights.inPiece (m.epsP β).modes ι)
        * vortAmp (gradField v) ι z.1 z.2 ^ 2) := by
    intro ι
    have eq : cnormSq (modeVel ι (vortField v) z.1 z.2) = vortAmp (gradField v) ι z.1 z.2 ^ 2 := by
      rw [← curlMode_eq_modeVel hv1]
      unfold vortAmp
      rw [Real.sq_sqrt (cnorm_nonneg _)]
    obtain ⟨h0, h1, h2⟩ := modeVel_rotationPart (m.epsP β).frame v ι z.1 z.2
    unfold modePart
    rw [curlMode_eq_modeVel hv1]
    refine le_trans (rotation_term_le _ _ _ _ h0 h1 h2) (le_of_eq ?_)
    rw [abs_mul, abs_sgn_eq_ind, abs_of_nonneg hwt0, eq]
    ring
  have hrs : Summable (fun ι =>
      modePart (m.epsP β).modes (m.epsP β).wt v (rotationPartWith (m.epsP β).frame v) ι z.1 z.2) :=
    (hsum.of_nonneg_of_le (fun ι => abs_nonneg _) hbd).of_abs
  refine ⟨hrs, ?_⟩
  have hn := norm_tsum_le_tsum_norm hrs.norm
  simp only [Real.norm_eq_abs] at hn
  have ht := hrs.abs.tsum_le_tsum hbd hsum
  rw [tsum_mul_left] at ht
  have hpn : pieceNorm (m.epsP β).modes (fun κ => vortAmp (gradField v) κ z.1 z.2) ^ 2
      = ∑' ι, ModeWeights.ind (PieceWeights.inPiece (m.epsP β).modes ι) * vortAmp (gradField v) ι z.1 z.2 ^ 2 := by
    unfold pieceNorm
    exact Real.sq_sqrt (tsum_nonneg fun ι => mul_nonneg (hi0 ι) (hq0 ι))
  rw [hpn]
  linarith [neg_le_abs (∑' ι, modePart (m.epsP β).modes (m.epsP β).wt v (rotationPartWith (m.epsP β).frame v) ι z.1 z.2)]

end RotationPart

end Internal.ExtendedPieceEps

end CoerciveWeak

end Breakdown
