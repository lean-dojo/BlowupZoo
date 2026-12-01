/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpYChargeSt
public import NavierStokes.Unforced.FracCell.AngularMode
public import NavierStokes.Unforced.FracCell.CircleWeak
public import NavierStokes.Unforced.FracCell.StrainFaceFaceTraceFree
public import NavierStokes.Unforced.FracCell.EnergyHeightProj

/-!
# The remainders of the gradient modes are trace free; unresolved modes obey the angular relation

## Motivation

The pointwise clauses of the cell scalars speak about arrays `s` with trace zero, and, for the
modes that a cell does not resolve, about pairs `(s, v)` tied by an angular relation. To apply
them to the remainders of the modes of a perturbation, these two properties must hold at
almost every point of the rectangle. This module proves them. It serves the analogue with
fractional dissipation, in the bound of one cell (question `unforced`).

## The idea

A field of second order is divergence free, so the trace of its gradient in the moving frame
vanishes almost everywhere, and with it the trace of every gradient mode at almost every point
of the rectangle. The low part of a resolved mode is the projection on polynomials; in the
orthonormal basis of the rectangle its coefficients are those of the mode, so the trace of the
low part has the coefficients of the trace of the mode, which are zero. Hence the remainder is
trace free almost everywhere. For a mode that the cell does not resolve the remainder is the
mode itself, and the relation `turnVec(n m)(vₙ) = r · Gₙ(·, θ)` is the angular mode identity:
the derivative of the velocity along the circle, in the moving frame, in terms of its Fourier
coefficients.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.sharpField`: the proposition `SharpFieldStatement`.
  For `1 < α < 5/4`, form data, cell data of a cell with an axisymmetric weight and an
  admissible field: for every `n`, `sharpGrad n p` has trace zero at almost every point `p` of
  the rectangle; for every unresolved `n`, at almost every point,
  `turnVec (azimuth c.order n) (modeVec n) = r · gradMode n (·, 1)`.

The module has 2 private lemmas: the trace of the low part, and `r > 0` almost everywhere on
the rectangle.

## Relations

`Breakdown.CellCert.CellAnalysis.SharpFieldStatement` is defined in
`NavierStokes.Unforced.FracCell.SharpYChargeSt`. The proof uses the angular mode identity of
`NavierStokes.Unforced.FracCell.AngularMode` with the weak derivative on circles of
`NavierStokes.Unforced.FracCell.CircleWeak`, the trace of the gradient modes from
`NavierStokes.Unforced.FracCell.StrainFaceFaceTraceFree` and the expansion of the projection
from `NavierStokes.Unforced.FracCell.EnergyHeightProj`.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` passes the result to
`Breakdown.CellCert.CellAnalysis.sharpYCharge_of_leaves`.

## What stays open

Nothing: the proposition is proved as stated, for every admissible field.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly SharpParts

private theorem low_trace {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H)
    (K : CellBox) (hK : IsCellBox K) (B : CellBases) (hB : IsCellBases K B) (n : ℤ) (Q : ℕ) (p : ℝ × ℝ) :
    ∑ a : Fin 3, K.lowStrainAt m n Q G p a a = 0 := by
  have hw : ∀ a b : Fin 3, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * gradMode m n G a b p) K.rect :=
    fun a b => LowEntry.Internal.gradMode_int K hK m n hs.measurable_gradient hs.gradient_two a b
  have hF : ∀ a : Fin 3, ∀ t s : ℝ → ℝ, Continuous t → Continuous s →
      IntegrableOn (fun p => ((K.lineWeight p.1 * t p.1 * s p.2 : ℝ) : ℂ) * gradMode m n G a a p) K.rect := by
    intro a t s ht hs'
    have hc : Continuous (fun p : ℝ × ℝ => ((t p.1 * s p.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((ht.comp continuous_fst).mul (hs'.comp continuous_snd))
    have h := (hw a a).continuousOn_mul hc.continuousOn (rect_compact K)
    refine h.congr_fun (fun p _ => ?_) (rect_meas K)
    push_cast
    ring
  have hsum := CellFormula.Internal.StrainFaceFaceTraceFree.grad_sum K hK hs n
  have hc : ∀ j l : ℕ, ∑ a : Fin 3, B.coef K (gradMode m n G a a) j l = 0 := by
    intro j l
    have hb : Continuous (fun p : ℝ × ℝ => ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (((radialPoly_continuous B j).comp continuous_fst).mul
        ((heightPoly_continuous B l).comp continuous_snd))
    have hI : ∀ a : Fin 3, Integrable (fun p => (K.lineWeight p.1 : ℂ) * gradMode m n G a a p *
        ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) (volume.restrict K.rect) :=
      fun a => (hw a a).mul_continuousOn hb.continuousOn (rect_compact K)
    simp only [CellBases.coef]
    rw [← integral_finsetSum _ (fun a _ => hI a)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hsum] with q hq
    rw [← Finset.sum_mul, ← Finset.mul_sum, hq]
    simp
  simp only [CellBox.lowStrainAt, CellBox.lowStrain]
  rw [Finset.sum_congr rfl (fun a _ => congrFun (CellEnergy.HeightProj.proj_eq_basis K B hB Q _ (hF a)) p)]
  calc ∑ a : Fin 3, ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1),
        B.coef K (gradMode m n G a a) j l * ((CellEnergy.basisFn B j l p : ℝ) : ℂ)
      = ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1),
          (∑ a : Fin 3, B.coef K (gradMode m n G a a) j l) * ((CellEnergy.basisFn B j l p : ℝ) : ℂ) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
    _ = 0 := by simp [hc]

theorem sharpField : SharpFieldStatement := by
  intro α _ _ k N c _ K S B Cl slots R hD _ x hx
  refine ⟨fun n => ?_, fun n _ => ?_⟩
  · filter_upwards [CellFormula.Internal.StrainFaceFaceTraceFree.grad_sum K hD.box hx.1 n] with p hp
    unfold IsTraceFree
    simp only [sharpGrad, Finset.sum_sub_distrib, hp, zero_sub, neg_eq_zero]
    unfold lowGrad
    split_ifs
    · exact low_trace hx.1 K hD.box B hD.bases n S.degHigh p
    · simp
  · filter_upwards [ae_restrict_of_ae (CellFormula.angularMode CellEnergy.circleWeak c.order x.1 x.2.1 x.2.2.1 hx.1 n),
      ae_rect_pos K hD.box] with p hp hpos
    obtain ⟨h1, h2, h3⟩ := hp hpos
    funext a
    fin_cases a <;> simp [turnVec, h1, h2, h3]

end Breakdown.CellCert.CellAnalysis
