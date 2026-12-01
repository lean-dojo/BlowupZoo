/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.AngularFrame
public import NavierStokes.Unforced.FracCell.PlaneDeleted
public import NavierStokes.Unforced.FracCell.CentreIdentityParts
public import NavierStokes.Unforced.FracCell.StAngularHeightMode

/-!
# The angular derivative of the axial column of the gradient, mode by mode

## Motivation

`NavierStokes.Unforced.FracCell.StrainFaceHeightTurn` treats moments of the strain on the faces
of a cell. It needs the angular modes of the mixed second derivative in the directions `e_z`
and `e_θ`, written through the modes of the gradient. This module proves that formula. It
serves the analogue with fractional dissipation, and the cell layer of the unforced chain uses
one of its lemmas (question `unforced`).

## The idea

Let `(v, G, H)` be a field of second order, `n` a mode index and `k = n m`. At almost every
`(r, z)` with `r > 0` the statement is
`r · modeThird H 0 1 2 = i k · gradMode G 0 2 - gradMode G 1 2`,
`r · modeThird H 1 1 2 = i k · gradMode G 1 2 + gradMode G 0 2`,
`r · modeThird H 2 1 2 = i k · gradMode G 2 2`.
Here `modeThird H a 1 2` is the mode of `⟨H(e_z, e_θ), e_a⟩`, and `gradMode G a 2` is the mode
of `⟨G e_z, e_a⟩`. The pointwise lemma of `NavierStokes.Unforced.FracCell.AngularFrame` gives
the formula for `⟨H(e_θ, e_z), e_a⟩`, the derivative of the axial column `G e_z` along the
circle: the factor `i k` and the turning of the frame. The weak second derivative of a field of
second order is symmetric almost everywhere, so the two slots of `H` can be exchanged in the
modes. This gives the statement.

## Main results

* **all** `Breakdown.CellCert.CellFormula.angularHeightMode_of_circle`: if `CircleWeakStatement`
  holds, then `AngularHeightModeStatement` holds: the three identities above, for every field
  of second order, every `n`, and almost every `(r, z)` with `r > 0`.
* **all** `Breakdown.CellCert.CellFormula.Internal.AngularHeightMode.turn_second`: under the
  same hypothesis, for all `a`, `b` and almost every `(r, z)` with `r > 0`,
  `angularGradMode m n H a b = ∑_{a', b'} angularComb k a b a' b' · gradMode m n G a' b'`.
* **all** `Breakdown.CellCert.CellFormula.Internal.AngularHeightMode.mode_swap`: for a field of
  second order, at almost every `(r, z)` with `r > 0`,
  `modeThird m n H a b c = modeThird m n H a c b` for all `a`, `b`, `c`.
* **general lemma** `Breakdown.CellCert.CellFormula.Internal.AngularHeightMode.third_swap`: if the
  bilinear map `Hy` is symmetric on the Cartesian basis, then
  `frameThird θ Hy a b c = frameThird θ Hy a c b`.

## Relations

The statement `Breakdown.CellCert.CellFormula.AngularHeightModeStatement` is in
`NavierStokes.Unforced.FracCell.StAngularHeightMode`. The proof uses
`Breakdown.CellCert.CellEnergy.Internal.AngularFrame.point`, the symmetry of the weak second
derivative (`Breakdown.CellCert.CentreIdentityParts.second_symm_field`), and the passage from
almost every point of `ℝ³` to almost every circle
(`Breakdown.CellCert.CellFormula.Internal.PlaneDeleted.cyl_ae`). The result is used by
`NavierStokes.Unforced.FracCell.StrainFaceHeightTurn`; `third_swap` is used by
`NavierStokes.Unforced.CertCell.LocalFaceHeight`.

The module uses the shared lemmas
`Breakdown.CoerciveWeak.Internal.SecondDerivSymm.bilinear_symm_of_basis` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveSecondDerivSymm`.

## What stays open

`Breakdown.CellCert.CellEnergy.CircleWeakStatement` is a hypothesis here. It is proved in
`NavierStokes.Unforced.FracCell.CircleWeak` (`Breakdown.CellCert.CellEnergy.circleWeak`).
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis CellEnergy

namespace Internal.AngularHeightMode

open CellEnergy.Internal.AngularFrame

theorem turn_second (hC : CircleWeakStatement) {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hF : IsSecondOrderField m v G H) (n : ℤ) (a b : Fin 3) :
    ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 →
      angularGradMode m n H a b p =
        ∑ a' : Fin 3, ∑ b' : Fin 3, angularComb (azimuth m n) a b a' b' * gradMode m n G a' b' p := by
  have locG : ∀ i, LocallyIntegrable (fun y => G y (unitVector i)) volume := fun i =>
    locInt_vec (hF.measurable_gradient.apply_continuousLinearMap (unitVector i)) hF.gradient_two fun y => SteadyCert.G_sq_le (G y) i
  have locH : ∀ j i, LocallyIntegrable (fun y => H y (unitVector j) (unitVector i)) volume := fun j i =>
    locInt_vec (meas_H hF.measurable_second j i) hF.second_two fun y => H_sq_le (H y) j i
  have locf : ∀ i l, LocallyIntegrable (fun y => inner ℝ (G y (unitVector i)) (unitVector l)) volume :=
    fun i l => locInt_sq ((hF.measurable_gradient.apply_continuousLinearMap (unitVector i)).inner aestronglyMeasurable_const)
      hF.gradient_two fun y => (inner_sq_le _ l).trans (SteadyCert.G_sq_le (G y) i)
  have locs : ∀ j i l, LocallyIntegrable (fun y => inner ℝ (H y (unitVector j) (unitVector i)) (unitVector l))
      volume := fun j i l => locInt_sq ((meas_H hF.measurable_second j i).inner aestronglyMeasurable_const)
      hF.second_two fun y => (inner_sq_le _ l).trans (H_sq_le (H y) j i)
  have locg : ∀ i l, LocallyIntegrable (fun y => gv (H y) i l) volume := by
    intro i l
    unfold gv
    refine locallyIntegrable_finsetSum Finset.univ fun j _ => ?_
    exact locallyIntegrable_iff.2 fun K hK => ((locs j i l).integrableOn_isCompact hK).smul_const _
  have hweak : ∀ i l, ∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) * inner ℝ (G y (unitVector i)) (unitVector l) =
        -∫ y, φ y * inner ℝ (gv (H y) i l) (unitVector j) := by
    intro i l φ hφ j
    have hw := hF.weak_second φ hφ i j
    have hcont : Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsupp : HasCompactSupport (fun y => fderiv ℝ φ y (unitVector j)) :=
      (hφ.2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℝ => L (unitVector j)) (by simp)
    have hi1 := (locG i).integrable_smul_left_of_hasCompactSupport hcont hsupp
    have hi2 := (locH j i).integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2
    set L : Space →L[ℝ] ℝ := innerSL ℝ (unitVector l)
    calc ∫ y, fderiv ℝ φ y (unitVector j) * inner ℝ (G y (unitVector i)) (unitVector l)
        = ∫ y, L (fderiv ℝ φ y (unitVector j) • G y (unitVector i)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp [L, innerSL_apply_apply, real_inner_comm]
      _ = L (∫ y, fderiv ℝ φ y (unitVector j) • G y (unitVector i)) := L.integral_comp_comm hi1
      _ = -L (∫ y, φ y • H y (unitVector j) (unitVector i)) := by rw [hw, map_neg]
      _ = -∫ y, L (φ y • H y (unitVector j) (unitVector i)) := by rw [L.integral_comp_comm hi2]
      _ = -∫ y, φ y * inner ℝ (gv (H y) i l) (unitVector j) := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp only [gv_inner]
          simp [L, innerSL_apply_apply, real_inner_comm]
  have hKer := fun i l => hC (fun y => inner ℝ (G y (unitVector i)) (unitVector l)) (fun y => gv (H y) i l)
    (locf i l) (locg i l) (hweak i l)
  have hk : azimuth m n = ((n * m : ℤ) : ℝ) := by
    simp [azimuth]
  have hint := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun l => (hKer i l).1
  have hid := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun l =>
    (hKer i l).2 (wgt (azimuth m n) a b i l) (wgt_smooth _ a b i l) (hk ▸ wgt_periodic _ a b i l)
  filter_upwards [hint, hid] with p h1 h2 hr
  obtain ⟨r, z⟩ := p
  exact point m n G H a b r z (fun i l => (h1 i l hr).1) (fun i l => (h1 i l hr).2)
    (fun i l => h2 i l hr)

/-- If the bilinear map `Hy` is symmetric on the Cartesian basis, then
`frameThird θ Hy a b c = frameThird θ Hy a c b`. -/
theorem third_swap (θ : ℝ) (Hy : Space →L[ℝ] Space →L[ℝ] Space)
    (hs : ∀ i j : Fin 3, Hy (unitVector i) (unitVector j) = Hy (unitVector j) (unitVector i)) (a b c : Fin 3) :
    frameThird θ Hy a b c = frameThird θ Hy a c b := by
  unfold frameThird
  rw [CoerciveWeak.Internal.SecondDerivSymm.bilinear_symm_of_basis hs]

theorem mode_swap {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hF : IsSecondOrderField m v G H) (n : ℤ) :
    ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 → ∀ a b c : Fin 3, modeThird m n H a b c p = modeThird m n H a c b p := by
  filter_upwards [Internal.PlaneDeleted.cyl_ae (CentreIdentityParts.second_symm_field hF)] with p hp hpos a b c
  have hθ := hp hpos
  have e := Internal.PlaneDeleted.mode_congr m n 1
    (Φ := fun θ => (frameThird θ (H (cylPoint p.1 θ p.2)) a b c : ℂ))
    (Ψ := fun θ => (frameThird θ (H (cylPoint p.1 θ p.2)) a c b : ℂ)) ?_ ?_ ?_
  · rw [one_mul] at e
    exact e
  · intro θ
    simp only [CellAnalysis.cyl_period, frameThird, frameUnit, CellAnalysis.radial_per,
      CellAnalysis.ang_per]
  · intro θ
    simp only [CellAnalysis.cyl_period, frameThird, frameUnit, CellAnalysis.radial_per,
      CellAnalysis.ang_per]
  · filter_upwards [hθ] with θ h
    rw [one_mul, third_swap θ _ h]

end Internal.AngularHeightMode

open Internal.AngularHeightMode in
theorem angularHeightMode_of_circle (hC : CircleWeakStatement) : AngularHeightModeStatement := by
  intro m v G H hF n
  filter_upwards [turn_second hC hF n 0 2, turn_second hC hF n 1 2, turn_second hC hF n 2 2, mode_swap hF n]
    with p h0 h1 h2 hsw hr
  have e0 := h0 hr
  have e1 := h1 hr
  have e2 := h2 hr
  simp [angularGradMode, Fin.sum_univ_three, angularComb, frameTurn] at e0 e1 e2
  rw [hsw hr 0 1 2, hsw hr 1 1 2, hsw hr 2 1 2]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination e0
  · linear_combination e1
  · linear_combination e2

end Breakdown.CellCert.CellFormula
