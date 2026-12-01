/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestTorus
public import NavierStokes.Unforced.CertCell.AssemblyTrueRegularParts
public import NavierStokes.Unforced.Cert.CoerciveSmoothMuDecay
import PDE.Analysis.Complex.NormSq

/-!
# Pointwise bound for the couplings of a row with the partner modes of one group

For one group of model harmonics, we bound the integrand of the deactivated piece of a row at each
point of the cell. For `azimuthOrder ≥ 1` and under `RowFunctionalConditions`,
`Breakdown.CertCell.Assembly.Internal.deact_pointwise` gives `∑_ℓ |deactGroupVec j ℓ p|² ≤ 2
groupVel_j² ∑ modeCurlSq ι' p + 2 groupCurl_j² ∑ modeVelSq ι' p`, with `ι'` over the row partners of
the group `j`. The proof is the inequality of Bessel for the trigonometric polynomials whose
coefficients are the model harmonics of the group.
`Breakdown.CertCell.Assembly.deactPieceBound_holds` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRest` integrates the bound over the cell.

## Motivation

The deactivated piece of a row is bounded group by group. For one group the integrand is a
sum, over the partner modes of the group, of the coupling of the mode with one harmonic of
the polynomial model. This module bounds the square of this sum at each point of the cell, and
provides the measurability and integrability of such couplings. It serves the cell calculus of
the chain from a cell system (question `unforced`): the row moment expansion.

## The idea

`crossVec U W Ω` is `curl U × W + Ω × v_U` for a profile `U` in `ℂ¹²`, a velocity `W` and a
vorticity `Ω` in `ℂ³`. For the group `j` consider the trigonometric polynomials in time and
angle whose coefficients are the model velocity and the model vorticity at the harmonics of
the group. The condition on the group bounds them by `groupVel` and `groupCurl` at every time
and angle. The coupling vector at the label `ℓ` is then a sum of couplings of the partner
profiles with the Fourier coefficients `ℓ - ι'` of these polynomials. The inequality of Bessel
for such sums gives the bound, summed over any finite set of labels `ℓ`.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.deact_pointwise`: under
  `RowFunctionalConditions`, with `azimuthOrder ≥ 1`, for a group `j`, a finite set `L` of
  labels and a point `p` of the cell:
  `∑_{ℓ ∈ L} |deactGroupVec j ℓ p|² ≤ 2 groupVel_j² ∑_{ι'} modeCurlSq ι' p +
  2 groupCurl_j² ∑_{ι'} modeVelSq ι' p`, the sums over the row partners `ι'` of the group.
* **definition** `Breakdown.CertCell.Assembly.Internal.deactGroupVec`: the sum over the row
  partners `ι'` of the group with `ℓ - ι'` among its harmonics of the coupling of the profile
  of `ι'` with the model velocity and vorticity at `ℓ - ι'`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.crossVec_sq_le`: if `|W|² ≤ CW` and
  `|Ω|² ≤ CΩ`, then `|crossVec U W Ω|² ≤ (4 CW + 2 CΩ) |U|²`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.crossVec_term_integrable`: on a valid cell
  box, for a measurable profile with `r |U|²` integrable, measurable `W`, `Ω` bounded almost
  everywhere and a continuous `φ`, the function `r ∑_c crossVec(U, W, Ω)_c conj(φ_c)` is
  integrable on the rectangle.

And 17 further declarations: bounds of `curlOfU` and `velOfU`, a bound of the coefficients of
a bounded trigonometric polynomial, bounds of the model harmonics of a group, a regrouping of
sums, and inequalities for the leak constants.

## Relations

The module uses the inequality of Bessel
`Breakdown.CertCell.Assembly.Internal.cross_coef_sum_le` and the coefficients `coefOf` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestTorus`.
`Breakdown.CertCell.Assembly.deactPieceBound_holds` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRest` uses `deact_pointwise` and
`sum_partners_eq`; `NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestError` uses the
lemmas on `crossVec`; `NavierStokes.Unforced.CertCell.AssemblyPotentialGroups` uses
`labelHarmonic_neg`.

The module uses the shared lemmas `Breakdown.CertCell.Assembly.Internal.crossVec_aesm`,
`Breakdown.CertCell.Assembly.Internal.curl_band_eq` and
`Breakdown.CertCell.Assembly.Internal.vel_band_eq` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestTorus`.

The module uses the shared lemmas `Breakdown.CertCell.labelHarmonic_neg` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

The module uses the shared lemmas `PDE.Analysis.sum_sum_eq_sum_sum_ite_mem` of
`PDE.Analysis.Scalar.Sums`.

## What stays open

The bounds `group_velocity` and `group_curl` of the model on the harmonics of a group are
fields of `RowFunctionalConditions`, a condition on the entries of a cell system.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

open Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation TorusMean CellCert.CellAnalysis CellCert.CellFormula
  CellCalculus

theorem curlOfU_sq_le (U : Fin 12 → ℂ) : ∑ i, ‖curlOfU U i‖ ^ 2 ≤ 2 * ∑ J, ‖U J‖ ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := curlOfU_explicit U
  rw [Fin.sum_univ_three, h0, h1, h2]
  have a := norm_sub_sq_le_two_mul (U 7) (U 5)
  have b := norm_sub_sq_le_two_mul (U 2) (U 6)
  have c := norm_sub_sq_le_two_mul (U 3) (U 1)
  have hn : ∀ J : Fin 12, 0 ≤ ‖U J‖ ^ 2 := fun J => by positivity
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun J => ‖U J‖ ^ 2)
    (Finset.subset_univ ({1, 2, 3, 5, 6, 7} : Finset (Fin 12))) (fun J _ _ => hn J)
  simp (config := {decide := true}) only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton] at hs
  linarith

theorem velOfU_sq_le (U : Fin 12 → ℂ) : ∑ a, ‖velOfU U a‖ ^ 2 ≤ ∑ J, ‖U J‖ ^ 2 := by
  have hn : ∀ J : Fin 12, 0 ≤ ‖U J‖ ^ 2 := fun J => by positivity
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun J => ‖U J‖ ^ 2)
    (Finset.subset_univ ({9, 10, 11} : Finset (Fin 12))) (fun J _ _ => hn J)
  simp (config := {decide := true}) only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton] at hs
  simp only [velOfU, Fin.sum_univ_three]
  have e : ‖U ⟨9 + (0 : Fin 3).val, by omega⟩‖ ^ 2 + ‖U ⟨9 + (1 : Fin 3).val, by omega⟩‖ ^ 2
      + ‖U ⟨9 + (2 : Fin 3).val, by omega⟩‖ ^ 2 = ‖U 9‖ ^ 2 + (‖U 10‖ ^ 2 + ‖U 11‖ ^ 2) := by
    rw [add_assoc]; rfl
  rw [e]
  exact hs

/-- If `|W|² ≤ CW` and `|Ω|² ≤ CΩ`, then `|crossVec U W Ω|² ≤ (4 CW + 2 CΩ) |U|²`. -/
theorem crossVec_sq_le (U : Fin 12 → ℂ) (W Ω : Fin 3 → ℂ) {CW CΩ : ℝ} (hW : ∑ a, ‖W a‖ ^ 2 ≤ CW)
    (hΩ : ∑ a, ‖Ω a‖ ^ 2 ≤ CΩ) : ∑ c, ‖crossVec U W Ω c‖ ^ 2 ≤ (4 * CW + 2 * CΩ) * ∑ J, ‖U J‖ ^ 2 := by
  have h := crossVec_norm_le U W Ω
  have h1 := curlOfU_sq_le U
  have h2 := velOfU_sq_le U
  have p1 : 0 ≤ ∑ i, ‖curlOfU U i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  have p2 : 0 ≤ ∑ i, ‖velOfU U i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  have p3 : 0 ≤ ∑ i, ‖W i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  have p4 : 0 ≤ ∑ i, ‖Ω i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  have p5 : 0 ≤ ∑ J, ‖U J‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith [mul_le_mul h1 hW p3 (by positivity), mul_le_mul hΩ h2 p2 (le_trans p4 hΩ)]

/-- On the rectangle of a valid cell box, the function `r ∑_c crossVec(U, W, Ω)_c conj(φ_c)` is
integrable. This is for a measurable profile `U` with `r |U|²` integrable, measurable `W`, `Ω` that
are bounded almost everywhere and a continuous `φ`. -/
theorem crossVec_term_integrable {K : CellBox} (hK : IsCellBox K) {U : ℝ × ℝ → Fin 12 → ℂ}
    {W Ω φ : ℝ × ℝ → Fin 3 → ℂ}
    (hU : ∀ j, AEStronglyMeasurable (fun p => U p j) (volume.restrict K.rect))
    (hUi : IntegrableOn (fun p => p.1 * ∑ j, ‖U p j‖ ^ 2) K.rect)
    (hW : ∀ a, AEStronglyMeasurable (fun p => W p a) (volume.restrict K.rect))
    (hΩ : ∀ a, AEStronglyMeasurable (fun p => Ω p a) (volume.restrict K.rect)) {CW CΩ : ℝ}
    (hWb : ∀ᵐ p ∂(volume.restrict K.rect), ∑ a, ‖W p a‖ ^ 2 ≤ CW)
    (hΩb : ∀ᵐ p ∂(volume.restrict K.rect), ∑ a, ‖Ω p a‖ ^ 2 ≤ CΩ)
    (hφ : ∀ c, Continuous (fun p => φ p c)) :
    IntegrableOn (fun p => (p.1 : ℂ) * ∑ c, crossVec (U p) (W p) (Ω p) c * (starRingEnd ℂ) (φ p c)) K.rect := by
  have hb : ∀ c, ∃ B, ∀ p ∈ K.rect, ‖φ p c‖ ≤ B := fun c =>
    (CellCert.CellAnalysis.rect_compact K).exists_bound_of_continuousOn (hφ c).continuousOn
  choose B hB using hb
  set Cφ := ∑ c, |B c| with hCφ
  have hφb : ∀ p ∈ K.rect, ∀ c, ‖φ p c‖ ≤ Cφ := fun p hp c =>
    (hB c p hp).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun c => |B c|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ c)))
  have hCφ0 : 0 ≤ Cφ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hp1 : IntegrableOn (fun p : ℝ × ℝ => p.1) K.rect := integrableOn_rect_of_continuous continuous_fst
  refine Integrable.mono' ((hp1.const_mul (3 * Cφ)).add (hUi.const_mul (Cφ * (4 * |CW| + 2 * |CΩ|)))) ?_ ?_
  · refine (Complex.continuous_ofReal.comp continuous_fst).aestronglyMeasurable.mul ?_
    exact Finset.aestronglyMeasurable_fun_sum _ (fun c _ => (crossVec_aesm hU hW hΩ c).mul
      (Complex.continuous_conj.comp (hφ c)).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem (CellCert.CellAnalysis.rect_meas K), hWb, hΩb] with p hp hw ho
    have hp0 : 0 ≤ p.1 := CellCert.CellAnalysis.fst_nonneg _ hK hp
    have hx := crossVec_sq_le (U p) (W p) (Ω p) (hw.trans (le_abs_self _)) (ho.trans (le_abs_self _))
    have hU0 : 0 ≤ ∑ j, ‖U p j‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
    have hs : ‖∑ c, crossVec (U p) (W p) (Ω p) c * (starRingEnd ℂ) (φ p c)‖
        ≤ Cφ * (3 + ∑ c, ‖crossVec (U p) (W p) (Ω p) c‖ ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ c, ‖crossVec (U p) (W p) (Ω p) c * (starRingEnd ℂ) (φ p c)‖
          ≤ ∑ c, Cφ * (1 + ‖crossVec (U p) (W p) (Ω p) c‖ ^ 2) := by
            refine Finset.sum_le_sum (fun c _ => ?_)
            rw [norm_mul, Complex.norm_conj]
            have h1 : ‖crossVec (U p) (W p) (Ω p) c‖ ≤ 1 + ‖crossVec (U p) (W p) (Ω p) c‖ ^ 2 := by
              nlinarith [sq_nonneg (‖crossVec (U p) (W p) (Ω p) c‖ - 1), norm_nonneg (crossVec (U p) (W p) (Ω p) c)]
            calc ‖crossVec (U p) (W p) (Ω p) c‖ * ‖φ p c‖ ≤ (1 + ‖crossVec (U p) (W p) (Ω p) c‖ ^ 2) * Cφ :=
                  mul_le_mul h1 (hφb p hp c) (norm_nonneg _) (by positivity)
              _ = Cφ * (1 + ‖crossVec (U p) (W p) (Ω p) c‖ ^ 2) := mul_comm _ _
        _ = Cφ * (3 + ∑ c, ‖crossVec (U p) (W p) (Ω p) c‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            simp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0]
    calc p.1 * ‖∑ c, crossVec (U p) (W p) (Ω p) c * (starRingEnd ℂ) (φ p c)‖
        ≤ p.1 * (Cφ * (3 + (4 * |CW| + 2 * |CΩ|) * ∑ j, ‖U p j‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (hs.trans ?_) hp0
          exact mul_le_mul_of_nonneg_left (by linarith) hCφ0
      _ = 3 * Cφ * p.1 + Cφ * (4 * |CW| + 2 * |CΩ|) * (p.1 * ∑ j, ‖U p j‖ ^ 2) := by ring

section Deact

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

open Classical in
/-- The sum over the row partners `ι'` of a group `j`, with `ℓ - ι'` among its harmonics, of the
coupling of the profile of `ι'` with the model at `ℓ - ι'`. The coupling is `crossVec` of the
profile of `ι'` with the model velocity and the model vorticity at the label `ℓ - ι'`. -/
def deactGroupVec {W : Type} (K : Fin D.mesh.count) (P : PotentialData W) (j : Fin P.groupCount)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (ℓ : ℤ × ℤ) (p : ℝ × ℝ) : Fin 3 → ℂ := fun c =>
  ∑ ι' ∈ P.rowPartners j, if ℓ - ι' ∈ P.groupHarmonics j then
    crossVec (bandProfile D ι' v G p) (modelVelocity D K (ℓ - ι') p) (modelVorticity D K (ℓ - ι') p) c else 0

/-- If `RowFunctionalConditions` holds and `D.azimuthOrder ≥ 1`, the sum over labels of
`|deactGroupVec|²` of a group `j` is bounded by its partner modes. For a finite set `L` of labels
and a point `p` of the cell, `∑_{ℓ ∈ L} |deactGroupVec j ℓ p|² ≤ 2 groupVel_j² ∑_{ι'} modeCurlSq ι'
p + 2 groupCurl_j² ∑_{ι'} modeVelSq ι' p`, the sums over the row partners `ι'` of the group. -/
theorem deact_pointwise (A : AssemblyEntry D R) (P : CouplingEntries D R) (hm : 1 ≤ D.azimuthOrder)
    {states : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop} (hF : RowFunctionalConditions D R A P states) (K : Fin D.mesh.count) (j : Fin (P.potential K).groupCount)
    (L : Finset (ℤ × ℤ)) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ)
    (hp : p ∈ (D.mesh.box K).rect) :
    ∑ ℓ ∈ L, ∑ c, ‖deactGroupVec D K (P.potential K) j v G ℓ p c‖ ^ 2
      ≤ 2 * (P.potential K).groupVel j ^ 2 * ∑ ι' ∈ (P.potential K).rowPartners j, modeCurlSq D ι' G p
        + 2 * (P.potential K).groupCurl j ^ 2 * ∑ ι' ∈ (P.potential K).rowPartners j, modeVelSq D ι' v p := by
  classical
  let Wg : ℝ → ℝ → Fin 3 → ℂ := fun τ φ a =>
    ∑ α ∈ (P.potential K).groupHarmonics j, modelVelocity D K α p a * labelPhase D.azimuthOrder α τ φ
  let Og : ℝ → ℝ → Fin 3 → ℂ := fun τ φ a =>
    ∑ α ∈ (P.potential K).groupHarmonics j, modelVorticity D K α p a * labelPhase D.azimuthOrder α τ φ
  have hy : ∀ ℓ c, deactGroupVec D K (P.potential K) j v G ℓ p c = ∑ ι' ∈ (P.potential K).rowPartners j,
      crossVec (bandProfile D ι' v G p) (fun a => coefOf D.azimuthOrder (ℓ - ι') (fun τ φ => Wg τ φ a))
        (fun a => coefOf D.azimuthOrder (ℓ - ι') (fun τ φ => Og τ φ a)) c := by
    intro ℓ c
    unfold deactGroupVec
    refine Finset.sum_congr rfl (fun ι' _ => ?_)
    have hw : (fun a => coefOf D.azimuthOrder (ℓ - ι') (fun τ φ => Wg τ φ a))
        = if ℓ - ι' ∈ (P.potential K).groupHarmonics j then modelVelocity D K (ℓ - ι') p else 0 := by
      funext a
      rw [coefOf_trig D.azimuthOrder hm]
      split_ifs <;> rfl
    have ho : (fun a => coefOf D.azimuthOrder (ℓ - ι') (fun τ φ => Og τ φ a))
        = if ℓ - ι' ∈ (P.potential K).groupHarmonics j then modelVorticity D K (ℓ - ι') p else 0 := by
      funext a
      rw [coefOf_trig D.azimuthOrder hm]
      split_ifs <;> rfl
    rw [hw, ho]
    split_ifs
    · rfl
    · exact (crossVec_zero_zero _ c).symm
  have hWi : ∀ a, IsTorusIntegrable (fun τ φ => Wg τ φ a) := fun a => trig_integrable D.azimuthOrder _ _
  have hOi : ∀ a, IsTorusIntegrable (fun τ φ => Og τ φ a) := fun a => trig_integrable D.azimuthOrder _ _
  have hWb : ∀ τ φ, ∑ a, ‖Wg τ φ a‖ ^ 2 ≤ (P.potential K).groupVel j ^ 2 := by
    intro τ φ
    have h := hF.group_velocity K j p hp τ φ
    unfold cnormSq at h
    refine le_of_eq_of_le (Finset.sum_congr rfl (fun a _ => ?_)) h
    simp only [Wg]
    rw [Finset.sum_congr rfl (fun α _ => mul_comm (modelVelocity D K α p a) (labelPhase D.azimuthOrder α τ φ))]
  have hOb : ∀ τ φ, ∑ a, ‖Og τ φ a‖ ^ 2 ≤ (P.potential K).groupCurl j ^ 2 := by
    intro τ φ
    have h := hF.group_curl K j p hp τ φ
    unfold cnormSq at h
    refine le_of_eq_of_le (Finset.sum_congr rfl (fun a _ => ?_)) h
    simp only [Og]
    rw [Finset.sum_congr rfl (fun α _ => mul_comm (modelVorticity D K α p a) (labelPhase D.azimuthOrder α τ φ))]
  have hg := cross_coef_sum_le D.azimuthOrder hm ((P.potential K).rowPartners j) L (fun ι' => bandProfile D ι' v G p)
    Wg Og hWi hOi _ _ hWb hOb
  simp only [curl_band_eq, vel_band_eq] at hg
  calc ∑ ℓ ∈ L, ∑ c, ‖deactGroupVec D K (P.potential K) j v G ℓ p c‖ ^ 2
      = ∑ ℓ ∈ L, ∑ c, ‖∑ ι' ∈ (P.potential K).rowPartners j,
          crossVec (bandProfile D ι' v G p) (fun a => coefOf D.azimuthOrder (ℓ - ι') (fun τ φ => Wg τ φ a))
            (fun a => coefOf D.azimuthOrder (ℓ - ι') (fun τ φ => Og τ φ a)) c‖ ^ 2 :=
        Finset.sum_congr rfl (fun ℓ _ => Finset.sum_congr rfl (fun c _ => by rw [hy ℓ c]))
    _ ≤ _ := hg

end Deact

end Internal

end Assembly

end CertCell

end Breakdown
