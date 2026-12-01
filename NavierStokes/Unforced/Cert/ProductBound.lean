/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Nodes
public import NavierStokes.Unforced.Cert.ReadingExists
public import NavierStokes.Unforced.Cert.ProjectionSpec
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic
public import PDE.Analysis.Lp.Functions
public import PDE.Analysis.MeasureTheory.Lintegral
public import PDE.Analysis.Scalar.Inequalities.Basic
public import PDE.Analysis.Scalar.Powers

/-!
# The nonlinear term is bounded by the weighted energy and the supremum of the gradient

The contraction of the fixed point of a certificate needs the nonlinear term `(u·∇)u'` in `L²` of a
period, with a bound by two quantities that the fixed point controls. The main result is
`Breakdown.Cert.productBoundHolds_of`: if `SliceSupBoundHolds`, `ReadingExistsHolds` and
`ReadingEnergyHolds` hold, then `‖productH u u'‖ ≤ supBoundFactor w₀ · √(energyW w u) · supGrad u'`.
The norm of `productField u u'` over a period has the same bound, for an admissible weight and
`supGrad u' < ∞`. `NavierStokes.Unforced.Cert.Main` and `NavierStokes.Unforced.Cert.ExtendedMain`
pass it to the assembly.

## Motivation

The contraction of the fixed point of a certificate needs the nonlinear term `(u·∇)u'` in
`L²` of a period, with a bound by the two quantities that the fixed point controls. This
module proves the bound. It serves the step "the nonlinear term" of the fixed point of a
certificate (question `unforced`), in the chains certificate and cell.

## The idea

At one time, `∫ |(v·∇)v'|² ≤ ‖v‖²_{L∞} ‖∇v'‖²_{L²}`, and the pointwise bound of a slice gives
`‖v‖²_{L∞} ≤ (1/2π) ‖∇v‖_{L²} ‖Δv‖_{L²}`. By `ab ≤ (b² + w₀a²)/(2√w₀)` the product of the two
norms is at most `(‖Δv‖² + w₀‖∇v‖²)/(2√w₀)`, whose integral over a period is at most the
weighted energy `energyW w u`, because `w ≥ w₀`. The factor `‖∇v'(t)‖_{L²}` is at most
`supGrad u'` for almost every `t`. Together the `L²` norm of `(u·∇)u'` over a period is at
most `c √(energyW w u) · supGrad u'` with `c = supBoundFactor w₀ = (4π√w₀)^(-1/2)`. The
solenoidal projection does not increase the norm, so `productH u u'` has the same bound.

## Main results

* **all** `Breakdown.Cert.productBoundHolds_of`: from `SliceSupBoundHolds`,
  `ReadingExistsHolds` and `ReadingEnergyHolds`, the proposition `ProductBoundHolds`. For a
  measurable weight with `0 < w₀ ≤ w ≤ C` and `u`, `u'` in `XX` with `supGrad u' < ∞`, the
  field `productField u u'` is measurable, of period one and square integrable over a period,
  and its norm over a period and the norm of `productH u u'` are at most
  `supBoundFactor w₀ · √(energyW w u) · supGrad u'`.
* **all** `Breakdown.Cert.Internal.ProductBound.lintegral_productSlice_le`,
  `Breakdown.Cert.Internal.ProductBound.lintegral_productField_le`: from `SliceSupBoundHolds`,
  at one time, `∫ |(v·∇)v'|² ≤ (1/2π) ‖gradPart q‖ ‖secondPart q‖ · ‖gradPart q'‖²`, for two
  elements of `XBar` and for two readings at almost every time.
* **all** `Breakdown.Cert.Internal.ProductBound.energy_ge`: for an admissible weight and a
  reading whose weighted energy is `energyW w u`,
  `‖secondCLM u‖² + w₀ ‖gradCLM u‖² ≤ energyW w u`.
* **all** `Breakdown.Cert.Internal.ProductBound.ae_gradient_eq`,
  `Breakdown.Cert.Internal.ProductBound.lintegral_matSq_eq`,
  `Breakdown.Cert.Internal.ProductBound.lintegral_trace_eq`: for a reading `(v, G, H)` of `u`
  and almost every time, `G` is the matrix of the partial derivatives of the slice,
  `∫ |G|² = ‖gradPart‖²` and `∫ |tr H|² = ‖secondPart‖²`.
* **all** `Breakdown.Cert.Internal.ProductBound.ae_norm_le_supGrad`: if `supGrad u < ∞`, then
  `‖gradPart (u t)‖ ≤ supGrad u` for almost every `t`.

The other 31 public declarations are steps of these proofs.

## Relations

`Breakdown.Cert.productH`, `Breakdown.Cert.productField`, `Breakdown.Cert.supGrad` and
`Breakdown.Cert.energyW` are defined in `NavierStokes.Unforced.Cert.Basic`, and
`Breakdown.supBoundFactor` in `NavierStokes.Unforced.Cert.Statement`. The hypotheses are
proved by `Breakdown.Cert.sliceSupBoundHolds_of`, `Breakdown.Cert.readingExistsHolds_proof`
and `Breakdown.Cert.readingEnergyHolds_of`. `NavierStokes.Unforced.Cert.Main` and
`NavierStokes.Unforced.Cert.ExtendedMain` pass the result to the nodes of the nonlinear term
and of the fixed point, among them `Breakdown.Cert.productPairingHolds_of` and
`Breakdown.Cert.heldContractsHolds_of`. `weakGradient_unique` is used by
`NavierStokes.Unforced.CertCell.ModeFlip` and `NavierStokes.Unforced.CertCell.StretchMeanIntegral`.

The module uses the shared lemmas `Breakdown.weakGradient_unique` of
`NavierStokes.Unforced.Space.Measure`, and `PDE.Analysis.mul_le_sq_add_mul_sq_div` of
`PDE.Analysis.Scalar.Inequalities.Basic`.

## What stays open

The three propositions are hypotheses here; other modules prove them. The bound needs
`supGrad u' < ∞`, a bound of the gradient that is uniform in time. In the fixed point this
is part of the set `heldSet` in which the solution is sought.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace Breakdown.Cert

open Freq Internal.SliceFields Internal.ReadingExists

namespace Internal.ProductBound

theorem norm_sum_smul_sq_le (a : Space) (c : Fin 3 → Space) :
    ‖∑ j : Fin 3, a j • c j‖ ^ 2 ≤ ‖a‖ ^ 2 * ∑ j : Fin 3, ‖c j‖ ^ 2 := by
  have h1 : ‖∑ j : Fin 3, a j • c j‖ ≤ ∑ j : Fin 3, |a j| * ‖c j‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_smul, Real.norm_eq_abs]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => |a j|) (fun j => ‖c j‖)
  have h3 : √(∑ j : Fin 3, |a j| ^ 2) = ‖a‖ := by
    simp [EuclideanSpace.norm_eq, sq_abs]
  rw [h3] at h2
  calc ‖∑ j : Fin 3, a j • c j‖ ^ 2 ≤ (‖a‖ * √(∑ j : Fin 3, ‖c j‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    _ = ‖a‖ ^ 2 * ∑ j : Fin 3, ‖c j‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]

theorem lintegral_sum_sq (p : Fin 3 → L2R) :
    ∫⁻ y, ENNReal.ofReal (∑ j : Fin 3, ‖(p j : Space → Space) y‖ ^ 2) =
      ENNReal.ofReal (∑ j : Fin 3, ‖p j‖ ^ 2) := by
  have hint : Integrable (fun y => ∑ j : Fin 3, ‖(p j : Space → Space) y‖ ^ 2) volume :=
    integrable_finsetSum _ fun j _ => integrable_norm_sq_L2R _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _), integral_finsetSum _ fun j _ => integrable_norm_sq_L2R _]
  simp only [Breakdown.Freq.Internal.BilinCompact.integral_sq_norm]

theorem lintegral_sum_smul_le (a : Space → Space) (p : Fin 3 → L2R) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ᵐ y, ‖a y‖ ^ 2 ≤ M) :
    ∫⁻ y, ENNReal.ofReal (‖∑ j : Fin 3, (a y) j • (p j : Space → Space) y‖ ^ 2) ≤
      ENNReal.ofReal M * ENNReal.ofReal (∑ j : Fin 3, ‖p j‖ ^ 2) := by
  rw [← lintegral_sum_sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ha] with y hy
  rw [← ENNReal.ofReal_mul hM]
  refine ENNReal.ofReal_le_ofReal ((norm_sum_smul_sq_le _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right hy (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem lintegral_productSlice_le (hs : SliceSupBoundHolds) (q q' : XBar) :
    ∫⁻ y, ENNReal.ofReal (‖productSlice (gradPart q) (gradPart q') y‖ ^ 2) ≤
      ENNReal.ofReal ((1 / (2 * Real.pi)) * ‖gradPart q‖ * ‖secondPart q‖) *
        ENNReal.ofReal (‖gradPart q'‖ ^ 2) := by
  simp only [productSlice_apply]
  have h := lintegral_sum_smul_le (velocity (gradPart q) : Space → Space)
    (fun j => partialX j (gradPart q')) (by positivity) (hs q)
  simp only [sum_norm_partialX_sq] at h
  exact h

theorem ae_gradient_eq {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) : ∀ᵐ σ : ℝ, G σ =ᵐ[volume]
      gradField fun j => (partialX j (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space) := by
  filter_upwards [hr.velocity_eq, hr.weak_gradient] with σ hv hw
  exact weakGradient_unique (isWeakGradient_congr hw hv EventuallyEq.rfl) (weakGradient_velocity _)

theorem lintegral_matSq_eq {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) :
    ∀ᵐ σ : ℝ, ∫⁻ y, ENNReal.ofReal (matSq (G σ y)) =
      ENNReal.ofReal (‖gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) := by
  filter_upwards [ae_gradient_eq hr] with σ hσ
  have e := lintegral_sum_sq (fun j => partialX j (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))))
  simp only [sum_norm_partialX_sq] at e
  rw [← e]
  refine lintegral_congr_ae ?_
  filter_upwards [hσ] with y hy
  simp only [matSq, hy, gradField_unit]

theorem lintegral_congr_neg {f : Space → Space} (g : L2R)
    (h : f =ᵐ[volume] fun y => -(g : Space → Space) y) :
    ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) = ENNReal.ofReal (‖g‖ ^ 2) := by
  rw [← Freq.ofReal_integral_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy, norm_neg]

theorem aemeasurable_of_ae_neg {f : Space → Space} (g : L2R)
    (h : f =ᵐ[volume] fun y => -(g : Space → Space) y) :
    AEMeasurable (fun y => ENNReal.ofReal (‖f y‖ ^ 2)) volume := by
  refine (((Lp.aestronglyMeasurable g).norm.aemeasurable.pow_const 2).ennreal_ofReal).congr ?_
  filter_upwards [h] with y hy
  rw [hy, norm_neg]

theorem lintegral_trace_eq {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) :
    ∀ᵐ σ : ℝ, ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2) =
      ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) := by
  filter_upwards [hr.trace_eq] with σ hσ
  exact (lintegral_congr_neg _ hσ).trans
    (congrArg (fun r : ℝ => ENNReal.ofReal (r ^ 2)) (norm_toPhysH _))

theorem apply_eq_productSlice {L : Space →L[ℝ] Space} {a : Space} {h h' : Freq.X} {y : Space}
    (hL : L = gradField (fun j => (partialX j h' : Space → Space)) y)
    (ha : a = (velocity h : Space → Space) y) : L a = productSlice h h' y := by
  rw [hL, ha, gradField_apply, productSlice_apply]

theorem lintegral_productField_le (hs : SliceSupBoundHolds) {u u' : XX} {v : VelField}
    {G : GradField} {H : SecondField} {v' : VelField} {G' : GradField} {H' : SecondField}
    (hr : IsReadingOf u v G H) (hr' : IsReadingOf u' v' G' H') :
    ∀ᵐ σ : ℝ, ∫⁻ y, ENNReal.ofReal (‖G' σ y (v σ y)‖ ^ 2) ≤
      ENNReal.ofReal ((1 / (2 * Real.pi)) * ‖gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ *
        ‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖) *
        ENNReal.ofReal (‖gradPart ((u' : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) := by
  filter_upwards [hr.velocity_eq, ae_gradient_eq hr'] with σ hv hG
  refine (lintegral_congr_ae ?_).trans_le (lintegral_productSlice_le hs _ _)
  filter_upwards [hv, hG] with y hy1 hy2
  exact congrArg (fun z : Space => ENNReal.ofReal (‖z‖ ^ 2)) (apply_eq_productSlice hy2 hy1)

theorem aemeasurable_sq (L : XBar →L[ℝ] Freq.X) (u : XX) :
    AEMeasurable (fun t : UnitAddCircle => ENNReal.ofReal (‖L ((u : UnitAddCircle → XBar) t)‖ ^ 2)) volume :=
  ((L.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).norm.aemeasurable.pow_const
    2).ennreal_ofReal

theorem lintegral_energy_slices (u : XX) (c : ℝ) :
    ∫⁻ σ in Icc (0 : ℝ) 1, (ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) +
      ENNReal.ofReal c * ENNReal.ofReal (‖gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2)) =
      ENNReal.ofReal (‖secondCLM u‖ ^ 2) + ENNReal.ofReal c * ENNReal.ofReal (‖gradCLM u‖ ^ 2) := by
  calc _ = ∫⁻ t, (ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) t)‖ ^ 2) +
        ENNReal.ofReal c * ENNReal.ofReal (‖gradPart ((u : UnitAddCircle → XBar) t)‖ ^ 2)) :=
      lintegral_Icc_coe_addCircle (fun t => ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) t)‖ ^ 2) +
        ENNReal.ofReal c * ENNReal.ofReal (‖gradPart ((u : UnitAddCircle → XBar) t)‖ ^ 2))
    _ = (∫⁻ t, ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) t)‖ ^ 2)) +
        ENNReal.ofReal c * ∫⁻ t, ENNReal.ofReal (‖gradPart ((u : UnitAddCircle → XBar) t)‖ ^ 2) :=
      lintegral_add_mul_eq (aemeasurable_sq secondPart u) c
    _ = _ := congrArg₂ (fun a b => a + ENNReal.ofReal c * b)
      (ofReal_norm_compLpL_sq secondPart u).symm (ofReal_norm_compLpL_sq gradPart u).symm

theorem slice_energy_bounds {f F w : Space → ℝ} {w₀ C : ℝ} (hw0 : 0 ≤ w₀) (hC0 : 0 ≤ C)
    (hlow : ∀ y, w₀ ≤ w y) (hC : ∀ y, w y ≤ C) (hF : ∀ y, 0 ≤ F y)
    (hf : AEMeasurable (fun y => ENNReal.ofReal (f y ^ 2)) volume) {A B : ℝ≥0∞}
    (h1 : ∫⁻ y, ENNReal.ofReal (f y ^ 2) = A) (h2 : ∫⁻ y, ENNReal.ofReal (F y) = B) :
    A + ENNReal.ofReal w₀ * B ≤ ∫⁻ y, ENNReal.ofReal (f y ^ 2 + w y * F y) ∧
      ∫⁻ y, ENNReal.ofReal (f y ^ 2 + w y * F y) ≤ A + ENNReal.ofReal C * B := by
  rw [← h1, ← h2, ← lintegral_add_mul_eq hf, ← lintegral_add_mul_eq hf]
  constructor
  · refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hw0 (hF y))]
    exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hlow y) (hF y)))
  · refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul hC0]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hC y) (hF y))

/-- For an admissible weight `w` and a reading of `u` whose weighted energy is `energyW w u`,
`‖secondCLM u‖² + w₀ ‖gradCLM u‖² ≤ energyW w u`. Here `w₀ > 0` is the lower bound of `w` in
`IsAdmissibleWeight w w₀`. -/
theorem energy_ge {w : Space → ℝ} {w₀ : ℝ} (hw : IsAdmissibleWeight w w₀) {u : XX} {v : VelField}
    {G : GradField} {H : SecondField} (hr : IsReadingOf u v G H)
    (he : weightedEnergy w G H = energyW w u) :
    ‖secondCLM u‖ ^ 2 + w₀ * ‖gradCLM u‖ ^ 2 ≤ energyW w u := by
  obtain ⟨hw0, -, hlow, C, hC⟩ := hw
  have hslice : ∀ᵐ σ : ℝ,
      ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) +
        ENNReal.ofReal w₀ * ENNReal.ofReal (‖gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) ≤
        ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y)) ∧
      ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y)) ≤
        ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) +
        ENNReal.ofReal (max C 0) *
          ENNReal.ofReal (‖gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) := by
    filter_upwards [lintegral_trace_eq hr, lintegral_matSq_eq hr, hr.trace_eq] with σ h1 h2 h3
    exact slice_energy_bounds hw0.le (le_max_right _ _) hlow (fun y => (hC y).trans (le_max_left _ _))
      (fun y => matSq_nonneg _) (aemeasurable_of_ae_neg _ h3) h1 h2
  have hlowI : ENNReal.ofReal (‖secondCLM u‖ ^ 2) + ENNReal.ofReal w₀ * ENNReal.ofReal (‖gradCLM u‖ ^ 2) ≤
      periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y)) :=
    (lintegral_energy_slices u w₀).symm.trans_le
      (lintegral_mono_ae (ae_restrict_of_ae (hslice.mono fun σ h => h.1)))
  have hupI : periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y)) ≤
      ENNReal.ofReal (‖secondCLM u‖ ^ 2) + ENNReal.ofReal (max C 0) * ENNReal.ofReal (‖gradCLM u‖ ^ 2) :=
    (lintegral_mono_ae (ae_restrict_of_ae (hslice.mono fun σ h => h.2))).trans_eq
      (lintegral_energy_slices u (max C 0))
  have hfin : periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) hupI
  exact (add_mul_le_toReal_of_ofReal_le hw0.le (sq_nonneg _) (sq_nonneg _) hfin hlowI).trans_eq he

/-- If `supGrad u < ∞`, then `‖gradPart (u t)‖ ≤ supGrad u` for almost every `t`. -/
theorem ae_norm_le_supGrad {u : XX} (hu : supGrad u < ⊤) :
    ∀ᵐ t : UnitAddCircle, ‖gradPart ((u : UnitAddCircle → XBar) t)‖ ≤ (supGrad u).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := fun t => gradPart ((u : UnitAddCircle → XBar) t))] with t ht
  have h2 : ‖gradPart ((u : UnitAddCircle → XBar) t)‖ₑ ≤ supGrad u := ht.trans_eq (eLpNorm_exponent_top
    (gradPart.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))).symm
  exact (toReal_eNorm _).symm.trans_le (ENNReal.toReal_mono hu.ne h2)

theorem supBoundFactor_sq {w₀ : ℝ} : supBoundFactor w₀ ^ 2 = 1 / (2 * Real.pi * (2 * Real.sqrt w₀)) := by
  have hp : 0 ≤ 2 * Real.pi * (2 * Real.sqrt w₀) := by positivity
  rw [supBoundFactor, div_pow, one_pow, Real.sq_sqrt hp]

theorem supBoundFactor_nonneg (w₀ : ℝ) : 0 ≤ supBoundFactor w₀ := by
  unfold supBoundFactor
  positivity

theorem slice_real_le {a b c K w₀ : ℝ} (hw : 0 < w₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcK : c ≤ K) :
    (1 / (2 * Real.pi)) * a * b * c ^ 2 ≤ supBoundFactor w₀ ^ 2 * K ^ 2 * (b ^ 2 + w₀ * a ^ 2) := by
  rw [supBoundFactor_sq]
  have h1 : a * b ≤ (b ^ 2 + w₀ * a ^ 2) / (2 * Real.sqrt w₀) := mul_le_sq_add_mul_sq_div hw
  have h2 : c ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hc hcK 2
  have hpi : 0 < 1 / (2 * Real.pi) := by positivity
  calc (1 / (2 * Real.pi)) * a * b * c ^ 2 = (1 / (2 * Real.pi)) * (a * b) * c ^ 2 := by ring
    _ ≤ (1 / (2 * Real.pi)) * ((b ^ 2 + w₀ * a ^ 2) / (2 * Real.sqrt w₀)) * K ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hpi.le) h2 (sq_nonneg _)
          (mul_nonneg hpi.le ((mul_nonneg ha hb).trans h1))
    _ = _ := by ring

theorem slice_ennreal_le {a b c K w₀ : ℝ} (hw : 0 < w₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcK : c ≤ K) :
    ENNReal.ofReal ((1 / (2 * Real.pi)) * a * b) * ENNReal.ofReal (c ^ 2) ≤
      ENNReal.ofReal (supBoundFactor w₀ ^ 2 * K ^ 2) *
        (ENNReal.ofReal (b ^ 2) + ENNReal.ofReal w₀ * ENNReal.ofReal (a ^ 2)) := by
  have e1 : ENNReal.ofReal ((1 / (2 * Real.pi)) * a * b) * ENNReal.ofReal (c ^ 2) =
      ENNReal.ofReal ((1 / (2 * Real.pi)) * a * b * c ^ 2) := by
    exact (ENNReal.ofReal_mul (p := (1 / (2 * Real.pi)) * a * b) (q := c ^ 2) (by positivity)).symm
  have e2 : ENNReal.ofReal (supBoundFactor w₀ ^ 2 * K ^ 2) *
      (ENNReal.ofReal (b ^ 2) + ENNReal.ofReal w₀ * ENNReal.ofReal (a ^ 2)) =
      ENNReal.ofReal (supBoundFactor w₀ ^ 2 * K ^ 2 * (b ^ 2 + w₀ * a ^ 2)) := by
    rw [ENNReal.ofReal_mul (p := supBoundFactor w₀ ^ 2 * K ^ 2) (by positivity),
      ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hw.le (sq_nonneg _)), ENNReal.ofReal_mul hw.le]
  rw [e1, e2]
  exact ENNReal.ofReal_le_ofReal (slice_real_le hw ha hb hc hcK)

theorem lintegral_Icc_le {w : Space → ℝ} {w₀ : ℝ} (hw : IsAdmissibleWeight w w₀) {u u' : XX}
    (he : ‖secondCLM u‖ ^ 2 + w₀ * ‖gradCLM u‖ ^ 2 ≤ energyW w u) (hu' : supGrad u' < ⊤)
    {F : ℝ → ℝ≥0∞}
    (hF : ∀ᵐ σ : ℝ, F σ ≤ ENNReal.ofReal ((1 / (2 * Real.pi)) *
        ‖gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ * ‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖) *
        ENNReal.ofReal (‖gradPart ((u' : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2)) :
    ∫⁻ σ in Icc (0 : ℝ) 1, F σ ≤
      ENNReal.ofReal ((supBoundFactor w₀ * Real.sqrt (energyW w u) * (supGrad u').toReal) ^ 2) := by
  have hw0 := hw.1
  have hsup := (ae_coe_iff _).1 (ae_norm_le_supGrad hu')
  have hS0 : 0 ≤ ‖secondCLM u‖ ^ 2 + w₀ * ‖gradCLM u‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hw0.le (sq_nonneg _))
  have hE0 : 0 ≤ energyW w u := hS0.trans he
  calc ∫⁻ σ in Icc (0 : ℝ) 1, F σ ≤ ∫⁻ σ in Icc (0 : ℝ) 1,
        ENNReal.ofReal (supBoundFactor w₀ ^ 2 * (supGrad u').toReal ^ 2) *
          (ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) +
            ENNReal.ofReal w₀ * ENNReal.ofReal (‖gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2)) := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [hF, hsup] with σ h1 h2
        exact h1.trans (slice_ennreal_le hw0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h2)
    _ = ENNReal.ofReal (supBoundFactor w₀ ^ 2 * (supGrad u').toReal ^ 2) *
          (ENNReal.ofReal (‖secondCLM u‖ ^ 2) + ENNReal.ofReal w₀ * ENNReal.ofReal (‖gradCLM u‖ ^ 2)) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans
          (congrArg (fun x => ENNReal.ofReal (supBoundFactor w₀ ^ 2 * (supGrad u').toReal ^ 2) * x)
            (lintegral_energy_slices u w₀))
    _ = ENNReal.ofReal (supBoundFactor w₀ ^ 2 * (supGrad u').toReal ^ 2 *
          (‖secondCLM u‖ ^ 2 + w₀ * ‖gradCLM u‖ ^ 2)) :=
        ofReal_mul_ofReal_sq_add_mul_sq (by positivity) hw0.le
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        (sq_mul_sq_mul_le_sqrt_sq hE0 he)

theorem ofReal_norm_toLpOrZero_sq_le (F : Space → Space) :
    ENNReal.ofReal (‖toLpOrZero 2 F‖ ^ 2) ≤ ∫⁻ y, ENNReal.ofReal (‖F y‖ ^ 2) := by
  unfold toLpOrZero
  split_ifs with h
  · exact (ofReal_norm_toLp_sq F h).le
  · simp

theorem ofReal_norm_solField_sq_le (F : Space → Space) :
    ENNReal.ofReal (‖solField F‖ ^ 2) ≤ ∫⁻ y, ENNReal.ofReal (‖F y‖ ^ 2) :=
  (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_solProj_le _) 2)).trans
    (ofReal_norm_toLpOrZero_sq_le F)

theorem ofReal_norm_circleLpOrZero_sq_le {E : Type*} [NormedAddCommGroup E] (f : UnitAddCircle → E)
    {B : ℝ≥0∞}
    (h : MemLp f 2 volume → ∫⁻ σ in Icc (0 : ℝ) 1, ENNReal.ofReal (‖f (σ : UnitAddCircle)‖ ^ 2) ≤ B) :
    ENNReal.ofReal (‖circleLpOrZero f‖ ^ 2) ≤ B := by
  unfold circleLpOrZero
  split_ifs with hm
  · rw [ofReal_norm_toLp_sq _ hm,
      ← lintegral_Icc_coe_addCircle (fun t => ENNReal.ofReal (‖f t‖ ^ 2))]
    exact h hm
  · simp

end Internal.ProductBound

open Internal.ProductBound

/-- The nonlinear term is bounded by the weighted energy of one factor and the gradient supremum of
the other. If `SliceSupBoundHolds`, `ReadingExistsHolds` and `ReadingEnergyHolds` hold, then for an
admissible weight and `supGrad u' < ∞` the field `productField u u'` is square integrable over a
period, and its norm over a period and `‖productH u u'‖` are at most
`supBoundFactor w₀ · √(energyW w u) · supGrad u'`. The proof bounds each time slice by
`lintegral_productField_le` or `lintegral_productSlice_le`, integrates over a period with
`lintegral_Icc_le`, and compares with `energyW w u` by `energy_ge`. -/
theorem productBoundHolds_of (h1 : SliceSupBoundHolds) (h2 : ReadingExistsHolds)
    (h3 : ReadingEnergyHolds) : ProductBoundHolds := by
  intro w w₀ hw u u' hu'
  have hr := isReadingOf_readingOf h2
  have hE := energy_ge hw (hr u) (h3 w w₀ hw u _ _ _ (hr u)).1
  have hB0 : 0 ≤ supBoundFactor w₀ * Real.sqrt (energyW w u) * (supGrad u').toReal :=
    mul_nonneg (mul_nonneg (supBoundFactor_nonneg _) (Real.sqrt_nonneg _)) ENNReal.toReal_nonneg
  have hP : periodLIntegral (fun σ y => ‖productField u u' σ y‖ ^ 2) ≤
      ENNReal.ofReal ((supBoundFactor w₀ * Real.sqrt (energyW w u) * (supGrad u').toReal) ^ 2) :=
    lintegral_Icc_le hw hE hu' (lintegral_productField_le h1 (hr u) (hr u'))
  refine ⟨⟨?_, fun σ y => ?_, hP.trans_lt ENNReal.ofReal_lt_top⟩, sqrt_toReal_le hB0 hP, ?_⟩
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hr u').measurable_gradient.prodMk (hr u).measurable_velocity)
  · exact congrArg₂ (fun (L : Space →L[ℝ] Space) (a : Space) => L a)
      ((hr u').periodic_gradient σ y) ((hr u).periodic_velocity σ y)
  · exact le_of_ofReal_sq_le (norm_nonneg _) hB0 (ofReal_norm_circleLpOrZero_sq_le _ fun _ =>
      lintegral_Icc_le hw hE hu' (ae_of_all _ fun σ =>
        (ofReal_norm_solField_sq_le _).trans (lintegral_productSlice_le h1 _ _)))

end Breakdown.Cert
