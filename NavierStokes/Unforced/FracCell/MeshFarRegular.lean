/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.MeshFarPoly
public import PDE.Analysis.MeasureTheory.Measurability
public import PDE.Analysis.Topology.Continuity

/-!
# The three tail families of a cell have measurable and bounded multipliers

## Motivation

The tail majorant applies to tail families whose multipliers are measurable in the point and
the angle and bounded on the rectangle (`IsTailRegular`). The multipliers of the far part of a
cell are built from the model strain and from the gradient of the model curl in the
cylindrical frame. This module proves that they are regular. It serves the analogue with
fractional dissipation (question `unforced`), and the cell layer of the unforced chain reaches
it too.

## The idea

Each multiplier is a continuous function of three quantities at the point `(r, z)` and the
angle `θ`: the factor `r / lineWeight` (or `r` times it), the frame matrix of the model strain,
and the frame matrix of the gradient of the model curl. A continuous function of a measurable
map with values in a bounded set is measurable and bounded. The frame matrices are measurable
if the composition of a measurable field with `(r, z, θ) ↦ cylPoint r θ z` is measurable, which
is the content of `CylinderCompStatement`. They are bounded because the model fields are
bounded on the cell region, which contains the solid cell.

## Main results

* **definition** `Breakdown.CellCert.CellAnalysis.CylinderCompStatement`: for every almost
  everywhere strongly measurable field `f` of matrices on `ℝ³`, the map
  `((r, z), θ) ↦ f (cylPoint r θ z)` is almost everywhere strongly measurable.
* **all** `Breakdown.CellCert.CellAnalysis.farRegular_of`: `CylinderCompStatement` gives
  `FarRegularStatement`: for `1 < α < 5/4`, form data `c`, a cell box whose solid lies in the
  cell region and scalars with `IsCellScalars`, the strain, velocity and band families are
  `IsTailRegular`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.MeshFarRegularInternal.regular_of`: a tail
  family whose multipliers are continuous functions `Φ` of a measurable map `X` that is bounded on
  the rectangle is `IsTailRegular`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.MeshFarRegularInternal.entry_meas`: from
  `CylinderCompStatement`, the frame entries of a measurable field of matrices are measurable
  on the product of the rectangle and the line of angles.
* **general lemma** `Breakdown.CellCert.CellAnalysis.MeshFarRegularInternal.frameMat_bound`,
  `Breakdown.CellCert.CellAnalysis.MeshFarRegularInternal.rHat_bound`: `‖frameMat θ M a b‖` is at
  most `4 ‖M‖`, and `|rHat K p|` is at most `max 1 r₂` on the rectangle.

There are 6 further lemmas on continuity, measurability and bounds.

## Relations

`Breakdown.CellCert.CellAnalysis.FarRegularStatement` is defined in
`NavierStokes.Unforced.FracCell.MeshFarSt`. `NavierStokes.Unforced.FracCell.CylinderComp` proves
`CylinderCompStatement`. `farRegular_of` is used by `NavierStokes.Unforced.FracCell.MeshFar` and
`NavierStokes.Unforced.FracCell.MeshFarCoef`; `regular_of` and the measurability lemmas are used
by `NavierStokes.Unforced.FracCell.GivenModelCover`.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.cyl_solid` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

## What stays open

`CylinderCompStatement` is a hypothesis of `farRegular_of`; another module proves it. The
bounds use the clause `model_bounded` of `IsFormData`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly MeshFarPolyInternal

def CylinderCompStatement : Prop :=
  ∀ (f : Space → (Space →L[ℝ] Space)), AEStronglyMeasurable f volume →
    AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => f (cylPoint q.1.1 q.2 q.1.2)) volume

namespace MeshFarRegularInternal

theorem frameMat_continuous (a b : Fin 3) :
    Continuous (fun x : (Space →L[ℝ] Space) × ℝ => frameMat x.2 x.1 a b) := by
  have hr : Continuous radialUnit := by
    unfold radialUnit
    exact ((continuous_euclideanSpace_single 0).comp Real.continuous_cos).add ((continuous_euclideanSpace_single 1).comp Real.continuous_sin)
  have ha : Continuous angularUnit := by
    unfold angularUnit
    exact ((continuous_euclideanSpace_single 0).comp Real.continuous_sin.neg).add ((continuous_euclideanSpace_single 1).comp Real.continuous_cos)
  unfold frameMat
  fin_cases a <;> fin_cases b <;> simp <;> fun_prop

theorem frame_vec_norm (θ : ℝ) (b : Fin 3) : ‖(![radialUnit θ, angularUnit θ, axialUnit] b : Space)‖ ≤ 2 := by
  have h1 : ∀ (i j : Fin 3) (x y : ℝ), |x| ≤ 1 → |y| ≤ 1 →
      ‖(EuclideanSpace.single i x + EuclideanSpace.single j y : EuclideanSpace ℝ (Fin 3))‖ ≤ 2 := by
    intro i j x y hx hy
    refine (norm_add_le _ _).trans ?_
    rw [PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  fin_cases b
  · exact h1 0 1 _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)
  · exact h1 0 1 _ _ (by rw [abs_neg]; exact Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ)
  · show ‖axialUnit‖ ≤ 2
    unfold axialUnit
    rw [PiLp.norm_single]
    norm_num

theorem frameMat_bound (θ : ℝ) (M : Space →L[ℝ] Space) (a b : Fin 3) : ‖frameMat θ M a b‖ ≤ 4 * ‖M‖ := by
  unfold frameMat
  rw [Real.norm_eq_abs]
  have h1 := abs_real_inner_le_norm (M (![radialUnit θ, angularUnit θ, axialUnit] b)) (![radialUnit θ, angularUnit θ, axialUnit] a)
  have h2 := M.le_opNorm (![radialUnit θ, angularUnit θ, axialUnit] b)
  have h3 := frame_vec_norm θ a
  have h4 := frame_vec_norm θ b
  have h5 := norm_nonneg M
  have h6 := norm_nonneg (M (![radialUnit θ, angularUnit θ, axialUnit] b))
  nlinarith


theorem regular_of (K : CellBox) {I O : Type} [Fintype I] [Fintype O] (T : TailFamily I O) {E : Type}
    [NormedAddCommGroup E] [ProperSpace E] (X : (ℝ × ℝ) × ℝ → E)
    (hX : AEStronglyMeasurable X ((volume.restrict K.rect).prod volume)) (R : ℝ)
    (hR : ∀ p ∈ K.rect, ∀ θ : ℝ, ‖X (p, θ)‖ ≤ R) (Φ : (i : I) → O → Fin (T.dim i) → E → ℂ)
    (hΦ : ∀ i o c, Continuous (Φ i o c)) (hm : ∀ i o c p θ, T.mult i o c p θ = Φ i o c (X (p, θ))) :
    IsTailRegular K T where
  mult_measurable i o c := by
    have e : (fun q : (ℝ × ℝ) × ℝ => T.mult i o c q.1 q.2) = fun q => Φ i o c (X q) :=
      funext (fun q => hm i o c q.1 q.2)
    rw [e]
    exact (hΦ i o c).comp_aestronglyMeasurable hX
  mult_bounded i o c := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn (hΦ i o c).continuousOn
    exact ⟨C, fun p hp θ => by
      rw [hm]
      exact hC _ (mem_closedBall_zero_iff.mpr (hR p hp θ))⟩

theorem entry_meas (hcyl : CylinderCompStatement) (K : CellBox) (f : Space → (Space →L[ℝ] Space))
    (hf : AEStronglyMeasurable f volume) (a b : Fin 3) :
    AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => ((frameMat q.2 (f (cylPoint q.1.1 q.2 q.1.2)) a b : ℝ) : ℂ))
      ((volume.restrict K.rect).prod volume) := by
  have hac : (volume.restrict K.rect).prod (volume : Measure ℝ) ≪ (volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ) :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).prod (Measure.AbsolutelyContinuous.refl _)
  have h0 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => f (cylPoint q.1.1 q.2 q.1.2))
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact hcyl f hf
  have h1 := h0.mono_ac hac
  have h2 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => (f (cylPoint q.1.1 q.2 q.1.2), q.2))
      ((volume.restrict K.rect).prod volume) := h1.prodMk continuous_snd.aestronglyMeasurable
  have hcont : Continuous (fun x : (Space →L[ℝ] Space) × ℝ => ((frameMat x.2 x.1 a b : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (frameMat_continuous a b)
  have h3 := hcont.comp_aestronglyMeasurable h2
  exact h3

theorem rHat_bound (K : CellBox) (hK : IsCellBox K) (p : ℝ × ℝ) (hp : p ∈ K.rect) :
    |CellScalars.rHat K p| ≤ max 1 K.r₂ := by
  have h0 : 0 ≤ p.1 := hK.r_order.1.trans hp.1.1
  unfold CellScalars.rHat CellBox.lineWeight
  split_ifs
  · rw [abs_div]
    exact (div_self_le_one _).trans (le_max_left _ _)
  · rw [div_one, abs_of_nonneg h0]
    exact hp.1.2.trans (le_max_right _ _)

theorem mat_bound (M : Space →L[ℝ] Space) (C : ℝ) (hM : ‖M‖ ≤ C) (θ : ℝ) :
    ‖(fun a b => ((frameMat θ M a b : ℝ) : ℂ) : Fin 3 → Fin 3 → ℂ)‖ ≤ 4 * C := by
  have hC : 0 ≤ 4 * C := by linarith [norm_nonneg M]
  refine (pi_norm_le_iff_of_nonneg hC).mpr (fun a => (pi_norm_le_iff_of_nonneg hC).mpr (fun b => ?_))
  rw [Complex.norm_real]
  linarith [frameMat_bound θ M a b]

end MeshFarRegularInternal

open MeshFarRegularInternal in
theorem farRegular_of (hcyl : CylinderCompStatement) : FarRegularStatement := by
  intro α hα1 hα2 k N c hc K S F hK hsol hS
  obtain ⟨Cm, hCm⟩ := hc.model_bounded
  have hmS := hc.model_measurable.2.2.1
  have hmG := hc.model_measurable.2.2.2
  have hin : ∀ p ∈ K.rect, ∀ θ : ℝ, cylPoint p.1 θ p.2 ∈ c.cellRegion := fun p hp θ => hsol (cyl_solid hK hp θ)
  have hSm : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => CellScalars.strainAt c q.1 q.2)
      ((volume.restrict K.rect).prod volume) :=
    aestronglyMeasurable_pi_pi_of_forall (fun a b => entry_meas hcyl K c.modelStrain hmS a b)
  have hGm : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => CellScalars.curlGradAt c q.1 q.2)
      ((volume.restrict K.rect).prod volume) :=
    aestronglyMeasurable_pi_pi_of_forall (fun a b => entry_meas hcyl K c.modelCurlGrad hmG a b)
  have hSb : ∀ p ∈ K.rect, ∀ θ : ℝ, ‖CellScalars.strainAt c p θ‖ ≤ 4 * Cm :=
    fun p hp θ => mat_bound _ Cm (hCm _ (hin p hp θ)).2.2.1 θ
  have hGb : ∀ p ∈ K.rect, ∀ θ : ℝ, ‖CellScalars.curlGradAt c p θ‖ ≤ 4 * Cm :=
    fun p hp θ => mat_bound _ Cm (hCm _ (hin p hp θ)).2.2.2 θ
  have hρ1 : Measurable (fun q : (ℝ × ℝ) × ℝ => ((CellScalars.rHat K q.1 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp ((rHat_measurable K).comp measurable_fst)
  have hρ2 : Measurable (fun q : (ℝ × ℝ) × ℝ => ((q.1.1 * CellScalars.rHat K q.1 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp ((measurable_fst.comp measurable_fst).mul ((rHat_measurable K).comp measurable_fst))
  refine ⟨?_, ?_, ?_⟩
  · refine regular_of K _ (fun q => (((CellScalars.rHat K q.1 : ℝ) : ℂ), CellScalars.strainAt c q.1 q.2,
      CellScalars.curlGradAt c q.1 q.2))
      (hρ1.aestronglyMeasurable.prodMk (hSm.prodMk hGm)) (max (max 1 K.r₂) (4 * Cm)) ?_
      (fun i o c' x => x.1 * (if i = 0 then -curlAdj (matVec x.2.1 (CellScalars.unitVec3 c')) o.1 o.2
        else (1 / 2 : ℂ) * couplingMap x.2.2 (CellScalars.unitVec3 c') o.1 o.2)) ?_ (fun i o c' p θ => rfl)
    · intro p hp θ
      refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact (rHat_bound K hK p hp).trans (le_max_left _ _)
      · exact (hSb p hp θ).trans (le_max_right _ _)
      · exact (hGb p hp θ).trans (le_max_right _ _)
    · intro i o c'
      by_cases hi : i = 0
      · simp only [hi, ite_true]
        unfold curlAdj matVec
        fun_prop
      · simp only [hi, ite_false]
        unfold couplingMap bracketMat
        fun_prop
  · refine regular_of K _ (fun q => (((CellScalars.rHat K q.1 : ℝ) : ℂ), CellScalars.strainAt c q.1 q.2,
      CellScalars.curlGradAt c q.1 q.2))
      (hρ1.aestronglyMeasurable.prodMk (hSm.prodMk hGm)) (max (max 1 K.r₂) (4 * Cm)) ?_
      (fun _ o e x => x.1 * waveActionVelocity x.2.2 (CellScalars.unitMat e) o) ?_ (fun i o e p θ => rfl)
    · intro p hp θ
      refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact (rHat_bound K hK p hp).trans (le_max_left _ _)
      · exact (hSb p hp θ).trans (le_max_right _ _)
      · exact (hGb p hp θ).trans (le_max_right _ _)
    · intro i o e
      unfold waveActionVelocity couplingAdj
      fun_prop
  · refine regular_of K _ (fun q => (((q.1.1 * CellScalars.rHat K q.1 : ℝ) : ℂ), CellScalars.strainAt c q.1 q.2,
      CellScalars.curlGradAt c q.1 q.2))
      (hρ2.aestronglyMeasurable.prodMk (hSm.prodMk hGm)) (max (K.r₂ * max 1 K.r₂) (4 * Cm)) ?_
      (fun _ o e x => x.1 * waveActionVelocity x.2.2 (CellScalars.unitMat e) o) ?_ (fun i o e p θ => rfl)
    · intro p hp θ
      refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have h0 : 0 ≤ p.1 := hK.r_order.1.trans hp.1.1
        rw [abs_of_nonneg h0]
        exact (mul_le_mul hp.1.2 (rHat_bound K hK p hp) (abs_nonneg _) (h0.trans hp.1.2)).trans (le_max_left _ _)
      · exact (hSb p hp θ).trans (le_max_right _ _)
      · exact (hGb p hp θ).trans (le_max_right _ _)
    · intro i o e
      unfold waveActionVelocity couplingAdj
      fun_prop

end CellAnalysis

end CellCert

end Breakdown
