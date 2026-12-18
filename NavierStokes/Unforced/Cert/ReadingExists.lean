/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.Nodes
public import NavierStokes.Unforced.Cert.JointRepresentative
public import NavierStokes.Unforced.Cert.SliceFields
public import NavierStokes.Unforced.Cert.PeriodIntegral
public import NavierStokes.Unforced.Cert.HalfOrderGraphMem
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Lp.Functions
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# Every element of `XX` has a reading: fields on `ℝ × ℝ³` with weak derivatives

An element `u` of `XX` is a class of curves on the Fourier side, while the weak equation and the
estimates of a certificate are about a velocity, its gradient and its second derivative as functions
of `(σ, y)`. `Breakdown.Cert.exists_reading` constructs them: every `u` in `XX` has fields `v`, `G`,
`H` on `ℝ × ℝ³` with `IsReadingOf u v G H` and `∫₀¹∫ ‖H‖² ≤ ‖secondCLM u‖²`. This is the proposition
`ReadingExistsHolds`, proved without a hypothesis, and `NavierStokes.Unforced.Cert.SliceReading`
reuses the lemmas on one slice.

## Motivation

An element `u` of `XX` is a class of curves on the Fourier side. The weak equation and the
estimates of a certificate are about functions of `(σ, y)`: a velocity, its gradient and its
second derivative. This module constructs them. It is a tool of the fixed point of a
certificate (question `unforced`), used in the chains certificate and cell.

## The idea

Apply to `u` the continuous linear maps `velocity ∘ gradPart`, with values in `L⁶`, and
`partialX j ∘ gradPart` and `partialX i ∘ derivX j ∘ secondPart`, with values in `L²`. Here
`derivX j` is the multiplier `iξⱼ/|ξ|`. Each image is an element of `L²(circle; Lᵖ(ℝ³))` and
has a jointly measurable representative of period one in the time. At almost every time the
slice is an element of `XBar`, whose second part is `2π|ξ|` times its gradient part. So the
first field has the second as weak gradient, the columns of the second have the third as
weak gradients, the trace of the third is minus the second part in physical space, and
`∫ |H|² ≤ ‖secondPart‖²`.

## Main results

* **construction** `Breakdown.Cert.exists_reading`: every `u` in `XX` has fields `v`, `G`, `H`
  on `ℝ × ℝ³` with `IsReadingOf u v G H` and `∫₀¹∫ ‖H‖² ≤ ‖secondCLM u‖²`.
* **all** `Breakdown.Cert.readingExistsHolds_proof`: the proposition `ReadingExistsHolds`,
  which is the previous statement.
* **all** `Breakdown.Cert.Internal.ReadingExists.slice_reading`: one time. Let `x`, `k` in `X`
  with `IsHalfSspOf x k`, and let `v'`, `g' j`, `h' i j` be almost everywhere equal to
  `velocity x`, `partialX j x` and `partialX i (derivX j k)`. Then the matrix field of the
  `g' j` is the weak gradient of `v'`, its columns have the weak gradients given by the
  `h' i j`, the trace of the second derivative field is `-toPhys k` almost everywhere, and
  the integral of its squared norm is at most `‖k‖²`.
* **all** `Breakdown.Cert.Internal.ReadingExists.weakGradient_velocity`,
  `Breakdown.Cert.Internal.ReadingExists.weakGradient_partial`: the velocity of `x` has the
  weak gradient with columns `partialX j x`; if `IsHalfSspOf x k`, then `partialX j x` has
  the weak gradient with columns `partialX i (derivX j k)`.
* **construction** `Breakdown.Cert.Internal.ReadingExists.exists_slice_representative`: for a
  continuous linear `L : E → Lᵖ(ℝ³; F)` and `u` in `L²(circle; E)` there is a measurable
  `f(σ, y)` of period one with `f(σ, ·) = L (u σ)` almost everywhere, for almost every `σ`.
* **general lemma** `Breakdown.Cert.Internal.ReadingExists.ofReal_norm_compLpL_sq`: for a continuous
  linear `L` and `u` in `L²(circle; E)`, `‖L ∘ u‖² = ∫ ‖L (u t)‖² dt`.

Four further lemmas are steps of these proofs.

## Relations

`Breakdown.Cert.IsReadingOf` and `Breakdown.Cert.readingOf` are defined in
`NavierStokes.Unforced.Cert.Basic`. The module uses `Breakdown.Cert.exists_joint_representative`,
`Breakdown.Cert.halfSsp_of_xbar`, the matrix fields of `NavierStokes.Unforced.Cert.SliceFields`
and `Breakdown.WeakProfile.velocityWeakGradient_holds`. The result is used by
`NavierStokes.Unforced.Cert.Main`, `NavierStokes.Unforced.Cert.ExtendedMain` and
`NavierStokes.Unforced.Cert.ConvectionTail`; `NavierStokes.Unforced.Cert.SliceReading`,
`NavierStokes.Unforced.Cert.ProductBound` and `NavierStokes.Unforced.Cert.ProductPairing`
use the lemmas on one slice.

The module uses the shared lemma `Breakdown.isWeakGradient_congr` of
`NavierStokes.Unforced.Space.Measure`.

## What stays open

Nothing: `ReadingExistsHolds` is proved for every `u`, without a hypothesis. A reading is
determined only almost everywhere; `readingOf u` is one reading, taken by choice.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace Breakdown.Cert

open Freq Internal.SliceFields

namespace Internal.ReadingExists

theorem gradField_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p q : Fin 3 → Space → F} (h : ∀ j, p j =ᵐ[volume] q j) :
    gradField p =ᵐ[volume] gradField q := by
  filter_upwards [ae_all_iff.2 h] with y hy
  simp only [gradField, hy]

theorem aestronglyMeasurable_gradField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (ℝ × Space)} {p : Fin 3 → ℝ → Space → F}
    (hp : ∀ j, AEStronglyMeasurable (fun z : ℝ × Space => p j z.1 z.2) μ) :
    AEStronglyMeasurable (fun z : ℝ × Space => gradField (fun j => p j z.1) z.2) μ := by
  have h : (fun z : ℝ × Space => gradField (fun j => p j z.1) z.2) = fun z =>
      ∑ j : Fin 3, ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space F (EuclideanSpace.proj j : Space →L[ℝ] ℝ) (p j z.1 z.2) := by
    funext z
    simp [gradField]
  rw [h]
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space F (EuclideanSpace.proj j : Space →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable (hp j)

theorem weakGradient_velocity (x : X) :
    IsWeakGradient (velocity x : Space → Space) (gradField fun j => (partialX j x : Space → Space)) :=
  ⟨(Lp.memLp (velocity x)).locallyIntegrable (by norm_num),
    (memLp_gradField fun j => Lp.memLp (partialX j x)).locallyIntegrable (by norm_num),
    fun φ hφ i => by
      simp only [gradField_unit]
      exact WeakProfile.velocityWeakGradient_holds x φ hφ i⟩

theorem weakGradient_partial (x k : X) (h : IsHalfSspOf x k) (j : Fin 3) :
    IsWeakGradient (partialX j x : Space → Space)
      (gradField fun i => (partialX i (derivX j k) : Space → Space)) :=
  ⟨(Lp.memLp (partialX j x)).locallyIntegrable (by norm_num),
    (memLp_gradField fun i => Lp.memLp (partialX i (derivX j k))).locallyIntegrable (by norm_num),
    fun φ hφ i => by
      simp only [gradField_unit]
      rw [WeakProfile.velocityWeakGradient_holds (derivX j k) φ hφ i]
      congr 1
      apply integral_congr_ae
      filter_upwards [velocityInverts_holds _ _ (halfSsp_derivX j h)] with y hy
      rw [hy, partialX_eq]⟩

/-- If `IsHalfSspOf x k`, fields equal almost everywhere to `velocity x` and to partial derivatives
of `x` and `k` are linked by weak gradients. Let `v'`, `g' j`, `h' i j` equal `velocity x`,
`partialX j x`, `partialX i (derivX j k)` almost everywhere: then `gradField g'` is the weak
gradient of `v'`, and the columns of `gradField g'` have the weak gradients given by
`secondDerivField h'`. The trace of `secondDerivField h'` is `-toPhys k` almost everywhere, and the
integral of `‖secondDerivField h' y‖ ^ 2` is at most `‖k‖ ^ 2`. -/
theorem slice_reading (x k : X) (hxk : IsHalfSspOf x k) (v' : Space → Space)
    (g' : Fin 3 → Space → Space) (h' : Fin 3 → Fin 3 → Space → Space)
    (hv : v' =ᵐ[volume] (velocity x : Space → Space))
    (hg : ∀ j, g' j =ᵐ[volume] (partialX j x : Space → Space))
    (hh : ∀ i j, h' i j =ᵐ[volume] (partialX i (derivX j k) : Space → Space)) :
    IsWeakGradient v' (gradField g') ∧
      (∀ j : Fin 3, IsWeakGradient (fun y => gradField g' y (unitVector j))
        (fun y => (secondDerivField h' y).flip (unitVector j))) ∧
      (fun y => secondDerivTrace (secondDerivField h' y)) =ᵐ[volume]
        (fun y => -(toPhys (k : L2C) : Space → Space) y) ∧
      ∫⁻ y, ENNReal.ofReal (‖secondDerivField h' y‖ ^ 2) ≤ ENNReal.ofReal (‖k‖ ^ 2) := by
  refine ⟨isWeakGradient_congr (weakGradient_velocity x) hv.symm (gradField_ae hg).symm,
    fun j => ?_, ?_, ?_⟩
  · refine isWeakGradient_congr (weakGradient_partial x k hxk j) ?_ ?_
    · filter_upwards [hg j] with y hy
      rw [gradField_unit, hy]
    · filter_upwards [gradField_ae fun i => hh i j] with y hy
      rw [flip_secondDerivField, hy]
  · filter_upwards [ae_all_iff.2 fun j => hh j j,
      Lp.coeFn_finsetSum Finset.univ (fun j : Fin 3 => partialX j (derivX j k)),
      Lp.coeFn_neg (toPhys (k : L2C))] with y hy h1 h2
    calc secondDerivTrace (secondDerivField h' y) = ∑ j : Fin 3, h' j j y := secondDerivTrace_secondDerivField h' y
      _ = ∑ j : Fin 3, (partialX j (derivX j k) : Space → Space) y :=
          Finset.sum_congr rfl fun j _ => hy j
      _ = ((∑ j : Fin 3, partialX j (derivX j k) : L2R) : Space → Space) y := by
          rw [h1, Finset.sum_apply]
      _ = ((-toPhys (k : L2C) : L2R) : Space → Space) y := by rw [sum_partialX_derivX]
      _ = -(toPhys (k : L2C) : Space → Space) y := by rw [h2, Pi.neg_apply]
  · have hnn : ∀ y, ENNReal.ofReal (‖secondDerivField h' y‖ ^ 2) ≤
        ENNReal.ofReal (∑ i : Fin 3, ∑ j : Fin 3, ‖h' i j y‖ ^ 2) := fun y =>
      ENNReal.ofReal_le_ofReal (by simpa only [secondDerivField_unit] using norm_secondDerivField_sq_le h' y)
    have hint : Integrable (fun y => ∑ i : Fin 3, ∑ j : Fin 3,
        ‖(partialX i (derivX j k) : Space → Space) y‖ ^ 2) volume :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_norm_sq_L2R _
    have hval : ∫ y, ∑ i : Fin 3, ∑ j : Fin 3, ‖(partialX i (derivX j k) : Space → Space) y‖ ^ 2 =
        ‖k‖ ^ 2 := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_norm_sq_L2R _]
      rw [Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => integrable_norm_sq_L2R _]
      simp only [Breakdown.Freq.Internal.BilinCompact.integral_sq_norm]
      rw [Finset.sum_comm]
      simp only [sum_norm_partialX_sq]
      exact sum_norm_derivX_sq k
    have hae : (fun y => ENNReal.ofReal (∑ i : Fin 3, ∑ j : Fin 3, ‖h' i j y‖ ^ 2)) =ᵐ[volume]
        fun y => ENNReal.ofReal (∑ i : Fin 3, ∑ j : Fin 3,
          ‖(partialX i (derivX j k) : Space → Space) y‖ ^ 2) := by
      filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => hh i j] with y hy
      simp only [hy]
    calc ∫⁻ y, ENNReal.ofReal (‖secondDerivField h' y‖ ^ 2)
        ≤ ∫⁻ y, ENNReal.ofReal (∑ i : Fin 3, ∑ j : Fin 3, ‖h' i j y‖ ^ 2) := lintegral_mono hnn
      _ = ∫⁻ y, ENNReal.ofReal (∑ i : Fin 3, ∑ j : Fin 3,
            ‖(partialX i (derivX j k) : Space → Space) y‖ ^ 2) := lintegral_congr_ae hae
      _ = ENNReal.ofReal (∫ y, ∑ i : Fin 3, ∑ j : Fin 3,
            ‖(partialX i (derivX j k) : Space → Space) y‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      _ = ENNReal.ofReal (‖k‖ ^ 2) := by rw [hval]

theorem ae_slice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : E →L[ℝ] Lp (α := Space) F p)
    (u : Lp (α := UnitAddCircle) E 2) (f : ℝ → Space → F)
    (hf : ∀ᵐ σ : ℝ, ((ContinuousLinearMap.compLpL 2 volume L u (σ : UnitAddCircle) :
      Lp (α := Space) F p) : Space → F) =ᵐ[volume] f σ) :
    ∀ᵐ σ : ℝ, f σ =ᵐ[volume] (L (u (σ : UnitAddCircle)) : Space → F) := by
  have h1 := (ae_coe_iff (fun t => ContinuousLinearMap.compLpL 2 volume L u t = L (u t))).1
    (ContinuousLinearMap.coeFn_compLpL L u)
  filter_upwards [h1, hf] with σ h1 h2
  rw [h1] at h2
  exact h2.symm

theorem ofReal_norm_sq_eq {E : Type*} [NormedAddCommGroup E] (f : Lp (α := UnitAddCircle) E 2) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow,
    ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f)),
    sq_eLpNorm_two _ _ (Lp.aestronglyMeasurable f)]
  congr 1
  funext t
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- For a continuous linear `L` and `u` in `L²(circle; E)`, `‖L ∘ u‖² = ∫ ‖L (u t)‖² dt`. -/
theorem ofReal_norm_compLpL_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (u : Lp (α := UnitAddCircle) E 2) :
    ENNReal.ofReal (‖ContinuousLinearMap.compLpL 2 volume L u‖ ^ 2) =
      ∫⁻ t, ENNReal.ofReal (‖L (u t)‖ ^ 2) := by
  rw [ofReal_norm_sq_eq]
  refine lintegral_congr_ae ((ContinuousLinearMap.coeFn_compLpL L u).mono fun t ht => ?_)
  simp only [ht]

/-- For a continuous linear `L : E → Lᵖ(ℝ³; F)` and `u` in `L²(circle; E)` there is a field
`f(σ, y)` of period one in `σ` that represents `L ∘ u`. For almost every `σ`, `f σ = L (u σ)` almost
everywhere, and `f` is almost everywhere strongly measurable in `(σ, y)`. Here `1 ≤ p` and `F` is
complete. -/
theorem exists_slice_representative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : E →L[ℝ] Lp (α := Space) F p) (u : Lp (α := UnitAddCircle) E 2) :
    ∃ f : ℝ → Space → F, AEStronglyMeasurable (fun z : ℝ × Space => f z.1 z.2) volume ∧
      IsTimePeriodic f ∧ ∀ᵐ σ : ℝ, f σ =ᵐ[volume] (L (u (σ : UnitAddCircle)) : Space → F) := by
  have hc := exists_joint_representative (ContinuousLinearMap.compLpL 2 volume L u)
  obtain ⟨f, hm, hp, ha⟩ := hc
  exact ⟨f, hm, hp, ae_slice L u f ha⟩

end Internal.ReadingExists

open Internal.ReadingExists

/-- Every `u` in `XX` has fields `v`, `G`, `H` on `ℝ × ℝ³` with `IsReadingOf u v G H` and
`∫₀¹∫ ‖H‖² ≤ ‖secondCLM u‖²`. -/
theorem exists_reading (u : XX) : ∃ v G H, IsReadingOf u v G H ∧
    periodLIntegral (fun σ y => ‖H σ y‖ ^ 2) ≤ ENNReal.ofReal (‖secondCLM u‖ ^ 2) := by
  have hv := exists_slice_representative (velocity ∘L gradPart) u
  obtain ⟨v, hvm, hvp, eA⟩ := hv
  have hg := fun j : Fin 3 => exists_slice_representative (partialX j ∘L gradPart) u
  choose g hgm hgp eB using hg
  have hh := fun i j : Fin 3 => exists_slice_representative (partialX i ∘L derivX j ∘L secondPart) u
  choose h hhm hhp eC using hh
  have eB' := ae_all_iff.2 eB
  have eC' := ae_all_iff.2 fun i => ae_all_iff.2 (eC i)
  have hmeas : AEMeasurable (fun t : UnitAddCircle => ENNReal.ofReal (‖secondPart (u t)‖ ^ 2)) volume :=
    ((secondPart.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)).norm.aemeasurable.pow_const 2).ennreal_ofReal
  refine ⟨v, fun σ y => gradField (fun j => g j σ) y, fun σ y => secondDerivField (fun i j => h i j σ) y,
    ⟨hvm, aestronglyMeasurable_gradField hgm,
      aestronglyMeasurable_gradField (p := fun i σ y => gradField (fun j => h i j σ) y)
        fun i => aestronglyMeasurable_gradField fun j => hhm i j,
      hvp, fun σ y => ?_, fun σ y => ?_, eA, ?_, ?_, ?_⟩, ?_⟩
  · show gradField (fun j => g j (σ + 1)) y = gradField (fun j => g j σ) y
    congr 1
    funext j y'
    exact hgp j σ y'
  · show secondDerivField (fun i j => h i j (σ + 1)) y = secondDerivField (fun i j => h i j σ) y
    congr 1
    funext i j y'
    exact hhp i j σ y'
  · filter_upwards [eA, eB', eC'] with σ hA hB hC
    exact (slice_reading (gradPart (u σ)) (secondPart (u σ)) (halfSsp_of_xbar (u σ)) _ _ _
      hA hB hC).1
  · filter_upwards [eA, eB', eC'] with σ hA hB hC
    exact (slice_reading (gradPart (u σ)) (secondPart (u σ)) (halfSsp_of_xbar (u σ)) _ _ _
      hA hB hC).2.1
  · filter_upwards [eA, eB', eC'] with σ hA hB hC
    exact (slice_reading (gradPart (u σ)) (secondPart (u σ)) (halfSsp_of_xbar (u σ)) _ _ _
      hA hB hC).2.2.1
  · unfold periodLIntegral
    calc ∫⁻ σ in Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖secondDerivField (fun i j => h i j σ) y‖ ^ 2)
        ≤ ∫⁻ σ in Icc (0 : ℝ) 1, ENNReal.ofReal (‖secondPart (u (σ : UnitAddCircle))‖ ^ 2) := by
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [eA, eB', eC'] with σ hA hB hC
          exact (slice_reading (gradPart (u σ)) (secondPart (u σ)) (halfSsp_of_xbar (u σ)) _ _ _
            hA hB hC).2.2.2
      _ = ∫⁻ t, ENNReal.ofReal (‖secondPart (u t)‖ ^ 2) := lintegral_Icc_coe_addCircle (fun t => ENNReal.ofReal (‖secondPart (u t)‖ ^ 2))
      _ = ENNReal.ofReal (‖secondCLM u‖ ^ 2) := (ofReal_norm_compLpL_sq secondPart u).symm

/-- The proposition `ReadingExistsHolds` holds: every `u` in `XX` has fields `v`, `G`, `H` on
`ℝ × ℝ³` with `IsReadingOf u v G H` and `∫₀¹∫ ‖H‖² ≤ ‖secondCLM u‖²`. -/
theorem readingExistsHolds_proof : ReadingExistsHolds := fun u => exists_reading u

end Breakdown.Cert
