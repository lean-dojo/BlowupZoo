/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof
public import NavierStokes.Unforced.Cert.CoerciveFrequencySeminormTransportModes
public import NavierStokes.Unforced.FracCell.AdjointConvectionPairingParts
import PDE.Analysis.MeasureTheory.Function.LocalL2
import PDE.Analysis.Scalar.ElementaryBounds
import PDE.Analysis.MeasureTheory.Integrability

/-!
# The remainder of the strong equation is orthogonal to divergence-free test fields

A perturbation solves the linearized equation only weakly, tested against divergence-free fields,
and no pressure appears. The main result is
`Breakdown.CertCell.Assembly.remainderAnnihilates_holds`: under `PressureFacts`, for a perturbation
and a right side `F` with `IsRightSide`, the remainder `strongRemainder` of the strong form
annihilates every divergence-free test field. `NavierStokes.Unforced.CertCell.CellLayerPartProofs`
uses it, with `Breakdown.CertCell.Assembly.remainderRegular_holds`, to recover the pressure.

## Motivation

A perturbation solves the linearized equation only in the weak sense: its right side `F` is
defined by testing with divergence-free fields (`IsRightSide`), and no pressure appears. The
cell calculus works with the strong form, which has a pressure gradient. This module proves
the first step: the remainder `F - (g - Δv + curl v × W + curl W × v + ∑ κᵢ bᵢ)` annihilates
every divergence-free space-time test field. It serves the cell calculus of the chain from a
cell system (question `unforced`): the recovery of the pressure.

## The idea

Pair the remainder with a divergence-free test field `φ` and compare with the weak identity,
which has the convection in the form `G·W + ∇W·v` and the term `⟨G, ∇φ⟩`. Two integrations by
parts close the gap. First, `H` is the weak gradient of `G`, so
`∫ ⟨G, ∇φ⟩ + ⟨tr H, φ⟩ = 0`. Second, `M x - (curl M) × x` paired with `ψ` is
`∑ M(eᵢ)_l x_l ψᵢ`; applied to `G`, `W` and to `∇W`, `v` the sum is the pairing of `φ` with the
gradient of `v·W`, which vanishes because `φ` is divergence free. The integrals exist because
the fields of a perturbation are locally integrable on space-time, `W` and `∇W` are bounded,
and `φ` has compact support. The library writes `secondDerivTrace H` for the Laplacian `Δv`
and calls the auxiliary forces `bᵢ` actuators.

## Main results

* **all** `Breakdown.CertCell.Assembly.remainderAnnihilates_holds`: the proposition
  `RemainderAnnihilatesHolds`. For all cell layer data with `PressureFacts`, a parameter of
  the certificate, a perturbation, multipliers `κ` and a measurable, time periodic right side
  `F` that is square integrable over a period and satisfies `IsRightSide`, the field
  `strongRemainder` is a space-time annihilator (`IsSpaceTimeAnnihilator`).
* **all** `Breakdown.CertCell.Assembly.Internal.RemainderAnnihilates.remainder_annihilates_of`:
  the same for any profile `W` with `IsWeakSecondDerivState` and any locally integrable fields
  `bᵢ`.
* **general lemma**
  `Breakdown.CertCell.Assembly.Internal.RemainderAnnihilates.second_derivative_pairing`: if each
  column of `Hs` is the weak gradient of the column of `Gs`, then `∫ (⟨Gs, ∇ψ⟩ + ⟨tr Hs, ψ⟩) = 0`
  for smooth `ψ` with compact support.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.RemainderAnnihilates.product_pairing`: if
  `Gs` is the weak gradient of `u`, `w` is `C¹` and `ψ` is smooth, divergence free with
  compact support, then `∫ ∑ (∂ᵢu_l w_l ψᵢ + ∂ᵢw_l u_l ψᵢ) = 0`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.RemainderAnnihilates.cross_identity`:
  `⟨M x - (curl M) × x, ψ⟩ = ∑ M(eᵢ)_l x_l ψᵢ` for a linear map `M` of `ℝ³`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.RemainderAnnihilates.weak_coord`: the weak
  gradient identity in coordinates, for a `C¹` scalar test function with compact support.

And 26 further lemmas: coordinates in `ℝ³`, derivatives of time slices of a function on
space-time, bounds and measurability of `matInner` and of `secondDerivTrace`.

## Relations

`Breakdown.CertCell.Assembly.RemainderAnnihilatesHolds`,
`Breakdown.CertCell.Assembly.strongRemainder` and
`Breakdown.CertCell.Assembly.IsSpaceTimeAnnihilator` are stated in
`NavierStokes.Unforced.CertCell.AssemblyStatements`. The module uses the local integrability
of the fields of a perturbation from
`NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof` and
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormTransportModes`.
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` uses `remainderAnnihilates_holds`; with
`Breakdown.CertCell.Assembly.remainderRegular_holds` and the statement that an annihilator is
a gradient it gives the recovery of the pressure.

The module uses the shared lemmas `PDE.Analysis.integrable_of_local_bound` of
`PDE.Analysis.MeasureTheory.Integrability`.

## What stays open

The weak equation `IsRightSide` and `PressureFacts` are hypotheses. The module does not show
that the remainder is a gradient; that is `AnnihilatorGradientHolds` and
`HarmonicAnnihilatorHolds`, proved in other modules.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace Breakdown.CertCell.Assembly

open CellCalculus

namespace Internal.RemainderAnnihilates

/-- `⟨M x - (curl M) × x, ψ⟩ = ∑ M(eᵢ)_l x_l ψᵢ` for a linear map `M` of `ℝ³`. -/
theorem cross_identity (M : Space →L[ℝ] Space) (x ψ : Space) :
    inner ℝ (M x - crossVec (curlVec M) x) ψ =
      ∑ l : Fin 3, ∑ i : Fin 3, M (unitVector i) l * x l * ψ i := by
  rw [inner_eq_sum]
  simp only [PiLp.sub_apply, Breakdown.Coercive.EnergyIdentityInternal.apply_self M x, crossVec, curlVec, sum_unit_apply]
  simp only [Fin.sum_univ_three, alternatingSymbol]
  norm_num
  ring

theorem coord_contDiff {n : WithTop ℕ∞} {ψ : Space → Space} (hψ : ContDiff ℝ n ψ) (m : Fin 3) :
    ContDiff ℝ n (fun y => ψ y m) :=
  (EuclideanSpace.proj m : Space →L[ℝ] ℝ).contDiff.comp hψ

/-- If `g` is the weak gradient of `f`, then `∫ φ g(eᵢ)ₘ = -∫ ∂ᵢφ fₘ` for every `C¹` scalar function
`φ` with compact support. This is the identity of the definition in coordinates, for test functions
that are `C¹` and need not be smooth. -/
theorem weak_coord {f : Space → Space} {g : Space → (Space →L[ℝ] Space)} (h : IsWeakGradient f g)
    {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (i m : Fin 3) :
    ∫ y, φ y * g y (unitVector i) m = -∫ y, fderiv ℝ φ y (unitVector i) * f y m := by
  have hOf : SteadyCert.IsWeakGradientOf f g := fun ψ hψ j => by
    rw [h.2.2 ψ hψ j, neg_neg]
  have e := FracInternal.ConvectionPairing.weak_of_C1 h.1 i (locallyIntegrable_column h.2.1 i) hOf hφ hφc
  have hd : Continuous (fun y => fderiv ℝ φ y (unitVector i)) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc : HasCompactSupport (fun y => fderiv ℝ φ y (unitVector i)) :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℝ => L (unitVector i)) rfl
  have I1 : Integrable (fun y => φ y • g y (unitVector i)) volume :=
    (locallyIntegrable_column h.2.1 i).integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  have I2 : Integrable (fun y => fderiv ℝ φ y (unitVector i) • f y) volume :=
    h.1.integrable_smul_left_of_hasCompactSupport hd hdc
  have c1 := (EuclideanSpace.proj m : Space →L[ℝ] ℝ).integral_comp_comm I1
  have c2 := (EuclideanSpace.proj m : Space →L[ℝ] ℝ).integral_comp_comm I2
  simp only [map_smul, smul_eq_mul] at c1 c2
  have c3 := congrArg (EuclideanSpace.proj m : Space →L[ℝ] ℝ) e
  rw [map_neg, ← c1, ← c2] at c3
  simp at c3
  linarith


/-- If each column of `Hs` is the weak gradient of the column of `Gs`, then
`∫ (⟨Gs, ∇ψ⟩ + ⟨tr Hs, ψ⟩) = 0` for smooth `ψ` with compact support. -/
theorem second_derivative_pairing {Gs : Space → (Space →L[ℝ] Space)} {Hs : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hH : ∀ j : Fin 3, IsWeakGradient (fun y => Gs y (unitVector j)) (fun y => (Hs y).flip (unitVector j)))
    {ψ : Space → Space} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ y, (matInner (Gs y) (fderiv ℝ ψ y) + inner ℝ (secondDerivTrace (Hs y)) (ψ y)) = 0 := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hdiff : Differentiable ℝ ψ := hψ1.differentiable one_ne_zero
  have term : ∀ j m : Fin 3,
      Integrable (fun y => Gs y (unitVector j) m * fderiv ℝ (fun y => ψ y m) y (unitVector j)) volume ∧
      Integrable (fun y => Hs y (unitVector j) (unitVector j) m * ψ y m) volume ∧
      ∫ y, (Gs y (unitVector j) m * fderiv ℝ (fun y => ψ y m) y (unitVector j)
        + Hs y (unitVector j) (unitVector j) m * ψ y m) = 0 := by
    intro j m
    have hc := coord_contDiff hψ1 m
    have hcs := coord_hasCompactSupport hψc m
    have hd : Continuous (fun y => fderiv ℝ (fun y => ψ y m) y (unitVector j)) :=
      (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdc : HasCompactSupport (fun y => fderiv ℝ (fun y => ψ y m) y (unitVector j)) :=
      (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℝ => L (unitVector j)) rfl
    have I1 := MeasureTheory.LocallyIntegrable.integrable_mul_right_of_hasCompactSupport (loc_coord (hH j).1 m) hd hdc
    have hHl : LocallyIntegrable (fun y => Hs y (unitVector j) (unitVector j) m) volume := by
      have := loc_coord (locallyIntegrable_column (hH j).2.1 j) m
      simpa [ContinuousLinearMap.flip_apply] using this
    have I2 := MeasureTheory.LocallyIntegrable.integrable_mul_right_of_hasCompactSupport hHl hc.continuous hcs
    refine ⟨I1, I2, ?_⟩
    rw [integral_add I1 I2]
    have e := weak_coord (hH j) hc hcs j m
    simp only [ContinuousLinearMap.flip_apply] at e
    have e2 : ∫ y, Hs y (unitVector j) (unitVector j) m * ψ y m =
        ∫ y, ψ y m * Hs y (unitVector j) (unitVector j) m := by
      congr 1; funext y; ring
    have e3 : ∫ y, Gs y (unitVector j) m * fderiv ℝ (fun y => ψ y m) y (unitVector j) =
        ∫ y, fderiv ℝ (fun y => ψ y m) y (unitVector j) * Gs y (unitVector j) m := by
      congr 1; funext y; ring
    rw [e2, e3, e]
    ring
  have pt : ∀ y, matInner (Gs y) (fderiv ℝ ψ y) + inner ℝ (secondDerivTrace (Hs y)) (ψ y) =
      ∑ j : Fin 3, ∑ m : Fin 3, (Gs y (unitVector j) m * fderiv ℝ (fun y => ψ y m) y (unitVector j)
        + Hs y (unitVector j) (unitVector j) m * ψ y m) := by
    intro y
    simp only [matInner, secondDerivTrace, inner_eq_sum, PDE.Analysis.fderiv_coordinate (hdiff y), Fin.sum_univ_three, PiLp.add_apply]
    ring
  have hsum : ∀ j m : Fin 3, Integrable (fun y => Gs y (unitVector j) m * fderiv ℝ (fun y => ψ y m) y (unitVector j)
      + Hs y (unitVector j) (unitVector j) m * ψ y m) volume := fun j m => (term j m).1.add (term j m).2.1
  rw [integral_congr_ae (Filter.Eventually.of_forall pt)]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun m _ => hsum j m))]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_finsetSum _ (fun m _ => hsum j m)]
  exact Finset.sum_eq_zero fun m _ => (term j m).2.2

/-- If `Gs` is the weak gradient of `u`, `w` is `C¹` and `ψ` is smooth, divergence free with compact
support, then `∫ ∑ (∂ᵢu_l w_l ψᵢ + ∂ᵢw_l u_l ψᵢ) = 0`. -/
theorem product_pairing {u : Space → Space} {Gs : Space → (Space →L[ℝ] Space)} (hw : IsWeakGradient u Gs)
    {w : Space → Space} (hwC : ContDiff ℝ 1 w) {ψ : Space → Space} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hdiv : ∀ y, divergenceAt ψ y = 0) :
    ∫ y, ∑ l : Fin 3, ∑ i : Fin 3, (Gs y (unitVector i) l * w y l * ψ y i
      + fderiv ℝ w y (unitVector i) l * u y l * ψ y i) = 0 := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hψd : Differentiable ℝ ψ := hψ1.differentiable one_ne_zero
  have hwd : Differentiable ℝ w := hwC.differentiable one_ne_zero
  have hwD : Continuous (fun y => fderiv ℝ w y) := hwC.continuous_fderiv one_ne_zero
  have hψD : Continuous (fun y => fderiv ℝ ψ y) := hψ1.continuous_fderiv one_ne_zero
  have term : ∀ l i : Fin 3,
      Integrable (fun y => Gs y (unitVector i) l * w y l * ψ y i
        + fderiv ℝ w y (unitVector i) l * u y l * ψ y i) volume ∧
      Integrable (fun y => u y l * (w y l * fderiv ℝ ψ y (unitVector i) i)) volume ∧
      ∫ y, (Gs y (unitVector i) l * w y l * ψ y i + fderiv ℝ w y (unitVector i) l * u y l * ψ y i) =
        -∫ y, u y l * (w y l * fderiv ℝ ψ y (unitVector i) i) := by
    intro l i
    have hwl := coord_contDiff hwC l
    have hψi := coord_contDiff hψ1 i
    have hψs := coord_hasCompactSupport hψc i
    have hχC : ContDiff ℝ 1 (fun y => w y l * ψ y i) := hwl.mul hψi
    have hχs : HasCompactSupport (fun y => w y l * ψ y i) := hψs.mul_left
    have hχd : ∀ y, fderiv ℝ (fun y => w y l * ψ y i) y (unitVector i) =
        fderiv ℝ w y (unitVector i) l * ψ y i + w y l * fderiv ℝ ψ y (unitVector i) i := by
      intro y
      have hm : HasFDerivAt (fun y => w y l * ψ y i)
          (w y l • fderiv ℝ (fun y => ψ y i) y + ψ y i • fderiv ℝ (fun y => w y l) y) y :=
        ((hwl.differentiable one_ne_zero) y).hasFDerivAt.mul ((hψi.differentiable one_ne_zero) y).hasFDerivAt
      rw [hm.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul,
        PDE.Analysis.fderiv_coordinate (hwd y), PDE.Analysis.fderiv_coordinate (hψd y)]
      ring
    have e := weak_coord hw hχC hχs i l
    have cW : Continuous (fun y => fderiv ℝ w y (unitVector i) l * ψ y i) :=
      ((continuous_coord l).comp (hwD.clm_apply continuous_const)).mul hψi.continuous
    have cP : Continuous (fun y => w y l * fderiv ℝ ψ y (unitVector i) i) :=
      hwl.continuous.mul ((continuous_coord i).comp (hψD.clm_apply continuous_const))
    have sP : HasCompactSupport (fun y => w y l * fderiv ℝ ψ y (unitVector i) i) :=
      ((hψc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] Space => L (unitVector i) i) (by simp)).mul_left
    have I1 : Integrable (fun y => Gs y (unitVector i) l * (w y l * ψ y i)) volume :=
      MeasureTheory.LocallyIntegrable.integrable_mul_right_of_hasCompactSupport (loc_coord (locallyIntegrable_column hw.2.1 i) l) hχC.continuous hχs
    have I2 : Integrable (fun y => u y l * (fderiv ℝ w y (unitVector i) l * ψ y i)) volume :=
      MeasureTheory.LocallyIntegrable.integrable_mul_right_of_hasCompactSupport (loc_coord hw.1 l) cW hψs.mul_left
    have I3 : Integrable (fun y => u y l * (w y l * fderiv ℝ ψ y (unitVector i) i)) volume :=
      MeasureTheory.LocallyIntegrable.integrable_mul_right_of_hasCompactSupport (loc_coord hw.1 l) cP sP
    have eA : ∫ y, Gs y (unitVector i) l * (w y l * ψ y i) =
        -((∫ y, u y l * (fderiv ℝ w y (unitVector i) l * ψ y i))
          + ∫ y, u y l * (w y l * fderiv ℝ ψ y (unitVector i) i)) := by
      calc ∫ y, Gs y (unitVector i) l * (w y l * ψ y i)
          = ∫ y, (w y l * ψ y i) * Gs y (unitVector i) l := by congr 1; funext y; ring
        _ = -∫ y, fderiv ℝ (fun y => w y l * ψ y i) y (unitVector i) * u y l := e
        _ = -∫ y, (u y l * (fderiv ℝ w y (unitVector i) l * ψ y i)
              + u y l * (w y l * fderiv ℝ ψ y (unitVector i) i)) := by
            congr 2; funext y; rw [hχd y]; ring
        _ = _ := by rw [integral_add I2 I3]
    refine ⟨(I1.add I2).congr (Filter.Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring), I3, ?_⟩
    calc ∫ y, (Gs y (unitVector i) l * w y l * ψ y i + fderiv ℝ w y (unitVector i) l * u y l * ψ y i)
        = ∫ y, (Gs y (unitVector i) l * (w y l * ψ y i) + u y l * (fderiv ℝ w y (unitVector i) l * ψ y i)) := by
          congr 1; funext y; ring
      _ = _ := by rw [integral_add I1 I2, eA]; ring
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun i _ => (term l i).1))]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [integral_finsetSum _ (fun i _ => (term l i).1)]
  simp only [fun i => (term l i).2.2]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => (term l i).2.1), neg_eq_zero]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  have h := hdiv y
  simp only [divergenceAt, Fin.sum_univ_three] at h
  simp only [Fin.sum_univ_three, Pi.zero_apply]
  linear_combination (u y l * w y l) * h

theorem slice_fderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Space → E}
    (hf : ContDiff ℝ 1 (fun z : ℝ × Space => f z.1 z.2)) :
    (fun z : ℝ × Space => fderiv ℝ (f z.1) z.2) =
      fun z => (fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) z).comp (ContinuousLinearMap.inr ℝ ℝ Space) := by
  funext z
  exact Coercive.EnergyIdentityInternal.space_fderiv_eq _ (hf.differentiable one_ne_zero) z.1 z.2

theorem slice_fderiv_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Space → E}
    (hf : ContDiff ℝ 1 (fun z : ℝ × Space => f z.1 z.2)) (hs : HasCompactSupport (fun z : ℝ × Space => f z.1 z.2)) :
    HasCompactSupport (fun z : ℝ × Space => fderiv ℝ (f z.1) z.2) := by
  rw [slice_fderiv_eq hf]
  exact (hs.fderiv (𝕜 := ℝ)).comp_left
    (g := fun L : ℝ × Space →L[ℝ] E => L.comp (ContinuousLinearMap.inr ℝ ℝ Space))
    (ContinuousLinearMap.zero_comp _)

theorem slice_support {E : Type*} [NormedAddCommGroup E] {f : ℝ → Space → E}
    (hs : HasCompactSupport (fun z : ℝ × Space => f z.1 z.2)) (σ : ℝ) : HasCompactSupport (f σ) := by
  refine HasCompactSupport.intro (IsCompact.image hs continuous_snd) fun y hy => ?_
  exact image_eq_zero_of_notMem_tsupport (f := fun z : ℝ × Space => f z.1 z.2) (fun h => hy ⟨(σ, y), h, rfl⟩)

theorem entry_pairing_abs_le (M N : Space →L[ℝ] Space) : |matInner M N| ≤ 3 * ‖M‖ * ‖N‖ := by
  unfold matInner
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i : Fin 3, |inner ℝ (M (unitVector i)) (N (unitVector i))| ≤ ‖M‖ * ‖N‖ := fun i =>
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (Breakdown.SteadyCert.col_le M i) (Breakdown.SteadyCert.col_le N i) (norm_nonneg _) (norm_nonneg _))
  calc ∑ i : Fin 3, |inner ℝ (M (unitVector i)) (N (unitVector i))| ≤ ∑ _i : Fin 3, ‖M‖ * ‖N‖ :=
        Finset.sum_le_sum fun i _ => h i
    _ = 3 * ‖M‖ * ‖N‖ := by simp; ring

theorem entry_pairing_measurable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A B : X → (Space →L[ℝ] Space)}
    (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ) :
    AEStronglyMeasurable (fun x => matInner (A x) (B x)) μ := by
  have h := continuous_matInner.comp_aestronglyMeasurable (hA.prodMk hB)
  exact h

theorem trace_measurable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : X → (Space →L[ℝ] Space →L[ℝ] Space)} (hA : AEStronglyMeasurable A μ) :
    AEStronglyMeasurable (fun x => secondDerivTrace (A x)) μ := by
  have h := secondDerivTrace_continuous.comp_aestronglyMeasurable hA
  exact h

/-- The remainder of the strong equation annihilates every divergence-free space-time test field.
Here `W` is any profile with `IsWeakSecondDerivState`, the fields `b i` are locally integrable,
`(v, G, H, g)` is a perturbation, and `F` is measurable, time periodic, square integrable over a
period and satisfies `IsRightSide`. The proof pairs `strongRemainder` with a test field `φ`,
rewrites the cross products by `cross_identity`, and reduces to the weak identity `IsRightSide` plus
two integrals that vanish by `product_pairing` and `second_derivative_pairing`. -/
theorem remainder_annihilates_of {k : ℕ} {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {B : ℝ} (hW : CoerciveWeak.IsWeakSecondDerivState W HW B) {b : Fin k → ℝ → Space → Space}
    (hb : ∀ i, LocallyIntegrable (fun z : ℝ × Space => b i z.1 z.2) volume)
    {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hP : IsPerturbation Γ P v G H g) (κ : Fin k → ℝ) {F : ℝ → Space → Space}
    (hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) (hFper : IsTimePeriodic F)
    (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) (hRS : IsRightSide W b κ v G g F) :
    IsSpaceTimeAnnihilator (strongRemainder W b κ v G H g F) := by
  -- Fix a test field `φ`: smooth with compact support in space-time (`hφs`, `hφc`) and
  -- divergence-free at each time (`hφd`).
  intro φ hφ
  obtain ⟨hφs, hφc, hφd⟩ := hφ
  have hφ1 : ContDiff ℝ 1 (fun z : ℝ × Space => φ z.1 z.2) := hφs.of_le (by simp)
  have hΦc : Continuous (fun z : ℝ × Space => φ z.1 z.2) := hφs.continuous
  have hDc := joint_fderiv_continuous hφ1
  have hDs := slice_fderiv_support hφ1 hφc
  have hWc : Continuous (fun z : ℝ × Space => W z.1 z.2) := hW.smooth.continuous
  have hDWc := joint_fderiv_continuous hW.smooth
  -- Both `W` and its derivative are bounded by `|B|` (`hWb`, `hDWb`), by the decay in `hW`.
  have hB : 0 ≤ |B| := abs_nonneg B
  have hWb : ∀ σ y, ‖W σ y‖ ≤ |B| := fun σ y => by
    have hp : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    calc ‖W σ y‖ ≤ B / (1 + ‖y‖) := (hW.decay σ y).1
      _ ≤ |B| / (1 + ‖y‖) := div_le_div_of_nonneg_right (le_abs_self B) (by linarith)
      _ ≤ |B| := div_le_self hB hp
  have hDWb : ∀ σ y, ‖fderiv ℝ (W σ) y‖ ≤ |B| := fun σ y => by
    have hp : (1 : ℝ) ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg y])
    calc ‖fderiv ℝ (W σ) y‖ ≤ B / (1 + ‖y‖) ^ 2 := (hW.decay σ y).2.1
      _ ≤ |B| / (1 + ‖y‖) ^ 2 := div_le_div_of_nonneg_right (le_abs_self B) (by linarith)
      _ ≤ |B| := div_le_self hB hp
  -- The fields `v`, `G`, `H`, `g` are locally integrable by `hP`, and `F` because it is periodic
  -- with finite square integral over a period.
  have hvL := Coercive.Internal.PerturbationFacts.velocity_locallyIntegrable hP
  have hGL := Coercive.Internal.PerturbationFacts.gradient_locallyIntegrable hP
  have hHL := Coercive.Internal.PerturbationFacts.secondDeriv_locallyIntegrable hP
  have hgL := Coercive.FrequencySeminorm.Internal.derivative_locallyIntegrable hP
  have hFL : LocallyIntegrable (fun z : ℝ × Space => F z.1 z.2) volume := by
    have hn := locallyIntegrable_of_periodic_sq (fun σ y => ‖F σ y‖)
      hFm.norm (fun σ y => by simp only [hFper σ y]) hF2
    exact hn.mono hFm (Filter.Eventually.of_forall fun z => by simp)
  have cφ : Continuous (fun z : ℝ × Space => ‖φ z.1 z.2‖) := hΦc.norm
  have sφ : HasCompactSupport (fun z : ℝ × Space => ‖φ z.1 z.2‖) := hφc.norm
  have cD : Continuous (fun z : ℝ × Space => ‖fderiv ℝ (φ z.1) z.2‖) := hDc.norm
  have sD : HasCompactSupport (fun z : ℝ × Space => ‖fderiv ℝ (φ z.1) z.2‖) := hDs.norm
  have mΦ := hΦc.aestronglyMeasurable (μ := volume)
  have mW := hWc.aestronglyMeasurable (μ := volume)
  have mDW := hDWc.aestronglyMeasurable (μ := volume)
  have mG := hGL.aestronglyMeasurable
  have mv := hvL.aestronglyMeasurable
  -- The pairings with `φ` and its derivative are integrable, each dominated by a locally integrable
  -- field times a continuous function of compact support.
  have iX1 : Integrable (fun z : ℝ × Space => inner ℝ (F z.1 z.2) (φ z.1 z.2)) volume :=
    integrable_of_local_bound hFL cφ sφ (hFm.inner mΦ) zero_le_one fun z => by
      rw [one_mul]; exact abs_real_inner_le_norm _ _
  have ig : Integrable (fun z : ℝ × Space => inner ℝ (g z.1 z.2) (φ z.1 z.2)) volume :=
    integrable_of_local_bound hgL cφ sφ (hgL.aestronglyMeasurable.inner mΦ) zero_le_one fun z => by
      rw [one_mul]; exact abs_real_inner_le_norm _ _
  have iGW : Integrable (fun z : ℝ × Space => inner ℝ (G z.1 z.2 (W z.1 z.2)) (φ z.1 z.2)) volume := by
    have m : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2 (W z.1 z.2)) volume :=
      (continuous_fst.clm_apply continuous_snd :
        Continuous fun p : (Space →L[ℝ] Space) × Space => p.1 p.2).comp_aestronglyMeasurable (mG.prodMk mW)
    refine integrable_of_local_bound hGL cφ sφ (m.inner mΦ) hB fun z => ?_
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖G z.1 z.2 (W z.1 z.2)‖ * ‖φ z.1 z.2‖ ≤ (‖G z.1 z.2‖ * |B|) * ‖φ z.1 z.2‖ :=
          mul_le_mul_of_nonneg_right (((G z.1 z.2).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hWb _ _) (norm_nonneg _))) (norm_nonneg _)
      _ = |B| * ‖G z.1 z.2‖ * ‖φ z.1 z.2‖ := by ring
  have iDWv : Integrable (fun z : ℝ × Space => inner ℝ (fderiv ℝ (W z.1) z.2 (v z.1 z.2)) (φ z.1 z.2)) volume := by
    have m : AEStronglyMeasurable (fun z : ℝ × Space => fderiv ℝ (W z.1) z.2 (v z.1 z.2)) volume :=
      (continuous_fst.clm_apply continuous_snd :
        Continuous fun p : (Space →L[ℝ] Space) × Space => p.1 p.2).comp_aestronglyMeasurable (mDW.prodMk mv)
    refine integrable_of_local_bound hvL cφ sφ (m.inner mΦ) hB fun z => ?_
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖fderiv ℝ (W z.1) z.2 (v z.1 z.2)‖ * ‖φ z.1 z.2‖ ≤ (|B| * ‖v z.1 z.2‖) * ‖φ z.1 z.2‖ :=
          mul_le_mul_of_nonneg_right (((fderiv ℝ (W z.1) z.2).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hDWb _ _) (norm_nonneg _))) (norm_nonneg _)
      _ = |B| * ‖v z.1 z.2‖ * ‖φ z.1 z.2‖ := by ring
  have iK : Integrable (fun z : ℝ × Space => inner ℝ (∑ i, κ i • b i z.1 z.2) (φ z.1 z.2)) volume := by
    have each : ∀ i, Integrable (fun z : ℝ × Space => κ i * inner ℝ (b i z.1 z.2) (φ z.1 z.2)) volume :=
      fun i => integrable_of_local_bound (hb i) cφ sφ
        (((hb i).aestronglyMeasurable.inner mΦ).const_mul (κ i)) (abs_nonneg (κ i)) fun z => by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    refine (integrable_finsetSum Finset.univ fun i _ => each i).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [sum_inner, real_inner_smul_left]
  have mFr : AEStronglyMeasurable (fun z : ℝ × Space => matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) volume :=
    entry_pairing_measurable mG hDc.aestronglyMeasurable
  have iFr : Integrable (fun z : ℝ × Space => matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) volume :=
    integrable_of_local_bound hGL cD sD mFr (by norm_num : (0 : ℝ) ≤ 3) fun z => entry_pairing_abs_le _ _
  have iTr : Integrable (fun z : ℝ × Space => inner ℝ (secondDerivTrace (H z.1 z.2)) (φ z.1 z.2)) volume := by
    have mTr : AEStronglyMeasurable (fun z : ℝ × Space => secondDerivTrace (H z.1 z.2)) volume :=
      trace_measurable hHL.aestronglyMeasurable
    refine integrable_of_local_bound hHL cφ sφ (mTr.inner mΦ) (by norm_num : (0 : ℝ) ≤ 3) fun z => ?_
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_trace_le _) (norm_nonneg _))
  have tA : ∀ l i : Fin 3, Integrable (fun z : ℝ × Space => G z.1 z.2 (unitVector i) l * W z.1 z.2 l * φ z.1 z.2 i
      + fderiv ℝ (W z.1) z.2 (unitVector i) l * v z.1 z.2 l * φ z.1 z.2 i) volume := by
    intro l i
    have c1 : Continuous (fun p : (Space →L[ℝ] Space) × Space × Space => p.1 (unitVector i) l * p.2.1 l * p.2.2 i) :=
      (((continuous_coord l).comp (continuous_fst.clm_apply continuous_const)).mul
        ((continuous_coord l).comp continuous_snd.fst)).mul ((continuous_coord i).comp continuous_snd.snd)
    have t1 : Integrable (fun z : ℝ × Space => G z.1 z.2 (unitVector i) l * W z.1 z.2 l * φ z.1 z.2 i) volume := by
      refine integrable_of_local_bound hGL cφ sφ (c1.comp_aestronglyMeasurable (mG.prodMk (mW.prodMk mΦ))) hB
        fun z => ?_
      rw [abs_mul, abs_mul]
      calc |G z.1 z.2 (unitVector i) l| * |W z.1 z.2 l| * |φ z.1 z.2 i| ≤ ‖G z.1 z.2‖ * |B| * ‖φ z.1 z.2‖ :=
            mul_le_mul (mul_le_mul (entry_abs_le _ _ _) ((coord_abs_le _ _).trans (hWb _ _)) (abs_nonneg _)
              (norm_nonneg _)) (coord_abs_le _ _) (abs_nonneg _) (mul_nonneg (norm_nonneg _) hB)
        _ = |B| * ‖G z.1 z.2‖ * ‖φ z.1 z.2‖ := by ring
    have t2 : Integrable (fun z : ℝ × Space => fderiv ℝ (W z.1) z.2 (unitVector i) l * v z.1 z.2 l * φ z.1 z.2 i)
        volume := by
      refine integrable_of_local_bound hvL cφ sφ (c1.comp_aestronglyMeasurable (mDW.prodMk (mv.prodMk mΦ))) hB
        fun z => ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul ((entry_abs_le _ _ _).trans (hDWb _ _)) (coord_abs_le _ _) (abs_nonneg _) hB)
              (coord_abs_le _ _) (abs_nonneg _) (mul_nonneg hB (norm_nonneg _))
    exact t1.add t2
  have iA : Integrable (fun z : ℝ × Space => ∑ l : Fin 3, ∑ i : Fin 3,
      (G z.1 z.2 (unitVector i) l * W z.1 z.2 l * φ z.1 z.2 i
        + fderiv ℝ (W z.1) z.2 (unitVector i) l * v z.1 z.2 l * φ z.1 z.2 i)) volume :=
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ => tA l i
  have iB : Integrable (fun z : ℝ × Space => matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)
      + inner ℝ (secondDerivTrace (H z.1 z.2)) (φ z.1 z.2)) volume := iFr.add iTr
  have iX2 : Integrable (fun z : ℝ × Space => inner ℝ (g z.1 z.2 + G z.1 z.2 (W z.1 z.2)
      + fderiv ℝ (W z.1) z.2 (v z.1 z.2) + ∑ i, κ i • b i z.1 z.2) (φ z.1 z.2)
      + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) volume := by
    refine ((((ig.add iGW).add iDWv).add iK).add iFr).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, inner_add_left]
  -- First vanishing integral (`hA0`): the products of `G`, `W`, `φ` and of the derivative of `W`,
  -- `v`, `φ`, by `product_pairing` at almost every time.
  have hA0 : ∫ z : ℝ × Space, (∑ l : Fin 3, ∑ i : Fin 3,
      (G z.1 z.2 (unitVector i) l * W z.1 z.2 l * φ z.1 z.2 i
        + fderiv ℝ (W z.1) z.2 (unitVector i) l * v z.1 z.2 l * φ z.1 z.2 i)) = 0 := by
    rw [Measure.volume_eq_prod] at iA ⊢
    rw [integral_prod _ iA]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hP.weak_gradient] with σ hσ
    exact product_pairing hσ (hW.smooth.comp (contDiff_const.prodMk contDiff_id))
      (hφs.comp (contDiff_const.prodMk contDiff_id)) (slice_support hφc σ) (hφd σ)
  -- Second vanishing integral (`hB0`): `G` against the derivative of `φ` plus the trace of `H`
  -- against `φ`, by `second_derivative_pairing`.
  have hB0 : ∫ z : ℝ × Space, (matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)
      + inner ℝ (secondDerivTrace (H z.1 z.2)) (φ z.1 z.2)) = 0 := by
    rw [Measure.volume_eq_prod] at iB ⊢
    rw [integral_prod _ iB]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hP.weak_secondDeriv] with σ hσ
    exact second_derivative_pairing hσ (hφs.comp (contDiff_const.prodMk contDiff_id)) (slice_support hφc σ)
  -- Pointwise (`pt`): the pairing of `strongRemainder` with `φ` is the `F` term minus the integrand
  -- of `IsRightSide` plus the integrands of `hA0`, `hB0`.
  have pt : ∀ z : ℝ × Space, inner ℝ (strongRemainder W b κ v G H g F z.1 z.2) (φ z.1 z.2) =
      inner ℝ (F z.1 z.2) (φ z.1 z.2)
        - (inner ℝ (g z.1 z.2 + G z.1 z.2 (W z.1 z.2) + fderiv ℝ (W z.1) z.2 (v z.1 z.2)
          + ∑ i, κ i • b i z.1 z.2) (φ z.1 z.2) + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2))
        + (∑ l : Fin 3, ∑ i : Fin 3, (G z.1 z.2 (unitVector i) l * W z.1 z.2 l * φ z.1 z.2 i
          + fderiv ℝ (W z.1) z.2 (unitVector i) l * v z.1 z.2 l * φ z.1 z.2 i))
        + (matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2) + inner ℝ (secondDerivTrace (H z.1 z.2)) (φ z.1 z.2)) := by
    intro z
    have c1 := cross_identity (G z.1 z.2) (W z.1 z.2) (φ z.1 z.2)
    have c2 := cross_identity (fderiv ℝ (W z.1) z.2) (v z.1 z.2) (φ z.1 z.2)
    simp only [inner_sub_left] at c1 c2
    simp only [strongRemainder, couplingField, vorticityOf, inner_sub_left, inner_add_left,
      Finset.sum_add_distrib]
    linarith
  -- Integrate: the first two terms cancel by the hypothesis `hRS`, and the other two integrals
  -- vanish by `hA0` and `hB0`.
  have hRS' := hRS φ ⟨hφs, hφc, hφd⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall pt)]
  have e1 := integral_add ((iX1.sub iX2).add iA) iB
  have e2 := integral_add (iX1.sub iX2) iA
  have e3 := integral_sub iX1 iX2
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2
  rw [e1, e2, e3, hRS', hA0, hB0]
  ring

end Internal.RemainderAnnihilates

open Internal.RemainderAnnihilates in
/-- The strong remainder of a cell layer annihilates divergence-free test fields
(`RemainderAnnihilatesHolds`). This holds for all cell layer data with `PressureFacts`, a parameter
of the certificate, a perturbation, multipliers `κ` and a measurable, time periodic right side `F`
that is square integrable over a period and satisfies `IsRightSide`. The proof is
`remainder_annihilates_of` applied to the given profile and the actuators, which are locally
integrable because they are periodic and square integrable over a period. -/
theorem remainderAnnihilates_holds : RemainderAnnihilatesHolds := by
  intro k C nE nM D hPF q hq v G H g hP κ F hFm hFper hF2 hRS
  obtain ⟨B, hW⟩ := hPF.model_state
  have hb : ∀ i, LocallyIntegrable (fun z : ℝ × Space => D.cert.actuator i z.1 z.2) volume := by
    intro i
    obtain ⟨S, hS⟩ := hPF.actuators i
    have hn := locallyIntegrable_of_periodic_sq
      (fun σ y => ‖D.cert.actuator i σ y‖) hS.measurable.norm (fun σ y => by simp only [hS.periodic σ y])
      hS.square_finite
    exact hn.mono hS.measurable (Filter.Eventually.of_forall fun z => by simp)
  exact remainder_annihilates_of hW hb hP κ hFm hFper hF2 hRS

end Breakdown.CertCell.Assembly
