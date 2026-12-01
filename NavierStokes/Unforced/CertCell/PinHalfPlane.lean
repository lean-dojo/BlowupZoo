/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.CertCell.TailFlipDecay
public import NavierStokes.Unforced.Cert.CoerciveMain
public import NavierStokes.Unforced.Cert.CoerciveFieldModes
public import NavierStokes.Unforced.Cert.CoerciveFrequencySeminormTransportModes
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof
public import NavierStokes.Unforced.Cert.CoerciveBordered
public import NavierStokes.Unforced.FracCell.CylinderComp
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
import PDE.Analysis.ENNReal.Basic
import PDE.Analysis.LinearAlgebra.InnerProduct

/-!
# The pairing of two gradient fields mode by mode: invariances and reduction to the half plane

The pairing density of the modes `ξ` of two matrix fields does not depend on the base time, is
rotation invariant, and follows the flip when both modes do. For a family `h ξ` with these
invariances, `Breakdown.CertCell.Bridge.Internal.PinHalf.signed_reduction` shows
`∑ ξ, ∫ h ξ = 4π ∑ ξ, ∫ h ξ (planePoint p) · r` over the half plane, given `HalfPlaneReductionHolds`
and `∑ ξ, ∫ |h ξ|` finite. `NavierStokes.Unforced.CertCell.InstancePairHalfPlane` applies it to the
pairing density `pairDensity`.

## Motivation

The pin values of a certificate and the pairings of the instance are integrals over a period
and over space of the inner product of two gradient fields. By the Parseval identity they
are sums over the indices `ξ` of integrals of a pairing density of the modes. The cell layer
needs these sums as sums of integrals over the half plane. This module proves the
invariances of the pairing density and a reduction to the half plane for signed summable
families. It serves the passage from space-time integrals to forms on the half plane in the
cell layer (question `unforced`).

## The idea

`pairDensity ξ A B σ y` is the real part of `∑ (modeGrad ξ A)_{ij} · conj (modeGrad ξ B)_{ij}`
at `(σ, y)`. A shift of the base time multiplies both modes by the same phase, so the density
does not depend on `σ` for periodic fields. A rotation of the base point multiplies both by
a phase and turns their indices by an orthogonal matrix, which leaves the sum unchanged,
when both fields are integrable on the orbit box. If both modes obey the flip rule, the
signs cancel in the product. The set of points where the density is rotation invariant for
all `ξ` is invariant and of full measure. The reduction to the half plane is known for
nonnegative families; applied to the positive and the negative parts of a family whose
absolute values are summable it gives the signed version.

## Main results

* **definition** `Breakdown.CertCell.Bridge.Internal.PinHalf.pairDensity`: the real part of
  the pairing of the modes `ξ` of two matrix fields.
* **all** `Breakdown.CertCell.Bridge.Internal.PinHalf.pairDensity_shift`,
  `Breakdown.CertCell.Bridge.Internal.PinHalf.pairDensity_rot` and
  `Breakdown.CertCell.Bridge.Internal.PinHalf.pairDensity_flip_of`: the density is independent
  of the base time for fields of period one, invariant under rotations of the point when
  both fields are integrable on the orbit box, and equal at `(flipLabel ξ, flipPoint y)` and
  `(ξ, y)` when both modes obey the flip rule.
* **definition** `Breakdown.CertCell.Bridge.Internal.PinHalf.goodSet`: the set of points at
  which the density at time `0` is invariant under all rotations for all `ξ`.
  `Breakdown.CertCell.Bridge.Internal.PinHalf.goodSet_rot` and
  `Breakdown.CertCell.Bridge.Internal.PinHalf.ae_goodSet` say that it is invariant under
  rotations and, for locally integrable periodic fields, of full measure.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.PinHalf.signed_reduction`: given
  `HalfPlaneReductionHolds`, for a family `h ξ` of measurable real functions on space that is
  rotation invariant on an invariant set of full measure, flip compatible, with
  `∑ ξ, ∫ |h ξ|` finite and measurable restrictions to the half plane,
  `∑ ξ, ∫ h ξ = 4π ∑ ξ, ∫ h ξ (planePoint p) · r` over the half plane.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.PinHalf.lint_identity`: the same identity
  for the positive parts, with values in `[0, ∞]`.
* **all** `Breakdown.CertCell.Bridge.Internal.PinHalf.term_eq`: for fields of period one, the
  integral over `[0, 1]` and space of the real part of the pairing of the modes `ξ` is the
  integral over space of `pairDensity ξ A B 0`.
* **all** `Breakdown.CertCell.Bridge.Internal.PinHalf.modeNorm_tsum_lt_top`: for a measurable
  periodic field with `∫₀¹ ∫ |A|²` finite, the sum over `ξ` of the integrals of the squared
  norms of the modes at time `0` is finite.
* **all** `Breakdown.CertCell.Bridge.Internal.PinHalf.lattice_flip`: given
  `LabelArithmeticHolds` and `m ≥ 1`, an index is a lattice harmonic if and only if its
  flipped label is.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.PinHalf.cdotMat_rot` and
  `Breakdown.CertCell.Bridge.Internal.PinHalf.abs_pair_le`: the pairing of two matrices is
  invariant under the rotation of their indices, and its real part is at most the sum of
  the two sums of squares.

There are 19 further lemmas on measurability, on local integrability and on the rotation
matrices.

## Relations

The module imports `NavierStokes.Unforced.CertCell.BridgeStatements`,
`NavierStokes.Unforced.CertCell.TailFlipDecay`, `NavierStokes.Unforced.FracCell.CylinderComp`
and, from the folder `Cert`, `NavierStokes.Unforced.Cert.CoerciveFieldModes`,
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormTransportModes` and
`NavierStokes.Unforced.Cert.CoerciveMain`. The results are used in
`NavierStokes.Unforced.CertCell.InstancePairHalfPlane`,
`NavierStokes.Unforced.CertCell.InstancePairByPartsModes`,
`NavierStokes.Unforced.CertCell.ModeDensityBridgeLinksParts`,
`NavierStokes.Unforced.CertCell.ModeDensityBridgeLinks` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpandLattice`.

## What stays open

The reduction to the half plane for nonnegative families and the label arithmetic are
hypotheses of the lemmas that use them; other modules prove them. The lemmas listed here are
otherwise proved as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

namespace Internal.PinHalf

open Coercive Coercive.Internal.ModeRotation

/-- The real part of the pairing of the modes `ξ` of two matrix fields. -/
def pairDensity (ξ : ℤ × ℤ) (A B : ℝ → Space → (Space →L[ℝ] Space)) (σ : ℝ) (y : Space) : ℝ :=
  (cdotMat (modeGrad ξ A σ y) (modeGrad ξ B σ y)).re

theorem cdotMat_phase (c : ℂ) (hc : ‖c‖ = 1) (x z : Fin 3 × Fin 3 → ℂ) :
    cdotMat (fun ij => c * x ij) (fun ij => c * z ij) = cdotMat x z := by
  have h : c * (starRingEnd ℂ) c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  unfold cdotMat
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [map_mul]
  linear_combination (x ij * (starRingEnd ℂ) (z ij)) * h

theorem cnormSq_phase (c : ℂ) (hc : ‖c‖ = 1) (x : Fin 3 × Fin 3 → ℂ) :
    cnormSq (fun ij => c * x ij) = cnormSq x := by
  unfold cnormSq
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [norm_mul, hc, one_mul]

theorem pairDensity_shift {A B : ℝ → Space → (Space →L[ℝ] Space)} (hA : IsTimePeriodic A)
    (hB : IsTimePeriodic B) (ξ : ℤ × ℤ) (σ : ℝ) (y : Space) :
    pairDensity ξ A B σ y = pairDensity ξ A B 0 y := by
  unfold pairDensity
  rw [FrequencySeminorm.Internal.modeGrad_shift ξ hA σ y, FrequencySeminorm.Internal.modeGrad_shift ξ hB σ y,
    cdotMat_phase _ (Complex.norm_exp_ofReal_mul_I _)]

theorem cnormSq_shift {A : ℝ → Space → (Space →L[ℝ] Space)} (hA : IsTimePeriodic A) (ξ : ℤ × ℤ) (σ : ℝ)
    (y : Space) : cnormSq (modeGrad ξ A σ y) = cnormSq (modeGrad ξ A 0 y) := by
  rw [FrequencySeminorm.Internal.modeGrad_shift ξ hA σ y, cnormSq_phase _ (Complex.norm_exp_ofReal_mul_I _)]

theorem rot_transpose (ψ : ℝ) (j c : Fin 3) :
    axialRot (-ψ) (unitVector j) c = axialRot ψ (unitVector c) j := by
  fin_cases j <;> fin_cases c <;> simp [axialRot, unitVector]

theorem rot_pair_orth (ψ : ℝ) (p q : Fin 3 × Fin 3) :
    ∑ ij : Fin 3 × Fin 3, (axialRot ψ (unitVector p.1) ij.1 * axialRot ψ (unitVector p.2) ij.2) *
      (axialRot ψ (unitVector q.1) ij.1 * axialRot ψ (unitVector q.2) ij.2) = if p = q then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  have e : ∀ i j : Fin 3, (axialRot ψ (unitVector p.1) i * axialRot ψ (unitVector p.2) j) *
      (axialRot ψ (unitVector q.1) i * axialRot ψ (unitVector q.2) j) =
      (axialRot ψ (unitVector p.1) i * axialRot ψ (unitVector q.1) i) *
      (axialRot ψ (unitVector p.2) j * axialRot ψ (unitVector q.2) j) := fun i j => by ring
  simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul, rot_orth]
  obtain ⟨a, c⟩ := p
  obtain ⟨b, d⟩ := q
  by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [hab, hcd]

theorem rotCMat_eq_sum (ψ : ℝ) (g : Fin 3 × Fin 3 → ℂ) (ij : Fin 3 × Fin 3) :
    rotCMat ψ g ij = ∑ p : Fin 3 × Fin 3,
      ((axialRot ψ (unitVector p.1) ij.1 * axialRot ψ (unitVector p.2) ij.2 : ℝ) : ℂ) * g p := by
  unfold rotCMat
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [rot_transpose]
  push_cast
  ring

theorem cdotMat_rot (ψ : ℝ) (x z : Fin 3 × Fin 3 → ℂ) :
    cdotMat (rotCMat ψ x) (rotCMat ψ z) = cdotMat x z := by
  unfold cdotMat
  simp_rw [rotCMat_eq_sum]
  have h := sum_mul_conj_of_orthonormal_columns (fun ij p : Fin 3 × Fin 3 => axialRot ψ (unitVector p.1) ij.1 *
    axialRot ψ (unitVector p.2) ij.2) (rot_pair_orth ψ) x z
  beta_reduce at h
  rw [← h]

theorem pairDensity_rot {A B : ℝ → Space → (Space →L[ℝ] Space)} {z : ℝ × Space}
    (hA : Integrable (fun p : ℝ × ℝ => A (z.1 + p.1) (axialRot p.2 z.2)) boxMeasure)
    (hB : Integrable (fun p : ℝ × ℝ => B (z.1 + p.1) (axialRot p.2 z.2)) boxMeasure) (ξ : ℤ × ℤ) (ψ : ℝ) :
    pairDensity ξ A B z.1 (axialRot ψ z.2) = pairDensity ξ A B z.1 z.2 := by
  unfold pairDensity
  rw [modeGrad_rotation_of axialRotationHolds_proof ξ ψ hA, modeGrad_rotation_of axialRotationHolds_proof ξ ψ hB,
    cdotMat_phase _ (Complex.norm_exp_ofReal_mul_I _), cdotMat_rot]

theorem abs_pair_le (x z : Fin 3 × Fin 3 → ℂ) : |(cdotMat x z).re| ≤ cnormSq x + cnormSq z := by
  unfold cdotMat cnormSq
  rw [← Finset.sum_add_distrib]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [norm_mul, Complex.norm_conj]
  nlinarith [norm_nonneg (x i), norm_nonneg (z i), sq_nonneg (‖x i‖ - ‖z i‖)]

theorem rot_unit_flip (φ : ℝ) (b : Fin 3) :
    axialRot φ (unitVector b) = frameSign b • flipPoint (axialRot (-φ) (unitVector b)) := by
  fin_cases b <;> ext i <;> fin_cases i <;> simp [axialRot, flipPoint, unitVector, frameSign]

theorem pairDensity_flip_of {A B : ℝ → Space → (Space →L[ℝ] Space)} {ξ : ℤ × ℤ} {σ : ℝ} {y : Space}
    (hA : modeGrad (flipLabel ξ) A σ (flipPoint y)
      = fun ab => ((frameSign ab.1 * frameSign ab.2 : ℝ) : ℂ) * modeGrad ξ A σ y ab)
    (hB : modeGrad (flipLabel ξ) B σ (flipPoint y)
      = fun ab => ((frameSign ab.1 * frameSign ab.2 : ℝ) : ℂ) * modeGrad ξ B σ y ab) :
    pairDensity (flipLabel ξ) A B σ (flipPoint y) = pairDensity ξ A B σ y := by
  unfold pairDensity cdotMat
  rw [hA, hB]
  congr 1
  refine Finset.sum_congr rfl fun ab _ => ?_
  have hs : (frameSign ab.1 * frameSign ab.2) * (frameSign ab.1 * frameSign ab.2) = 1 := by
    unfold frameSign
    split_ifs <;> norm_num
  have hc : ((frameSign ab.1 * frameSign ab.2 : ℝ) : ℂ) * ((frameSign ab.1 * frameSign ab.2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast hs
  rw [map_mul, Complex.conj_ofReal]
  linear_combination (modeGrad ξ A σ y ab * (starRingEnd ℂ) (modeGrad ξ B σ y ab)) * hc


theorem aesm_of_snd {f : Space → ℝ} (h : AEStronglyMeasurable (fun z : ℝ × Space => f z.2) volume) :
    AEStronglyMeasurable f volume := by
  rw [Measure.volume_eq_prod] at h
  obtain ⟨σ, hσ⟩ := h.prodMk_left.exists
  exact hσ

theorem aesm_pairDensity {A B : ℝ → Space → (Space →L[ℝ] Space)}
    (hA : AEStronglyMeasurable (fun z : ℝ × Space => A z.1 z.2) volume)
    (hB : AEStronglyMeasurable (fun z : ℝ × Space => B z.1 z.2) volume) (ξ : ℤ × ℤ) :
    AEStronglyMeasurable (fun z : ℝ × Space => pairDensity ξ A B z.1 z.2) volume := by
  unfold pairDensity cdotMat
  refine Complex.continuous_re.comp_aestronglyMeasurable ?_
  refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3 × Fin 3)) fun ij _ => ?_
  exact (Internal.FieldModes.aestronglyMeasurable_modeGrad hA ξ ij).mul
    (Complex.continuous_conj.comp_aestronglyMeasurable (Internal.FieldModes.aestronglyMeasurable_modeGrad hB ξ ij))

theorem aesm_pairDensity_zero {A B : ℝ → Space → (Space →L[ℝ] Space)}
    (hA : AEStronglyMeasurable (fun z : ℝ × Space => A z.1 z.2) volume)
    (hB : AEStronglyMeasurable (fun z : ℝ × Space => B z.1 z.2) volume)
    (hAp : IsTimePeriodic A) (hBp : IsTimePeriodic B) (ξ : ℤ × ℤ) :
    AEStronglyMeasurable (fun y => pairDensity ξ A B 0 y) volume := by
  refine aesm_of_snd ((aesm_pairDensity hA hB ξ).congr (Filter.Eventually.of_forall fun z => ?_))
  exact pairDensity_shift hAp hBp ξ z.1 z.2

theorem aemeas_cnormSq_zero {A : ℝ → Space → (Space →L[ℝ] Space)}
    (hA : AEStronglyMeasurable (fun z : ℝ × Space => A z.1 z.2) volume) (hAp : IsTimePeriodic A) (ξ : ℤ × ℤ) :
    AEMeasurable (fun y => ENNReal.ofReal (cnormSq (modeGrad ξ A 0 y))) volume := by
  have h : AEStronglyMeasurable (fun z : ℝ × Space => cnormSq (modeGrad ξ A z.1 z.2)) volume := by
    unfold cnormSq
    exact Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3 × Fin 3)) fun ij _ =>
      ((Internal.FieldModes.aestronglyMeasurable_modeGrad hA ξ ij).norm).pow 2
  have h2 : AEStronglyMeasurable (fun y => cnormSq (modeGrad ξ A 0 y)) volume :=
    aesm_of_snd (h.congr (Filter.Eventually.of_forall fun z => cnormSq_shift hAp ξ z.1 z.2))
  exact h2.aemeasurable.ennreal_ofReal

/-- For a measurable periodic field with `∫₀¹ ∫ |A|²` finite, the sum over `ξ` of the integrals of
the squared norms of the modes at time `0` is finite. -/
theorem modeNorm_tsum_lt_top {A : ℝ → Space → (Space →L[ℝ] Space)}
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => A z.1 z.2) volume) (hp : IsTimePeriodic A)
    (hf : periodLIntegral (fun σ y => matSq (A σ y)) < ⊤) :
    ∑' ξ : ℤ × ℤ, ∫⁻ y, ENNReal.ofReal (cnormSq (modeGrad ξ A 0 y)) < ⊤ := by
  have h := modeSquareSumHolds_proved.2.1 A hm hp hf
  have e : ∀ ξ : ℤ × ℤ, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeGrad ξ A σ y))) =
      ∫⁻ y, ENNReal.ofReal (cnormSq (modeGrad ξ A 0 y)) := by
    intro ξ
    simp_rw [cnormSq_shift hp ξ]
    rw [setLIntegral_const, Real.volume_Icc]
    simp
  simp_rw [e] at h
  rw [← h]
  exact hf

/-- The set of points `y` at which `pairDensity ξ A B 0` is invariant under all rotations about the
axis, for all `ξ`. `Breakdown.CertCell.Bridge.Internal.PinHalf.goodSet_rot` and
`Breakdown.CertCell.Bridge.Internal.PinHalf.ae_goodSet` say that it is invariant under rotations
and, for locally integrable periodic fields, of full measure. -/
def goodSet (A B : ℝ → Space → (Space →L[ℝ] Space)) : Set Space :=
  {y | ∀ (ξ : ℤ × ℤ) (φ : ℝ), pairDensity ξ A B 0 (axialRot φ y) = pairDensity ξ A B 0 y}

theorem goodSet_rot (A B : ℝ → Space → (Space →L[ℝ] Space)) (φ : ℝ) (y : Space) :
    axialRot φ y ∈ goodSet A B ↔ y ∈ goodSet A B := by
  have fwd : ∀ (ψ : ℝ) (w : Space), w ∈ goodSet A B → axialRot ψ w ∈ goodSet A B := by
    intro ψ w hw
    simp only [goodSet, Set.mem_ofPred_eq] at hw ⊢
    intro ξ φ'
    rw [← RotationInternal.axialRot_add, hw ξ (φ' + ψ), hw ξ ψ]
  refine ⟨fun h => ?_, fwd φ y⟩
  have h' := fwd (-φ) _ h
  rwa [RotationInternal.axialRot_neg_self] at h'

theorem ae_goodSet {A B : ℝ → Space → (Space →L[ℝ] Space)} (hAp : IsTimePeriodic A) (hBp : IsTimePeriodic B)
    (hAl : LocallyIntegrable (fun z : ℝ × Space => A z.1 z.2) volume)
    (hBl : LocallyIntegrable (fun z : ℝ × Space => B z.1 z.2) volume) :
    ∀ᵐ y, y ∈ goodSet A B := by
  refine ae_snd ?_
  filter_upwards [ae_integrable_orbit axialRotationHolds_proof hAl,
    ae_integrable_orbit axialRotationHolds_proof hBl] with z hA hB
  simp only [goodSet, Set.mem_ofPred_eq]
  intro ξ φ
  rw [← pairDensity_shift hAp hBp ξ z.1 (axialRot φ z.2), ← pairDensity_shift hAp hBp ξ z.1 z.2]
  exact pairDensity_rot hA hB ξ φ

open CellCert.CellAnalysis.LowEntry.Internal (cylArg) in
theorem aesm_plane {f : Space → ℝ} (hf : AEStronglyMeasurable f volume) (S : Set Space)
    (hSr : ∀ φ y, axialRot φ y ∈ S ↔ y ∈ S) (hSa : ∀ᵐ y, y ∈ S)
    (hrot : ∀ φ, ∀ y ∈ S, f (axialRot φ y) = f y) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => f (planePoint p)) volume := by
  have hq := CellCert.CellAnalysis.CylinderCompInternal.qmp_full
  have h1 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => f (cylArg q)) volume :=
    hf.comp_quasiMeasurePreserving hq
  have h2 : ∀ᵐ q : (ℝ × ℝ) × ℝ, f (cylArg q) = f (planePoint q.1) := by
    filter_upwards [hq.ae hSa] with q hqS
    have e : cylArg q = axialRot q.2 (planePoint q.1) := TailBand.Internal.FlipDecay.cylArg_eq q.1 q.2
    rw [e] at hqS ⊢
    exact hrot q.2 _ ((hSr q.2 _).1 hqS)
  have h3 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => f (planePoint q.1))
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact h1.congr h2
  obtain ⟨θ, hθ⟩ := h3.prod_swap.prodMk_left.exists
  exact hθ

/-- If `LabelArithmeticHolds` holds and `m ≥ 1`, an index is a lattice harmonic if and only if its
flipped label is. -/
theorem lattice_flip (hL : LabelArithmeticHolds) {m : ℕ} (hm : 1 ≤ m) (ξ : ℤ × ℤ) :
    IsLatticeHarmonic m (flipLabel ξ) ↔ IsLatticeHarmonic m ξ := by
  have hf := (hL m hm).2.1
  have hinv : ∀ ζ : ℤ × ℤ, flipLabel (flipLabel ζ) = ζ := fun ζ => by simp [flipLabel]
  constructor
  · rintro ⟨ι, hι⟩
    exact ⟨labelFlip ι, by rw [hf, hι, hinv]⟩
  · rintro ⟨ι, hι⟩
    exact ⟨labelFlip ι, by rw [hf, hι]⟩

/-- If `HalfPlaneReductionHolds` holds, then `∑ ξ, ∫ (k ξ)⁺ = 4π ∑ ξ, ∫ (k ξ (planePoint p))⁺ · r`
over the half plane, with values in `[0, ∞]`. Here `(·)⁺` is the positive part and `k ξ` is a family
of measurable real functions on space, rotation invariant on an invariant set of full measure. It is
flip compatible: `k (flipLabel ξ) (flipPoint y) = k ξ y` almost everywhere. -/
theorem lint_identity (hH : HalfPlaneReductionHolds) (k : ℤ × ℤ → Space → ℝ)
    (hm : ∀ ξ, AEStronglyMeasurable (k ξ) volume) (S : Set Space)
    (hSr : ∀ φ y, axialRot φ y ∈ S ↔ y ∈ S) (hSa : ∀ᵐ y, y ∈ S)
    (hrot : ∀ ξ φ, ∀ y ∈ S, k ξ (axialRot φ y) = k ξ y)
    (hflip : ∀ ξ, ∀ᵐ y, k (flipLabel ξ) (flipPoint y) = k ξ y) :
    ∑' ξ, ∫⁻ y, ENNReal.ofReal (k ξ y) = ENNReal.ofReal (4 * Real.pi) *
      ∑' ξ, ∫⁻ p in halfPlane, ENNReal.ofReal (k ξ (planePoint p)) * ENNReal.ofReal p.1 := by
  have hmeas : ∀ ξ, AEMeasurable (fun y => ENNReal.ofReal (k ξ y)) volume :=
    fun ξ => (hm ξ).aemeasurable.ennreal_ofReal
  rw [← lintegral_tsum hmeas]
  refine hH (fun ξ y => ENNReal.ofReal (k ξ y)) hmeas S hSr hSa ?_ ?_
  · intro ξ φ y hy
    simp only [hrot ξ φ y hy]
  · intro ξ
    filter_upwards [hflip ξ] with y hy
    simp only [hy]

/-- If `HalfPlaneReductionHolds` holds, `∑ ξ, ∫ h ξ = 4π ∑ ξ, ∫ h ξ (planePoint p) · r` over the
half plane for a family `h ξ` with `∑ ξ, ∫ |h ξ|` finite. The `h ξ` are measurable real functions on
space, rotation invariant on an invariant set of full measure and flip compatible:
`h (flipLabel ξ) (flipPoint y) = h ξ y` almost everywhere. Their restrictions to the half plane are
measurable. -/
theorem signed_reduction (hH : HalfPlaneReductionHolds) (h : ℤ × ℤ → Space → ℝ)
    (hm : ∀ ξ, AEStronglyMeasurable (h ξ) volume) (S : Set Space)
    (hSr : ∀ φ y, axialRot φ y ∈ S ↔ y ∈ S) (hSa : ∀ᵐ y, y ∈ S)
    (hrot : ∀ ξ φ, ∀ y ∈ S, h ξ (axialRot φ y) = h ξ y)
    (hflip : ∀ ξ, ∀ᵐ y, h (flipLabel ξ) (flipPoint y) = h ξ y)
    (hfin : ∑' ξ, ∫⁻ y, ENNReal.ofReal |h ξ y| < ⊤)
    (hhp : ∀ ξ, AEStronglyMeasurable (fun p : ℝ × ℝ => h ξ (planePoint p)) (volume.restrict halfPlane)) :
    ∑' ξ, ∫ y, h ξ y = 4 * Real.pi * ∑' ξ, ∫ p in halfPlane, h ξ (planePoint p) * p.1 := by
  have hA := lint_identity hH h hm S hSr hSa hrot hflip
  have hB := lint_identity hH (fun ξ y => -h ξ y) (fun ξ => (hm ξ).neg) S hSr hSa
    (fun ξ φ y hy => by simp only [hrot ξ φ y hy]) (fun ξ => by
      filter_upwards [hflip ξ] with y hy
      simp only [hy])
  beta_reduce at hB
  set a : ℤ × ℤ → ℝ≥0∞ := fun ξ => ∫⁻ y, ENNReal.ofReal (h ξ y) with ha
  set b : ℤ × ℤ → ℝ≥0∞ := fun ξ => ∫⁻ y, ENNReal.ofReal (-h ξ y) with hb
  set a' : ℤ × ℤ → ℝ≥0∞ := fun ξ => ∫⁻ p in halfPlane, ENNReal.ofReal (h ξ (planePoint p)) * ENNReal.ofReal p.1
    with ha'
  set b' : ℤ × ℤ → ℝ≥0∞ := fun ξ => ∫⁻ p in halfPlane, ENNReal.ofReal (-h ξ (planePoint p)) * ENNReal.ofReal p.1
    with hb'
  have habs : ∀ ξ, ∫⁻ y, ENNReal.ofReal |h ξ y| = a ξ + b ξ := by
    intro ξ
    simp only [ha, hb, ofReal_abs_eq_ofReal_add_ofReal_neg]
    exact lintegral_add_left' (hm ξ).aemeasurable.ennreal_ofReal _
  have hsum : ∑' ξ, (a ξ + b ξ) < ⊤ := by
    simp_rw [← habs]
    exact hfin
  rw [tsum_add] at hsum
  have haT : ∑' ξ, a ξ ≠ ⊤ := (ENNReal.add_lt_top.1 hsum).1.ne
  have hbT : ∑' ξ, b ξ ≠ ⊤ := (ENNReal.add_lt_top.1 hsum).2.ne
  have h4 : ENNReal.ofReal (4 * Real.pi) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have ha'T : ∑' ξ, a' ξ ≠ ⊤ := by
    intro hT
    apply haT
    rw [hA, hT, ENNReal.mul_top h4]
  have hb'T : ∑' ξ, b' ξ ≠ ⊤ := by
    intro hT
    apply hbT
    rw [hB, hT, ENNReal.mul_top h4]
  have haf : ∀ ξ, a ξ ≠ ⊤ := fun ξ => ne_top_of_le_ne_top haT (le_tsum a ξ)
  have hbf : ∀ ξ, b ξ ≠ ⊤ := fun ξ => ne_top_of_le_ne_top hbT (le_tsum b ξ)
  have ha'f : ∀ ξ, a' ξ ≠ ⊤ := fun ξ => ne_top_of_le_ne_top ha'T (le_tsum a' ξ)
  have hb'f : ∀ ξ, b' ξ ≠ ⊤ := fun ξ => ne_top_of_le_ne_top hb'T (le_tsum b' ξ)
  have hint : ∀ ξ, ∫ y, h ξ y = (a ξ).toReal - (b ξ).toReal := by
    intro ξ
    refine integral_eq_lintegral_pos_part_sub_lintegral_neg_part ⟨hm ξ, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [Real.eNorm_eq_ofReal_abs]
    rw [habs]
    exact ENNReal.add_lt_top.2 ⟨(haf ξ).lt_top, (hbf ξ).lt_top⟩
  have hpos : ∀ ξ, ∀ p ∈ halfPlane, ENNReal.ofReal (h ξ (planePoint p) * p.1) =
      ENNReal.ofReal (h ξ (planePoint p)) * ENNReal.ofReal p.1 := by
    intro ξ p hp
    exact ENNReal.ofReal_mul' (le_of_lt hp.1)
  have hneg : ∀ ξ, ∀ p ∈ halfPlane, ENNReal.ofReal (-(h ξ (planePoint p) * p.1)) =
      ENNReal.ofReal (-h ξ (planePoint p)) * ENNReal.ofReal p.1 := by
    intro ξ p hp
    rw [← ENNReal.ofReal_mul' (le_of_lt hp.1), neg_mul]
  have hhint : ∀ ξ, ∫ p in halfPlane, h ξ (planePoint p) * p.1 = (a' ξ).toReal - (b' ξ).toReal := by
    intro ξ
    have hm' : AEStronglyMeasurable (fun p : ℝ × ℝ => h ξ (planePoint p) * p.1) (volume.restrict halfPlane) :=
      (hhp ξ).mul continuous_fst.aestronglyMeasurable
    have hfi : HasFiniteIntegral (fun p : ℝ × ℝ => h ξ (planePoint p) * p.1) (volume.restrict halfPlane) := by
      rw [hasFiniteIntegral_iff_eNorm]
      have e : ∫⁻ p in halfPlane, ‖h ξ (planePoint p) * p.1‖ₑ = a' ξ + b' ξ := by
        have hmA : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (h ξ (planePoint p)) * ENNReal.ofReal p.1)
            (volume.restrict halfPlane) :=
          ((hhp ξ).aemeasurable.ennreal_ofReal).mul continuous_fst.measurable.ennreal_ofReal.aemeasurable
        rw [ha', hb']
        dsimp only
        rw [← lintegral_add_left' hmA]
        refine setLIntegral_congr_fun measurableSet_halfPlane fun p hp => ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos (a := p.1) hp.1, ENNReal.ofReal_mul' (le_of_lt hp.1),
          ofReal_abs_eq_ofReal_add_ofReal_neg, add_mul]
      rw [e]
      exact ENNReal.add_lt_top.2 ⟨(ha'f ξ).lt_top, (hb'f ξ).lt_top⟩
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part ⟨hm', hfi⟩,
      setLIntegral_congr_fun measurableSet_halfPlane (hpos ξ),
      setLIntegral_congr_fun measurableSet_halfPlane (hneg ξ)]
  simp_rw [hint, hhint]
  rw [(ENNReal.summable_toReal haT).tsum_sub (ENNReal.summable_toReal hbT),
    (ENNReal.summable_toReal ha'T).tsum_sub (ENNReal.summable_toReal hb'T),
    ← ENNReal.tsum_toReal_eq haf, ← ENNReal.tsum_toReal_eq hbf, ← ENNReal.tsum_toReal_eq ha'f,
    ← ENNReal.tsum_toReal_eq hb'f, hA, hB, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- For fields of period one, the integral over `[0, 1]` and space of the real part of the pairing
of the modes `ξ` equals `∫ pairDensity ξ A B 0` over space. -/
theorem term_eq {A B : ℝ → Space → (Space →L[ℝ] Space)} (hAp : IsTimePeriodic A) (hBp : IsTimePeriodic B)
    (ξ : ℤ × ℤ) :
    ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (cdotMat (modeGrad ξ A σ y) (modeGrad ξ B σ y)).re =
      ∫ y, pairDensity ξ A B 0 y := by
  have e : ∀ σ, ∫ y, (cdotMat (modeGrad ξ A σ y) (modeGrad ξ B σ y)).re = ∫ y, pairDensity ξ A B 0 y := by
    intro σ
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact pairDensity_shift hAp hBp ξ σ y
  simp only [e]
  rw [setIntegral_const]
  simp

end Internal.PinHalf

end Bridge

end CertCell

end Breakdown
