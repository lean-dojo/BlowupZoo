/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialExpandPairs
public import NavierStokes.Unforced.CertCell.TailAngularPlane
public import NavierStokes.Unforced.CertCell.ModeConjugate
public import NavierStokes.Unforced.CertCell.MeanStretchModeSum
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsBounds
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Assembly
import PDE.Analysis.LinearAlgebra.Matrix
import PDE.Analysis.MeasureTheory.Measurability

/-!
# The coupling matrix of a harmonic of the given field

A harmonic `α` of the given field couples the modes `κ` and `κ - α` of the perturbation through the
matrix `trueCoupling D α p` of size twelve. The main result is
`Breakdown.CertCell.Assembly.Internal.StretchPairs.sesq12_trueCoupling_eq`: its sesquilinear form is
`Breakdown.CertCell.Bridge.stretchTriple` at the modes `α` of the gradient and second derivative of
the given field. We also prove that the matrix is symmetric and, for a given field with a weak
second derivative, bounded and measurable.
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpandLattice`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpand` and
`NavierStokes.Unforced.CertCell.AssemblyExteriorStretch` use these lemmas.

## Motivation

In the expansion of the stretch term, a harmonic `α` of the given field couples the mode `κ`
of the perturbation to the mode `κ - α` through a matrix of size twelve, `trueCoupling`. The
expansion and its split need the symmetries of this matrix, its measurability and a bound.
This module proves them. It serves the cell layer (question `unforced`), in the potential
stage of the assembly.

## The idea

The matrix `C_α(p) = trueCoupling D α p` is the matrix of the trilinear stretch form in the
twelve entries of a mode (nine of the gradient, three of the velocity). Its coefficients are
the mode `α` of the strain of the given field and the mode `α` of the gradient of its
vorticity, read off the second derivative. So each entry is a continuous function of these
two modes (`entryFn`). The modes of a real field at `-α` are the conjugates of the modes at
`α`, which gives `C_{-α} = conj C_α`; the stretch form is symmetric in its two arguments,
which gives `C_α` symmetric. If the given field has a weak second derivative with bound `B`,
its modes are bounded by `B` and measurable in the half plane, so the entries of `C_α` are
bounded and measurable.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.StretchPairs.sesq12_trueCoupling_eq`: the
  sesquilinear form of `C_α(p)` at `U`, `V` is `Bridge.stretchTriple` of the modes `α` of the
  gradient and of the second derivative of the given field, at the velocity and gradient
  parts of `V` and the conjugates of those of `U`.
* **all** `Breakdown.CertCell.Assembly.Internal.StretchPairs.trueCoupling_symm`,
  `Breakdown.CertCell.Assembly.Internal.StretchPairs.trueCoupling_neg`,
  `Breakdown.CertCell.Assembly.Internal.StretchPairs.sesq12_trueCoupling_neg`: `C_α` is a
  symmetric matrix, `C_{-α}` is its entrywise conjugate, and `⟨V, C_{-α} U⟩` is the conjugate
  of `⟨U, C_α V⟩`.
* **all** `Breakdown.CertCell.Assembly.Internal.StretchPairs.trueCoupling_bound`,
  `Breakdown.CertCell.Assembly.Internal.StretchPairs.trueCoupling_meas`: if the given field
  has a weak second derivative (`IsWeakSecondDerivState`), the entries of `C_α` are bounded
  uniformly in the point and are measurable in the half plane.
* **all** `Breakdown.CertCell.Assembly.Internal.StretchPairs.labelGrad_given_le`,
  `Breakdown.CertCell.Assembly.Internal.StretchPairs.labelSecond_given_le`: under the same
  hypothesis with bound `B`, every mode of the gradient and of the second derivative of the
  field has entries of norm at most `B`.
* **general lemma** `Breakdown.CertCell.labelHarmonic_neg` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`), `Breakdown.CertCell.labelHarmonic_sub`
  (in `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`),
  `Breakdown.CertCell.Assembly.Internal.StretchPairs.labelHarmonic_add`: the map from labels to
  harmonics is additive.
* **all** `Breakdown.CertCell.Assembly.Internal.StretchPairs.labelGrad_neg`,
  `Breakdown.CertCell.Assembly.Internal.StretchPairs.labelSecond_neg`: the modes of the
  gradient and of the second derivative at `-α` are the conjugates of the modes at `α`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.StretchPairs.triple_expand`: the form
  `modelTriple` at two vectors of twelve entries is the double sum of its values at the unit
  vectors times the entries.

The other 23 public declarations are the linearity and conjugation rules of `modelBilin` and
`modelTriple`, the entry function `entryFn` with its continuity and bound, and identities for
the entries of a band profile.

## Relations

The matrix `Breakdown.CertCell.Assembly.trueCoupling` is defined in
`NavierStokes.Unforced.CertCell.AssemblyPotentialParts`. The module imports
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpandPairs`,
`NavierStokes.Unforced.CertCell.ModeConjugate` and
`NavierStokes.Unforced.CertCell.MeanStretchModeSum`. Its results are used by
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpandLattice`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpand` and
`NavierStokes.Unforced.CertCell.AssemblyExteriorStretch`.

## What stays open

Nothing: the lemmas are proved as stated. The bound and the measurability assume that the
given field has a weak second derivative, a hypothesis on the data.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

namespace Internal.StretchPairs

section Coupling

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)

theorem labelGrad_neg (m : ℕ) (α : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) :
    labelGrad m (-α) G p = fun ab => (starRingEnd ℂ) (labelGrad m α G p ab) := by
  funext ab
  unfold labelGrad modeGrad
  rw [labelHarmonic_neg]
  exact modeAverage_neg _ _ _

theorem labelSecond_neg (m : ℕ) (α : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ × ℝ) :
    labelHess m (-α) H p = fun abc => (starRingEnd ℂ) (labelHess m α H p abc) := by
  funext abc
  unfold labelHess modeSecondDeriv
  rw [labelHarmonic_neg]
  exact modeAverage_neg _ _ _

theorem conj_velOf_single (j : Fin 12) : (fun x => (starRingEnd ℂ) (velOf (Pi.single j (1 : ℂ)) x))
    = velOf (Pi.single j 1) := by
  funext x
  simp only [velOf, Pi.single_apply]
  split_ifs <;> simp

theorem conj_gradOf_single (j : Fin 12) : (fun x => (starRingEnd ℂ) (gradOf (Pi.single j (1 : ℂ)) x))
    = gradOf (Pi.single j 1) := by
  funext x
  simp only [gradOf, Pi.single_apply]
  split_ifs <;> simp

theorem curlSecond_conj (h : Fin 3 × Fin 3 × Fin 3 → ℂ) (il : Fin 3 × Fin 3) :
    curlGradOfSecondDeriv (fun x => (starRingEnd ℂ) (h x)) il = (starRingEnd ℂ) (curlGradOfSecondDeriv h il) := by
  simp only [curlGradOfSecondDeriv, map_sum, map_mul, Complex.conj_ofReal]

theorem trueCoupling_symm (α : ℤ × ℤ) (p : ℝ × ℝ) (i j : Fin 12) :
    trueCoupling D α p i j = trueCoupling D α p j i := by
  simp only [trueCoupling, star_velOf_single, star_gradOf_single]
  exact modelTriple_swap _ _ _ _ _ _

theorem trueCoupling_neg (α : ℤ × ℤ) (p : ℝ × ℝ) (i j : Fin 12) :
    trueCoupling D (-α) p i j = (starRingEnd ℂ) (trueCoupling D α p i j) := by
  simp only [trueCoupling, star_velOf_single, star_gradOf_single, conj_modelTriple, conj_velOf_single,
    conj_gradOf_single, labelGrad_neg, labelSecond_neg, curlSecond_conj, map_add, map_div₀, map_ofNat]

theorem sesq12_trueCoupling_neg (α : ℤ × ℤ) (p : ℝ × ℝ) (U V : Fin 12 → ℂ) :
    sesq12 (trueCoupling D (-α) p) V U = (starRingEnd ℂ) (sesq12 (trueCoupling D α p) U V) := by
  simp only [sesq12, trueCoupling_neg, map_sum, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [trueCoupling_symm D α p j i]
  ring

end Coupling

section CouplingRegular

open Coercive.Internal.SmoothPieceEps Coercive.Internal.ModeRotation TailBand.Internal.AngularPlane

def entryFn (i j : Fin 12) (gh : (Fin 3 × Fin 3 → ℂ) × (Fin 3 × Fin 3 × Fin 3 → ℂ)) : ℂ :=
  modelTriple (fun a b => (gh.1 (a, b) + gh.1 (b, a)) / 2) (fun a b => curlGradOfSecondDeriv gh.2 (a, b))
    (velOf (Pi.single j 1)) (gradOf (Pi.single j 1)) (star (velOf (Pi.single i 1))) (star (gradOf (Pi.single i 1)))

theorem continuous_entryFn (i j : Fin 12) : Continuous (entryFn i j) := by
  unfold entryFn modelTriple modelBilin curlOfGrad curlGradOfSecondDeriv
  fun_prop

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)

theorem trueCoupling_eq (α : ℤ × ℤ) (p : ℝ × ℝ) (i j : Fin 12) :
    trueCoupling D α p i j = entryFn i j (labelGrad D.azimuthOrder α (gradField D.given) p,
      labelHess D.azimuthOrder α D.givenHess p) := rfl

theorem labelGrad_given_le {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {B : ℝ}
    (hW : CoerciveWeak.IsWeakSecondDerivState W HW B) (m : ℕ) (α : ℤ × ℤ) (p : ℝ × ℝ) (ab : Fin 3 × Fin 3) :
    ‖labelGrad m α (gradField W) p ab‖ ≤ B := by
  have hB := CoerciveWeak.decay_nonneg hW
  unfold labelGrad modeGrad
  refine modeAverage_norm_le (labelHarmonic m α) _ ab fun τ φ => ?_
  simp only [gradField]
  refine le_trans (coord_abs_le _ _) ?_
  rw [rot_norm]
  refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
  rw [norm_rot_unit, mul_one]
  refine ((hW.decay (0 + τ) (axialRot φ (planePoint p))).2.1).trans ?_
  exact div_le_self hB (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

theorem labelSecond_given_le {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {B : ℝ}
    (hW : CoerciveWeak.IsWeakSecondDerivState W HW B) (m : ℕ) (α : ℤ × ℤ) (p : ℝ × ℝ) (abc : Fin 3 × Fin 3 × Fin 3) :
    ‖labelHess m α HW p abc‖ ≤ B := by
  have hB := CoerciveWeak.decay_nonneg hW
  unfold labelHess modeSecondDeriv
  refine modeAverage_norm_le (labelHarmonic m α) _ abc fun τ φ => ?_
  refine le_trans (coord_abs_le _ _) ?_
  rw [rot_norm]
  refine le_trans (ContinuousLinearMap.le_opNorm₂ _ _ _) ?_
  rw [norm_rot_unit, norm_rot_unit, mul_one, mul_one]
  refine ((hW.decay (0 + τ) (axialRot φ (planePoint p))).2.2).trans ?_
  exact div_le_self hB (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

theorem labelGiven_meas {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {B : ℝ}
    (hW : CoerciveWeak.IsWeakSecondDerivState W HW B) (m : ℕ) (α : ℤ × ℤ) :
    AEStronglyMeasurable (labelGrad m α (gradField W)) (volume.restrict halfPlane) ∧
      AEStronglyMeasurable (labelHess m α HW) (volume.restrict halfPlane) := by
  refine ⟨aestronglyMeasurable_pi_of_forall fun ij => ?_, aestronglyMeasurable_pi_of_forall fun ijl => ?_⟩
  · have hΦ : Continuous (fun q : ℝ × (Space →L[ℝ] Space) =>
        axialRot (-q.1) (q.2 (axialRot q.1 (unitVector ij.2))) ij.1) := by
      unfold axialRot
      fun_prop
    have hu : AEStronglyMeasurable (fun z : ℝ × Space => gradField W z.1 z.2) volume :=
      (continuous_gradField hW.smooth).aestronglyMeasurable
    have h := (aestronglyMeasurable_orbitAverage hu (labelHarmonic m α)
      (fun φ x => axialRot (-φ) (x (axialRot φ (unitVector ij.2))) ij.1) hΦ).const_mul (1 / (2 * Real.pi) : ℂ)
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [labelGrad, modeGrad, modeAverage_eq, zero_add]
  · have hΦ : Continuous (fun q : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) =>
        axialRot (-q.1) (q.2 (axialRot q.1 (unitVector ijl.2.1)) (axialRot q.1 (unitVector ijl.2.2))) ijl.1) := by
      unfold axialRot
      fun_prop
    have h := (aestronglyMeasurable_orbitAverage hW.secondDeriv_measurable (labelHarmonic m α)
      (fun φ x => axialRot (-φ) (x (axialRot φ (unitVector ijl.2.1)) (axialRot φ (unitVector ijl.2.2))) ijl.1)
      hΦ).const_mul (1 / (2 * Real.pi) : ℂ)
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [labelHess, modeSecondDeriv, modeAverage_eq, zero_add]

theorem entryFn_bound (B : ℝ) (i j : Fin 12) : ∃ c : ℝ, ∀ gh : (Fin 3 × Fin 3 → ℂ) × (Fin 3 × Fin 3 × Fin 3 → ℂ),
    (∀ ab, ‖gh.1 ab‖ ≤ B) → (∀ abc, ‖gh.2 abc‖ ≤ B) → ‖entryFn i j gh‖ ≤ c := by
  obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : (Fin 3 × Fin 3 → ℂ) × (Fin 3 × Fin 3 × Fin 3 → ℂ)) B).exists_bound_of_continuousOn
    (continuous_entryFn i j).continuousOn
  refine ⟨c, fun gh h1 h2 => hc gh ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (h1 (0, 0))
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg hB).2 h1) ((pi_norm_le_iff_of_nonneg hB).2 h2)

theorem trueCoupling_bound (hW : ∃ B, CoerciveWeak.IsWeakSecondDerivState D.given D.givenHess B) (α : ℤ × ℤ) :
    ∃ c : ℝ, ∀ p : ℝ × ℝ, ∀ i j, ‖trueCoupling D α p i j‖ ≤ c := by
  obtain ⟨B, hB⟩ := hW
  choose c hc using fun (i j : Fin 12) => entryFn_bound B i j
  refine ⟨∑ i, ∑ j, |c i j|, fun p i j => ?_⟩
  rw [trueCoupling_eq]
  refine (hc i j _ (labelGrad_given_le hB _ _ p) (labelSecond_given_le hB _ _ p)).trans ?_
  refine (le_abs_self _).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (c i j))
    (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => |c i j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)

theorem trueCoupling_meas (hW : ∃ B, CoerciveWeak.IsWeakSecondDerivState D.given D.givenHess B) (α : ℤ × ℤ)
    (i j : Fin 12) : AEStronglyMeasurable (fun p => trueCoupling D α p i j) (volume.restrict halfPlane) := by
  obtain ⟨B, hB⟩ := hW
  obtain ⟨h1, h2⟩ := labelGiven_meas hB D.azimuthOrder α
  have e : (fun p => trueCoupling D α p i j) = fun p => entryFn i j (labelGrad D.azimuthOrder α (gradField D.given) p,
      labelHess D.azimuthOrder α D.givenHess p) := funext fun p => trueCoupling_eq D α p i j
  rw [e]
  exact (continuous_entryFn i j).comp_aestronglyMeasurable (h1.prodMk h2)

end CouplingRegular

section Expand

theorem bilin_smul_left (c : ℂ) (S Gω : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ)
    (g' : Fin 3 × Fin 3 → ℂ) :
    modelBilin S Gω (fun x => c * a x) (fun x => c * g x) a' g' = c * modelBilin S Gω a g a' g' := by
  simp only [modelBilin, Breakdown.CertCell.Bridge.Internal.MeanStretch.curlOfGrad_smul]
  have e1 : ∑ i : Fin 3, ∑ j : Fin 3, c * curlOfGrad g i * S i j * curlOfGrad g' j
      = c * ∑ i : Fin 3, ∑ j : Fin 3, curlOfGrad g i * S i j * curlOfGrad g' j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j : Fin 3, (∑ l : Fin 3, c * a l * Gω j l) * curlOfGrad g' j
      = c * ∑ j : Fin 3, (∑ l : Fin 3, a l * Gω j l) * curlOfGrad g' j := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have e3 : ∑ i : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3, ∑ j : Fin 3,
        (alternatingSymbol i l n : ℂ) * Gω j l * (c * g (i, j)) * a' n
      = c * ∑ i : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3, ∑ j : Fin 3,
        (alternatingSymbol i l n : ℂ) * Gω j l * g (i, j) * a' n := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, e3]
  ring

theorem bilin_smul_right (c : ℂ) (S Gω : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ)
    (g' : Fin 3 × Fin 3 → ℂ) :
    modelBilin S Gω a g (fun x => c * a' x) (fun x => c * g' x) = c * modelBilin S Gω a g a' g' := by
  simp only [modelBilin, Breakdown.CertCell.Bridge.Internal.MeanStretch.curlOfGrad_smul]
  have e1 : ∑ i : Fin 3, ∑ j : Fin 3, curlOfGrad g i * S i j * (c * curlOfGrad g' j)
      = c * ∑ i : Fin 3, ∑ j : Fin 3, curlOfGrad g i * S i j * curlOfGrad g' j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j : Fin 3, (∑ l : Fin 3, a l * Gω j l) * (c * curlOfGrad g' j)
      = c * ∑ j : Fin 3, (∑ l : Fin 3, a l * Gω j l) * curlOfGrad g' j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ i : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3, ∑ j : Fin 3,
        (alternatingSymbol i l n : ℂ) * Gω j l * g (i, j) * (c * a' n)
      = c * ∑ i : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3, ∑ j : Fin 3,
        (alternatingSymbol i l n : ℂ) * Gω j l * g (i, j) * a' n := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, e3]
  ring

def firstSlot (S Gω : Fin 3 → Fin 3 → ℂ) (a' : Fin 3 → ℂ) (g' : Fin 3 × Fin 3 → ℂ) : (Fin 12 → ℂ) →ₗ[ℂ] ℂ where
  toFun Y := modelTriple S Gω (velOf Y) (gradOf Y) a' g'
  map_add' Y Y' := by
    simp only [modelTriple, modelBilin, curlOfGrad, velOf, gradOf, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
    ring
  map_smul' c Y := by
    have hv : velOf (c • Y) = fun x => c * velOf Y x := rfl
    have hg : gradOf (c • Y) = fun x => c * gradOf Y x := rfl
    simp only [RingHom.id_apply, smul_eq_mul, modelTriple, hv, hg, bilin_smul_left, bilin_smul_right]
    ring

def secondSlot (S Gω : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) : (Fin 12 → ℂ) →ₗ[ℂ] ℂ where
  toFun X := modelTriple S Gω a g (velOf X) (gradOf X)
  map_add' X X' := by
    simp only [modelTriple, modelBilin, curlOfGrad, velOf, gradOf, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
    ring
  map_smul' c X := by
    have hv : velOf (c • X) = fun x => c * velOf X x := rfl
    have hg : gradOf (c • X) = fun x => c * gradOf X x := rfl
    simp only [RingHom.id_apply, smul_eq_mul, modelTriple, hv, hg, bilin_smul_left, bilin_smul_right]
    ring

/-- The form `modelTriple` at two vectors of twelve entries is the double sum of its values at the
unit vectors times the entries. -/
theorem triple_expand (S Gω : Fin 3 → Fin 3 → ℂ) (X Y : Fin 12 → ℂ) :
    modelTriple S Gω (velOf Y) (gradOf Y) (velOf X) (gradOf X)
      = ∑ i, ∑ j, X i * modelTriple S Gω (velOf (Pi.single j 1)) (gradOf (Pi.single j 1))
          (velOf (Pi.single i 1)) (gradOf (Pi.single i 1)) * Y j := by
  have h1 := LinearMap.pi_apply_eq_sum_univ (firstSlot S Gω (velOf X) (gradOf X)) Y
  have h2 : ∀ j, modelTriple S Gω (velOf (Pi.single j 1)) (gradOf (Pi.single j 1)) (velOf X) (gradOf X)
      = ∑ i, X i * modelTriple S Gω (velOf (Pi.single j 1)) (gradOf (Pi.single j 1))
          (velOf (Pi.single i 1)) (gradOf (Pi.single i 1)) := by
    intro j
    have := LinearMap.pi_apply_eq_sum_univ (secondSlot S Gω (velOf (Pi.single j 1)) (gradOf (Pi.single j 1))) X
    simp only [secondSlot, LinearMap.coe_mk, AddHom.coe_mk, fun_ite_eq_pi_single_one, smul_eq_mul] at this
    exact this
  simp only [firstSlot, LinearMap.coe_mk, AddHom.coe_mk, fun_ite_eq_pi_single_one, smul_eq_mul] at h1
  rw [h1]
  simp only [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Expand

section Pointwise

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)

/-- The sesquilinear form `sesq12 (trueCoupling D α p) U V` is `Bridge.stretchTriple` of the modes
`α` of the gradient and second derivative of the given field. The form is taken at the velocity and
gradient parts of `V` and the conjugates of those of `U`. -/
theorem sesq12_trueCoupling_eq (α : ℤ × ℤ) (p : ℝ × ℝ) (U V : Fin 12 → ℂ) :
    sesq12 (trueCoupling D α p) U V
      = Bridge.stretchTriple (labelGrad D.azimuthOrder α (gradField D.given) p)
          (labelHess D.azimuthOrder α D.givenHess p) (velOf V) (gradOf V) (star (velOf U)) (star (gradOf U)) := by
  have h := triple_expand (fun a b => (labelGrad D.azimuthOrder α (gradField D.given) p (a, b)
      + labelGrad D.azimuthOrder α (gradField D.given) p (b, a)) / 2)
    (fun a b => curlGradOfSecondDeriv (labelHess D.azimuthOrder α D.givenHess p) (a, b)) (star U) V
  have e : Bridge.stretchTriple (labelGrad D.azimuthOrder α (gradField D.given) p)
      (labelHess D.azimuthOrder α D.givenHess p) (velOf V) (gradOf V) (star (velOf U)) (star (gradOf U))
      = modelTriple (fun a b => (labelGrad D.azimuthOrder α (gradField D.given) p (a, b)
      + labelGrad D.azimuthOrder α (gradField D.given) p (b, a)) / 2)
        (fun a b => curlGradOfSecondDeriv (labelHess D.azimuthOrder α D.givenHess p) (a, b))
        (velOf V) (gradOf V) (velOf (star U)) (gradOf (star U)) := rfl
  rw [e, h]
  unfold sesq12
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [trueCoupling, star_velOf_single, star_gradOf_single, Pi.star_apply, Complex.star_def]

theorem stretchTriple_zero_left (gW : Fin 3 × Fin 3 → ℂ) (hW : Fin 3 × Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ)
    (g' : Fin 3 × Fin 3 → ℂ) : Bridge.stretchTriple gW hW 0 0 a' g' = 0 := by
  simp [Bridge.stretchTriple, Bridge.stretchBilin, curlOfGrad]

theorem stretchTriple_zero_right (gW : Fin 3 × Fin 3 → ℂ) (hW : Fin 3 × Fin 3 × Fin 3 → ℂ) (a : Fin 3 → ℂ)
    (g : Fin 3 × Fin 3 → ℂ) : Bridge.stretchTriple gW hW a g 0 0 = 0 := by
  simp [Bridge.stretchTriple, Bridge.stretchBilin, curlOfGrad]

theorem labelHarmonic_add (m : ℕ) (ι κ : ℤ × ℤ) : labelHarmonic m (ι + κ) = labelHarmonic m ι + labelHarmonic m κ := by
  simp only [labelHarmonic, labelTime, labelAzimuth, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  congr 1 <;> ring

end Pointwise

end Internal.StretchPairs

end Assembly

end CertCell

end Breakdown
