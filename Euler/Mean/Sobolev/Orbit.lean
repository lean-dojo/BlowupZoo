/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Reconstruction.SmoothRepresentative
public import Euler.Analysis.Sobolev.Embedding.JointEvaluation

/-!
# Sobolev arrays of translation orbits

For an L² field with smooth translation orbit, the finite array of orbit derivatives along
coordinate words defines an element of the Sobolev space on the unit cylinder. Its value
component is the lifted field, and its entries are the lifted orbit derivatives. Sobolev
evaluation then bounds the smooth representative pointwise.

## Main definitions

* `ordinarySobolev`: the cylinder Sobolev array of a field with smooth orbit.

## Main results

* `ordinarySobolev_norm_le`: its norm is bounded by the orbit derivatives.
* `ordinarySobolev_continuous`: continuity in a parameter.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section


namespace Euler.MeanSmoothRepresentative

open MeasureTheory EulerMeanSolenoidal Euler.MeanOrdinaryLift Euler.SpatialSobolevInverse
  Euler.CylinderSobolev Euler.CylinderSobolevSpace

open scoped ContDiff

/-- The tuple of spatial directions read off a word in the four cylinder letters. -/
@[expose] def coordinateTuple {n : ℕ} (w : Fin n → Fin 4) : Fin n → ℝ^3 :=
  fun i ↦ (standardDirection (w i)).1

/-- The direction tuple of a word has norm at most one. -/
private theorem coordinateTuple_norm_le {n : ℕ} (w : Fin n → Fin 4) : ‖coordinateTuple w‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  have hdir (i : Fin 4) : ‖(standardDirection i).1‖ ≤ 1 := by
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp only [standardDirection_zero, norm_zero, zero_le_one]
    · simp only [standardDirection_succ, PiLp.norm_single, norm_one, le_refl]
  exact hdir (w j)

/-- The `n`th derivative of the orbit of `∂ᵥ u` is the `(n + 1)`th derivative of the orbit of `u`
with `v` appended. -/
private theorem iteratedFDeriv_orbitDerivative (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u)
    (v : ℝ^3) (n : ℕ) (a : ℝ^3) (m : Fin n → ℝ^3) :
    iteratedFDeriv ℝ n
    (fun b : ℝ^3 ↦ EulerMeanSolenoidal.translation b (orbitDerivative u v)) a m =
      iteratedFDeriv ℝ (n+1) (fun b : ℝ^3 ↦ EulerMeanSolenoidal.translation b u) a
      (Fin.snoc m v) := by
  let F : ℝ^3 → EulerMeanSolenoidal.L2 := fun b ↦ EulerMeanSolenoidal.translation b u
  have H := (ContinuousLinearMap.apply ℝ EulerMeanSolenoidal.L2 v).iteratedFDeriv_comp_left
    (hu.fderiv_right (m := ∞) (by simp)).contDiffAt (x := a) (i := n) (by simp)
  have He := congrArg (fun G ↦ G m) H
  change iteratedFDeriv ℝ n (fun b ↦ fderiv ℝ F b v) a m =
    iteratedFDeriv ℝ n (fderiv ℝ F) a m v at He
  have heq : (fun b : ℝ^3 ↦ EulerMeanSolenoidal.translation b (orbitDerivative u v)) =
      fun b : ℝ^3 ↦ fderiv ℝ F b v :=
    funext fun b ↦ orbitDerivative_translation u hu v b
  rw [heq, He, iteratedFDeriv_succ_apply_right]
  simp only [Fin.init_snoc, Fin.snoc_last]
  rfl

/-- Each word of the cylinder jet is the lift of the spatial orbit derivative along its direction
tuple. -/
private theorem ordinarySpatialJet_word (n q : ℕ) (hn : n ≤ q) (u : EulerMeanSolenoidal.L2)
    (hu : SmoothOrbit u) (w : Fin n → Fin 4) :
    (ordinarySpatialJet q u hu).word w = ordinaryLift
      (iteratedFDeriv ℝ n (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a u) 0
        (coordinateTuple w)) := by
  induction n generalizing q u with
  | zero =>
    simp only [SpatialJet.word_zero, iteratedFDeriv_zero_apply,
      EulerMeanSolenoidal.translation_zero]
  | succ n ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [ordinarySpatialJet, SpatialJet.word_succ]
      rw [ih q (by omega) (orbitDerivative u (standardDirection (w (Fin.last n))).1)
        (orbitDerivative_smooth u hu (standardDirection (w (Fin.last n))).1) (Fin.init w)]
      rw [iteratedFDeriv_orbitDerivative u hu]
      congr 2
      change Fin.snoc (Fin.init (coordinateTuple w)) ((coordinateTuple w) (Fin.last n)) =
          coordinateTuple w
      exact Fin.snoc_init_self _

/-- The Sobolev array of order `q` of a field with smooth orbit, in the cylinder Sobolev space. -/
@[expose]
def ordinarySobolev (q : ℕ) (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) : SobolevSpace 1 q :=
  ofJet 1 (ordinarySpatialJet q u hu)

/-- The value component of the Sobolev array is the lifted field. -/
@[simp] theorem ordinarySobolev_value (q : ℕ) (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    value 1 (ordinarySobolev q u hu) = ordinaryLift u := value_ofJet 1 _

/-- Each entry of the Sobolev array is the lifted orbit derivative along its word. -/
theorem ordinarySobolev_coordinate (q : ℕ) (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u)
    (w : SobolevWord q) :
    (ordinarySobolev q u hu).val w = ordinaryLift
      (iteratedFDeriv ℝ w.1.val (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a u) 0
        (coordinateTuple w.2)) :=
  ordinarySpatialJet_word w.1.val q (Nat.le_of_lt_succ w.1.isLt) u hu w.2

/-- The Sobolev norm is at most the sum of the norms of the first `q` orbit derivatives. -/
theorem ordinarySobolev_norm_le (q : ℕ) (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    ‖ordinarySobolev q u hu‖ ≤ ∑ n ∈ Finset.range (q+1),
      ‖iteratedFDeriv ℝ n (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a u) 0‖ := by
  change ‖(ordinarySobolev q u hu).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))).mpr
  intro w
  rw [ordinarySobolev_coordinate, LinearIsometry.norm_map]
  have Heval := (iteratedFDeriv ℝ w.1.val
    (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a u) 0).unit_le_opNorm
        (coordinateTuple_norm_le w.2)
  apply Heval.trans
  exact Finset.single_le_sum
    (f := fun n ↦ ‖iteratedFDeriv ℝ n (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a u) 0‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr w.1.isLt)

/-- A family whose orbit derivatives up to order `q` are continuous is continuous in the Sobolev
norm. -/
theorem ordinarySobolev_continuous {T : Type*} [TopologicalSpace T]
    (q : ℕ) (u : T → EulerMeanSolenoidal.L2) (hu : ∀ t, SmoothOrbit (u t))
    (hjet : ∀ n ≤ q, Continuous
      (fun t ↦ iteratedFDeriv ℝ n (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a (u t)) 0)) :
    Continuous (fun t ↦ ordinarySobolev q (u t) (hu t)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  have heq : (fun t ↦ (ordinarySobolev q (u t) (hu t)).val w) =
      fun t ↦ ordinaryLift
        (iteratedFDeriv ℝ w.1.val (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a (u t)) 0
          (coordinateTuple w.2)) := funext fun t ↦ ordinarySobolev_coordinate q (u t) (hu t) w
  change Continuous (fun t ↦ (ordinarySobolev q (u t) (hu t)).val w)
  rw [heq]
  exact ordinaryLift.continuous.comp
    ((continuous_eval_const (coordinateTuple w.2)).comp
      (hjet w.1.val (Nat.le_of_lt_succ w.1.isLt)))

end Euler.MeanSmoothRepresentative
