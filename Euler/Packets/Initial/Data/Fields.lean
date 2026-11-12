/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Field.Time.TimeFreeze
public import Euler.Packets.Finite.Profile.Fields

/-!
# The oscillatory and mean initial increments

At a fixed time the packet expansion splits into its oscillatory part `∑ κᵖAₚ + κᵖ⁺¹Cₚ` and its
angle-independent mean part `∑ κᵖBₚ`, as in (3.60) (`packet_split`). Both parts are realized as
cylinder fields from the continuous `L²` paths of the profiles. The oscillatory part vanishes
outside the transverse support, and the mean part does not depend on the angle.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.9.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 12 and 13.2.
-/

public section

noncomputable section


namespace Euler.PacketInitial

open Set Finset Euler.PacketProfileRecursion Euler.PacketPointJets Euler.PacketCylinderField
  Euler.FiniteGrades

/-- The field frozen at time `t`. -/
@[expose] def timeSlice (t : ℝ) (f : VectorField) : VectorField := fun z ↦ f (t, z.2)

/-- The grade coefficients `Aₚ + Cₚ₋₁` of the oscillatory part at time `t`. -/
@[expose] def highGrade (N : ℕ) (t : ℝ) (a : ℕ → Profile) : ℕ → VectorField :=
  assemble N (fun i ↦ timeSlice t (a i).high) (fun i ↦ timeSlice t (a i).corrector)

/-- The grade coefficients `Bₚ` of the mean part at time `t`. -/
@[expose] def meanGrade (N : ℕ) (t : ℝ) (a : ℕ → Profile) : ℕ → VectorField :=
  truncate N (fun i ↦ timeSlice t (a i).mean)

/-- The oscillatory part `∑ κᵖAₚ + κᵖ⁺¹Cₚ` at time `t`. -/
@[expose] def high (N : ℕ) (κ t : ℝ) (a : ℕ → Profile) : VectorField :=
  fieldSum (N+1) κ (highGrade N t a)

/-- The mean part `∑ κᵖBₚ` at time `t`. -/
@[expose] def mean (N : ℕ) (κ t : ℝ) (a : ℕ → Profile) : VectorField :=
  fieldSum (N+1) κ (meanGrade N t a)

/-- The oscillatory part is `∑ κᵖAₚ + κ ∑ κᵖCₚ`. -/
private theorem high_eq (N : ℕ) (κ t : ℝ) (a : ℕ → Profile) :
    high N κ t a = fieldSum N κ (fun i ↦ timeSlice t (a i).high) +
      κ • fieldSum N κ (fun i ↦ timeSlice t (a i).corrector) := by
  funext z
  have h := congrFun (evaluate_assemble N κ (fun i ↦ timeSlice t (a i).high)
    (fun i ↦ timeSlice t (a i).corrector)) z
  simpa only [high, highGrade, fieldSum, evaluate, Finset.sum_apply, Pi.smul_apply,
      Pi.add_apply] using h

/-- The mean part is `∑ κᵖBₚ`. -/
theorem mean_eq (N : ℕ) (κ t : ℝ) (a : ℕ → Profile) :
    mean N κ t a = fieldSum N κ (fun i ↦ timeSlice t (a i).mean) := by
  funext z
  have h := congrFun (evaluate_truncate_extend N (N+1) (by omega) κ
    (fun i ↦ timeSlice t (a i).mean)) z
  simpa only [mean, meanGrade, fieldSum, evaluate, Finset.sum_apply, Pi.smul_apply] using h

/-- The packet velocity at time `t` is the oscillatory part plus the mean part. -/
theorem packet_split (N : ℕ) (κ t : ℝ) (a : ℕ → Profile) :
    timeSlice t (fieldSum (N+1) κ (assembledVelocity N a)) =
      high N κ t a + mean N κ t a := by
  rw [high_eq, mean_eq]
  funext z
  have he := congrFun (evaluate_assemble N κ (fun i ↦ (a i).high+(a i).mean)
    (fun i ↦ (a i).corrector)) (t, z.2)
  simpa only [timeSlice, fieldSum, evaluate, assembledVelocity, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, smul_add, sum_add_distrib, add_assoc, add_comm, add_left_comm] using he

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 ≤ T} {N : ℕ}
  {a : ℕ → Profile} {support : Set ℝ^3}

/-- The oscillatory grade coefficients as cylinder fields. -/
@[expose] def highGradeField (G : ∀ i, i ≤ N → ProfileRegularity P T hT support (a i))
    (t : Icc (0 : ℝ) T) (n : ℕ) : Field P T (highGrade N t a n) :=
  Field.assembleFamily N _ _ (fun i hi ↦ (G i hi).high.freeze t)
    (fun i hi ↦ (G i hi).corrector.freeze t) n

/-- The mean grade coefficients as cylinder fields. -/
@[expose] def meanGradeField (G : ∀ i, i ≤ N → ProfileRegularity P T hT support (a i))
    (t : Icc (0 : ℝ) T) (n : ℕ) : Field P T (meanGrade N t a n) :=
  Field.truncateFamily N _ (fun i hi ↦ (G i hi).mean.freeze t) n

/-- The oscillatory part as a cylinder field. -/
@[expose] def highField (G : ∀ i, i ≤ N → ProfileRegularity P T hT support (a i))
    (t : Icc (0 : ℝ) T) (κ : ℝ) : Field P T (high N κ t a) :=
  Field.evaluateFamily (N+1) κ _ (highGradeField G t)

/-- The mean part as a cylinder field. -/
@[expose] def meanField (G : ∀ i, i ≤ N → ProfileRegularity P T hT support (a i))
    (t : Icc (0 : ℝ) T) (κ : ℝ) : Field P T (mean N κ t a) :=
  Field.evaluateFamily (N+1) κ _ (meanGradeField G t)

/-- The oscillatory part vanishes outside the transverse support. -/
theorem high_zero_outside (G : ∀ i, i ≤ N → ProfileRegularity P T hT support (a i))
    (t : Icc (0 : ℝ) T) (κ s : ℝ) (x : ℝ^3) (hx : x ∉ support) (θ : ℝ) :
    high N κ t a (s, (x, θ)) = 0 := by
  rw [high_eq]
  change (∑ i ∈ range (N+1), κ^i • (a i).high (t, (x, θ))) +
    κ • (∑ i ∈ range (N+1), κ^i • (a i).corrector (t, (x, θ))) = 0
  have hh : (∑ i ∈ range (N+1), κ^i • (a i).high (t, (x, θ))) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [(G i (by have := mem_range.mp hi; omega)).high_zero t x hx θ, smul_zero]
  have hc : (∑ i ∈ range (N+1), κ^i • (a i).corrector (t, (x, θ))) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [(G i (by have := mem_range.mp hi; omega)).corrector_zero t x hx θ, smul_zero]
  rw [hh, hc, smul_zero, add_zero]

/-- The mean part does not depend on the angle. -/
theorem mean_angle (G : ∀ i, i ≤ N → ProfileRegularity P T hT support (a i))
    (t : Icc (0 : ℝ) T) (κ s : ℝ) (x : ℝ^3) (θ : ℝ) :
    mean N κ t a (s, (x, θ)) = mean N κ t a (s, (x, 0)) := by
  rw [mean_eq]
  change (∑ i ∈ range (N+1), κ^i • (a i).mean (t, (x, θ))) =
    ∑ i ∈ range (N+1), κ^i • (a i).mean (t, (x, 0))
  apply sum_congr rfl
  intro i hi
  rw [(G i (by have := mem_range.mp hi; omega)).mean_angle t x θ]

/-- The mean part vanishes outside a set containing the supports of all `Bₚ`. -/
theorem mean_zero_outside (t : ℝ) (κ s : ℝ) (a : ℕ → Profile)
    (K : Set ℝ^3)
    (hmean : ∀ i, i ≤ N → ∀ x, x ∉ K → ∀ θ, (a i).mean (t, (x, θ)) = 0)
    (x : ℝ^3) (hx : x ∉ K) (θ : ℝ) :
    mean N κ t a (s, (x, θ)) = 0 := by
  rw [mean_eq]
  change (∑ i ∈ range (N+1), κ^i • (a i).mean (t, (x, θ))) = 0
  apply sum_eq_zero
  intro i hi
  rw [hmean i (by have := mem_range.mp hi; omega) x hx θ, smul_zero]

end Euler.PacketInitial
