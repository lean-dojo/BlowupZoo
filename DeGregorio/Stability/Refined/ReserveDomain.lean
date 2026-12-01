/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Boundary
public import PDE.Analysis.MeasureTheory.Lp.WeightedL2.Coefficient

/-!
# Integrability forced by the refined boundary reserve

The profile certificate `S₃ ϕ ≥ 0` implies that every nonnegative summand of
`S₂ ϕ` is dominated by `7.5 ϕ`. Consequently, finite paper energy gives the
profile and Hardy density factors in the refined derivative calculation, with
no perturbation-dependent domain certificate for these terms.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8, the cross term in the weighted `H¹` estimate,
  equations (8.15) to (8.24) and the choice `S₃ = 7.5 - S₂` of (8.29).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace DeGregorio.LinearStability.Refined

/-- Measurability of the left step cutoff in (8.16). -/
theorem measurable_stepLeft : Measurable stepLeft := by
  exact measurable_const.piecewise measurableSet_Iic measurable_const

/-- Measurability of the complementary step cutoff in (8.18). -/
theorem measurable_stepRight : Measurable stepRight :=
  measurable_const.sub measurable_stepLeft

private theorem bulkDensity_controls
    {L x : ℝ} {A AX phi : ℝ → ℝ} (hphi : 0 ≤ phi x) :
    0 ≤ bulkDensity L A AX phi x ∧
      625 * hilbertRemainder A x ^ 2 ≤ bulkDensity L A AX phi x ∧
      AX x ^ 2 * stepLeft x / leftDenominator x ≤ bulkDensity L A AX phi x ∧
      (100 / 27 : ℝ) * ((x - L) ^ 2 * AX x * stepRight x) ^ 2 ≤
        bulkDensity L A AX phi x := by
  have hchi : 0 ≤ stepLeft x := by unfold stepLeft; split_ifs <;> norm_num
  have hden : 0 ≤ leftDenominator x := by unfold leftDenominator; positivity
  have h1 : 0 ≤ (3 / 20 : ℝ) * phi x := by positivity
  have h2 : 0 ≤ 625 * hilbertRemainder A x ^ 2 := by positivity
  have h3 : 0 ≤ (2 : ℝ) / x ^ 4 := by positivity
  have h4 : 0 ≤ (1 / 20 : ℝ) / x ^ 2 := by positivity
  have h5 : 0 ≤ AX x ^ 2 * stepLeft x / leftDenominator x := by positivity
  have h6 : 0 ≤ (3 / 100 : ℝ) * (1 / (x - L) ^ 2 + 1 / (x + L) ^ 2) := by positivity
  have h7 : 0 ≤ (100 / 27 : ℝ) * ((x - L) ^ 2 * AX x * stepRight x) ^ 2 := by positivity
  dsimp only [bulkDensity]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The density `S₂ ϕ` of (8.22) is nonnegative where `ϕ ≥ 0`. -/
private theorem bulkDensity_nonneg {L x : ℝ} {A AX phi : ℝ → ℝ} (hphi : 0 ≤ phi x) :
    0 ≤ bulkDensity L A AX phi x :=
  (bulkDensity_controls hphi).1

/-- Measurability of the bulk density, including both step cutoffs. -/
private theorem measurable_bulkDensity
    {L : ℝ} {A AX phi : ℝ → ℝ}
    (hA : Measurable A) (hAX : Measurable AX) (hphi : Measurable phi) :
    Measurable (bulkDensity L A AX phi) := by
  have hc := measurable_stepLeft
  have hr := measurable_stepRight
  unfold bulkDensity hilbertRemainder leftDenominator
  fun_prop

/-- Measurability of `S₃ ϕ`. -/
theorem measurable_boundaryWeight
    {L : ℝ} {A AX phi : ℝ → ℝ}
    (hA : Measurable A) (hAX : Measurable AX) (hphi : Measurable phi) :
    Measurable (boundaryWeight L A AX phi) :=
  (hphi.const_mul _).sub (measurable_bulkDensity hA hAX hphi)

/-- Integration of the eight bulk-density terms. Only their weighted
`L²` memberships and the left density's integrability are needed. -/
theorem integral_bulkDensity_eq
    {L : ℝ} {A AX phi omega : ℝ → ℝ}
    (hE0 : IntegrableOn (fun x ↦ omega x ^ 2 * phi x) (Ioo 0 L))
    (hω2 : MemLp omega 2 (volume.restrict (Ioo 0 L)))
    (hBω : MemLp (fun x ↦ hilbertRemainder A x * omega x) 2
      (volume.restrict (Ioo 0 L)))
    (hsecond : MemLp (fun x ↦ omega x / x ^ 2) 2 (volume.restrict (Ioo 0 L)))
    (hq : MemLp (fun x ↦ omega x / x) 2 (volume.restrict (Ioo 0 L)))
    (hqL : MemLp (fun x ↦ omega x / (x - L)) 2 (volume.restrict (Ioo 0 L)))
    (hqNeg : MemLp (fun x ↦ omega x / (x + L)) 2 (volume.restrict (Ioo 0 L)))
    (hleft : IntegrableOn
      (fun x ↦ AX x ^ 2 * stepLeft x * omega x ^ 2 / leftDenominator x) (Ioo 0 L))
    (hright : MemLp (fun x ↦ (x - L) ^ 2 * AX x * stepRight x * omega x)
      2 (volume.restrict (Ioo 0 L))) :
    IntegrableOn (fun x ↦ omega x ^ 2 * bulkDensity L A AX phi x) (Ioo 0 L) ∧
    (∫ x in Ioo 0 L, omega x ^ 2 * bulkDensity L A AX phi x) =
      (3 / 20 : ℝ) * (∫ x in Ioo 0 L, omega x ^ 2 * phi x) +
      (1 / 2500 : ℝ) * (∫ x in Ioo 0 L, omega x ^ 2) +
      625 * (∫ x in Ioo 0 L, (hilbertRemainder A x * omega x) ^ 2) +
      2 * (∫ x in Ioo 0 L, (omega x / x ^ 2) ^ 2) +
      (1 / 20 : ℝ) * (∫ x in Ioo 0 L, (omega x / x) ^ 2) +
      (∫ x in Ioo 0 L, AX x ^ 2 * stepLeft x * omega x ^ 2 / leftDenominator x) +
      (3 / 100 : ℝ) * (∫ x in Ioo 0 L,
        (omega x / (x - L)) ^ 2 + (omega x / (x + L)) ^ 2) +
      (100 / 27 : ℝ) * ∫ x in Ioo 0 L,
        ((x - L) ^ 2 * AX x * stepRight x * omega x) ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ (3 / 20 : ℝ) * (omega x ^ 2 * phi x) +
    (1 / 2500 : ℝ) * omega x ^ 2 + 625 * (hilbertRemainder A x * omega x) ^ 2 +
    2 * (omega x / x ^ 2) ^ 2 + (1 / 20 : ℝ) * (omega x / x) ^ 2 +
    AX x ^ 2 * stepLeft x * omega x ^ 2 / leftDenominator x +
    (3 / 100 : ℝ) * ((omega x / (x - L)) ^ 2 + (omega x / (x + L)) ^ 2) +
    (100 / 27 : ℝ) * ((x - L) ^ 2 * AX x * stepRight x * omega x) ^ 2
  have hF : IntegrableOn F (Ioo 0 L) :=
    (((((((hE0.const_mul _).add (hω2.integrable_sq.const_mul _)).add
      (hBω.integrable_sq.const_mul _)).add (hsecond.integrable_sq.const_mul _)).add
      (hq.integrable_sq.const_mul _)).add hleft).add
      ((hqL.integrable_sq.add hqNeg.integrable_sq).const_mul _)).add
      (hright.integrable_sq.const_mul _)
  have hFval : (∫ x in Ioo 0 L, F x) =
      (3 / 20 : ℝ) * (∫ x in Ioo 0 L, omega x ^ 2 * phi x) +
      (1 / 2500 : ℝ) * (∫ x in Ioo 0 L, omega x ^ 2) +
      625 * (∫ x in Ioo 0 L, (hilbertRemainder A x * omega x) ^ 2) +
      2 * (∫ x in Ioo 0 L, (omega x / x ^ 2) ^ 2) +
      (1 / 20 : ℝ) * (∫ x in Ioo 0 L, (omega x / x) ^ 2) +
      (∫ x in Ioo 0 L, AX x ^ 2 * stepLeft x * omega x ^ 2 / leftDenominator x) +
      (3 / 100 : ℝ) * (∫ x in Ioo 0 L,
        (omega x / (x - L)) ^ 2 + (omega x / (x + L)) ^ 2) +
      (100 / 27 : ℝ) * ∫ x in Ioo 0 L,
        ((x - L) ^ 2 * AX x * stepRight x * omega x) ^ 2 := by
    dsimp only [F]
    repeat rw [integral_add]
    · simp only [integral_const_mul, integral_add hqL.integrable_sq hqNeg.integrable_sq]
    all_goals
      repeat' first
        | apply Integrable.add
        | exact hE0.const_mul _
        | exact hω2.integrable_sq.const_mul _
        | exact hBω.integrable_sq.const_mul _
        | exact hsecond.integrable_sq.const_mul _
        | exact hq.integrable_sq.const_mul _
        | exact hleft
        | exact (hqL.integrable_sq.add hqNeg.integrable_sq).const_mul _
        | exact hright.integrable_sq.const_mul _
        | exact hqL.integrable_sq
        | exact hqNeg.integrable_sq
  have hFpoint (x : ℝ) : F x = omega x ^ 2 * bulkDensity L A AX phi x := by
    dsimp only [F, bulkDensity]
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  have hFeq : F = fun x ↦ omega x ^ 2 * bulkDensity L A AX phi x := funext hFpoint
  rw [hFeq] at hF hFval
  exact ⟨hF, hFval⟩

variable {L : ℝ} {A AX phi omega : ℝ → ℝ}
variable (hA : Measurable A) (hAX : Measurable AX) (hphi : Measurable phi)
variable (homega : AEStronglyMeasurable omega (volume.restrict (Ioo 0 L)))
variable (hphi0 : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ phi x)
variable (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ boundaryWeight L A AX phi x)
variable (henergy : IntegrableOn (fun x ↦ omega x ^ 2 * phi x) (Ioo 0 L))

include hA hAX hphi homega hphi0 hW henergy in
/-- Finite ordinary energy gives the boundary-weighted `L²` factor in (8.24). -/
theorem memLp_boundaryWeight_of_energy :
    MemLp (fun x ↦ omega x * √(boundaryWeight L A AX phi x))
      2 (volume.restrict (Ioo 0 L)) := by
  have hm : AEStronglyMeasurable (boundaryWeight L A AX phi)
      (volume.restrict (Ioo 0 L)) :=
    (measurable_boundaryWeight hA hAX hphi).aestronglyMeasurable
  apply memLp_mul_sqrt_of_integrable_weighted_sq_ae homega hm hW
  have hi := integrable_mul_weighted_sq_of_le hm homega hW
    (C := 15 / 2) ?_ henergy
  · simpa only [mul_comm] using hi
  filter_upwards [hphi0] with x hx
  have h := bulkDensity_nonneg (L := L) (A := A) (AX := AX) hx
  dsimp only [boundaryWeight]
  linarith

include hA homega hphi0 hW henergy in
/-- The factor `(ω̄xx ψ - d₁/x + d₂x) ω` of (8.15) is square integrable from reserve positivity. -/
theorem memLp_hilbertRemainder_of_energy :
    MemLp (fun x ↦ hilbertRemainder A x * omega x)
      2 (volume.restrict (Ioo 0 L)) := by
  have hm : Measurable (hilbertRemainder A) := by
    unfold hilbertRemainder
    fun_prop
  apply memLp_mul_of_sq_le_weight hm.aestronglyMeasurable homega
    (C := (15 / 2) / 625) ?_ henergy
  filter_upwards [hphi0, hW] with x hx hwx
  have h := (bulkDensity_controls (L := L) (A := A) (AX := AX) hx).2.1
  dsimp only [boundaryWeight] at hwx
  linarith

include hAX homega hphi0 hW henergy in
/-- The left Young density in (8.17) is integrable from the same energy. -/
theorem integrable_left_density_of_energy :
    IntegrableOn
      (fun x ↦ AX x ^ 2 * stepLeft x * omega x ^ 2 / leftDenominator x) (Ioo 0 L) := by
  have hc := measurable_stepLeft
  have hm : Measurable (fun x ↦ AX x ^ 2 * stepLeft x / leftDenominator x) := by
    unfold leftDenominator
    fun_prop
  have hi := integrable_mul_weighted_sq_of_le hm.aestronglyMeasurable homega
    (C := 15 / 2) ?_ ?_ henergy
  · apply hi.congr
    exact Eventually.of_forall fun x ↦ by dsimp; ring
  · exact Eventually.of_forall fun x ↦ by
      have hchi : 0 ≤ stepLeft x := by unfold stepLeft; split_ifs <;> norm_num
      have hden : 0 ≤ leftDenominator x := by unfold leftDenominator; positivity
      positivity
  · filter_upwards [hphi0, hW] with x hx hwx
    have h := (bulkDensity_controls (L := L) (A := A) (AX := AX) hx).2.2.1
    dsimp only [boundaryWeight] at hwx
    linarith

include hAX homega hphi0 hW henergy in
/-- The right Young factor in (8.19) is square integrable from reserve positivity. -/
theorem memLp_right_density_of_energy :
    MemLp (fun x ↦ (x - L) ^ 2 * AX x * stepRight x * omega x)
      2 (volume.restrict (Ioo 0 L)) := by
  have hc := measurable_stepRight
  have hm : Measurable (fun x ↦ (x - L) ^ 2 * AX x * stepRight x) := by fun_prop
  apply memLp_mul_of_sq_le_weight hm.aestronglyMeasurable homega
    (C := (15 / 2) / (100 / 27)) ?_ henergy
  filter_upwards [hphi0, hW] with x hx hwx
  have h := (bulkDensity_controls (L := L) (A := A) (AX := AX) hx).2.2.2
  dsimp only [boundaryWeight] at hwx
  linarith

end DeGregorio.LinearStability.Refined
