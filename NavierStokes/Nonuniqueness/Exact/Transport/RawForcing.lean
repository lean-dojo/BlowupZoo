/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Odd.ResidualRule
public import NavierStokes.Nonuniqueness.Exact.Trial.GramRules
public import NavierStokes.Nonuniqueness.Exact.Transport.Tables
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Interaction
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassRule
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.PeriodOrbitForm

/-!
# The Gram form of the forcing fields of even fields against a stored odd field

## Motivation

The fields of (4.57) of arXiv:2509.25116v3 (p. 40) are `F_j = (φ_j · ∇) v̄ + (v̄ · ∇) φ_j` for
even fields `φ_j` and the eigenfunction `v̄`, a stored odd field up to a constant factor. (4.83)
needs the quadratic form `c ↦ ∫ |∑ⱼ cⱼ F_j|²` over `ℝ³`. Is it a finite sum of values of tables,
and which sums does a certificate have to bound?

## The idea

The stored odd field is its first spherical column plus the field of the tables of the later
columns (`Exact/Odd/ColumnSplit.lean`), and a transport is additive in each field. So the
weighted frame components of `F_j` are the values of two tables, `forcingTrig₀` for the first
column and `forcingTrig₁` for the rest. The first is odd and the second even about `β = 0`,
both are odd about `β = π/2`, and both have the parities in `θ` of a velocity odd in `z`.

The square of a combination is integrated exactly by the rule on the full period in `β` and
the sine rule in `θ`. By orbits (`PeriodOrbitForm`) this is a sum over the rows `β_j` in
`(0, π/2)` of the form of the combination, with the weight of the nodes `β`, `π - β`, and of the
form with the second table reversed, with the weight of the nodes `π + β`, `2π - β`. The second
weight is small and has both signs. The reversed form is at most twice the first form plus
eight times the form of the first column alone, and that one is at most its trace times `|c|²`.
So the whole form is bounded from bounds of the first form and of the trace at each row.

## Main results

All for a stored odd field `B` with `M` by `L` modes and even fields with `Mφ` by `Lφ` modes of
the same positive scale (scope: all).

* `rawForcing`, `memLp_two_rawForcing`: the field and its class.
* `forcingTrig₀`, `forcingTrig₁`, `inner_frame_rawForcing`: the two tables and their meaning.
* `forcingTrig₀_parityAtβ_zero` and seven companions, `eval_forcingTrig₁_zero`: the parities
  and the value of the even table at `β = 0`.
* `forcingRowForm`, `forcingRowTrace₀`, `forcingRowForm_nonneg`, `forcingRowForm_neg_one_le`,
  `forcingRowForm_zero_le`: the forms of a row and the two inequalities between them.
* `integral_norm_sq_sum_smul_rawForcing_eq_periodRule`: the exact rule on the period.
* `integral_norm_sq_sum_smul_rawForcing_eq_orbits`: the same sum by orbits.
* `integral_norm_sq_sum_smul_rawForcing_le_of_rows`: the bound from bounds of the rows.

## Relations

`CompactifiedTrig.forcing` and its parities (`Exact/Transport/Tables.lean`);
`CandidateCoefficients.cartesianVelocity_eq_add`, `laterVelocity_eventuallyEq`,
`laterVelocityTrig` (`Exact/Odd/`); `TrigPoly2.integral_integral_sum_mul_mul_sin_eq_periodRule`
(staged PDEAtlas); `sum_periodNodes_sq_eq_orbits`, `sum_orbit_forms_le` (`PeriodOrbitForm`). The
twin for the residual of the eigenpair is `integral_inner_rawResidual_eq_periodRule`
(`Exact/Odd/ResidualRule.lean`), whose proof this module follows. Level 8's
`DecayingCoefficients.integral_sq_interaction_eq_nodes` is the case of one transport of two
even fields, where the quarter rule is exact. `Exact/Transport/ForcingEven.lean` applies the
last theorem to the November fields.

## What stays open

The forms of the rows and the traces are not bounded here; that is the row program of the
certificate. The lower bound of the mass of the stored field is not needed here.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
  PDE.CoordinateSystems.Spherical CAS.Analysis Set Finset
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients OddCoefficients)
open NavierStokes.SpectralProfile.CompactifiedTrig (field forcing inner_frame_forcing
  forcing_parityAtβ_zero_of_odd_of_odd forcing_parityAtβ_zero_of_odd_of_even
  forcing_parityAtβ_pi_div_two forcing_parityAtθ_zero forcing_parityAtθ_pi_div_two
  eval_forcing_zero)
open scoped RealInnerProductSpace Topology

variable {M L Mφ Lφ n : ℕ} (B : CandidateCoefficients M L)

/-! ### The field and its tables -/

/-- The raw forcing field `(Φ · ∇) v + (v · ∇) Φ` of an even field `Φ` and a stored odd field
`v`, as a field on `ℝ³`. -/
def rawForcing (Φ : DecayingCoefficients Mφ Lφ) (x : ℝ^3) : ℝ^3 :=
  fderiv ℝ B.cartesianVelocity x (Φ.cartesianVelocity x) +
    fderiv ℝ Φ.cartesianVelocity x (B.cartesianVelocity x)

/-- The table of the raw forcing field with the first spherical column of the stored field:
odd about `β = 0`. -/
def forcingTrig₀ (Φ : DecayingCoefficients Mφ Lφ) (k : Fin 3) :
    TrigPoly2 (2 * Mφ + 2 * M + 8) (2 * Lφ + 2 * L + 1) ℝ :=
  forcing B.scale Φ.velocityTrig B.firstColumn.velocityTrig k

/-- The table of the raw forcing field with the columns `l ≥ 1` and the swirl of the stored
field: even about `β = 0`. -/
def forcingTrig₁ (Φ : DecayingCoefficients Mφ Lφ) (k : Fin 3) :
    TrigPoly2 (2 * Mφ + 2 * M + 8) (2 * Lφ + 2 * L + 1) ℝ :=
  forcing B.scale Φ.velocityTrig B.laterVelocityTrig k

/-- The raw forcing field of an even field and a stored odd field of positive scales is square
integrable: in each term one factor is bounded and the other is square integrable, as in
`November.memLp_two_forcingEven`. -/
theorem memLp_two_rawForcing (Φ : DecayingCoefficients Mφ Lφ) (hs : 0 < B.scale)
    (hΦ : 0 < Φ.scale) : MemLp (B.rawForcing Φ) 2 volume := by
  have hB := B.decayingFieldBounds hs
  have hΦb := Φ.decayingFieldBounds hΦ
  obtain ⟨C, hC, hb⟩ := B.exists_one_add_norm_sq_bound_cartesianVelocity hs
  obtain ⟨D, hD, hd⟩ := hB.fderiv_bound
  exact (memLp_two_advectiveDerivative_of_fderiv_bound hΦb.continuous hΦb.memLp_two
    ⟨D, fun x ↦ (hd x).trans (div_le_self hD (one_le_pow₀ (by linarith [norm_nonneg x])))⟩).add
    (memLp_two_advectiveDerivative_of_bound hB.continuous
      ⟨C, fun x ↦ (hb x).trans (div_le_self hC (one_le_pow₀ (by linarith [norm_nonneg x])))⟩
      hΦb.memLp_two_fderiv)

/-- **The weighted frame components of the raw forcing field are the sum of the values of its
two tables**, at every point off the axis, for fields of one positive scale. The stored field
and its derivative split by columns; near the point each part and the even field are fields of
tables, and `inner_frame_forcing` applies to each part. -/
theorem inner_frame_rawForcing (Φ : DecayingCoefficients Mφ Lφ) (hs : 0 < B.scale)
    (hΦ : Φ.scale = B.scale) {β θ : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 *
        ⟪frame θ φ k, B.rawForcing Φ (point (B.scale * Real.tan β) θ φ)⟫ =
      (B.forcingTrig₀ Φ k).eval β θ + (B.forcingTrig₁ Φ k).eval β θ := by
  have hx := point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ
  have hx0 := ne_zero_of_notMem_symmetryAxis hx
  have e0 := B.firstColumn.cartesianVelocity_eventuallyEq hx
  rw [firstColumn_scale] at e0
  have e1 := B.laterVelocity_eventuallyEq hx
  have eΦ := Φ.cartesianVelocity_eventuallyEq hx
  rw [hΦ] at eΦ
  have c0 : ContDiffAt ℝ 2 B.firstColumn.cartesianVelocity
      (point (B.scale * Real.tan β) θ φ) :=
    (B.firstColumn.contDiffAt_cartesianVelocity hx0).of_le (by simp)
  have d0 : DifferentiableAt ℝ B.firstColumn.cartesianVelocity
      (point (B.scale * Real.tan β) θ φ) := c0.differentiableAt (by norm_num)
  have d1 : DifferentiableAt ℝ B.laterVelocity (point (B.scale * Real.tan β) θ φ) :=
    (B.contDiffAt_laterVelocity hx0).differentiableAt (by norm_num)
  -- the stored field and its derivative, by columns, as fields of tables
  have hD : fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ) =
      fderiv ℝ (field B.scale B.firstColumn.velocityTrig) (point (B.scale * Real.tan β) θ φ) +
        fderiv ℝ (field B.scale B.laterVelocityTrig) (point (B.scale * Real.tan β) θ φ) := by
    rw [B.cartesianVelocity_eq_add, fderiv_fun_add d0 d1, e0.fderiv_eq, e1.fderiv_eq]
  have hsum : B.cartesianVelocity (point (B.scale * Real.tan β) θ φ) =
      B.firstColumn.cartesianVelocity (point (B.scale * Real.tan β) θ φ) +
        B.laterVelocity (point (B.scale * Real.tan β) θ φ) :=
    congrFun B.cartesianVelocity_eq_add _
  have hU0 : ∀ i k l, (B.firstColumn.velocityTrig 2).coeff i 0 k l = 0 :=
    fun i k l ↦ B.firstColumn.swirlTrig_coeff_cos_θ i k l
  have h0 := inner_frame_forcing (Nβ := 2 * Mφ + 2 * M + 8) (Nθ := 2 * Lφ + 2 * L + 1)
    (A := Φ.velocityTrig) (U := B.firstColumn.velocityTrig) hs hβ hθ φ
    Φ.velocityTrig_supported.swirl_coeff_cos_θ hU0 (by omega) (by omega) k
  have h1 := inner_frame_forcing (Nβ := 2 * Mφ + 2 * M + 8) (Nθ := 2 * Lφ + 2 * L + 1)
    (A := Φ.velocityTrig) (U := B.laterVelocityTrig) hs hβ hθ φ
    Φ.velocityTrig_supported.swirl_coeff_cos_θ B.laterVelocityTrig_supported.swirl_coeff_cos_θ
    (by omega) (by omega) k
  rw [forcingTrig₀, forcingTrig₁, ← h0, ← h1, ← mul_add, ← inner_add_right, rawForcing, hD,
    hsum, e0.eq_of_nhds, e1.eq_of_nhds, eΦ.fderiv_eq, eΦ.eq_of_nhds]
  congr 2
  simp only [PDE.advectiveDerivative, add_apply, _root_.map_add]
  abel

/-! ### Parities of the two tables -/

/-- The swirl table of the first column has no cosine in `θ` (it is zero). -/
theorem firstColumn_velocityTrig_two_coeff_cos_θ (i : Fin 2) (k : Fin (2 * M + 3 + 1))
    (l : Fin (2 * L + 1)) : (B.firstColumn.velocityTrig 2).coeff i 0 k l = 0 :=
  B.firstColumn.swirlTrig_coeff_cos_θ i k l

/-- The table of the first column is odd about `β = 0`: the even field is odd there and the
first column even. -/
theorem forcingTrig₀_parityAtβ_zero (Φ : DecayingCoefficients Mφ Lφ) (k : Fin 3) :
    ParityAtβ 0 false (B.forcingTrig₀ Φ k) := by
  unfold forcingTrig₀
  exact forcing_parityAtβ_zero_of_odd_of_even Φ.velocityTrig_supported.swirl_coeff_cos_θ
    B.firstColumn_velocityTrig_two_coeff_cos_θ (by omega) (by omega)
    Φ.velocityTrig_parityAtβ_zero B.firstColumn.velocityTrig_parityAtβ_zero k

/-- The table of the first column is odd about `β = π/2`. -/
theorem forcingTrig₀_parityAtβ_pi_div_two (Φ : DecayingCoefficients Mφ Lφ) (k : Fin 3) :
    ParityAtβ (Real.pi / 2) false (B.forcingTrig₀ Φ k) := by
  unfold forcingTrig₀
  exact forcing_parityAtβ_pi_div_two Φ.velocityTrig_supported.swirl_coeff_cos_θ
    B.firstColumn_velocityTrig_two_coeff_cos_θ (by omega) (by omega)
    Φ.velocityTrig_parityAtβ_pi_div_two B.firstColumn.velocityTrig_parityAtβ_pi_div_two k

/-- The table of the later columns is even about `β = 0`: both fields are odd there. -/
theorem forcingTrig₁_parityAtβ_zero (Φ : DecayingCoefficients Mφ Lφ) (k : Fin 3) :
    ParityAtβ 0 true (B.forcingTrig₁ Φ k) := by
  unfold forcingTrig₁
  exact forcing_parityAtβ_zero_of_odd_of_odd Φ.velocityTrig_supported.swirl_coeff_cos_θ
    B.laterVelocityTrig_supported.swirl_coeff_cos_θ (by omega) (by omega)
    Φ.velocityTrig_parityAtβ_zero B.laterVelocityTrig_parityAtβ_zero k

/-- The table of the later columns is odd about `β = π/2`. -/
theorem forcingTrig₁_parityAtβ_pi_div_two (Φ : DecayingCoefficients Mφ Lφ) (k : Fin 3) :
    ParityAtβ (Real.pi / 2) false (B.forcingTrig₁ Φ k) := by
  unfold forcingTrig₁
  exact forcing_parityAtβ_pi_div_two Φ.velocityTrig_supported.swirl_coeff_cos_θ
    B.laterVelocityTrig_supported.swirl_coeff_cos_θ (by omega) (by omega)
    Φ.velocityTrig_parityAtβ_pi_div_two B.laterVelocityTrig_parityAtβ_pi_div_two k

/-- The table of the first column has the parities of a velocity about `θ = 0`. -/
theorem forcingTrig₀_parityAtθ_zero (Φ : DecayingCoefficients Mφ Lφ) (k : Fin 3) :
    ParityAtθ 0 (![true, false, false] k) (B.forcingTrig₀ Φ k) := by
  unfold forcingTrig₀
  exact forcing_parityAtθ_zero (by omega) (by omega) Φ.velocityTrig_parityAtθ_zero
    B.firstColumn.velocityTrig_parityAtθ_zero k

/-- The table of the first column has the parities of a velocity odd in `z` about `θ = π/2`. -/
theorem forcingTrig₀_parityAtθ_pi_div_two (Φ : DecayingCoefficients Mφ Lφ) (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (![false, true, false] k) (B.forcingTrig₀ Φ k) := by
  unfold forcingTrig₀
  exact forcing_parityAtθ_pi_div_two Φ.velocityTrig_supported.swirl_coeff_cos_θ
    B.firstColumn_velocityTrig_two_coeff_cos_θ (by omega) (by omega)
    Φ.velocityTrig_parityAtθ_pi_div_two B.firstColumn.velocityTrig_parityAtθ_pi_div_two k

/-- The table of the later columns has the parities of a velocity about `θ = 0`. -/
theorem forcingTrig₁_parityAtθ_zero (Φ : DecayingCoefficients Mφ Lφ) (k : Fin 3) :
    ParityAtθ 0 (![true, false, false] k) (B.forcingTrig₁ Φ k) := by
  unfold forcingTrig₁
  exact forcing_parityAtθ_zero (by omega) (by omega) Φ.velocityTrig_parityAtθ_zero
    B.laterVelocityTrig_parityAtθ_zero k

/-- The table of the later columns has the parities of a velocity odd in `z` about
`θ = π/2`. -/
theorem forcingTrig₁_parityAtθ_pi_div_two (Φ : DecayingCoefficients Mφ Lφ) (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (![false, true, false] k) (B.forcingTrig₁ Φ k) := by
  unfold forcingTrig₁
  exact forcing_parityAtθ_pi_div_two Φ.velocityTrig_supported.swirl_coeff_cos_θ
    B.laterVelocityTrig_supported.swirl_coeff_cos_θ (by omega) (by omega)
    Φ.velocityTrig_parityAtθ_pi_div_two B.laterVelocityTrig_parityAtθ_pi_div_two k

/-- The table of the later columns vanishes at `β = 0`, although it is even there. -/
theorem eval_forcingTrig₁_zero (Φ : DecayingCoefficients Mφ Lφ) (k : Fin 3) (θ : ℝ) :
    (B.forcingTrig₁ Φ k).eval 0 θ = 0 := by
  unfold forcingTrig₁
  exact eval_forcing_zero (by omega) (by omega) Φ.velocityTrig_parityAtβ_zero
    B.laterVelocityTrig_parityAtβ_zero k θ

/-! ### Combinations of the tables of a family -/

/-- The combination `∑ⱼ cⱼ T⁰ⱼ` of the tables of the first column of a family. -/
def combinedForcingTrig₀ (F : Fin n → DecayingCoefficients Mφ Lφ) (c : Fin n → ℝ) (k : Fin 3) :
    TrigPoly2 (2 * Mφ + 2 * M + 8) (2 * Lφ + 2 * L + 1) ℝ :=
  ∑ j, c j • B.forcingTrig₀ (F j) k

/-- The combination `∑ⱼ cⱼ T¹ⱼ` of the tables of the later columns of a family. -/
def combinedForcingTrig₁ (F : Fin n → DecayingCoefficients Mφ Lφ) (c : Fin n → ℝ) (k : Fin 3) :
    TrigPoly2 (2 * Mφ + 2 * M + 8) (2 * Lφ + 2 * L + 1) ℝ :=
  ∑ j, c j • B.forcingTrig₁ (F j) k

/-- The value of the combined table of the first column. -/
theorem eval_combinedForcingTrig₀ (F : Fin n → DecayingCoefficients Mφ Lφ) (c : Fin n → ℝ)
    (k : Fin 3) (β θ : ℝ) : (B.combinedForcingTrig₀ F c k).eval β θ =
      ∑ j, c j * (B.forcingTrig₀ (F j) k).eval β θ := by
  simp only [combinedForcingTrig₀, eval_sum, eval_smul, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- The value of the combined table of the later columns. -/
theorem eval_combinedForcingTrig₁ (F : Fin n → DecayingCoefficients Mφ Lφ) (c : Fin n → ℝ)
    (k : Fin 3) (β θ : ℝ) : (B.combinedForcingTrig₁ F c k).eval β θ =
      ∑ j, c j * (B.forcingTrig₁ (F j) k).eval β θ := by
  simp only [combinedForcingTrig₁, eval_sum, eval_smul, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- The two combined tables with a sign `σ` on the second, as one combination. -/
theorem eval_combinedForcingTrig_add (F : Fin n → DecayingCoefficients Mφ Lφ) (c : Fin n → ℝ)
    (k : Fin 3) (σ β θ : ℝ) :
    (B.combinedForcingTrig₀ F c k).eval β θ + σ * (B.combinedForcingTrig₁ F c k).eval β θ =
      ∑ j, c j * ((B.forcingTrig₀ (F j) k).eval β θ + σ * (B.forcingTrig₁ (F j) k).eval β θ) := by
  rw [eval_combinedForcingTrig₀, eval_combinedForcingTrig₁, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

/-! ### The forms of a row -/

/-- The form of the row `β` of a family with the sign `σ` of the second part: the weighted sum
over the nodes in `θ` of the squares of the combination `∑ⱼ cⱼ (T⁰ⱼ + σ T¹ⱼ)`. The field itself
is `σ = 1`, the field at the reflected nodes `σ = -1`, the part of the first column `σ = 0`. -/
def forcingRowForm (F : Fin n → DecayingCoefficients Mφ Lφ) (σ : ℝ) (P : ℕ) (β : ℝ)
    (c : Fin n → ℝ) : ℝ :=
  ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3,
    (∑ j, c j * ((B.forcingTrig₀ (F j) k).eval β (m * Real.pi / (2 * P)) +
      σ * (B.forcingTrig₁ (F j) k).eval β (m * Real.pi / (2 * P)))) ^ 2

/-- The trace of the form of the part of the first column at the row `β`. -/
def forcingRowTrace₀ (F : Fin n → DecayingCoefficients Mφ Lφ) (P : ℕ) (β : ℝ) : ℝ :=
  ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3,
    ∑ j, (B.forcingTrig₀ (F j) k).eval β (m * Real.pi / (2 * P)) ^ 2

/-- The form of a row in the combined tables. -/
theorem forcingRowForm_eq (F : Fin n → DecayingCoefficients Mφ Lφ) (σ : ℝ) (P : ℕ) (β : ℝ)
    (c : Fin n → ℝ) : B.forcingRowForm F σ P β c =
      ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3,
        ((B.combinedForcingTrig₀ F c k).eval β (m * Real.pi / (2 * P)) +
          σ * (B.combinedForcingTrig₁ F c k).eval β (m * Real.pi / (2 * P))) ^ 2 := by
  simp only [forcingRowForm, eval_combinedForcingTrig_add]

/-- The form of a row is nonnegative: the sine weights are positive. -/
theorem forcingRowForm_nonneg (F : Fin n → DecayingCoefficients Mφ Lφ) (σ : ℝ) {P : ℕ}
    (hP : 0 < P) (β : ℝ) (c : Fin n → ℝ) : 0 ≤ B.forcingRowForm F σ P β c :=
  sum_nonneg fun m _ ↦ mul_nonneg (quarterSinWeight_pos hP m).le
    (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **The form with the second part reversed is at most twice the form of the field plus eight
times the form of the first column**: `(x - y)² ≤ 2 (x + y)² + 8 x²` at every node. -/
theorem forcingRowForm_neg_one_le (F : Fin n → DecayingCoefficients Mφ Lφ) {P : ℕ}
    (hP : 0 < P) (β : ℝ) (c : Fin n → ℝ) :
    B.forcingRowForm F (-1) P β c ≤
      2 * B.forcingRowForm F 1 P β c + 8 * B.forcingRowForm F 0 P β c := by
  rw [forcingRowForm_eq, forcingRowForm_eq, forcingRowForm_eq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine sum_le_sum fun m _ ↦ ?_
  have hw := (quarterSinWeight_pos hP m).le
  have hk : ∑ k : Fin 3, ((B.combinedForcingTrig₀ F c k).eval β (m * Real.pi / (2 * P)) +
      -1 * (B.combinedForcingTrig₁ F c k).eval β (m * Real.pi / (2 * P))) ^ 2 ≤
      2 * ∑ k : Fin 3, ((B.combinedForcingTrig₀ F c k).eval β (m * Real.pi / (2 * P)) +
        1 * (B.combinedForcingTrig₁ F c k).eval β (m * Real.pi / (2 * P))) ^ 2 +
      8 * ∑ k : Fin 3, ((B.combinedForcingTrig₀ F c k).eval β (m * Real.pi / (2 * P)) +
        0 * (B.combinedForcingTrig₁ F c k).eval β (m * Real.pi / (2 * P))) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun k _ ↦ ?_
    nlinarith [sq_nonneg (3 * (B.combinedForcingTrig₀ F c k).eval β (m * Real.pi / (2 * P)) +
      (B.combinedForcingTrig₁ F c k).eval β (m * Real.pi / (2 * P)))]
  calc quarterSinWeight P m * ∑ k : Fin 3,
        ((B.combinedForcingTrig₀ F c k).eval β (m * Real.pi / (2 * P)) +
          -1 * (B.combinedForcingTrig₁ F c k).eval β (m * Real.pi / (2 * P))) ^ 2
      ≤ quarterSinWeight P m *
          (2 * ∑ k : Fin 3, ((B.combinedForcingTrig₀ F c k).eval β (m * Real.pi / (2 * P)) +
            1 * (B.combinedForcingTrig₁ F c k).eval β (m * Real.pi / (2 * P))) ^ 2 +
          8 * ∑ k : Fin 3, ((B.combinedForcingTrig₀ F c k).eval β (m * Real.pi / (2 * P)) +
            0 * (B.combinedForcingTrig₁ F c k).eval β (m * Real.pi / (2 * P))) ^ 2) :=
        mul_le_mul_of_nonneg_left hk hw
    _ = _ := by ring

/-- **The form of the first column is at most its trace times `|c|²`**, by the inequality of
Cauchy and Schwarz at every node and component. -/
theorem forcingRowForm_zero_le (F : Fin n → DecayingCoefficients Mφ Lφ) {P : ℕ} (hP : 0 < P)
    (β : ℝ) (c : Fin n → ℝ) :
    B.forcingRowForm F 0 P β c ≤ B.forcingRowTrace₀ F P β * ∑ j, c j ^ 2 := by
  unfold forcingRowForm forcingRowTrace₀
  rw [Finset.sum_mul]
  refine sum_le_sum fun m _ ↦ ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (quarterSinWeight_pos hP m).le
  rw [Finset.sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  have h : (∑ j, c j * (B.forcingTrig₀ (F j) k).eval β (m * Real.pi / (2 * P))) ^ 2 ≤
      (∑ j, c j ^ 2) * ∑ j, (B.forcingTrig₀ (F j) k).eval β (m * Real.pi / (2 * P)) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c _
  simp only [zero_mul, add_zero]
  exact h.trans (mul_comm _ _).le

/-! ### The exact rule -/

/-- The weighted square of a combination of raw forcing fields at a point off the axis is the
sum of the squares of the three combined tables. -/
theorem weighted_norm_sq_sum_smul_rawForcing_point (F : Fin n → DecayingCoefficients Mφ Lφ)
    (hs : 0 < B.scale) (hF : ∀ j, (F j).scale = B.scale) (c : Fin n → ℝ) {β θ : ℝ}
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    Real.sin β ^ 2 / Real.cos β ^ 4 *
        ‖∑ j, c j • B.rawForcing (F j) (point (B.scale * Real.tan β) θ φ)‖ ^ 2 =
      ∑ k, (B.combinedForcingTrig₀ F c k + B.combinedForcingTrig₁ F c k).eval β θ *
        (B.combinedForcingTrig₀ F c k + B.combinedForcingTrig₁ F c k).eval β θ := by
  have hentry : ∀ k : Fin 3, Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      ∑ j, c j • B.rawForcing (F j) (point (B.scale * Real.tan β) θ φ)⟫ =
      (B.combinedForcingTrig₀ F c k + B.combinedForcingTrig₁ F c k).eval β θ := by
    intro k
    rw [eval_add, eval_combinedForcingTrig₀, eval_combinedForcingTrig₁, inner_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, ← mul_add, ← B.inner_frame_rawForcing (F j) hs (hF j) hβ hθ φ k]
    ring
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_frame θ φ, Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← hentry k]
  ring

/-- **The form of a combination of raw forcing fields as a node sum on the period.** For even
fields `F j` and a stored odd field of one positive scale `s`, every `c`, and every `Nn`, `P`
with `2 (2Mφ + 2M + 8) < Nn` and `2Lφ + 2L + 1 ≤ P`,
`∫ |∑ⱼ cⱼ F_j|² = 4π s³ ∑_{i < 2Nn} W_i (form of the row i π / Nn with σ = 1)`, with no
remainder. The proof is that of `integral_inner_rawResidual_eq_periodRule`. -/
theorem integral_norm_sq_sum_smul_rawForcing_eq_periodRule
    (F : Fin n → DecayingCoefficients Mφ Lφ) (hs : 0 < B.scale)
    (hF : ∀ j, (F j).scale = B.scale) (c : Fin n → ℝ) {Nn P : ℕ}
    (hN : 2 * (2 * Mφ + 2 * M + 8) < Nn) (hLP : 2 * Lφ + 2 * L + 1 ≤ P) :
    ∫ x, ‖∑ j, c j • B.rawForcing (F j) x‖ ^ 2 =
      4 * Real.pi * B.scale ^ 3 * ∑ i : Fin (2 * Nn),
        quarterPeriodWeight Nn i * B.forcingRowForm F 1 P (i * Real.pi / Nn) c := by
  have hP : 0 < P := by omega
  have hFs : ∀ j, 0 < (F j).scale := fun j ↦ (hF j).symm ▸ hs
  have hint : Integrable fun x ↦ ‖∑ j, c j • B.rawForcing (F j) x‖ ^ 2 :=
    (memLp_finsetSum Finset.univ fun j _ ↦
      (B.memLp_two_rawForcing (F j) hs (hFs j)).const_smul (c j)).norm.integrable_sq
  -- the parities in `θ` of the combined tables
  have hθ0 : ∀ k : Fin 3, ParityAtθ 0 (![true, false, false] k)
      (B.combinedForcingTrig₀ F c k + B.combinedForcingTrig₁ F c k) := fun k ↦
    (ParityAtθ.sum _ fun j _ ↦ (B.forcingTrig₀_parityAtθ_zero (F j) k).smul (c j)).add
      (ParityAtθ.sum _ fun j _ ↦ (B.forcingTrig₁_parityAtθ_zero (F j) k).smul (c j))
  have hθπ : ∀ k : Fin 3, ParityAtθ (Real.pi / 2) (![false, true, false] k)
      (B.combinedForcingTrig₀ F c k + B.combinedForcingTrig₁ F c k) := fun k ↦
    (ParityAtθ.sum _ fun j _ ↦ (B.forcingTrig₀_parityAtθ_pi_div_two (F j) k).smul (c j)).add
      (ParityAtθ.sum _ fun j _ ↦ (B.forcingTrig₁_parityAtθ_pi_div_two (F j) k).smul (c j))
  rw [integral_eq_quadrant_of_compactified hint hs
    (G := fun β θ ↦ ∑ k, (B.combinedForcingTrig₀ F c k + B.combinedForcingTrig₁ F c k).eval β θ *
      (B.combinedForcingTrig₀ F c k + B.combinedForcingTrig₁ F c k).eval β θ)
    (continuous_finsetSum _ fun k _ ↦
      ((B.combinedForcingTrig₀ F c k + B.combinedForcingTrig₁ F c k).continuous_eval.mul
        (B.combinedForcingTrig₀ F c k + B.combinedForcingTrig₁ F c k).continuous_eval))
    (fun β hβ θ hθ φ ↦ B.weighted_norm_sq_sum_smul_rawForcing_point F hs hF c hβ hθ φ)
    (fun β θ ↦ sum_eval_mul_eval_pi_sub univ _ _ (fun k _ ↦ ⟨_, hθπ k, hθπ k⟩) β θ)]
  rw [integral_integral_sum_mul_mul_sin_eq_periodRule univ _ _ (N := Nn) (P := P) (by omega) hP
    (by omega) (fun k _ ↦ ⟨_, hθ0 k, hθ0 k⟩) (fun k _ ↦ ⟨_, hθπ k, hθπ k⟩)]
  -- the node sum, row by row
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [forcingRowForm_eq, Finset.mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [mul_assoc]
  congr 2
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval_add, one_mul, sq]

/-- **The same form by orbits.** With `4 (H + 1)` nodes on the period, `2 (2Mφ + 2M + 8) <
2 (H + 1)`: the sum over the rows `j < H` of the weight of the nodes `β`, `π - β` times the form
of the field and the weight of the nodes `π + β`, `2π - β` times the form with the second part
reversed. At the four fixed nodes both tables vanish. -/
theorem integral_norm_sq_sum_smul_rawForcing_eq_orbits
    (F : Fin n → DecayingCoefficients Mφ Lφ) (hs : 0 < B.scale)
    (hF : ∀ j, (F j).scale = B.scale) (c : Fin n → ℝ) {H P : ℕ}
    (hN : 2 * (2 * Mφ + 2 * M + 8) < 2 * (H + 1)) (hLP : 2 * Lφ + 2 * L + 1 ≤ P) :
    ∫ x, ‖∑ j, c j • B.rawForcing (F j) x‖ ^ 2 =
      4 * Real.pi * B.scale ^ 3 * ∑ j ∈ range H,
        (orbitPlusWeight H j * B.forcingRowForm F 1 P (orbitNode H j) c +
          orbitMinusWeight H j * B.forcingRowForm F (-1) P (orbitNode H j) c) := by
  -- the parities in `β` of the two combined tables, and the value of the second at `0`
  have ha0 : ∀ k ∈ (univ : Finset (Fin 3)), ParityAtβ 0 false (B.combinedForcingTrig₀ F c k) :=
    fun k _ ↦ ParityAtβ.sum _ fun j _ ↦ (B.forcingTrig₀_parityAtβ_zero (F j) k).smul (c j)
  have haπ : ∀ k ∈ (univ : Finset (Fin 3)),
      ParityAtβ (Real.pi / 2) false (B.combinedForcingTrig₀ F c k) :=
    fun k _ ↦ ParityAtβ.sum _ fun j _ ↦
      (B.forcingTrig₀_parityAtβ_pi_div_two (F j) k).smul (c j)
  have hb0 : ∀ k ∈ (univ : Finset (Fin 3)), ParityAtβ 0 true (B.combinedForcingTrig₁ F c k) :=
    fun k _ ↦ ParityAtβ.sum _ fun j _ ↦ (B.forcingTrig₁_parityAtβ_zero (F j) k).smul (c j)
  have hbπ : ∀ k ∈ (univ : Finset (Fin 3)),
      ParityAtβ (Real.pi / 2) false (B.combinedForcingTrig₁ F c k) :=
    fun k _ ↦ ParityAtβ.sum _ fun j _ ↦
      (B.forcingTrig₁_parityAtβ_pi_div_two (F j) k).smul (c j)
  have hbz : ∀ k ∈ (univ : Finset (Fin 3)), ∀ θ, (B.combinedForcingTrig₁ F c k).eval 0 θ = 0 :=
    fun k _ θ ↦ by
      rw [eval_combinedForcingTrig₁]
      exact sum_eq_zero fun j _ ↦ by rw [B.eval_forcingTrig₁_zero (F j) k θ, mul_zero]
  have horb := sum_periodNodes_sq_eq_orbits (univ : Finset (Fin 3))
    (univ : Finset (Fin (P + 1))) (B.combinedForcingTrig₀ F c) (B.combinedForcingTrig₁ F c)
    ha0 haπ hb0 hbπ hbz H (quarterPeriodWeight (2 * (H + 1)))
    (fun m : Fin (P + 1) ↦ quarterSinWeight P m) (fun m : Fin (P + 1) ↦ m * Real.pi / (2 * P))
  rw [B.integral_norm_sq_sum_smul_rawForcing_eq_periodRule F hs hF c hN hLP,
    Fin.sum_univ_eq_sum_range (fun i ↦ quarterPeriodWeight (2 * (H + 1)) i *
      B.forcingRowForm F 1 P (i * Real.pi / (2 * (H + 1) : ℕ)) c) (2 * (2 * (H + 1)))]
  congr 1
  simp only [forcingRowForm_eq, one_mul, neg_one_mul, ← sub_eq_add_neg, orbitPlusWeight,
    orbitMinusWeight]
  exact horb

/-! ### The bound from the rows -/

/-- **The form of a combination of raw forcing fields from bounds of the rows.** If `q j c`
bounds the form of the row `j` of the field and `t j` the trace of the part of the first column,
and `a j ≥ w⁺ⱼ + 2 max(w⁻ⱼ, 0)`, `a j ≥ 0`, `b j ≥ 8 max(w⁻ⱼ, 0)`, then
`∫ |∑ⱼ cⱼ F_j|² ≤ 4π s³ (∑ⱼ a j q j c + (∑ⱼ b j t j) |c|²)`. The weights `w⁺`, `w⁻` are
`orbitPlusWeight`, `orbitMinusWeight`. -/
theorem integral_norm_sq_sum_smul_rawForcing_le_of_rows
    (F : Fin n → DecayingCoefficients Mφ Lφ) (hs : 0 < B.scale)
    (hF : ∀ j, (F j).scale = B.scale) {H P : ℕ}
    (hN : 2 * (2 * Mφ + 2 * M + 8) < 2 * (H + 1)) (hLP : 2 * Lφ + 2 * L + 1 ≤ P)
    (a b t : ℕ → ℝ) (q : ℕ → (Fin n → ℝ) → ℝ) (ha0 : ∀ j < H, 0 ≤ a j)
    (ha : ∀ j < H, orbitPlusWeight H j + 2 * max (orbitMinusWeight H j) 0 ≤ a j)
    (hb : ∀ j < H, 8 * max (orbitMinusWeight H j) 0 ≤ b j)
    (hq : ∀ j < H, ∀ c : Fin n → ℝ, B.forcingRowForm F 1 P (orbitNode H j) c ≤ q j c)
    (ht : ∀ j < H, B.forcingRowTrace₀ F P (orbitNode H j) ≤ t j) (c : Fin n → ℝ) :
    ∫ x, ‖∑ j, c j • B.rawForcing (F j) x‖ ^ 2 ≤
      4 * Real.pi * B.scale ^ 3 * (∑ j ∈ range H, a j * q j c +
        (∑ j ∈ range H, b j * t j) * ∑ k, c k ^ 2) := by
  have hP : 0 < P := by omega
  have hc2 : 0 ≤ ∑ k, c k ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpos : (0 : ℝ) ≤ 4 * Real.pi * B.scale ^ 3 := by positivity
  rw [B.integral_norm_sq_sum_smul_rawForcing_eq_orbits F hs hF c hN hLP]
  refine mul_le_mul_of_nonneg_left ?_ hpos
  have h1 := sum_orbit_forms_le H (orbitPlusWeight H) (orbitMinusWeight H) a b
    (fun j ↦ B.forcingRowForm F 1 P (orbitNode H j) c)
    (fun j ↦ B.forcingRowForm F (-1) P (orbitNode H j) c)
    (fun j ↦ B.forcingRowForm F 0 P (orbitNode H j) c)
    (fun j _ ↦ B.forcingRowForm_nonneg F 1 hP _ c)
    (fun j _ ↦ B.forcingRowForm_nonneg F (-1) hP _ c)
    (fun j _ ↦ B.forcingRowForm_nonneg F 0 hP _ c)
    (fun j _ ↦ B.forcingRowForm_neg_one_le F hP _ c) ha hb
  refine h1.trans ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine sum_le_sum fun j hj ↦ ?_
  change a j * B.forcingRowForm F 1 P (orbitNode H j) c +
      b j * B.forcingRowForm F 0 P (orbitNode H j) c ≤
    a j * q j c + b j * t j * ∑ k, c k ^ 2
  have hj' := mem_range.mp hj
  have hb0 : 0 ≤ b j :=
    (mul_nonneg (by norm_num) (le_max_right (orbitMinusWeight H j) 0)).trans (hb j hj')
  have h0 : B.forcingRowForm F 0 P (orbitNode H j) c ≤ t j * ∑ k, c k ^ 2 :=
    (B.forcingRowForm_zero_le F hP _ c).trans (mul_le_mul_of_nonneg_right (ht j hj') hc2)
  have s1 := mul_le_mul_of_nonneg_left (hq j hj' c) (ha0 j hj')
  have s2 := mul_le_mul_of_nonneg_left h0 hb0
  have e : b j * (t j * ∑ k, c k ^ 2) = b j * t j * ∑ k, c k ^ 2 := by ring
  linarith

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients
