/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Bundle
public import BoussinesqBlowup.Boundary.Stability.JetDefect
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The modes of the velocity approximation are regular

## Motivation

The near-origin Taylor arguments of Part I, Lemma 4.7 and Section 5.8 use two properties of the
velocity approximation (`VelocityApproximation.IsRegular`): its mode fields are `C²` up to the
boundary, and the ranges `F̄ᵢ = B_op(modeᵢ, W̄)` of its modes vanish to third order at the
origin, Part I (4.55b). Are both proved for the approximation of Part I, Section 4.3, whose
modes (`VelocityModeParameters.mode`) are polynomials times smooth cutoffs?
(question `bb-assumed`)

## The idea

The cutoffs are compositions of `χ = Real.smoothTransition` with affine maps, so every mode
field is smooth, with no condition on the parameters. Near the origin the boundary modes are the
coefficients `C_f` of Part I (4.28) times cutoffs bounded by one, and `C_u, C_v = O(|x|³)`,
`C_{u_x}, C_{u_y}, C_{v_x} = O(|x|²)`; the far modes vanish on the ball of radius `R₀`, where
every `S^R_i` is zero once the radii are positive and increasing. Fields in the places of
`ũ, ṽ` that are `O(|x|³)` and in the places of `ũ_x, ũ_y, ṽ_x` that are `O(|x|²)` make
`B_op(U, W̄)` vanish to third order (`FrozenProfile.Spec.velocityTerm_isBigO`), which is (4.55b)
mode by mode.

## Main results

* `contDiff_cutoffComplement`, `contDiff_boundaryPartialSum`, `contDiff_farPartialSum`: the
  cutoffs are smooth.
* `VelocityModeParameters.contDiff_mode`: every mode field is smooth.
* `vanishesToOrder_taylorCoefficient`: the orders of the coefficients of (4.28) at the origin.
* `VelocityModeParameters.farMode_eventually_zero`: the far modes are zero near the origin.
* `VelocityModeParameters.vanishesToOrder_mode`: the mode fields vanish at the origin as the
  velocity quantities do.
* `VelocityModeParameters.isRegular`, `FiniteRankData.Spec.approximation`: the approximation is
  regular at the origin when its modes are those of stored parameters with positive increasing
  radii.

## Relations

The module uses `Interfaces/VelocityModes.lean`, `Interfaces/Bundle.lean` and
`FrozenProfile.Spec.velocityTerm_isBigO` of `Stability/JetDefect.lean`. The regularity is used
by `FrozenProfile.Spec.originJet_localResidualRaw` and
`FrozenProfile.Spec.originJet_modeRange_eq_zero` (`Stability/JetDefect.lean`), through
`FiniteRankData.Spec.approximation` in `Stability/SplitState.lean`,
`Stability/FiniteRankStability.lean`, `Stability/StrainComponents.lean` and the Euler library.

## What stays open

Nothing here: the regularity, a field of `FiniteRankData.Spec` before, is a theorem.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Filter Asymptotics Set
open scoped Topology ContDiff
open EuclideanSpace (abs_apply_le_norm)

set_option linter.missingDocs true

/-- `χ̃` is smooth. -/
theorem contDiff_cutoffComplement {n : ℕ∞} : ContDiff ℝ n cutoffComplement :=
  contDiff_const.sub Real.smoothTransition.contDiff

/-- `|χ̃| ≤ 1`. -/
theorem abs_cutoffComplement_le (t : ℝ) : |cutoffComplement t| ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  rw [cutoffComplement, abs_le]
  constructor <;> linarith

/-- `χ̃ = 1` on `(-∞, 0]`. -/
theorem cutoffComplement_of_nonpos {t : ℝ} (ht : t ≤ 0) : cutoffComplement t = 1 := by
  rw [cutoffComplement, Real.smoothTransition.zero_of_nonpos ht, sub_zero]

/-- The even extension of `χ̃` is smooth. -/
theorem contDiff_evenCutoffComplement {n : ℕ∞} (a d : ℝ) :
    ContDiff ℝ n (evenCutoffComplement a d) :=
  (contDiff_cutoffComplement.comp ((contDiff_id.sub contDiff_const).div_const d)).mul
    (contDiff_cutoffComplement.comp ((contDiff_id.neg.sub contDiff_const).div_const d))

/-- The even extension of `χ̃` is between `0` and `1` in absolute value. -/
theorem abs_evenCutoffComplement_le (a d s : ℝ) : |evenCutoffComplement a d s| ≤ 1 := by
  rw [evenCutoffComplement, abs_mul]
  exact (mul_le_mul (abs_cutoffComplement_le _) (abs_cutoffComplement_le _) (abs_nonneg _)
    zero_le_one).trans_eq (mul_one 1)

/-- The even extension of `χ̃((· - a)/d)` is `1` on `[-a, a]`. -/
theorem evenCutoffComplement_of_abs_le {a d s : ℝ} (hd : 0 < d) (hs : |s| ≤ a) :
    evenCutoffComplement a d s = 1 := by
  have h1 : (s - a) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [le_abs_self s])
    hd.le
  have h2 : (-s - a) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [neg_abs_le s])
    hd.le
  rw [evenCutoffComplement, cutoffComplement_of_nonpos h1, cutoffComplement_of_nonpos h2,
    mul_one]

private theorem contDiff_coord {n : ℕ∞} (i : Fin 2) : ContDiff ℝ n fun z : ℝ^2 ↦ z i :=
  (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).contDiff

/-- The partial sums `S_j` are smooth. -/
theorem contDiff_boundaryPartialSum {n : ℕ∞} {k : ℕ} (x : Fin (k + 2) → ℝ) (y₀ : ℝ)
    (j : Fin (k + 1)) : ContDiff ℝ n (boundaryPartialSum x y₀ j) :=
  ((contDiff_evenCutoffComplement _ _).comp (contDiff_coord 0)).mul
    (contDiff_cutoffComplement.comp (((contDiff_coord 1).sub contDiff_const).div_const _))

/-- `|S_j| ≤ 1`. -/
theorem abs_boundaryPartialSum_le {k : ℕ} (x : Fin (k + 2) → ℝ) (y₀ : ℝ) (j : Fin (k + 1))
    (z : ℝ^2) : |boundaryPartialSum x y₀ j z| ≤ 1 := by
  rw [boundaryPartialSum, abs_mul]
  exact (mul_le_mul (abs_evenCutoffComplement_le _ _ _) (abs_cutoffComplement_le _)
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- The partial sums `S^R_i` are smooth. -/
theorem contDiff_farPartialSum {n : ℕ∞} {m : ℕ} (R : Fin (m + 1) → ℝ) (i : Fin m) :
    ContDiff ℝ n (farPartialSum R i) :=
  contDiff_const.sub (((contDiff_evenCutoffComplement _ _).comp (contDiff_coord 0)).mul
    (contDiff_cutoffComplement.comp (((contDiff_coord 1).sub contDiff_const).div_const _)))

/-- `S^R_i = 0` on the square `max(|x|, |y|) ≤ R_{i-1}`. -/
theorem farPartialSum_eq_zero {m : ℕ} {R : Fin (m + 1) → ℝ} {i : Fin m}
    (hR : R i.castSucc < R i.succ) {z : ℝ^2} (h0 : |z 0| ≤ R i.castSucc)
    (h1 : z 1 ≤ R i.castSucc) : farPartialSum R i z = 0 := by
  have hd : 0 < R i.succ - R i.castSucc := sub_pos.2 hR
  rw [farPartialSum, evenCutoffComplement_of_abs_le hd h0,
    cutoffComplement_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), mul_one,
    sub_self]

/-- The coefficients `C_{f0}` are smooth. -/
theorem contDiff_originCoefficient {n : ℕ∞} (f : VelocityComponent) :
    ContDiff ℝ n (originCoefficient f) := by
  cases f
  · exact contDiff_coord 0
  · exact (contDiff_coord 1).neg
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

/-- The coefficients `C_f` are smooth. -/
theorem contDiff_taylorCoefficient {n : ℕ∞} (f : VelocityComponent) :
    ContDiff ℝ n (taylorCoefficient f) := by
  have c0 := contDiff_coord (n := n) 0
  have c1 := contDiff_coord (n := n) 1
  cases f
  · exact (((c0.pow 3).div_const 3).sub (c0.mul (c1.pow 2))).neg
  · exact ((c0.pow 2).mul c1).sub ((c1.pow 3).div_const 3)
  · exact ((c0.pow 2).sub (c1.pow 2)).neg
  · exact (contDiff_const.mul c0).mul c1
  · exact (contDiff_const.mul c0).mul c1

namespace VelocityModeParameters

variable (p : VelocityModeParameters)

/-- A property of all modes from the property of each family. -/
theorem forall_mode {Q : (VelocityComponent → ℝ^2 → ℝ) → Prop} (hfar : ∀ i, Q (p.farMode i))
    (horigin : Q p.originMode) (hux : ∀ j, Q (p.uxMode j)) (hu : ∀ j, Q (p.uMode j))
    (k : Fin p.rank) : Q (p.mode k) := by
  suffices h : ∀ k : Fin (p.farCount + (1 + ((p.uxCount + 1) + (p.uCount + 1)))),
      Q (Fin.addCases p.farMode (Fin.addCases (fun _ ↦ p.originMode)
        (Fin.addCases p.uxMode p.uMode)) k) from h k
  intro k
  induction k using Fin.addCases with
  | left i => rw [Fin.addCases_left]; exact hfar i
  | right k =>
    rw [Fin.addCases_right]
    induction k using Fin.addCases with
    | left i => rw [Fin.addCases_left]; exact horigin
    | right k =>
      rw [Fin.addCases_right]
      induction k using Fin.addCases with
      | left i => rw [Fin.addCases_left]; exact hux i
      | right k => rw [Fin.addCases_right]; exact hu k

/-- The fields of every mode are smooth. -/
theorem contDiff_mode {n : ℕ∞} (k : Fin p.rank) (f : VelocityComponent) :
    ContDiff ℝ n (p.mode k f) := by
  have hS : ∀ {m : ℕ} (x : Fin (m + 2) → ℝ) (y₀ : ℝ) (j : Fin (m + 1)),
      ContDiff ℝ n (boundaryPartialSum x y₀ j) := fun x y₀ j ↦ contDiff_boundaryPartialSum x y₀ j
  have hO : ContDiff ℝ n p.originCutoff := hS _ _ _
  have hT : ∀ f, ContDiff ℝ n (p.boundaryTotal f) := by
    intro f; cases f <;> exact hS _ _ _
  refine p.forall_mode (Q := fun U ↦ ∀ f, ContDiff ℝ n (U f)) (fun i f ↦ ?_) (fun f ↦ ?_)
    (fun j f ↦ ?_) (fun j f ↦ ?_) k f
  · exact ((contDiff_originCoefficient f).mul (contDiff_const.sub (hT f))).mul
      (contDiff_farPartialSum _ _)
  · cases f <;> first | exact contDiff_const | exact (contDiff_taylorCoefficient _).mul hO
  · cases f <;> first | exact contDiff_const | exact (contDiff_taylorCoefficient _).mul (hS _ _ _)
  · cases f <;> first | exact contDiff_const | exact (contDiff_taylorCoefficient _).mul (hS _ _ _)

end VelocityModeParameters

section Vanishing

private theorem vanishes_zero {n : ℕ} : VanishesToOrder n fun _ ↦ (0 : ℝ) :=
  isBigO_zero _ _

private theorem vanishes_mul_bounded {n : ℕ} {c s : ℝ^2 → ℝ} (hc : VanishesToOrder n c)
    (hs : ∀ z, |s z| ≤ 1) : VanishesToOrder n fun z ↦ c z * s z := by
  have h : s =O[nhdsWithin (0 : ℝ^2) {x | 0 ≤ x 1}] fun _ ↦ (1 : ℝ) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by simpa using hs z)
  simpa only [VanishesToOrder, mul_one] using hc.mul h

private theorem isBigO_coord (l : Filter (ℝ^2)) (i : Fin 2) :
    (fun z : ℝ^2 ↦ z i) =O[l] fun z ↦ ‖z‖ :=
  IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by
    simpa [Real.norm_eq_abs] using abs_apply_le_norm z i)

/-- `C_u, C_v = O(|x|³)` and `C_{u_x}, C_{u_y}, C_{v_x} = O(|x|²)`. -/
theorem vanishesToOrder_taylorCoefficient :
    VanishesToOrder 3 (taylorCoefficient .u) ∧ VanishesToOrder 3 (taylorCoefficient .v) ∧
      VanishesToOrder 2 (taylorCoefficient .ux) ∧ VanishesToOrder 2 (taylorCoefficient .uy) ∧
      VanishesToOrder 2 (taylorCoefficient .vx) := by
  set l := nhdsWithin (0 : ℝ^2) {x | 0 ≤ x 1}
  have h0 := isBigO_coord l 0
  have h1 := isBigO_coord l 1
  have e3 : ∀ {g : ℝ^2 → ℝ}, g =O[l] (fun z ↦ ‖z‖ * ‖z‖ ^ 2) → g =O[l] fun z ↦ ‖z‖ ^ 3 :=
    fun h ↦ h.congr_right fun z ↦ by ring
  have e2 : ∀ {g : ℝ^2 → ℝ}, g =O[l] (fun z ↦ ‖z‖ * ‖z‖) → g =O[l] fun z ↦ ‖z‖ ^ 2 :=
    fun h ↦ h.congr_right fun z ↦ by ring
  have e2' : ∀ {g : ℝ^2 → ℝ}, g =O[l] (fun z ↦ ‖z‖ ^ 2 * ‖z‖) → g =O[l] fun z ↦ ‖z‖ ^ 3 :=
    fun h ↦ h.congr_right fun z ↦ by ring
  have p3 := h0.pow 3
  have q3 := h1.pow 3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (((p3.const_mul_left (1 / 3)).congr_left fun z ↦ by ring).sub
      (e3 (h0.mul (h1.pow 2)))).neg_left
  · exact (e2' ((h0.pow 2).mul h1)).sub ((q3.const_mul_left (1 / 3)).congr_left fun z ↦ by ring)
  · exact ((h0.pow 2).sub (h1.pow 2)).neg_left
  · exact e2 ((h0.const_mul_left 2).mul h1)
  · exact e2 ((h0.const_mul_left 2).mul h1)

/-- A field that is zero near the origin vanishes to every order. -/
private theorem vanishes_of_eventually_zero {n : ℕ} {g : ℝ^2 → ℝ} (h : g =ᶠ[𝓝 0] 0) :
    VanishesToOrder n g :=
  (h.filter_mono nhdsWithin_le_nhds).trans_isBigO (isBigO_zero _ _)

namespace VelocityModeParameters

variable (p : VelocityModeParameters)

/-- The far modes are zero near the origin. -/
theorem farMode_eventually_zero (hR : p.HasIncreasingRadii) (i : Fin p.farCount)
    (f : VelocityComponent) : p.farMode i f =ᶠ[𝓝 0] 0 := by
  have hpos : 0 < p.radius i.castSucc :=
    hR.pos.trans_le (hR.strictMono.monotone (Fin.zero_le _))
  have hlt : p.radius i.castSucc < p.radius i.succ :=
    hR.strictMono Fin.castSucc_lt_succ
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ^2) hpos] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have h0 : |z 0| ≤ p.radius i.castSucc := (abs_apply_le_norm z 0).trans hz.le
  have h1 : z 1 ≤ p.radius i.castSucc :=
    (le_abs_self _).trans ((abs_apply_le_norm z 1).trans hz.le)
  simp only [farMode, Pi.zero_apply, farPartialSum_eq_zero hlt h0 h1, mul_zero]

/-- The fields of every mode vanish at the origin as the velocity quantities do:
`O(|x|³)` for `u, v` and `O(|x|²)` for `u_x, u_y, v_x`. -/
theorem vanishesToOrder_mode (hR : p.HasIncreasingRadii) (k : Fin p.rank) :
    VanishesToOrder 3 (p.mode k .u) ∧ VanishesToOrder 3 (p.mode k .v) ∧
      VanishesToOrder 2 (p.mode k .ux) ∧ VanishesToOrder 2 (p.mode k .uy) ∧
      VanishesToOrder 2 (p.mode k .vx) := by
  obtain ⟨tu, tv, tux, tuy, tvx⟩ := vanishesToOrder_taylorCoefficient
  have hS : ∀ {m : ℕ} (x : Fin (m + 2) → ℝ) (y₀ : ℝ) (j : Fin (m + 1)) (z : ℝ^2),
      |boundaryPartialSum x y₀ j z| ≤ 1 := fun x y₀ j z ↦ abs_boundaryPartialSum_le x y₀ j z
  refine p.forall_mode (Q := fun U ↦ VanishesToOrder 3 (U .u) ∧ VanishesToOrder 3 (U .v) ∧
    VanishesToOrder 2 (U .ux) ∧ VanishesToOrder 2 (U .uy) ∧ VanishesToOrder 2 (U .vx))
    (fun i ↦ ?_) ?_ (fun j ↦ ?_) (fun j ↦ ?_) k
  · exact ⟨vanishes_of_eventually_zero (p.farMode_eventually_zero hR i _),
      vanishes_of_eventually_zero (p.farMode_eventually_zero hR i _),
      vanishes_of_eventually_zero (p.farMode_eventually_zero hR i _),
      vanishes_of_eventually_zero (p.farMode_eventually_zero hR i _),
      vanishes_of_eventually_zero (p.farMode_eventually_zero hR i _)⟩
  · exact ⟨vanishes_zero, vanishes_mul_bounded tv (hS _ _ _), vanishes_zero,
      vanishes_mul_bounded tuy (hS _ _ _), vanishes_mul_bounded tvx (hS _ _ _)⟩
  · exact ⟨vanishes_zero, vanishes_zero, vanishes_mul_bounded tux (hS _ _ _), vanishes_zero,
      vanishes_zero⟩
  · exact ⟨vanishes_mul_bounded tu (hS _ _ _), vanishes_zero, vanishes_zero, vanishes_zero,
      vanishes_zero⟩

end VelocityModeParameters

end Vanishing

namespace VelocityModeParameters

/-- **The velocity approximation of Part I, Section 4.3 is regular at the origin**
(`VelocityApproximation.IsRegular`) for any approximation whose modes are those of stored
parameters with positive increasing radii, with any functionals and kernels: the mode fields are
smooth, and the ranges `F̄ᵢ = B_op(modeᵢ, W̄)` are `O(|x|³)` on the open upper half-plane,
Part I (4.55b). -/
theorem isRegular {P : FrozenProfile} (hP : P.Spec) {A : VelocityApproximation}
    {p : VelocityModeParameters} (hR : p.HasIncreasingRadii) (hA : A.HasModes p) :
    A.IsRegular P where
  range_vanishes i j := by
    rw [P.modeRange_eq_velocityTerm, hA.mode_eq i]
    obtain ⟨hu, hv, hux, huy, hvx⟩ := p.vanishesToOrder_mode hR (Fin.cast hA.rank_eq i)
    exact hP.velocityTerm_isBigO hu hv hux huy hvx j
  mode_contDiffOn i f := by
    rw [hA.mode_eq i]
    exact (p.contDiff_mode (n := 2) _ f).contDiffOn

end VelocityModeParameters

/-- **The velocity approximation of the data is regular at the origin**, the property that was
the field `FiniteRankData.Spec.approximation`: from the fields `modes` and `radii` and the
profile. -/
theorem FiniteRankData.Spec.approximation {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (h : D.Spec P B) (hP : P.Spec) : D.approx.IsRegular P :=
  VelocityModeParameters.isRegular hP h.radii h.modes

end Boussinesq.BoundaryBlowup
