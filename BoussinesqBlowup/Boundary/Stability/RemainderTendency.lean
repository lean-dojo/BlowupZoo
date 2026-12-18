/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.SplitEvolution
public import BoussinesqBlowup.Boundary.Stability.StrainOde
import BoussinesqBlowup.Boundary.FiniteRank.Regularity
import BoussinesqBlowup.Boundary.FiniteRank.JetEvolution
import PDE.Analysis.Evolution.FiniteRankResponse.Discontinuous
import PDE.FDeriv.PartialDeriv.WithinVanishing
import PDE.FDeriv.Calculus
import PDE.Fluid.Incompressible.HalfPlane.VelocityHolder

/-!
# The time derivative of the energy component near the axis and in the far field

## Motivation

The strain scalars of the energy are integrals of `W₁` against a kernel that is singular at the
axis and decays slowly. Can such an integral be differentiated in time under the integral sign?
This module proves the two bounds of the time derivative of `W₁` that make it possible: it
vanishes far away, and it is `O(x₁)` near the axis (step 3 of the outline, the energy: the
equations of the strain scalars; question `bb-steps`).

## The idea

Along a split of an admissible history the right time derivative of `W₁ⱼ` at `(τ, x)` is the
modified tendency of (5.103) (`FrozenProfile.modifiedTendency`). On every compact interval of
positive times below the horizon it vanishes outside a fixed disc (outside the support of the
solution and the box of the modes, `W₁ = -W̄` does not change in time) and, for the vorticity and
the horizontal temperature gradient, it is `O(x₁)` near the axis with one constant: it is the
tendency of the solution minus the right derivative `∑_{m,k} C'_{mk}(τ) G_{mk}` of the finite-rank
part, both vanish on the axis by the symmetry, and their gradients are bounded on compact sets.
These are the bounds that differentiate the strain pairings `⟨W₁ⱼ, q f_*⟩` in time.

The finite-rank part has a separated representation, so `Ŵ₂ⱼ(τ, x) = ∑_{m,k} C_{mk}(τ) G_{mk,j}(x)`
with scalar coefficients `C_{mk}` that are Duhamel integrals of the time coefficients of the
modes. Their right derivatives exist at every time, the stopping times included, and are bounded
on bounded intervals.

## Main results

* `FiniteRankData.SeparatedSolution.coeffDeriv` (definition),
  `FiniteRankData.SeparatedSolution.hasDerivWithinAt_remainderCoeff`,
  `FiniteRankData.SeparatedSolution.hasDerivWithinAt_remainderField`: the right derivatives of
  the coefficients `C_{mk}` and of `Ŵ₂`, the stopping times included, and
  `FiniteRankData.SeparatedSolution.exists_abs_coeffDeriv_le`: they are bounded on `[0, u)` (all
  separated representations whose time coefficients are integrals of their derivatives with one
  jump, all coefficient functions continuous on `[0, u]`).
* `SplitHistory.IsSplit.hasDerivWithinAt_remainder_modifiedTendency`: the modified tendency is
  the right time derivative of `W₁` at every `t ∈ (0, T₀)` and every point of the open upper
  half-plane (all splits of admissible histories, with `P.Spec` and the bundle).
* `SplitHistory.IsSplit.exists_modifiedTendency_eq_zero`: the far field (the same scope; the
  radius is not computed).
* `SplitHistory.IsSplit.modifiedTendency_eq`: for `ω` and `η` the modified tendency is the
  tendency of the solution minus the right derivative of `Ŵ₂` (the same scope).
* `SplitHistory.IsSplit.exists_abs_modifiedTendency_le`: the near field, `|∂ₜ⁺W₁ⱼ| ≤ K x₁` for
  `j = ω, η` on the quadrant, and zero beyond a radius, uniformly on `[a, b] ⊂ (0, T₀)` (the same
  scope; `K` and the radius are not computed).

## Relations

The modified tendency `FrozenProfile.modifiedTendency` is defined in `Stability/StrainOde.lean`,
and the right time derivative of `W₁` along a split is from `Stability/SplitEvolution.lean`. The
separated form of the finite-rank part is `FiniteRankData.SeparatedSolution.remainderField`
(`FiniteRank/NearField.lean`). The support, the symmetry and the regularity of the solution are
from `Stability/SplitState.lean` and `Stability/SolutionTransport.lean`. The right derivative of
a Duhamel integral whose kernel has one jump is of PDEAtlas
(`PDE.Analysis.Evolution.hasDerivWithinAt_integral_smul_of_hasDerivWithJump`).

`Stability/StrainComponents.lean` uses `hasDerivWithinAt_remainder_modifiedTendency` and
`exists_abs_modifiedTendency_le` to differentiate the strain pairings in time. For 3D Euler,
`EulerBlowup/Boundary/Stability/SplitEvolution.lean` and
`EulerBlowup/Boundary/Stability/StrainScalars.lean` use the right derivatives of the
coefficients.

## What stays open

Nothing in this module beyond its hypotheses (`P.Spec`, the bundle, an admissible history and a
split). The constants are not computed, and the bounds are for positive times below the horizon
only. The component `ξ` is not treated near the axis.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.68), (5.103) and Lemma 4.7.
-/

@[expose] public noncomputable section

open PDE (advectiveDerivative_eq_sum_mul_partialDeriv partialDeriv_neg)

namespace Boussinesq.BoundaryBlowup

open Set Filter MeasureTheory PDE.Analysis.Evolution PDE.Common IncompressibleFlow
open PDE.Hyperbolic.Transport
open HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {k : ℕ} {α : ℝ≥0}
  {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}

/-! ### The right derivative of the finite-rank part -/

namespace FiniteRankData.SeparatedSolution

variable (R : D.SeparatedSolution) {a : D.Mode → ℝ → ℝ} {u : ℝ}

/-- The right derivative `C'_{mk}(t) = a_m(t) φ_{mk}(0) + ∫₀ᵗ a_m(s) φ'_{mk}(t - s) ds +
1_{T_m ≤ t} a_m(t - T_m) J_{mk}` of the coefficient `C_{mk}` of the Duhamel sum of the coefficient
functions `a`, for the jumps `J` of the time coefficients. -/
def coeffDeriv (a : D.Mode → ℝ → ℝ) (J : ∀ m, Fin (R.size m) → ℝ) (m : D.Mode)
    (n : Fin (R.size m)) (t : ℝ) : ℝ :=
  a m t * R.coeff m n 0 + (∫ s in 0..t, a m s * deriv (R.coeff m n) (t - s)) +
    if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) * J m n else 0

variable {R} {J : ∀ m, Fin (R.size m) → ℝ}

/-- **The right derivative of `C_{mk}`** at every `t ∈ [0, u)`, the stopping time included. -/
theorem hasDerivWithinAt_remainderCoeff
    (hJ : ∀ m n, HasDerivWithJump (R.coeff m n) (deriv (R.coeff m n)) (D.stoppingTime m) (J m n))
    (hT : ∀ m, 0 < D.stoppingTime m)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 u)) (m : D.Mode)
    (n : Fin (R.size m)) {t : ℝ} (ht : 0 ≤ t) (htu : t < u) :
    HasDerivWithinAt (R.remainderCoeff a m n) (R.coeffDeriv a J m n t) (Ici t) t := by
  have h := hasDerivWithinAt_integral_smul_of_hasDerivWithJump (hJ m n) (hT m) (ha m) ht htu
  simp only [smul_eq_mul] at h
  exact h

/-- **The right derivative of `Ŵ₂`**: `τ ↦ Ŵ₂ⱼ(τ, x)` has the right derivative
`∑_{m,k} C'_{mk}(t) G_{mk,j}(x)` at every `t ∈ [0, u)`. -/
theorem hasDerivWithinAt_remainderField
    (hJ : ∀ m n, HasDerivWithJump (R.coeff m n) (deriv (R.coeff m n)) (D.stoppingTime m) (J m n))
    (hT : ∀ m, 0 < D.stoppingTime m)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 u)) {t : ℝ}
    (ht : 0 ≤ t) (htu : t < u) (j : Fin 3) (x : ℝ^2) :
    HasDerivWithinAt (fun τ ↦ R.remainderField a τ j x)
      (∑ m, ∑ n, R.coeffDeriv a J m n t * (R.field m n).component j x) (Ici t) t := by
  simp only [remainderField]
  exact HasDerivWithinAt.fun_sum fun m _ ↦ HasDerivWithinAt.fun_sum fun n _ ↦
    (hasDerivWithinAt_remainderCoeff hJ hT ha m n ht htu).mul_const _

/-- The right derivatives `C'_{mk}` are bounded on `[0, u)`. -/
theorem exists_abs_coeffDeriv_le
    (hJ : ∀ m n, HasDerivWithJump (R.coeff m n) (deriv (R.coeff m n)) (D.stoppingTime m) (J m n))
    (hT : ∀ m, 0 < D.stoppingTime m)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 u)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m n, ∀ t ∈ Icc 0 u, |R.coeffDeriv a J m n t| ≤ K := by
  have hK : IsCompact (Icc 0 u) := isCompact_Icc
  have hone : ∀ m (n : Fin (R.size m)), ∃ K, ∀ t ∈ Icc 0 u, |R.coeffDeriv a J m n t| ≤ K := by
    intro m n
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (ha m)
    have hI : ContinuousOn
        (fun t ↦ ∫ s in 0..t, a m s * deriv (R.coeff m n) (t - s))
        (Icc 0 u) := by
      have h := continuousOn_responseIntegral_Icc
        (integrableOn_toSpanSingleton ((hJ m n).integrableOn u)) (ha m)
      refine h.congr fun t _ ↦ ?_
      rw [responseIntegral_toSpanSingleton]
      simp only [smul_eq_mul]
    obtain ⟨I, hIb⟩ := hK.exists_bound_of_continuousOn hI
    refine ⟨A * |R.coeff m n 0| + I + A * |J m n|, fun t ht ↦ ?_⟩
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA t ht)
    have h1 : |a m t * R.coeff m n 0| ≤ A * |R.coeff m n 0| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using hA t ht) (abs_nonneg _)
    have h2 := hIb t ht
    rw [Real.norm_eq_abs] at h2
    have h3 : |(if D.stoppingTime m ≤ t then
        a m (t - D.stoppingTime m) * J m n
        else 0)| ≤ A * |J m n| := by
      split_ifs with hle
      · rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hmem : t - D.stoppingTime m ∈ Icc 0 u :=
          ⟨by linarith, by linarith [ht.2, hT m]⟩
        simpa using hA _ hmem
      · rw [abs_zero]
        positivity
    calc |R.coeffDeriv a J m n t| ≤ |a m t * R.coeff m n 0| +
          |∫ s in 0..t, a m s * deriv (R.coeff m n) (t - s)| +
          |(if D.stoppingTime m ≤ t then
            a m (t - D.stoppingTime m) * J m n
            else 0)| := abs_add_three _ _ _
      _ ≤ _ := by linarith
  choose K hK using hone
  refine ⟨∑ m, ∑ n, |K m n|, by positivity, fun m n t ht ↦ (hK m n t ht).trans ?_⟩
  calc K m n ≤ |K m n| := le_abs_self _
    _ ≤ ∑ n', |K m n'| := Finset.single_le_sum (f := fun n' ↦ |K m n'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ n)
    _ ≤ ∑ m', ∑ n', |K m' n'| := Finset.single_le_sum (f := fun m' ↦ ∑ n', |K m' n'|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ m)

end FiniteRankData.SeparatedSolution


/-! ### Bounds near the axis -/

/-- A function vanishing on the closed vertical half-axis has `∂ᵧ = 0` there where it is
differentiable. -/
private theorem partialDeriv_one_eq_zero_of_axis {g : ℝ^2 → ℝ}
    (hg : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → g y = 0) {p : ℝ^2} (hp0 : p 0 = 0) (hp1 : 0 ≤ p 1)
    (hd : DifferentiableAt ℝ g p) : (∂[1] g) p = 0 := by
  have hray : ∀ τ : ℝ, 0 ≤ τ →
      p + τ • EuclideanSpace.single 1 (1 : ℝ) ∈ (univ : Set (ℝ^2)) ∧
        g (p + τ • EuclideanSpace.single 1 (1 : ℝ)) = 0 := fun τ hτ ↦
    ⟨mem_univ _, hg _ (by simp [hp0]) (by simp; linarith)⟩
  have h := PDE.fderivWithin_apply_eq_zero_of_ray hray hd.differentiableWithinAt
  rw [fderivWithin_univ] at h
  exact h

/-- `|∂ᵢf(x)| ≤ ‖Df(x)‖`. -/
private theorem abs_partialDeriv_le_norm_fderiv (f : ℝ^2 → ℝ) (i : Fin 2) (x : ℝ^2) :
    |(∂[i] f) x| ≤ ‖fderiv ℝ f x‖ := by
  have h := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
  rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h

/-- For a tangent Lipschitz field on the closed quadrant, `|v₁(x)| ≤ K x₁` and `|v(x)| ≤ K |x|`:
`v₁` vanishes on the vertical face and `v(0) = 0`. -/
private theorem abs_le_of_isTangentLipschitzField {v : ℝ → ℝ^2 → ℝ^2} {a b : ℝ} {K : ℝ≥0}
    (hv : IsTangentLipschitzField univ v a b K) {t : ℝ} (ht : t ∈ Icc a b) {z : ℝ^2}
    (hz : z ∈ closedOrthant (univ : Set (Fin 2))) :
    |v t z 0| ≤ K * z 0 ∧ ‖v t z‖ ≤ K * ‖z‖ := by
  set z' : ℝ^2 := EuclideanSpace.single 1 (z 1)
  have hz' : z' ∈ closedOrthant (univ : Set (Fin 2)) := by
    intro j _
    fin_cases j
    · simp [z']
    · simpa [z'] using hz 1 (mem_univ _)
  have h0 : (0 : ℝ^2) ∈ closedOrthant (univ : Set (Fin 2)) :=
    fun j _ ↦ by simp
  have hz'0 : v t z' 0 = 0 := hv.tangent t ht z' hz' 0 (mem_univ _) (by simp [z'])
  have hv0 : v t 0 = 0 := by
    ext j
    exact hv.tangent t ht 0 h0 j (mem_univ _) (by simp)
  have hL := hv.lipschitzOnWith t ht
  refine ⟨?_, ?_⟩
  · calc |v t z 0| = |(v t z - v t z') 0| := by rw [PiLp.sub_apply, hz'0, sub_zero]
      _ ≤ ‖v t z - v t z'‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 0
      _ ≤ K * ‖z - z'‖ := hL.norm_sub_le hz hz'
      _ = K * z 0 := by
          rw [norm_sub_single_one, abs_of_nonneg (hz 0 (mem_univ _))]
  · calc ‖v t z‖ = ‖v t z - v t 0‖ := by rw [hv0, sub_zero]
      _ ≤ K * ‖z - 0‖ := hL.norm_sub_le hz h0
      _ = K * ‖z‖ := by rw [sub_zero]


/-- The algebra of the near-axis bounds of the two tendencies. -/
private theorem abs_tendency_le {ω η ξ ωy ηy ωx ηx V0 V1 cw cd pxy pxx M M0 K R Kk y : ℝ}
    (hM : 0 ≤ M) (hM0 : 0 ≤ M0) (hK : 0 ≤ K) (hR : 0 ≤ R) (hKk : 0 ≤ Kk) (hy : 0 ≤ y)
    (hω : |ω| ≤ M * y) (hη : |η| ≤ M * y) (hξ : |ξ| ≤ M * y) (hωy : |ωy| ≤ M * y)
    (hηy : |ηy| ≤ M * y) (hωx : |ωx| ≤ M) (hηx : |ηx| ≤ M) (hV0 : |V0| ≤ K * y)
    (hV1 : |V1| ≤ K * R) (hcw : |cw| ≤ M0) (hcd : |cd| ≤ M0) (hpxy : |pxy| ≤ Kk)
    (hpxx : |pxx| ≤ Kk) :
    |cw * ω + η - (V0 * ωx + V1 * ωy)| ≤ ((M0 + Kk + 1) * M + Kk * M + K * M + K * R * M) * y ∧
      |(cd + pxy) * η - pxx * ξ - (V0 * ηx + V1 * ηy)| ≤
        ((M0 + Kk + 1) * M + Kk * M + K * M + K * R * M) * y := by
  have e1 : |cw * ω| ≤ M0 * (M * y) := by
    rw [abs_mul]; exact mul_le_mul hcw hω (abs_nonneg _) hM0
  have e2 : |V0 * ωx| ≤ K * y * M := by
    rw [abs_mul]; exact mul_le_mul hV0 hωx (abs_nonneg _) (by positivity)
  have e3 : |V1 * ωy| ≤ K * R * (M * y) := by
    rw [abs_mul]; exact mul_le_mul hV1 hωy (abs_nonneg _) (by positivity)
  have e4 : |(cd + pxy) * η| ≤ (M0 + Kk) * (M * y) := by
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (add_le_add hcd hpxy)) hη (abs_nonneg _)
      (by positivity)
  have e5 : |pxx * ξ| ≤ Kk * (M * y) := by
    rw [abs_mul]; exact mul_le_mul hpxx hξ (abs_nonneg _) hKk
  have e6 : |V0 * ηx| ≤ K * y * M := by
    rw [abs_mul]; exact mul_le_mul hV0 hηx (abs_nonneg _) (by positivity)
  have e7 : |V1 * ηy| ≤ K * R * (M * y) := by
    rw [abs_mul]; exact mul_le_mul hV1 hηy (abs_nonneg _) (by positivity)
  have hMy : 0 ≤ M * y := by positivity
  constructor
  · calc |cw * ω + η - (V0 * ωx + V1 * ωy)|
        ≤ |cw * ω| + |η| + (|V0 * ωx| + |V1 * ωy|) := by
          refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ ≤ M0 * (M * y) + M * y + (K * y * M + K * R * (M * y)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hKk hMy, mul_nonneg hKk hMy]
  · calc |(cd + pxy) * η - pxx * ξ - (V0 * ηx + V1 * ηy)|
        ≤ |(cd + pxy) * η| + |pxx * ξ| + (|V0 * ηx| + |V1 * ηy|) := by
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans le_rfl) (abs_add_le _ _))
      _ ≤ (M0 + Kk) * (M * y) + Kk * (M * y) + (K * y * M + K * R * (M * y)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hKk hMy, hMy]

namespace IsAdmissibleHistory

variable {sol : VorticityStreamFields} (h : IsAdmissibleHistory P k α ω₀ θ₀ T sol cl cω cθ)
include h

/-- **Uniform bounds of the jets** on compact sets of space and time. -/
private theorem exists_norm_iteratedFDeriv_le {a b : ℝ} (hab : Icc a b ⊆ lifeSpan T) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc a b, ∀ z : ℝ^2, ‖z‖ ≤ R →
      (∀ m ≤ 3, ‖iteratedFDeriv ℝ m (fun y ↦ sol.vorticity y τ) z‖ ≤ M) ∧
      (∀ m ≤ 4, ‖iteratedFDeriv ℝ m (fun y ↦ sol.temperature y τ) z‖ ≤ M) := by
  have hK : IsCompact (Metric.closedBall (0 : ℝ^2) R ×ˢ Icc a b) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hsub : Metric.closedBall (0 : ℝ^2) R ×ˢ Icc a b ⊆ univ ×ˢ lifeSpan T :=
    prod_mono (subset_univ _) hab
  have hω : ∀ m : Fin 4, ∃ C, ∀ q ∈ Metric.closedBall (0 : ℝ^2) R ×ˢ Icc a b,
      ‖iteratedFDeriv ℝ m (fun y ↦ sol.vorticity y q.2) q.1‖ ≤ C := fun m ↦
    hK.exists_bound_of_continuousOn ((h.jets.vorticity m (by omega)).mono hsub)
  have hθ : ∀ m : Fin 5, ∃ C, ∀ q ∈ Metric.closedBall (0 : ℝ^2) R ×ˢ Icc a b,
      ‖iteratedFDeriv ℝ m (fun y ↦ sol.temperature y q.2) q.1‖ ≤ C := fun m ↦
    hK.exists_bound_of_continuousOn ((h.jets.temperature m (by omega)).mono hsub)
  choose Cω hCω using hω
  choose Cθ hCθ using hθ
  have hle1 : ∀ m : Fin 4, Cω m ≤ ∑ m, |Cω m| + ∑ m, |Cθ m| := fun m ↦
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun m ↦ |Cω m|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ m)).trans (le_add_of_nonneg_right (by positivity)))
  have hle2 : ∀ m : Fin 5, Cθ m ≤ ∑ m, |Cω m| + ∑ m, |Cθ m| := fun m ↦
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun m ↦ |Cθ m|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ m)).trans (le_add_of_nonneg_left (by positivity)))
  refine ⟨∑ m, |Cω m| + ∑ m, |Cθ m|, by positivity, fun τ hτ z hz ↦
    ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩⟩
  · exact (hCω ⟨m, by omega⟩ (z, τ) ⟨mem_closedBall_zero_iff.2 hz, hτ⟩).trans (hle1 _)
  · exact (hCθ ⟨m, by omega⟩ (z, τ) ⟨mem_closedBall_zero_iff.2 hz, hτ⟩).trans (hle2 _)

/-- **The second derivatives of the stream function are bounded** on the open upper half-plane,
uniformly on `[0, t₀]`, by the Kato bound of the velocity gradient. -/
private theorem abs_partialDeriv_partialDeriv_stream_le {t₀ : ℝ} (ht₀ : t₀ ∈ lifeSpan T)
    {R B M : ℝ} (hω : IsVorticityHistory (fun t x ↦ sol.vorticity x t) 0 t₀ (1 / 2) R B M)
    {τ : ℝ} (hτ : τ ∈ Icc 0 t₀) {y : ℝ^2} (hy : y ∈ upperHalfPlane) (i l : Fin 2) :
    |(∂[i] (∂[l] fun w ↦ sol.streamFunction w τ)) y| ≤ katoBound (1 / 2) (max R 0) B M := by
  have hτL := Icc_subset_lifeSpan ht₀ hτ
  set ω : ℝ^2 → ℝ := fun w ↦ sol.vorticity w τ
  set G := GreenFunction.halfSpaceGreenPotential ω
  have hloc : (fun w ↦ sol.streamFunction w τ) =ᶠ[𝓝 y] G :=
    eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hy) fun w (hw : 0 < w 1) ↦
      h.streamFunction_eqOn hτL (le_of_lt hw : 0 ≤ w 1)
  rw [((hloc.partialDeriv l).partialDeriv i).eq_of_nhds]
  have hyU : y ∈ SobolevSpace.HalfSpace.upper 2 := hy
  have hc := (h.contDiff_vorticity hτL).continuous
  have hcs := h.hasCompactSupport_vorticity hτL
  have hd := fderiv_halfPlaneVelocity_apply hc hcs (by norm_num) (by norm_num)
    (hω.holder τ hτ) hyU
  have hnorm : ‖fderiv ℝ (halfPlaneVelocity ω) y‖ ≤ katoBound (1 / 2) (max R 0) B M := by
    have h1 := hω.norm_fderivWithin_le (by norm_num) (by norm_num) hτ (le_of_lt hy)
    rwa [fderivWithin_of_mem_nhds (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)]
      at h1
  have hentry (k' : Fin 2) : |(∂[i] (fun w ↦ halfPlaneVelocity ω w k')) y| ≤
      katoBound (1 / 2) (max R 0) B M := by
    rw [← hd i k', ← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ k').trans (((fderiv ℝ (halfPlaneVelocity ω) y).le_opNorm
      _).trans ?_)
    rw [PiLp.norm_single, norm_one, mul_one]
    exact hnorm
  fin_cases l
  · have he : ∂[(0 : Fin 2)] G = fun w ↦ halfPlaneVelocity ω w 1 :=
      (halfPlaneVelocity_one ω).symm
    simp only [Fin.zero_eta]
    rw [he]
    exact hentry 1
  · have he : ∂[(1 : Fin 2)] G = -(fun w ↦ halfPlaneVelocity ω w 0) := by
      rw [halfPlaneVelocity_zero, neg_neg]
    simp only [Fin.mk_one]
    rw [he, partialDeriv_neg, abs_neg]
    exact hentry 0

end IsAdmissibleHistory

/-! ### The modified tendency along a split -/

/-- The modified tendency is the right side `-(c̄_l x + ū^N)·∇W₁ⱼ + d^N_j W₁ⱼ + Gⱼ` of the modified
system. -/
theorem FrozenProfile.modifiedTendency_eq_add (A : VelocityApproximation)
    (W₁ W W₂ R : PerturbationState) (ψ₁ ψ : ℝ^2 → ℝ) (j : Fin 3) (x : ℝ^2) :
    P.modifiedTendency A W₁ W W₂ R ψ₁ ψ j x =
      -PDE.advectiveDerivativeWithin P.numericalTransport (W₁.component j) {y | 0 ≤ y 1} x +
        P.numericalRate j x * W₁.component j x + P.modifiedForcing A W₁ W W₂ R ψ₁ ψ j x := by
  simp only [FrozenProfile.modifiedTendency, FrozenProfile.modifiedForcing, add_assoc]

namespace SplitHistory.IsSplit

variable {S : SplitHistory P D}

/-- The modified tendency of the split at the time `t`. -/
local notation "𝕋" S:max t:max => P.modifiedTendency D.approx (SplitHistory.remainder S t)
  (SplitHistory.perturbation S t) (SplitHistory.finiteRankPart S t) (SplitHistory.residual S t)
  (SplitHistory.remainderStream S t) (SplitHistory.stream S t)

/-- **The modified tendency is the right time derivative of `W₁`**: at every `t ∈ (0, T₀)` and
every point of the open upper half-plane. The strain pairings are differentiated in time with
it. Proof: `SplitHistory.IsSplit.hasDerivWithinAt_remainder`, whose right side is the modified
tendency. -/
theorem hasDerivWithinAt_remainder_modifiedTendency (hS : S.IsSplit) (hP : P.Spec)
    (C : Certificates P D B) (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ)
    (hT₀ : S.horizon ∈ lifeSpan T) {t : ℝ} (ht : 0 < t) (htT : t < S.horizon) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) (j : Fin 3) :
    HasDerivWithinAt (fun τ ↦ (S.remainder τ).component j x) ((𝕋 S t) j x) (Ici t) t := by
  rw [FrozenProfile.modifiedTendency_eq_add]
  exact hS.hasDerivWithinAt_remainder hP C h hT₀ ht htT hx j

/-- **The modified tendency vanishes in the far field**: beyond the support of the solution and
the box of the modes, `W₁ = -W̄` does not change in time. -/
theorem exists_modifiedTendency_eq_zero (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t, 0 < t → t < S.horizon → ∀ x ∈ upperHalfPlane, R < ‖x‖ → ∀ j,
      (𝕋 S t) j x = 0 := by
  obtain ⟨ρ, hρ⟩ := h.exists_support hT₀
  refine ⟨max (max ρ (2 * B.spaceTime.support)) 0, le_max_right _ _,
    fun t ht htT x hx hxR j ↦ ?_⟩
  have hd := hS.hasDerivWithinAt_remainder_modifiedTendency hP C h hT₀ ht htT hx j
  have hconst : HasDerivWithinAt (fun τ ↦ (S.remainder τ).component j x) 0 (Ici t) t := by
    refine (hasDerivWithinAt_const t (Ici t) (-P.state.component j x)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds htT))] with τ hτ
      exact finiteRankRemainder_eq_neg hρ C.spaceTime.support.2 hS.eq_sub
        ⟨ht.le.trans hτ.1, (mem_Iio.1 hτ.2).le⟩ j hx ((le_max_left _ _).trans_lt hxR)
    · exact finiteRankRemainder_eq_neg hρ C.spaceTime.support.2 hS.eq_sub ⟨ht.le, htT.le⟩ j hx
        ((le_max_left _ _).trans_lt hxR)
  exact (uniqueDiffWithinAt_Ici t).eq_deriv _ hd hconst

/-- **The modified tendency is the tendency of the solution minus the right derivative of
`Ŵ₂`**: for the vorticity, `c_ω ω + θ_x - V·∇ω - ∑ C'_{mk} G_{mk,ω}`, and for `θ_x`, the tendency
of `θ_x` of the rescaled equations minus `∑ C'_{mk} G_{mk,η}`, at every `t ∈ (0, T₀)` and every
point of the open upper half-plane. -/
theorem modifiedTendency_eq (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    (R : D.SeparatedSolution) {J : ∀ m, Fin (R.size m) → ℝ}
    (hJ : ∀ m n, HasDerivWithJump (R.coeff m n) (deriv (R.coeff m n)) (D.stoppingTime m) (J m n))
    {t : ℝ} (ht : 0 < t) (htT : t < S.horizon) {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
    (𝕋 S t) 0 x = rescaledVorticityTendency (cl t) (cω t) (fun y ↦ S.sol.vorticity y t)
        (∂[0] fun y ↦ S.sol.temperature y t) (fun y ↦ S.sol.streamFunction y t) x -
        ∑ m, ∑ n, R.coeffDeriv S.coefficient J m n t *
          (R.field m n).component 0 x ∧
      (𝕋 S t) 1 x = rescaledEtaTendency (cl t) (cθ t) (∂[0] fun y ↦ S.sol.temperature y t)
        (∂[1] fun y ↦ S.sol.temperature y t) (fun y ↦ S.sol.streamFunction y t) x -
        ∑ m, ∑ n, R.coeffDeriv S.coefficient J m n t *
          (R.field m n).component 1 x := by
  have htI : t ∈ Icc 0 S.horizon := ⟨ht.le, htT.le⟩
  have htL : t ∈ lifeSpan T := Icc_subset_lifeSpan hT₀ htI
  have hrep (j : Fin 3) (A' : ℝ)
      (hA : HasDerivAt (fun τ ↦ (totalState S.sol τ).component j x) A' t) :
      HasDerivWithinAt (fun τ ↦ (S.remainder τ).component j x)
        (A' - ∑ m, ∑ n, R.coeffDeriv S.coefficient J m n t *
          (R.field m n).component j x) (Ici t) t := by
    have hF := R.hasDerivWithinAt_remainderField hJ C.spaceTime.stoppingTime_pos
      hS.continuousOn_coefficient ht.le htT j x
    have h1 := (hA.hasDerivWithinAt (s := Ici t)).sub_const (P.state.component j x)
    refine ((h1.sub hF).congr_of_eventuallyEq ?_ ?_).congr_deriv (by ring)
    · filter_upwards [inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds htT))] with τ hτ
      exact hS.remainder_component_eq hP R h hT₀ ⟨ht.le.trans hτ.1, (mem_Iio.1 hτ.2).le⟩ j hx
    · exact hS.remainder_component_eq hP R h hT₀ htI j hx
  -- the time derivative of the vorticity
  have hd0 : HasDerivAt (fun τ ↦ (totalState S.sol τ).component 0 x)
      (rescaledVorticityTendency (cl t) (cω t) (fun y ↦ S.sol.vorticity y t)
        (∂[0] fun y ↦ S.sol.temperature y t) (fun y ↦ S.sol.streamFunction y t) x) t := by
    have hdiff := h.solution.regularity.vorticity_differentiableAt_time (x := x) htL
    have he := h.solution.equations.1 htL hx
    refine hdiff.hasDerivAt.congr_deriv ?_
    simp only [rescaledVorticityTendency]
    change deriv (fun τ ↦ S.sol.vorticity x τ) t = _
    have hV : (fun y ↦ rescaledTransportVelocity S.sol cl y t) =
        fun y ↦ cl t • y + planarStreamVelocity (fun y ↦ S.sol.streamFunction y t) y := rfl
    rw [hV] at he
    linarith
  -- the time derivative of `θ_x`
  have hd1 : HasDerivAt (fun τ ↦ (totalState S.sol τ).component 1 x)
      (rescaledEtaTendency (cl t) (cθ t) (∂[0] fun y ↦ S.sol.temperature y t)
        (∂[1] fun y ↦ S.sol.temperature y t) (fun y ↦ S.sol.streamFunction y t) x) t := by
    have hd := h.hasDerivAt_partialDeriv_temperature hT₀ ⟨ht, htT⟩ hx 0
    rw [Boussinesq.partialDeriv_temperatureTendency_eq _ _
      ((h.contDiff_temperature htL).of_le (by norm_num)).contDiffOn
      (h.solution.regularity.streamFunction_spatial_contDiff htL).contDiffOn hx] at hd
    exact hd
  have hT := hS.hasDerivWithinAt_remainder_modifiedTendency hP C h hT₀ ht htT hx
  exact ⟨(uniqueDiffWithinAt_Ici t).eq_deriv _ (hT 0) (hrep 0 _ hd0),
    (uniqueDiffWithinAt_Ici t).eq_deriv _ (hT 1) (hrep 1 _ hd1)⟩

/-- `Ŵ₂ⱼ` vanishes on the closed vertical half-axis for `j = ω, η`: the modes are odd there. -/
private theorem finiteRankPart_component_eq_zero_of_axis (C : Certificates P D B)
    {W₁ W : ℝ → PerturbationState} {t : ℝ} (ht : 0 ≤ t) (j : Fin 2) {p : ℝ^2} (hp0 : p 0 = 0)
    (hp1 : 0 ≤ p 1) :
    (Boussinesq.BoundaryBlowup.finiteRankPart P D W₁ W t).component j.castSucc p = 0 := by
  have h := FiniteRankData.duhamelSum_component_reflection C.spaceTime
    (a := fun m s ↦ D.coefficient P (W₁ s) (W s) m) ht j.castSucc hp1
  rw [Boussinesq.BoundaryBlowup.finiteRankPart]
  rw [(coordinateReflection_eq_self_iff 0 p).2 hp0] at h
  have hpar : componentParity j.castSucc = -1 := by fin_cases j <;> rfl
  rw [hpar] at h
  linarith

/-- **The modified tendency of `ω₁` and `η₁` is `O(x₁)` near the axis and vanishes far away**:
on every `[a, b] ⊂ (0, T₀)` there are `K ≥ 0` and a radius `R` with `|∂ₜ⁺W₁ⱼ(τ, x)| ≤ K x₁` on the
quadrant and `∂ₜ⁺W₁ⱼ(τ, x) = 0` for `|x| > R`, `j = ω, η`. This is the domination that
differentiates the strain pairings under the integral sign. Proof: by `modifiedTendency_eq` the
tendency is that of the solution minus the right derivative of `Ŵ₂`; each term vanishes on the
axis by the symmetry and has a bounded gradient on the disc, uniformly in time. -/
theorem exists_abs_modifiedTendency_le (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < S.horizon) :
    ∃ K R : ℝ, 0 ≤ K ∧ 0 ≤ R ∧ ∀ τ ∈ Icc a b, ∀ y ∈ quadrant, ∀ j : Fin 2,
      |(𝕋 S τ) j.castSucc y| ≤ K * y 0 ∧ (R < ‖y‖ → (𝕋 S τ) j.castSucc y = 0) := by
  obtain ⟨Rf, hRf0, hfar⟩ := hS.exists_modifiedTendency_eq_zero hP C h hT₀
  have hT0 : 0 < S.horizon := by linarith
  have hτI : ∀ τ ∈ Icc a b, 0 < τ ∧ τ < S.horizon := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have habL : Icc a b ⊆ lifeSpan T := fun τ hτ ↦
    Icc_subset_lifeSpan hT₀ ⟨(hτI τ hτ).1.le, (hτI τ hτ).2.le⟩
  obtain ⟨Rs, hfield, hcoef, -, -⟩ := C.separated.exists_separated
  choose J hJ using hcoef.hasDerivWithJump
  obtain ⟨Kc, hKc0, hKc⟩ := Rs.exists_abs_coeffDeriv_le hJ C.spaceTime.stoppingTime_pos
    hS.continuousOn_coefficient
  -- the gradients of the spatial states
  have hG1 : ∀ m (n : Fin (Rs.size m)) (j : Fin 3), ∃ G, ∀ z ∈ Metric.closedBall (0 : ℝ^2) Rf,
      ‖fderiv ℝ ((Rs.field m n).component j) z‖ ≤ G := fun m n j ↦
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (((hfield m n j).continuous_fderiv (by norm_num)).continuousOn)
  choose G hG using hG1
  set KG : ℝ := ∑ m, ∑ n, ∑ j, |G m n j|
  have hKG : ∀ m n j, ∀ z : ℝ^2, ‖z‖ ≤ Rf → ‖fderiv ℝ ((Rs.field m n).component j) z‖ ≤ KG := by
    intro m n j z hz
    refine (hG m n j z (mem_closedBall_zero_iff.2 hz)).trans ((le_abs_self _).trans ?_)
    calc |G m n j| ≤ ∑ j', |G m n j'| :=
          Finset.single_le_sum (f := fun j' ↦ |G m n j'|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ j)
      _ ≤ ∑ n', ∑ j', |G m n' j'| :=
          Finset.single_le_sum (f := fun n' ↦ ∑ j', |G m n' j'|) (fun _ _ ↦ by positivity)
            (Finset.mem_univ n)
      _ ≤ KG := Finset.single_le_sum (f := fun m' ↦ ∑ n', ∑ j', |G m' n' j'|)
            (fun _ _ ↦ by positivity) (Finset.mem_univ m)
  have hKG0 : 0 ≤ KG := by positivity
  -- the jets, the velocity, the stream function and the rates
  obtain ⟨M, hM0, hM⟩ := h.exists_norm_iteratedFDeriv_le habL Rf
  obtain ⟨K, hK⟩ := h.exists_isTangentLipschitzField hP hT₀ hT0 ha.le hb.le
  obtain ⟨Rv, Bv, Mv, hω⟩ := h.exists_isVorticityHistory hT₀ hT0
  set Kk := katoBound (1 / 2) (max Rv 0) Bv Mv
  have hKk0 : 0 ≤ Kk := (abs_nonneg _).trans (h.abs_partialDeriv_partialDeriv_stream_le hT₀ hω
    (t₀ := S.horizon) ⟨ha.le, (hτI a ⟨le_rfl, hab⟩).2.le⟩ (y := EuclideanSpace.single 1 1)
    (show (0 : ℝ) < (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : ℝ^2) 1 by simp) 0 0)
  have hcw : ContinuousOn cω (Icc a b) := h.solution.vorticityRate_continuousOn.mono habL
  have hcd : ContinuousOn (fun τ ↦ cθ τ - cl τ) (Icc a b) :=
    (h.continuousOn_temperatureRate.mono habL).sub (h.solution.spatialRate_continuousOn.mono habL)
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hcw
  obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd
  set M0 := max (max Mw Md) 0
  have hM00 : 0 ≤ M0 := le_max_right _ _
  set K₁ := (M0 + Kk + 1) * M + Kk * M + K * M + K * Rf * M
  set K₂ := ∑ m : D.Mode, ∑ _n : Fin (Rs.size m), Kc * KG
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨K₁ + K₂, Rf, by positivity, hRf0, fun τ hτ y hy j ↦ ?_⟩
  obtain ⟨hτ0, hτT⟩ := hτI τ hτ
  have hy0 : 0 < y 0 := hy.1
  refine ⟨?_, fun hyR ↦ hfar τ hτ0 hτT y hy.2 hyR _⟩
  by_cases hyR : Rf < ‖y‖
  · rw [hfar τ hτ0 hτT y hy.2 hyR, abs_zero]
    positivity
  push Not at hyR
  have hτL := habL hτ
  set ω : ℝ^2 → ℝ := fun z ↦ S.sol.vorticity z τ
  set θ : ℝ^2 → ℝ := fun z ↦ S.sol.temperature z τ
  set ψ : ℝ^2 → ℝ := fun z ↦ S.sol.streamFunction z τ
  have hωc : ContDiff ℝ 3 ω := h.contDiff_vorticity hτL
  have hθc : ContDiff ℝ 4 θ := h.contDiff_temperature hτL
  have hsym := h.symmetric hτL
  have hθx : ContDiff ℝ 3 (∂[0] θ) := hθc.partialDeriv 0
  have hθy : ContDiff ℝ 3 (∂[1] θ) := hθc.partialDeriv 1
  have hωy : ContDiff ℝ 2 (∂[1] ω) := hωc.partialDeriv 1
  have hθxy : ContDiff ℝ 2 (∂[1] (∂[0] θ)) := hθx.partialDeriv 1
  -- vanishing on the axis
  have v1 : ∀ p : ℝ^2, p 0 = 0 → 0 ≤ p 1 → ω p = 0 := fun p hp0 hp1 ↦
    hsym.vorticity_odd.apply_eq_zero hp0 hp1
  have v2 : ∀ p : ℝ^2, p 0 = 0 → 0 ≤ p 1 → (∂[0] θ) p = 0 := fun p hp0 hp1 ↦
    totalState_component_eq_zero_of_axis (hθc.of_le (by norm_num)) hsym 1 hp0 hp1
  have v3 : ∀ p : ℝ^2, p 0 = 0 → 0 ≤ p 1 → (∂[1] θ) p = 0 := fun p hp0 hp1 ↦
    totalState_component_eq_zero_of_axis (hθc.of_le (by norm_num)) hsym 2 hp0 hp1
  have v4 : ∀ p : ℝ^2, p 0 = 0 → 0 ≤ p 1 → (∂[1] ω) p = 0 := fun p hp0 hp1 ↦
    partialDeriv_one_eq_zero_of_axis v1 hp0 hp1 (hωc.differentiable (by norm_num) p)
  have v5 : ∀ p : ℝ^2, p 0 = 0 → 0 ≤ p 1 → (∂[1] (∂[0] θ)) p = 0 := fun p hp0 hp1 ↦
    partialDeriv_one_eq_zero_of_axis v2 hp0 hp1 (hθx.differentiable (by norm_num) p)
  -- gradient bounds on the closed quadrant inside the disc
  have hb1 : ∀ z : ℝ^2, ‖z‖ ≤ Rf → ‖fderiv ℝ ω z‖ ≤ M := fun z hz ↦ by
    rw [← norm_iteratedFDeriv_one]; exact (hM τ hτ z hz).1 1 (by norm_num)
  have hb2 : ∀ (i : Fin 2), ∀ z : ℝ^2, ‖z‖ ≤ Rf → ‖fderiv ℝ (∂[i] θ) z‖ ≤ M := fun i z hz ↦ by
    rw [← norm_iteratedFDeriv_one]
    exact (norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (m := 1)
      (hθc.of_le (by norm_num)).contDiffAt i).trans ((hM τ hτ z hz).2 2 (by norm_num))
  have hb4 : ∀ z : ℝ^2, ‖z‖ ≤ Rf → ‖fderiv ℝ (∂[1] ω) z‖ ≤ M := fun z hz ↦ by
    rw [← norm_iteratedFDeriv_one]
    exact (norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (m := 1)
      (hωc.of_le (by norm_num)).contDiffAt 1).trans ((hM τ hτ z hz).1 2 (by norm_num))
  have hb5 : ∀ z : ℝ^2, ‖z‖ ≤ Rf → ‖fderiv ℝ (∂[1] (∂[0] θ)) z‖ ≤ M := fun z hz ↦ by
    rw [← norm_iteratedFDeriv_one]
    exact ((norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (m := 1)
      (hθx.of_le (by norm_num)).contDiffAt 1).trans
        (norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (m := 2)
          (hθc.of_le (by norm_num)).contDiffAt 0)).trans ((hM τ hτ z hz).2 3 (by norm_num))
  have near : ∀ {g : ℝ^2 → ℝ}, Differentiable ℝ g → (∀ p : ℝ^2, p 0 = 0 → 0 ≤ p 1 → g p = 0) →
      (∀ z : ℝ^2, ‖z‖ ≤ Rf → ‖fderiv ℝ g z‖ ≤ M) → |g y| ≤ M * y 0 := fun hg hv hb ↦
    abs_le_of_vanishing_on_axis hg hv (fun z _ _ hz ↦ hb z hz) hy hyR
  have e1 := near (hωc.differentiable (by norm_num)) v1 hb1
  have e2 := near (hθx.differentiable (by norm_num)) v2 (hb2 0)
  have e3 := near (hθy.differentiable (by norm_num)) v3 (hb2 1)
  have e4 := near (hωy.differentiable (by norm_num)) v4 hb4
  have e5 := near (hθxy.differentiable (by norm_num)) v5 hb5
  have e6 : |(∂[0] ω) y| ≤ M := (abs_partialDeriv_le_norm_fderiv ω 0 y).trans (hb1 y hyR)
  have e7 : |(∂[0] (∂[0] θ)) y| ≤ M :=
    (abs_partialDeriv_le_norm_fderiv _ 0 y).trans (hb2 0 y hyR)
  -- the velocity
  have hyO : y ∈ closedOrthant (univ : Set (Fin 2)) := fun i _ ↦ by
    fin_cases i
    · exact hy.1.le
    · exact hy.2.le
  have hV : cl τ • y + planarStreamVelocity ψ y =
      P.modifiedTransport (perturbationStream P S.sol τ) y := by
    rw [h.modifiedTransport_eq hP hτL hy.2.le, h.planarStreamVelocity_eq hτL hy.2.le,
      h.spatialRate_eq hP hτL]
  obtain ⟨hV0, hVn⟩ := abs_le_of_isTangentLipschitzField hK hτ hyO
  rw [← hV] at hV0 hVn
  have hV1 : |(cl τ • y + planarStreamVelocity ψ y) 1| ≤ K * Rf := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ 1).trans (hVn.trans (mul_le_mul_of_nonneg_left hyR K.val_nonneg))
  -- the stream function and the rates
  have hτ0' : τ ∈ Icc 0 S.horizon := ⟨hτ0.le, hτT.le⟩
  have p1 := h.abs_partialDeriv_partialDeriv_stream_le hT₀ hω hτ0' hy.2 0 1
  have p2 := h.abs_partialDeriv_partialDeriv_stream_le hT₀ hω hτ0' hy.2 0 0
  have c1 : |cω τ| ≤ M0 := by
    have := hMw τ hτ; rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  have c2 : |cθ τ - cl τ| ≤ M0 := by
    have := hMd τ hτ; rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨A0, A1⟩ := abs_tendency_le hM0 hM00 K.val_nonneg hRf0 hKk0 hy0.le e1 e2 e3 e4 e5 e6 e7
    hV0 hV1 c1 c2 p1 p2
  -- the finite-rank part
  have hRF : ∀ j' : Fin 2, |∑ m, ∑ n, Rs.coeffDeriv S.coefficient J m n τ *
      (Rs.field m n).component j'.castSucc y| ≤ K₂ * y 0 := by
    intro j'
    set g : ℝ^2 → ℝ := fun z ↦ ∑ m, ∑ n, Rs.coeffDeriv S.coefficient J m n τ *
      (Rs.field m n).component j'.castSucc z
    have hgd : ∀ z, HasFDerivAt g (∑ m, ∑ n, Rs.coeffDeriv S.coefficient J m n τ •
        fderiv ℝ ((Rs.field m n).component j'.castSucc) z) z := fun z ↦
      HasFDerivAt.fun_sum fun m _ ↦ HasFDerivAt.fun_sum fun n _ ↦
        ((((hfield m n _).differentiable (by norm_num)) z).hasFDerivAt.const_mul _)
    have hgv : ∀ p : ℝ^2, p 0 = 0 → 0 ≤ p 1 → g p = 0 := by
      intro p hp0 hp1
      have hd := Rs.hasDerivWithinAt_remainderField hJ C.spaceTime.stoppingTime_pos
        hS.continuousOn_coefficient hτ0.le hτT j'.castSucc p
      have hz : HasDerivWithinAt (fun σ ↦ Rs.remainderField S.coefficient σ
          j'.castSucc p) 0 (Ici τ) τ := by
        refine (hasDerivWithinAt_const τ (Ici τ) 0).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds hτT))] with σ hσ
          have hσ0 : 0 ≤ σ := hτ0.le.trans hσ.1
          rw [← Rs.duhamelSum_component_eq hσ0 (fun m ↦ (hS.continuousOn_coefficient m).mono
            (Icc_subset_Icc_right (mem_Iio.1 hσ.2).le))]
          exact finiteRankPart_component_eq_zero_of_axis C hσ0 j' hp0 hp1
        · rw [← Rs.duhamelSum_component_eq hτ0.le (fun m ↦
            (hS.continuousOn_coefficient m).mono (Icc_subset_Icc_right hτT.le))]
          exact finiteRankPart_component_eq_zero_of_axis C hτ0.le j' hp0 hp1
      exact (uniqueDiffWithinAt_Ici τ).eq_deriv _ hd hz
    have hgb : ∀ z : ℝ^2, ‖z‖ ≤ Rf → ‖fderiv ℝ g z‖ ≤ K₂ := by
      intro z hz
      rw [(hgd z).fderiv]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun n _ ↦ ?_))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hKc m n τ ⟨hτ0.le, hτT.le⟩) (hKG m n _ z hz) (norm_nonneg _) hKc0
    exact abs_le_of_vanishing_on_axis (fun z ↦ (hgd z).differentiableAt) hgv
      (fun z _ _ hz ↦ hgb z hz) hy hyR
  obtain ⟨E0, E1⟩ := hS.modifiedTendency_eq hP C h hT₀ Rs hJ hτ0 hτT hy.2
  have hfin : ∀ (A F : ℝ), |A| ≤ K₁ * y 0 → |F| ≤ K₂ * y 0 → |A - F| ≤ (K₁ + K₂) * y 0 :=
    fun A F hA hF ↦ (abs_sub _ _).trans (by rw [add_mul]; exact add_le_add hA hF)
  fin_cases j
  · simp only [Fin.zero_eta, Fin.castSucc_zero]
    rw [E0]
    refine hfin _ _ ?_ (hRF 0)
    simp only [rescaledVorticityTendency, advectiveDerivative_eq_sum_mul_partialDeriv,
      Fin.sum_univ_two]
    exact A0
  · simp only [Fin.mk_one, Fin.castSucc_one]
    rw [E1]
    refine hfin _ _ ?_ (hRF 1)
    simp only [rescaledEtaTendency, advectiveDerivative_eq_sum_mul_partialDeriv,
      Fin.sum_univ_two]
    exact A1

end SplitHistory.IsSplit

end Boussinesq.BoundaryBlowup
