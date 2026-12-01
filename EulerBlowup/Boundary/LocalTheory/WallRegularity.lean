/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityHigher
public import EulerBlowup.Boundary.Normalization.Scaling
import PDE.FDeriv.PartialDeriv.Dilation
import PDE.Representations.Similarity.Calculus

/-!
# Regularity of the stream function of the cell at the wall, at every scale

## Motivation

A stream function of the cell is `C²` by definition. The jets at the wall point that the
normalization reads need four derivatives up to the wall. Is the stream function of a `C³`
vorticity `C⁴` near the wall, at every scale `C_l`? (step 1 of the Euler outline, the local
theory near the wall; question `bb-euler`)

## The idea

For a scale `c > 0` and a source `ω` of class `C³` with compact support, every stream function
`φ` of the cell at the scale `c` (`IsRescaledStream c ω φ`) has a velocity
`rescaledVelocity c φ` of class `C³` and is itself of class `C⁴` on the closed upper half-plane
inside the disc of radius `1/(2c)`. The change of variables `X = c • x` maps the cell at the
scale `c` onto the cell at the scale `1` (`IsRescaledStream.const_mul_comp_smul`); with
`Ψ X = c² φ (c⁻¹ • X)` the velocities satisfy
`rescaledVelocity c φ x = c⁻¹ • rescaledVelocity 1 Ψ (c • x)`
(`rescaledVelocity_const_mul_comp_smul`), and at the scale `1` the higher regularity near the
wall (`exists_rescaledVelocity_higher`) applies to the source, which is of class `C^{2,1/2}`
with finite norms. The stream inherits the regularity of the velocity through `∂ₓφ = v` and
`∂ᵧφ = -u + (c/r) φ`, by induction on the order.

## Main results

* `IsRescaledStream.contDiffOn_higher`: for **all** scales `c > 0`, all sources of class `C³`
  with compact support and all cell streams of the source, the velocity is `C³` and the stream
  is `C⁴` on the closed upper half-plane inside the disc of radius `1/(2c)`.
* `contDiffOn_succ_of_rescaledVelocity`: a `C²` stream whose velocity is `C^m` on a set with
  unique derivatives where `r ≠ 0` is `C^{m+1}` there (**all** `m`, scales and such sets).
* `exists_norm_iteratedFDerivWithin_le_of_hasCompactSupport`: the `C^{k,α}` norms within the
  closed upper half-plane of a compactly supported `C^{k+1}` function are finite (**all** `k`
  and `α ∈ (0, 1]`).

## Relations

The regularity at the scale one is `exists_rescaledVelocity_higher`
(`NearWallVelocityHigher.lean`) with `k = 2` and `α = 1/2`. The change of scale is
`IsRescaledStream.const_mul_comp_smul` and `rescaledVelocity_const_mul_comp_smul`
(`Normalization/Scaling.lean`). `weightedStream_bounds` (`NearWallVelocityHigherData.lean`) is
the counterpart of `contDiffOn_succ_of_rescaledVelocity` for the weighted stream, with bounds.

`WallJets.lean` uses `IsRescaledStream.contDiffOn_higher` to make the localized stream a jet
stream, and `Velocity/MainSourceRegularity.lean` uses it for the regularity of the main source.
`Stability/PlanarJets.lean` uses the bound of the norms of compactly supported data.

## What stays open

No bound of the derivatives is stated, only the regularity. Sources below `C³` and the region
beyond the radius `1/(2c)` are not treated.
-/

@[expose] public noncomputable section

open Set Filter Metric IncompressibleFlow
open PDE (laplacian)
open scoped Topology

open PDE (fderiv_eq_sum_partialDeriv_smul_proj)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

variable {c : ℝ} {ω φ : ℝ^2 → ℝ}

/-! ### Norms of compactly supported data -/

/-- **The `C^{k,α}` norms of a compactly supported `C^{k+1}` datum** within the closed upper
half-plane are finite. Proof: the derivatives of orders up to `k + 1` are bounded by
compactness, and a bounded derivative of order `k + 1` makes the derivative of order `k`
Lipschitz, hence `α`-Hölder. -/
theorem exists_norm_iteratedFDerivWithin_le_of_hasCompactSupport {k : ℕ} {f : ℝ^2 → ℝ}
    (hf : ContDiff ℝ (k + 1) f) (hfs : HasCompactSupport f) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) :
    ∃ N : ℝ, (∀ j ≤ k, ∀ y : ℝ^2, 0 ≤ y 1 → ‖iteratedFDerivWithin ℝ j f H̄ y‖ ≤ N) ∧
      ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        ‖iteratedFDerivWithin ℝ k f H̄ y - iteratedFDerivWithin ℝ k f H̄ z‖ ≤
          N * ‖y - z‖ ^ α := by
  have hu : UniqueDiffOn ℝ H̄ := uniqueDiffOn_closedUpper
  have hconv : Convex ℝ H̄ :=
    convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).isLinear 0
  have hb : ∀ j ≤ k + 1, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M := fun j hj ↦
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hj)).bounded_above_of_compact_support
      (hfs.iteratedFDeriv j)
  choose! M hM using hb
  set B : ℝ := ∑ j ∈ Finset.range (k + 2), max (M j) 0 with hB
  have hMB : ∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B := fun j hj x ↦ by
    refine (hM j hj x).trans ((le_max_left _ 0).trans ?_)
    exact Finset.single_le_sum (f := fun j ↦ max (M j) 0) (fun i _ ↦ le_max_right _ _)
      (Finset.mem_range.2 (by omega))
  have hw : ∀ j ≤ k + 1, ∀ y : ℝ^2, 0 ≤ y 1 →
      iteratedFDerivWithin ℝ j f H̄ y = iteratedFDeriv ℝ j f y := fun j hj y hy ↦
    iteratedFDerivWithin_eq_iteratedFDeriv hu
      ((hf.of_le (by exact_mod_cast hj)).contDiffAt) hy
  have hbw : ∀ j ≤ k + 1, ∀ y ∈ H̄, ‖iteratedFDerivWithin ℝ j f H̄ y‖ ≤ B := fun j hj y hy ↦ by
    rw [hw j hj y hy]
    exact hMB j hj y
  refine ⟨3 * B + B, fun j hj y hy ↦ ?_, fun y z hy hz ↦ ?_⟩
  · have := hbw j (by omega) y hy
    have hB0 : 0 ≤ B := (norm_nonneg _).trans this
    linarith
  · have h := PDE.Analysis.norm_iteratedFDerivWithin_sub_le_rpow_of_convex hconv hu
      hf.contDiffOn (j := k) (by exact_mod_cast Nat.lt_succ_self k) hα hα1
      (fun x hx ↦ hbw k (by omega) x hx) (fun x hx ↦ hbw (k + 1) le_rfl x hx) hy hz
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hbw 0 (by omega) y hy)
    have ht : 0 ≤ ‖y - z‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    nlinarith

/-! ### The stream from the velocity -/

/-- **The stream inherits the regularity of the velocity.** If `φ` is `C²` and its velocity at
the scale `c` is `C^m` on a set with unique derivatives where `r ≠ 0`, then `φ` is `C^{m+1}`
there: `∂ₓφ = v` and `∂ᵧφ = -u + (c/r) φ`. -/
theorem contDiffOn_succ_of_rescaledVelocity {S : Set (ℝ^2)} (hS : UniqueDiffOn ℝ S)
    (hr : ∀ x ∈ S, radius c x ≠ 0) (hφ : ContDiff ℝ 2 φ) {m : ℕ}
    (hV : ContDiffOn ℝ m (rescaledVelocity c φ) S) : ContDiffOn ℝ (m + 1) φ S := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have h0 : ∀ x, (∂[(0 : Fin 2)] φ) x = rescaledVelocity c φ x 1 := fun x ↦ by
    simp [rescaledVelocity]
  have h1 : ∀ x ∈ S, (∂[(1 : Fin 2)] φ) x =
      -rescaledVelocity c φ x 0 + c / radius c x * φ x := fun x _ ↦ by
    simp [rescaledVelocity]
  have hVi : ∀ i : Fin 2, ContDiffOn ℝ m (fun x ↦ rescaledVelocity c φ x i) S := fun i ↦
    (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hV
  have hrc : ContDiffOn ℝ m (fun x ↦ c / radius c x) S := by
    refine contDiffOn_const.div ?_ hr
    exact (contDiff_const.sub (contDiff_const.mul
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff)).contDiffOn
  have key : ∀ k ≤ m, ContDiffOn ℝ (k + 1) φ S := by
    intro k
    induction k with
    | zero => intro _; exact (hφ.of_le (by norm_num)).contDiffOn
    | succ k ih =>
      intro hk
      have hφk := ih (by omega)
      have hk' : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ m := by exact_mod_cast hk
      have hp0 : ContDiffOn ℝ (k + 1) (∂[(0 : Fin 2)] φ) S :=
        ((hVi 1).of_le hk').congr fun x _ ↦ h0 x
      have hp1 : ContDiffOn ℝ (k + 1) (∂[(1 : Fin 2)] φ) S :=
        ((((hVi 0).of_le hk').neg).add ((hrc.of_le hk').mul hφk)).congr fun x hx ↦ h1 x hx
      have hfd : ContDiffOn ℝ (k + 1) (fderivWithin ℝ φ S) S := by
        have hsum : ContDiffOn ℝ (k + 1) (fun x ↦ ∑ i : Fin 2,
            (∂[i] φ) x • (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ)) S := by
          refine ContDiffOn.sum fun i _ ↦ ?_
          fin_cases i
          · exact hp0.smul contDiffOn_const
          · exact hp1.smul contDiffOn_const
        refine hsum.congr fun x hx ↦ ?_
        rw [(hd x).fderivWithin (hS x hx), fderiv_eq_sum_partialDeriv_smul_proj]
      have : ContDiffOn ℝ ((k + 1 : ℕ) + 1) φ S :=
        (contDiffOn_succ_iff_fderivWithin hS).2 ⟨hd.differentiableOn, fun h ↦ by simp at h, hfd⟩
      exact_mod_cast this
  exact key m le_rfl

/-! ### Regularity at the scale `c` -/

/-- **Regularity of the stream function of the cell at the wall.** For `c > 0` and a source `ω`
of class `C³` with compact support, every stream function `φ` of the cell at the scale `c` has a
velocity of class `C³` and is of class `C⁴` on the closed upper half-plane inside the disc of
radius `1/(2c)`.

It matters because the jets at the wall point need four derivatives of the stream up to the
wall. Proof: the dilation `X = c • x` turns the stream into a stream at the scale one, whose
velocity is `C³` near the wall by the higher regularity for a source of class `C^{2,1/2}`; the
velocity at the scale `c` is the dilated one, and the stream gains one derivative over its
velocity. -/
theorem IsRescaledStream.contDiffOn_higher (hc : 0 < c) (hφ : IsRescaledStream c ω φ)
    (hω : ContDiff ℝ 3 ω) (hωs : HasCompactSupport ω) :
    ContDiffOn ℝ 3 (rescaledVelocity c φ) (H̄ ∩ ball 0 (1 / (2 * c))) ∧
      ContDiffOn ℝ 4 φ (H̄ ∩ ball 0 (1 / (2 * c))) := by
  have hl : 0 < c⁻¹ := inv_pos.2 hc
  have hc0 : c ≠ 0 := hc.ne'
  set Ψ : ℝ^2 → ℝ := fun X ↦ 1 / c⁻¹ ^ 2 * φ (c⁻¹ • X) with hΨ
  set f : ℝ^2 → ℝ := fun X ↦ ω (c⁻¹ • X) with hf
  have hΨs : IsRescaledStream 1 f Ψ := by
    simpa only [one_mul] using hφ.const_mul_comp_smul 1 hc hl (mul_inv_cancel₀ hc0)
  have hfC : ContDiff ℝ 3 f := hω.comp (contDiff_const_smul c⁻¹)
  have hfs : HasCompactSupport f := hωs.comp_smul (inv_ne_zero hc0)
  obtain ⟨N, hNb, hNh⟩ := exists_norm_iteratedFDerivWithin_le_of_hasCompactSupport
    (k := 2) (f := f) (by exact_mod_cast hfC) hfs (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  obtain ⟨C, -, hC⟩ := exists_rescaledVelocity_higher (k := 2) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hV1 : ContDiffOn ℝ 3 (rescaledVelocity 1 Ψ) (H̄ ∩ ball 0 (1 / 2)) :=
    (hC (hfC.of_le (by norm_num)).contDiffOn hNb hNh hΨs).1
  -- the velocity at the scale `c` is the dilated velocity at the scale `1`
  have hrel : ∀ x, rescaledVelocity c φ x = c⁻¹ • rescaledVelocity 1 Ψ (c • x) := by
    intro x
    have h := rescaledVelocity_const_mul_comp_smul (a := c)
      (hφ.contDiff.differentiable (by norm_num)) 1 (inv_ne_zero hc0) (mul_inv_cancel₀ hc0) (c • x)
    rw [inv_smul_smul₀ hc0, show (1 : ℝ) / c⁻¹ = c by rw [one_div, inv_inv]] at h
    rw [h, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  set S := H̄ ∩ ball (0 : ℝ^2) (1 / (2 * c)) with hSdef
  have hmaps : MapsTo (fun x : ℝ^2 ↦ c • x) S (H̄ ∩ ball 0 (1 / 2)) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · simp only [mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg hc.le hx.1
    · have h2 := hx.2
      rw [mem_ball_zero_iff] at h2 ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      calc c * ‖x‖ < c * (1 / (2 * c)) := mul_lt_mul_of_pos_left h2 hc
        _ = 1 / 2 := by field_simp
  have hVc : ContDiffOn ℝ 3 (rescaledVelocity c φ) S := by
    have h := (hV1.comp (contDiff_const_smul c).contDiffOn hmaps).const_smul c⁻¹
    exact h.congr fun x _ ↦ hrel x
  refine ⟨hVc, ?_⟩
  have hu : UniqueDiffOn ℝ S :=
    uniqueDiffOn_closedUpper_inter_ball (by positivity : (0 : ℝ) < 1 / (2 * c))
  have hr : ∀ x ∈ S, radius c x ≠ 0 := by
    intro x hx
    have h2 := hx.2
    rw [mem_ball_zero_iff] at h2
    have hx1 : x 1 ≤ ‖x‖ := by
      have := PiLp.norm_apply_le (p := 2) x (1 : Fin 2)
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    have : c * x 1 < 1 / 2 := by
      calc c * x 1 ≤ c * ‖x‖ := mul_le_mul_of_nonneg_left hx1 hc.le
        _ < c * (1 / (2 * c)) := mul_lt_mul_of_pos_left h2 hc
        _ = 1 / 2 := by field_simp
    simp only [radius]
    linarith
  exact contDiffOn_succ_of_rescaledVelocity (m := 3) hu hr hφ.contDiff hVc

end Euler.BoundaryBlowup
