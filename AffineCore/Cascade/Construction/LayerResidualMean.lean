/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.SourcesOffTube

public import AffineCore.Cascade.Statement.Composition
public import AffineCore.Cascade.Statement.LevelOps
import AffineCore.Cascade.Construction.OwnedOmegaLinear
public import AffineCore.Cascade.Construction.LayerResidualSymmetry

/-!
# The residual on a linear background, and where it vanishes

`Etil D θ ψ = ∂_t Δψ + (D x + ∇⊥ψ) · ∇Δψ - ∂_0 θ` is the vorticity residual of a layer on the linear
background velocity `D x`. It vanishes where the layer vanishes nearby, so for a layer supported in
a ball it vanishes outside that ball (`Etil_layer_zero_far`). The hypothesis `H6` provides what
`ownedOmega_child_58` needs of the background inside the core (`child_inputs_of_H6`). Integrals
ignore the sphere `|x| = R`.
-/

public section

noncomputable section
open Real Set Filter Topology InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff

namespace AffineCore.Construction.Cascade.LayerResidualMean

open BoussinesqBlowup AffineCore.Construction.Cascade.OwnedOmegaLinear

/-- The vorticity residual `∂_t Δψ + (D(t) x + ∇⊥ψ) · ∇Δψ - ∂_0 θ` of a layer on a linear
background. -/
@[expose] def Etil (Dm : ℝ → Mat2) (θ ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  pdt (fun τ y ↦ Δ (ψ τ) y) t x
    + advect (fun y ↦ Dm t y + perpGrad (ψ t) y) (fun y ↦ Δ (ψ t) y) x - pd 0 (θ t) x

/-- `Etil` vanishes at `(t, x)` when the layer vanishes near `(t, x)`. -/
private theorem Etil_eq_zero_of_local {Dm : ℝ → Mat2} {θ ψ : ℝ → R2 → ℝ} {t : ℝ} {x : R2}
    (hθ : ∀ᶠ q in 𝓝 ((t, x) : ℝ × R2), θ q.1 q.2 = 0)
    (hψ : ∀ᶠ q in 𝓝 ((t, x) : ℝ × R2), ψ q.1 q.2 = 0) : Etil Dm θ ψ t x = 0 := by
  have hΔ : ∀ᶠ q in 𝓝 ((t, x) : ℝ × R2), Δ (ψ q.1) q.2 = 0 := by
    filter_upwards [hψ.eventually_nhds] with q hq
    have hsec : (ψ q.1) =ᶠ[𝓝 q.2] fun _ ↦ (0 : ℝ) := by
      have : ∀ᶠ y in 𝓝 q.2, ψ q.1 y = 0 := by
        have hc : Continuous fun y : R2 ↦ ((q.1, y) : ℝ × R2) := by fun_prop
        exact hc.continuousAt.eventually (by simpa using hq)
      exact this
    rw [(laplacian_congr_nhds hsec).self_of_nhds]
    simp
  have hθx : (θ t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    have hc : Continuous fun y : R2 ↦ ((t, y) : ℝ × R2) := by fun_prop
    exact hc.continuousAt.eventually (by simpa using hθ)
  have hΔx : (fun y ↦ Δ (ψ t) y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    have hc : Continuous fun y : R2 ↦ ((t, y) : ℝ × R2) := by fun_prop
    exact hc.continuousAt.eventually (by simpa using hΔ)
  have hΔt : (fun τ ↦ Δ (ψ τ) x) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    have hc : Continuous fun τ : ℝ ↦ ((τ, x) : ℝ × R2) := by fun_prop
    exact hc.continuousAt.eventually (by simpa using hΔ)
  have e1 : pdt (fun τ y ↦ Δ (ψ τ) y) t x = 0 := by
    rw [pdt_congr_58 (f := fun τ y ↦ Δ (ψ τ) y) (g := fun _ _ ↦ (0 : ℝ)) hΔt]
    simp [pdt]
  have e2 : ∀ i, pd i (fun y ↦ Δ (ψ t) y) x = 0 := fun i ↦ by
    rw [pd_congr_nhds hΔx]; simp [pd]
  have e3 : pd 0 (θ t) x = 0 := by rw [pd_congr_nhds hθx]; simp [pd]
  simp [Etil, advect, e1, e2, e3]

/-- Two functions that agree off a sphere agree almost everywhere. -/
private theorem ae_eq_of_eq_off_sphere {f g : R2 → ℝ} {R : ℝ} (h : ∀ x : R2, ‖x‖ ≠ R → f x = g x) :
    f =ᵐ[volume] g := by
  have h0 : volume (Metric.sphere (0 : R2) R) = 0 := Measure.addHaar_sphere volume 0 R
  have hsub : {x : R2 | f x ≠ g x} ⊆ Metric.sphere (0 : R2) R := by
    intro x hx
    by_contra hs
    exact hx (h x (by simpa [Metric.mem_sphere, dist_zero_right] using hs))
  exact measure_mono_null hsub h0

/-- Two functions that agree off a sphere are integrable together and have the same integral. -/
theorem integral_eq_of_eq_off_sphere {f g : R2 → ℝ} {R : ℝ} (h : ∀ x : R2, ‖x‖ ≠ R → f x = g x) :
    (Integrable f ↔ Integrable g) ∧ ∫ x, f x = ∫ x, g x :=
  ⟨integrable_congr (ae_eq_of_eq_off_sphere h), integral_congr_ae (ae_eq_of_eq_off_sphere h)⟩

open AffineCore.Cascade in
open AffineCore.CascadeClasses (OffTube) in
/-- The layer temperature and stream function vanish at points with `|Minv x| > ℓ` when all levels
vanish for `|a| > ℓ`. -/
private theorem layerFields_zero_of_vanOut {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {L : LayerCoeffs} {Y : ℕ → LevelPair} {ℓ : ℝ}
    (hV : ∀ n, n ≤ J k m → OffTube ℓ (lvV Y n)) (hW : ∀ n, n ≤ J k m → OffTube ℓ (lvW Y n))
    {τ : ℝ} {y : R2} (hy : ℓ < ‖S.Minv m τ y‖) :
    layerTheta P N1 k S m Y τ y = 0 ∧ layerPsi P N1 k S m L Y τ y = 0 := by
  have h1 : OffTube ℓ (Fields.sumUpTo (J k m) (lvV Y)) :=
    CascadeClasses.OffTube.fsum (Finset.range (J k m + 1)) (fun j hj ↦ hV j (by
      have := Finset.mem_range.1 hj; omega))
  have h2 : OffTube ℓ (Fields.sumUpTo (J k m) (PsiLv L Y)) :=
    CascadeClasses.OffTube.fsum (Finset.range (J k m + 1)) (fun j hj ↦
      SourcesOffTube.OffTube.Psi L (hW j (by
      have := Finset.mem_range.1 hj; omega)))
  exact ⟨h1 _ hy, h2 _ hy⟩

open AffineCore.Cascade in
open AffineCore.CascadeClasses (OffTube) in
/-- On the window, `Etil` of the layer vanishes for `|x| > R` when the tube lies in the ball of
radius `R` and all levels vanish for `|a| > ℓ`. -/
theorem Etil_layer_zero_far {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {L : LayerCoeffs} {Y : ℕ → LevelPair} {ℓ R : ℝ}
    (hV : ∀ n, n ≤ J k m → OffTube ℓ (lvV Y n)) (hW : ∀ n, n ≤ J k m → OffTube ℓ (lvW Y n))
    (htube : ∀ τ ∈ S.Iwin m, TwoScale.tube (S.Minv m τ) ℓ ⊆ Metric.closedBall (0 : R2) R)
    {t : ℝ} (ht : t ∈ Ioo (S.tIn m) S.Tstar) {x : R2} (hx : R < ‖x‖) :
    Etil (S.Dbelow P N1 k m) (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x = 0 := by
  have hU : IsOpen {q : ℝ × R2 | q.1 ∈ Ioo (S.tIn m) S.Tstar ∧ R < ‖q.2‖} :=
    (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))
  have hmem : ((t, x) : ℝ × R2) ∈ {q : ℝ × R2 | q.1 ∈ Ioo (S.tIn m) S.Tstar ∧ R < ‖q.2‖} := ⟨ht, hx⟩
  have hfar : ∀ q ∈ {q : ℝ × R2 | q.1 ∈ Ioo (S.tIn m) S.Tstar ∧ R < ‖q.2‖},
      ℓ < ‖S.Minv m q.1 q.2‖ := by
    intro q ⟨hq1, hq2⟩
    by_contra hle
    have hin : q.2 ∈ TwoScale.tube (S.Minv m q.1) ℓ := by
      simpa [TwoScale.tube] using not_lt.1 hle
    have := htube q.1 ⟨hq1.1.le, hq1.2⟩ hin
    have : ‖q.2‖ ≤ R := by simpa using this
    linarith
  refine Etil_eq_zero_of_local ?_ ?_
  · exact Filter.eventually_of_mem (hU.mem_nhds hmem)
      (fun q hq ↦ (layerFields_zero_of_vanOut (P := P) (N1 := N1) (L := L) hV hW (hfar q hq)).1)
  · exact Filter.eventually_of_mem (hU.mem_nhds hmem)
      (fun q hq ↦ (layerFields_zero_of_vanOut (P := P) (N1 := N1) hV hW (hfar q hq)).2)

open AffineCore.Cascade in
/-- Inside the core, the affine background of `H6` is differentiable, `C²` near `(t, x)`, has
velocity `Dbelow x` and locally constant vorticity, as `ownedOmega_child_58` requires. -/
theorem child_inputs_of_H6 {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ} (haff : CascadeHypH6Affine P N1 k S m K Θb Ψb) {t : ℝ}
    (ht : t ∈ Ioo (S.tIn m) S.Tstar) {x : R2} (hx : ‖x‖ < K * ell P N1 m)
    (hc : DifferentiableAt ℝ
      (fun τ ↦ 2 * S.psidot τ + ∑ j ∈ Finset.Ico 1 m, S.ramp P N1 k j τ * S.Omega j τ) t) :
    DifferentiableAt ℝ (Θb t) x ∧ (∀ᶠ τ in 𝓝 t, ContDiffAt ℝ 2 (Ψb τ) x) ∧
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (Ψb t) y) ∧ perpGrad (Ψb t) x = S.Dbelow P N1 k m t x ∧
      (∀ᶠ y in 𝓝 x, Δ (Ψb t) y = Δ (Ψb t) x) ∧ DifferentiableAt ℝ (fun τ ↦ Δ (Ψb τ) x) t := by
  have ht' : t ∈ S.Iwin m := ⟨ht.1.le, ht.2⟩
  have hxc : x ∈ Metric.closedBall (0 : R2) (K * ell P N1 m) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.le
  have hxb : Metric.ball (0 : R2) (K * ell P N1 m) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  obtain ⟨O, hO, hsub, hΨ3, hΘd, hid⟩ := haff t ht'
  have hOx : O ∈ 𝓝 x := hO.mem_nhds (hsub hxc)
  have hnear : Ioo (S.tIn m) S.Tstar ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  refine ⟨hΘd.differentiableAt hOx, ?_, ?_, (hid x hxc).2.1, ?_, ?_⟩
  · filter_upwards [hnear] with τ hτ
    obtain ⟨O', hO', hsub', hΨ3', -, -⟩ := haff τ ⟨hτ.1.le, hτ.2⟩
    exact (hΨ3'.contDiffAt (hO'.mem_nhds (hsub' hxc))).of_le (by norm_num)
  · filter_upwards [hOx] with y hy
    exact (hΨ3.contDiffAt (hO.mem_nhds hy)).of_le (by norm_num)
  · filter_upwards [hxb] with y hy
    rw [(hid y (Metric.ball_subset_closedBall hy)).2.2, (hid x hxc).2.2]
  · refine (hc.congr_of_eventuallyEq ?_)
    filter_upwards [hnear] with τ hτ
    obtain ⟨-, -, -, -, -, hid'⟩ := haff τ ⟨hτ.1.le, hτ.2⟩
    exact (hid' x hxc).2.2

end AffineCore.Construction.Cascade.LayerResidualMean
