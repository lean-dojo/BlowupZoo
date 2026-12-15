import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.CutoffShell
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.KernelSourceDerivative
import Upstream.PDEAtlas.EnergyMethods.Dirichlet.CutoffCommutator
import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoffBounds

/-!
# The physical velocity shell as an integral of the stream

## Motivation
Can the localized velocity error be estimated without any decay assumption on stream derivatives?

## The idea
Use a compact stream representative outside the shell and a kernel representative cut off
near its poles. Apply the box commutator, then use agreement on a neighborhood of the shell
to replace both representatives by the physical quantities.

## Main results
* `IsHalfPlaneStream.exists_compact_box_stream` (all streams): a zero-trace representative.
* `IsHalfPlaneStream.velocityShell_eq_integral_stream` (all streams; either velocity component).

## Relations
Uses `Energy.integral_cutoff_laplacian_commutator_box` and `exists_smooth_shell_kernel`
to rewrite the shell integrand in `IsHalfPlaneStream.tendsto_cutoffShell`.

## What stays open
The finite-shell identity is not a limiting estimate or a bound for a differentiated velocity.
-/

noncomputable section

open PDE PDE.Common MeasureTheory Filter Topology Set GreenFunction
open SobolevSpace SobolevSpace.Approximation PotentialTheory.Planar

namespace Boussinesq.BoundaryBlowup

/-- The compact stream can be chosen to vanish on every face of the integration square.
Oddness gives the vertical trace; the Dirichlet condition gives the horizontal trace. -/
theorem IsHalfPlaneStream.exists_compact_box_stream {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) {S L : ℝ} (hS : 0 < S) (hL : 2 * S ≤ L) :
    ∃ u : ℝ^2 → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
      EqOn u (radialCutoff S * ψ) {y | 0 ≤ y 1} ∧
      Energy.VanishesOnBoxFaces (m := 1) 0 (WithLp.toLp 2 fun _ ↦ L) u := by
  have hr : ContDiffOn ℝ 2 (radialCutoff S * ψ) {y | 0 ≤ y 1} :=
    ((radialCutoff_contDiff S).of_le (by simp)).contDiffOn.mul hψ.contDiffOn
  obtain ⟨u, hu, hc, he⟩ := PDE.Analysis.exists_contDiff_compact_extension_halfSpace
    (1 : Fin 2) 2 hr (radialCutoff_hasCompactSupport hS).mul_right
  refine ⟨u, hu, hc, he, fun i z hz ↦ ?_⟩
  let v (s : ℝ) : ℝ^2 := WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) s z)
  have same (s : ℝ) : v s i = s := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i s z
  have upper (s : ℝ) (hs : 0 ≤ s) : 0 ≤ v s 1 := by
    by_cases hi : (1 : Fin 2) = i
    · simpa only [hi, same] using hs
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
      change 0 ≤ i.insertNth (α := fun _ ↦ ℝ) s z 1
      rw [← hj, Fin.insertNth_apply_succAbove]; exact hz.1 j
  have hb : 0 ≤ L := by linarith
  constructor
  · change u (v L) = 0
    rw [he (upper _ hb), Pi.mul_apply, radialCutoff_eq_zero_of_le_norm hS, zero_mul]
    have hbnd := EuclideanSpace.abs_apply_le_norm (v L) i
    rw [same] at hbnd; exact hL.trans ((le_abs_self L).trans hbnd)
  · change u (v 0) = 0
    rw [he (upper _ le_rfl), Pi.mul_apply]; apply mul_eq_zero_of_right
    fin_cases i
    · have ho := hψ.odd (v 0) (upper _ le_rfl)
      rw [(coordinateReflection_eq_self_iff 0 _).2 (same 0)] at ho; linarith
    · have hy : v 0 = horizontalBoundaryPoint (v 0 0) := by
        ext j; fin_cases j
        · rfl
        · exact same 0
      exact (congrArg ψ hy).trans (hψ.boundary _)

private theorem IsHalfPlaneStream.cutoffShell_eq_integral_stream {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) {R : ℝ} (hR : 0 < R) {G : ℝ^2 → ℝ}
    (hkernel : ∃ K : ℝ^2 → ℝ, ContDiff ℝ 1 K ∧
      ∀ y ∈ quadrant, 2 * (R / 3) ≤ ‖y‖ → K y = G y) :
    ∫ y in quadrant, (-laplacian (radialCutoff R * ψ) y - radialCutoff R y * ω y) * G y =
    ∫ y in quadrant, ψ y * (G y * laplacian (radialCutoff R) y +
      2 * ∑ i, ∂[i] G y * ∂[i] (radialCutoff R) y) := by
  let χ : ℝ^2 → ℝ := radialCutoff R
  let err (v : ℝ^2 → ℝ) (y : ℝ^2) := χ y * laplacian v y - laplacian (χ * v) y
  let transfer (v k : ℝ^2 → ℝ) (y : ℝ^2) := v y * (k y * laplacian χ y +
    2 * ∑ i, ∂[i] k y * ∂[i] χ y)
  let Q := (fun y : ℝ^2 ↦ y.ofLp) ⁻¹' Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 7 * R)
  obtain ⟨u, hu, _, he, hface⟩ := hψ.exists_compact_box_stream (S := 3 * R) (L := 7 * R)
    (by positivity) (by linarith)
  obtain ⟨K, hK, hKe⟩ := hkernel
  have off {y : ℝ^2} (hout : ‖y‖ < R ∨ 2 * R < ‖y‖) :
      ∀ v : ℝ^2 → ℝ, err v y = 0 := by
    intro v
    rcases hout with hin | hout
    · have hh : χ =ᶠ[𝓝 y] (1 : ℝ^2 → ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hin] with z hz
        exact radialCutoff_eq_one hR hz.le
      have hv := hh.mul (Filter.EventuallyEq.rfl (f := v))
      simp only [one_mul] at hv
      simp [err, hh.eq_of_nhds, EuclideanLaplacian.laplacian_congr_nhds hv]
    · have hh : χ =ᶠ[𝓝 y] (0 : ℝ^2 → ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hout] with z hz
        exact radialCutoff_eq_zero_of_le_norm hR hz.le
      have hv := hh.mul (Filter.EventuallyEq.rfl (f := v))
      simp only [zero_mul] at hv
      dsimp only [err]; rw [hh.eq_of_nhds, EuclideanLaplacian.laplacian_congr_nhds hv]
      change 0 * laplacian v y - laplacian (fun _ ↦ (0 : ℝ)) y = 0
      rw [laplacian_const, zero_mul, sub_zero]
  have off' {y : ℝ^2} (hout : ‖y‖ < R ∨ 2 * R < ‖y‖) (v k : ℝ^2 → ℝ) :
      transfer v k y = 0 := by
    simp [transfer, χ, laplacian_radialCutoff_eq_zero hR hout,
      fun i ↦ partialDeriv_radialCutoff_eq_zero i hR hout]
  have germs {y : ℝ^2} (hy : y ∈ quadrant) (h₁ : R ≤ ‖y‖) (h₂ : ‖y‖ ≤ 2 * R) :
      u =ᶠ[𝓝 y] ψ ∧ K =ᶠ[𝓝 y] G := by
    constructor
    · filter_upwards [isOpen_quadrant.mem_nhds hy,
        (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖y‖ < 3 * R by linarith)]
        with z hz hd
      have hc : radialCutoff (3 * R) z = 1 := radialCutoff_eq_one (by positivity) hd.le
      exact (he hz.2.le).trans (by rw [Pi.mul_apply, hc, one_mul])
    · filter_upwards [isOpen_quadrant.mem_nhds hy,
        (isOpen_lt continuous_const continuous_norm).mem_nhds (show 2 * (R / 3) < ‖y‖ by linarith)]
        with z hz hd using hKe z hz hd.le
  calc _ = ∫ y in quadrant, err ψ y * G y := by
              apply setIntegral_congr_fun isOpen_quadrant.measurableSet
              intro y hy; dsimp only [err, χ]; rw [← hψ.poisson y hy.2]; ring
    _ = ∫ y in Q, err u y * K y := by
      apply GreenFunction.setIntegral_quadrant_eq_closedBox
        (F := fun y ↦ err ψ y * G y) (G := fun y ↦ err u y * K y)
        (A := 2 * R) (L := 7 * R) (by linarith)
        (fun y _ h ↦ by rw [off (.inr h) ψ, zero_mul])
        (fun y _ h ↦ by rw [off (.inr h) u, zero_mul])
      intro y hy hd
      by_cases hi : ‖y‖ < R
      · rw [off (.inl hi) ψ, off (.inl hi) u, zero_mul, zero_mul]
      obtain ⟨hs, hk⟩ := germs hy (le_of_not_gt hi) hd
      dsimp only [err]; rw [EuclideanLaplacian.laplacian_congr_nhds hs,
        EuclideanLaplacian.laplacian_congr_nhds ((Filter.EventuallyEq.rfl (f := χ)).mul hs),
        hk.eq_of_nhds]
    _ = ∫ y in Q, transfer u K y := Energy.integral_cutoff_laplacian_commutator_box
      (a := 0) (b := WithLp.toLp 2 fun _ : Fin 2 ↦ 7 * R) (χ := χ)
      (fun _ ↦ by change 0 ≤ 7 * R; positivity) hu
      ((radialCutoff_contDiff R).of_le (by simp)) hK hface
    _ = _ := by
      symm
      apply GreenFunction.setIntegral_quadrant_eq_closedBox (F := transfer ψ G) (G := transfer u K)
        (A := 2 * R) (L := 7 * R) (by linarith)
        (fun y _ h ↦ off' (.inr h) ψ G) (fun y _ h ↦ off' (.inr h) u K)
      intro y hy hd
      by_cases hi : ‖y‖ < R
      · rw [off' (.inl hi), off' (.inl hi)]
      obtain ⟨hs, hk⟩ := germs hy (le_of_not_gt hi) hd
      simp only [transfer, hs.eq_of_nhds, hk.eq_of_nhds, fun i ↦ partialDeriv_congr_nhds i hk]

/-- On a shell separated from the evaluation point, integration by parts moves both
cutoff derivatives off the actual stream. No finite-energy or vorticity decay is required. -/
theorem IsHalfPlaneStream.velocityShell_eq_integral_stream {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) {x : ℝ^2} {R : ℝ} (hR : 3 * ‖x‖ < R)
    {f : VelocityComponent} (hf : f = .u ∨ f = .v) :
    ∫ y in quadrant, (-laplacian (radialCutoff R * ψ) y - radialCutoff R y * ω y) *
      originCorrectedKernel f x y =
    ∫ y in quadrant, ψ y * (originCorrectedKernel f x y * laplacian (radialCutoff R) y +
      2 * ∑ i, ∂[i] (originCorrectedKernel f x) y * ∂[i] (radialCutoff R) y) :=
  hψ.cutoffShell_eq_integral_stream (by linarith [norm_nonneg x])
    (exists_smooth_shell_kernel hf (show ‖x‖ < R / 3 by linarith))

end Boussinesq.BoundaryBlowup
