import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.StoppedPoisson
import Upstream.PDEAtlas.Analysis.Approximation.NodalTensor

/-!
# The first cell and the exterior of an evolved Poisson error

## Motivation
What do the stored vorticity and stream grids imply about the corrected physical error?

## The idea
Construct the two raw fields from their own tensor levels. On the first cell the Laplacian
sees a single smooth branch. Outside both grids it sees zero once both correctors vanish.

## Main results
* `withNodalEvolution` (construction): compute the two raw fields before either correction.
* `exists_smooth_modeErrorRemainder_firstCell` (family): a smooth first-cell representative.
* `modeErrorRemainder_zero_of_nodal_exterior` (family): the error vanishes on the open exterior.

## Relations
Uses `Reconstruction.eval_eq_piece`, `Reconstruction.eval_eq_zero` and
`modeError_eq_first_before_stop` for Part II (3.41)–(3.42) and Appendix C.1.

## What stays open
The input grids have not been instantiated. No arbitrary field in `FiniteRankData` is thereby
identified with a spline, nor is an inequality of Part II, Lemma 2.3 discharged.
-/

open CAS.Numerics.TensorSpline Filter PDE Set Topology
open scoped ContDiff

namespace Boussinesq.BoundaryBlowup.FiniteRankData

variable (base : FiniteRankData) (vorticity stream : base.Mode → Reconstruction ℝ)

/-- Use the stored grids for the computed vorticity and numerical stream. The other two
state components, exact stream, amplitudes and stopping data are inherited, not certified. -/
noncomputable def withNodalEvolution : FiniteRankData where
  __ := base
  computedRaw m t := { base.computedRaw m t with
    omega := fun x ↦ (vorticity m).eval t (x 0) (x 1) }
  computedNumericalStream m t x := (stream m).eval t (x 0) (x 1)

private theorem corrected_germ {D : FiniteRankData} {m : D.Mode} {t : ℝ}
    (ht : t < D.stoppingTime m) {x : ℝ^2} {W Q : ℝ^2 → ℝ}
    (hW : (D.computedRaw m t).omega x = W x) (hQ : D.computedNumericalStream m t =ᶠ[𝓝 x] Q)
    (hs : ContDiffAt ℝ 2 Q x) : D.modeErrorRemainder m t x = W x + laplacian Q x -
      (xDerivAtOrigin (D.computedRaw m t).omega +
        xDerivAtOrigin (laplacian (D.computedNumericalStream m t))) * laplacian streamCorrector x -
      mixedDerivAtOrigin (D.modeError m t) * laplacian modeErrorCorrector x := by
  rw [modeErrorRemainder, D.modeError_eq_first_before_stop m ht x
    (hs.congr_of_eventuallyEq hQ), hW, EuclideanLaplacian.laplacian_congr_nhds hQ]

local notation "𝒟" => base.withNodalEvolution vorticity stream

/-- On the first open square the corrected error agrees with a smooth function. Only the
individual cell representatives are extended; the joined numerical stream need not be smooth
across its knots. Both subtracted coefficients remain the physical jets. -/
theorem exists_smooth_modeErrorRemainder_firstCell (m : base.Mode) {t r : ℝ}
    (ht : t < base.stoppingTime m) (hr : 0 < r)
    (hω : (vorticity m).Separated 0 r 0 r) (hφ : (stream m).Separated 0 r 0 r)
    (hw : ∀ i, ContDiff ℝ ∞ ((vorticity m).weight i))
    (hp : ∀ i, ContDiff ℝ ∞ ((stream m).weight i)) :
    ∃ F : ℝ^2 → ℝ, ContDiff ℝ ∞ F ∧ EqOn ((𝒟).modeErrorRemainder m t) F
      {x | x 0 ∈ Ioo 0 r ∧ x 1 ∈ Ioo 0 r} := by
  let branch := fun (data : Reconstruction ℝ) (x : ℝ^2) ↦ data.piece 0 r 0 r t (x 0) (x 1)
  have smooth (data : Reconstruction ℝ) (h : ∀ i, ContDiff ℝ ∞ (data.weight i)) :
      ContDiff ℝ ∞ (branch data) := data.contDiff_piece h
        (horizontal := fun x : ℝ^2 ↦ x 0) (vertical := fun x : ℝ^2 ↦ x 1)
        (EuclideanSpace.proj 0 : ℝ^2 →L[ℝ] ℝ).contDiff
        (EuclideanSpace.proj 1 : ℝ^2 →L[ℝ] ℝ).contDiff 0 r 0 r t
  have eqBranch (data : Reconstruction ℝ) (h : data.Separated 0 r 0 r)
      (hwt : ∀ i, ContDiff ℝ ∞ (data.weight i)) (x : ℝ^2)
      (hx : x 0 ∈ Ioo 0 r ∧ x 1 ∈ Ioo 0 r) : data.eval t (x 0) (x 1) = branch data x :=
    data.eval_eq_piece (fun i ↦ (hwt i).of_le (by simp)) h hr hr
      (Ioo_subset_Icc_self hx.1) (Ioo_subset_Icc_self hx.2) t
  have hU : IsOpen {x : ℝ^2 | x 0 ∈ Ioo 0 r ∧ x 1 ∈ Ioo 0 r} :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj 0 : ℝ^2 →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1 : ℝ^2 →L[ℝ] ℝ).continuous)
  let c := xDerivAtOrigin ((𝒟).computedRaw m t).omega +
    xDerivAtOrigin (laplacian ((𝒟).computedNumericalStream m t))
  let d := mixedDerivAtOrigin ((𝒟).modeError m t)
  refine ⟨fun x ↦ branch (vorticity m) x + laplacian (branch (stream m)) x -
    c * laplacian streamCorrector x - d * laplacian modeErrorCorrector x, ?_, ?_⟩
  · exact (((smooth _ hw).add ((smooth _ hp).coordinate_laplacian (by simp))).sub
      (contDiff_const.mul (contDiff_streamCorrector.coordinate_laplacian (by simp)))).sub
      (contDiff_const.mul (contDiff_modeErrorCorrector.coordinate_laplacian (by simp)))
  intro x hx
  have hQ : (𝒟).computedNumericalStream m t =ᶠ[𝓝 x] branch (stream m) := by
    filter_upwards [hU.mem_nhds hx] with y hy using eqBranch _ hφ hp y hy
  exact corrected_germ (D := 𝒟) (m := m) ht (eqBranch _ hω hw x hx) hQ
    ((smooth _ hp).of_le (by simp)).contDiffAt

/-- Both jet correctors use the same cutoff, zero beyond either outer coordinate. -/
theorem modeErrorCutoff_eq_zero_of_exterior {Y : ℝ} (hc : (modeErrorCutoffScale 1 : ℝ) ≤ Y)
    {y : ℝ^2} (hy : Y < y 0 ∨ Y < y 1) : modeErrorCutoff y = 0 := by
  rcases hy with hy | hy
  · simp [modeErrorCutoff, nearCutoff_eq_zero modeErrorCutoffScale_one_pos
      (hc.trans (hy.le.trans (le_abs_self _)))]
  · simp [modeErrorCutoff, nearCutoff_eq_zero modeErrorCutoffScale_one_pos
      (hc.trans (hy.le.trans (le_abs_self _)))]

/-- Beyond either outer knot bound the corrected error is zero, provided the same outer
square contains the cutoff of both jet correctors. The stream may use the larger grid. -/
theorem modeErrorRemainder_zero_of_nodal_exterior (m : base.Mode) {t : ℝ}
    (ht : t < base.stoppingTime m)
    {Y : ℚ} (hω : (vorticity m).VanishesOutside Y Y) (hφ : (stream m).VanishesOutside Y Y)
    (hcut : modeErrorCutoffScale 1 ≤ Y) {x : ℝ^2} (hx : (Y : ℝ) < x 0 ∨ (Y : ℝ) < x 1) :
    (𝒟).modeErrorRemainder m t x = 0 := by
  let U := {y : ℝ^2 | (Y : ℝ) < y 0 ∨ (Y : ℝ) < y 1}
  have hU : IsOpen U := (isOpen_lt (g := fun y : ℝ^2 ↦ y 0) (f := fun _ ↦ (Y : ℝ))
    continuous_const (EuclideanSpace.proj 0 : ℝ^2 →L[ℝ] ℝ).continuous).union
    (isOpen_lt (g := fun y : ℝ^2 ↦ y 1) (f := fun _ ↦ (Y : ℝ))
      continuous_const (EuclideanSpace.proj 1 : ℝ^2 →L[ℝ] ℝ).continuous)
  have hz (data : Reconstruction ℝ) (h : data.VanishesOutside Y Y) (y : ℝ^2) (hy : y ∈ U) :
      data.eval t (y 0) (y 1) = 0 := h t _ _ (hy.imp le_of_lt le_of_lt)
  have hχ : modeErrorCutoff =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hc : (modeErrorCutoffScale 1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hcut
    exact modeErrorCutoff_eq_zero_of_exterior hc hy
  have hΔ (f : ℝ^2 → ℝ) (h : f =ᶠ[𝓝 x] fun _ ↦ 0) : laplacian f x = 0 :=
    (EuclideanLaplacian.laplacian_congr_nhds h).trans (laplacian_const _ _)
  have h₁ : laplacian streamCorrector x = 0 := hΔ _ (by
    filter_upwards [hχ] with y hy; simp [streamCorrector, hy])
  have h₂ : laplacian modeErrorCorrector x = 0 := hΔ _ (by
    filter_upwards [hχ] with y hy; simp [modeErrorCorrector, hy])
  have hQ : (𝒟).computedNumericalStream m t =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy using hz _ hφ y hy
  simpa [laplacian_const, h₁, h₂] using corrected_germ (D := 𝒟) (W := fun _ ↦ 0) ht
    (hz _ hω x hx) hQ contDiffAt_const

end Boussinesq.BoundaryBlowup.FiniteRankData
