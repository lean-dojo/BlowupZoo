/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.HalfSpaceReflection
public import EulerBlowup.Boundary.StreamExistence
public import PDE.Fluid.Euler.Axisymmetric.StreamRegularityApprox

/-!
# The stream function of the cell for vorticities of finite regularity

## Motivation

Does a vorticity near the wall of the cylinder with finitely many derivatives have a stream
function of the cell, so that the velocity of the Euler system near the wall is defined before
any smoothness is known? This module answers yes for vorticities of class `C⁶` (step 1 of the
Euler outline, the local theory near the wall; question `bb-euler`).

## The idea

Let `n ≥ 2` and `ω` be of class `C^{3n}` within the closed upper half-plane, odd in `x` there,
and vanishing there outside the disk `|x| < 1/(2 C_l)`. Its weighted reflection `ω̃` of order `3n`
across the wall (`PDE.Analysis.contDiff_weightedReflectionFun`) is a global `C^{3n}` function, odd
in `x`, vanishing where `|x| ≥ 1/(2 C_l)` or `|y| ≥ 1/(2 C_l)`. The cell profile of `ω̃` is then a
compactly supported `C^{3n}` function of `(s, z)`, odd in `z` and vanishing for `|z| > 1/2`. The
physical stream function of its `2`-periodic extension
(`Euler.Cylinder.exists_isStreamFunction_of_contDiff`) is of class `Cⁿ` on the meridian plane, odd
in `r` and in `z`, and rescaled it is a rescaled stream function of `ω`. The case `n = 2` gives
the stream functions of `C⁶` vorticities.

At the scale one, `cellStream ω` is a rescaled stream function of `ω`, chosen when one exists.
The elliptic problem of `IsRescaledStream` is linear in the pair `(ω, φ)`: differences, sums,
constant multiples and finite sums of rescaled stream functions are rescaled stream functions of
the same combinations of the vorticities.

## Main results

* `exists_physicalStream_of_contDiffOn`: for **all** `C_l > 0`, `n ≥ 2` and vorticities of class
  `C^{3n}` as above there is a physical stream function `φ̃` of class `Cⁿ`, odd in `r` and in
  `z`, whose rescaling `C_l⁻² φ̃(1 - C_l y, C_l x)` is a rescaled stream function of `ω`.
* `exists_isRescaledStream_of_contDiffOn`: a rescaled stream function exists for **all** such
  vorticities of class `C⁶`. It is the case `n = 2`.
* `cellStream`: the stream function of the cell at the scale one (a definition by choice; it is
  zero when no rescaled stream function exists).
* `isRescaledStream_cellStream_of_exists`, `isRescaledStream_cellStream`: `cellStream ω` is a
  rescaled stream function of `ω` when one exists, hence for **all** `ω` of class `C⁶` within the
  closed upper half-plane, odd in `x` and vanishing outside the disk `|x| < 1/2`.
* `IsRescaledStream.sub`, `IsRescaledStream.add`, `IsRescaledStream.const_smul`,
  `IsRescaledStream.zero`, `IsRescaledStream.sum`: linearity, for **all** scales, vorticities and
  stream functions.

## Relations

The existence uses the stream function of the cylinder of the library and, from
`StreamExistence.lean`, the cell profile `cellProfile` with `cellProfile_eval` and the passage
`isRescaledStream_of_isStreamFunction` from physical to rescaled stream functions. Two rescaled
stream functions of the same vorticity agree on the closed cell (`IsRescaledStream.eqOn`, same
file), and `|φ| ≤ B / (4 C_l²)` there when `|ω| ≤ B` (`IsRescaledStream.abs_le`,
`NearWallVelocityBound.lean`).

`CellStreamLower.lean` lowers the regularity from `C⁶` to `C²`, starting from
`exists_isRescaledStream_of_contDiffOn` and subtracting with `IsRescaledStream.sub`;
`CellStreamLowerHolder.lean` reaches Hölder vorticities through
`isRescaledStream_cellStream_of_exists`. `PhysicalStream.lean` applies
`exists_physicalStream_of_contDiffOn` to the slices of a solution. The velocity law of the wall
(`WallLaw.lean`, `WallLawDerivative.lean`) and the solution of the local theory
(`WellPosednessSolution.lean`) are built on `cellStream`. The linearity is used in the bootstrap
(`Stability/Rate.lean`, `Stability/ScaleContinuity.lean`, `Stability/SplitConstruction.lean`).

## What stays open

The count of derivatives is not sharp: a vorticity of class `C^{3n}` gives a stream function of
class `Cⁿ`. Vorticities below `C⁶` are not treated in this module. Nothing is claimed about
`cellStream ω` when `ω` has no rescaled stream function at the scale one.
-/

@[expose] public section

open PDE (laplacian partialDeriv)

open PDE (laplacian_add laplacian_const laplacian_const_smul laplacian_sub partialDeriv_const_smul)

open PDE (partialDeriv_add partialDeriv_const partialDeriv_sub)

namespace Euler.BoundaryBlowup

open Set Euler.Cylinder Boussinesq.BoundaryBlowup SobolevSpace.GraphSpace.HigherOrderReflection
open PDE.Common (coordinateReflection coordinateReflection_apply_same
  coordinateReflection_apply_of_ne pointPairEquiv)
open AxisymmetricFlow (squaredRadiusMap)

set_option linter.missingDocs true

noncomputable section

/-- The cell profile of a `C^n` vorticity is `C^n`. -/
theorem contDiff_cellProfile_of_contDiff {n : ℕ} (scale : ℝ) {ω : ℝ^2 → ℝ}
    (hω : ContDiff ℝ n ω) : ContDiff ℝ n (cellProfile scale ω) := by
  have hn : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  have hζ : ContDiff ℝ n axialCellCutoff :=
    (contDiff_modeStep.comp (contDiff_const.add
      ((contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const)).div_const _))).of_le hn
  have hη : ContDiff ℝ n axisCutoff :=
    (contDiff_const.sub (contDiff_modeStep.comp (contDiff_const.mul contDiff_id))).of_le hn
  have hvec : ∀ u v : ℝ, (WithLp.toLp 2 ![u, v] : ℝ^2) =
      u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + v • EuclideanSpace.single (1 : Fin 2) 1 := by
    intro u v
    ext i
    fin_cases i <;> simp
  refine (hζ.comp contDiff_snd).mul ?_
  rw [contDiff_iff_contDiffAt]
  rintro ⟨s₀, z₀⟩
  by_cases hs : 0 < s₀
  · have hsqrt : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ Real.sqrt q.1) (s₀, z₀) :=
      (Real.contDiffAt_sqrt hs.ne').comp _ contDiff_fst.contDiffAt
    have hpt : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦
        (WithLp.toLp 2 ![q.2 / scale, (1 - Real.sqrt q.1) / scale] : ℝ^2)) (s₀, z₀) := by
      simp only [hvec]
      exact ((contDiff_snd.div_const _).contDiffAt.smul contDiffAt_const).add
        (((contDiffAt_const.sub hsqrt).div_const _).smul contDiffAt_const)
    exact (hη.comp contDiff_fst).contDiffAt.mul (hω.contDiffAt.comp _ hpt)
  · rw [not_lt] at hs
    have hev : (fun q : ℝ × ℝ ↦ axisCutoff q.1 *
        ω (WithLp.toLp 2 ![q.2 / scale, (1 - Real.sqrt q.1) / scale])) =ᶠ[nhds (s₀, z₀)]
        fun _ ↦ 0 := by
      have hopen : Iio (1 / 16 : ℝ) ∈ nhds s₀ := Iio_mem_nhds (by linarith)
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hopen] with q hq
      simp only [Set.mem_preimage, Set.mem_Iio] at hq
      have : axisCutoff q.1 = 0 := by
        rw [axisCutoff, modeStep_of_le (by linarith), sub_self]
      rw [this, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- The weighted reflection across the wall of a function odd in `x` on the closed upper
half-plane is odd in `x` on the whole plane. -/
private theorem weightedReflectionFun_reflect {f : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd f) (k : ℕ)
    (x : ℝ^2) :
    weightedReflectionFun 1 k f (coordinateReflection 0 x) = -weightedReflectionFun 1 k f x := by
  have h1 : coordinateReflection (0 : Fin 2) x 1 = x 1 :=
    coordinateReflection_apply_of_ne 0 1 (by decide) x
  by_cases hx : x 1 < 0
  · rw [PDE.Analysis.weightedReflectionFun_of_neg 1 k f (by rwa [h1]),
      PDE.Analysis.weightedReflectionFun_of_neg 1 k f hx,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomm : normalDilation 1 (reflectionNode k j) (coordinateReflection 0 x) =
        coordinateReflection 0 (normalDilation 1 (reflectionNode k j) x) := by
      ext i
      fin_cases i <;>
        simp [coordinateReflection_apply_same]
    have hpos : 0 ≤ normalDilation 1 (reflectionNode k j) x 1 := by
      have : normalDilation 1 (reflectionNode k j) x 1 = reflectionNode k j * x 1 := by simp
      rw [this]
      exact mul_nonneg_of_nonpos_of_nonpos (reflectionNode_neg k j).le hx.le
    rw [hcomm, hodd _ hpos, mul_neg]
  · rw [not_lt] at hx
    rw [weightedReflectionFun_eq_of_nonneg 1 k f _ (by rwa [h1]),
      weightedReflectionFun_eq_of_nonneg 1 k f _ hx, hodd x hx]

/-- The weighted reflection across the wall of a function vanishing on the closed upper
half-plane outside the disk `|x| < R` vanishes where `|x| ≥ R` or `|y| ≥ R`. -/
private theorem weightedReflectionFun_eq_zero {f : ℝ^2 → ℝ} {R : ℝ}
    (hf : ∀ x : ℝ^2, 0 ≤ x 1 → R ≤ ‖x‖ → f x = 0) (k : ℕ) {y : ℝ^2}
    (hy : R ≤ |y 0| ∨ R ≤ |y 1|) : weightedReflectionFun 1 k f y = 0 := by
  have hn : ∀ (z : ℝ^2) (i : Fin 2), |z i| ≤ ‖z‖ := fun z i ↦ by
    simpa using PiLp.norm_apply_le z i
  by_cases h : y 1 < 0
  · rw [PDE.Analysis.weightedReflectionFun_of_neg 1 k f h]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    set z := normalDilation 1 (reflectionNode k j) y
    have hz0 : z 0 = y 0 := by simp [z]
    have hz1 : z 1 = reflectionNode k j * y 1 := by simp [z]
    have hnode : reflectionNode k j ≤ -1 := by
      have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [reflectionNode]
      linarith
    have hz1' : |y 1| ≤ z 1 := by
      rw [hz1, abs_of_neg h]
      nlinarith
    have hR : R ≤ ‖z‖ := by
      rcases hy with hy | hy
      · calc R ≤ |y 0| := hy
          _ = |z 0| := by rw [hz0]
          _ ≤ ‖z‖ := hn z 0
      · exact hy.trans (hz1'.trans ((le_abs_self _).trans (hn z 1)))
    rw [hf z (by linarith [abs_nonneg (y 1)]) hR, mul_zero]
  · rw [not_lt] at h
    rw [weightedReflectionFun_eq_of_nonneg 1 k f y h]
    exact hf y h (hy.elim (fun h0 ↦ h0.trans (hn y 0)) (fun h1 ↦ h1.trans (hn y 1)))

/-- **The physical stream function of the cell for vorticities of class `C^{3n}`.** For `C_l > 0`,
`n ≥ 2` and a rescaled vorticity `ω` of class `C^{3n}` within the closed upper half-plane, odd in
`x` there and vanishing there outside the disk `|x| < 1/(2 C_l)`, let `ω̃` be its weighted
reflection of order `3n` across the wall. The angular vorticity of the `2`-periodic cell profile of
`ω̃` has a physical stream function `φ̃` in the cylinder of class `Cⁿ` on the whole meridian plane,
odd in `r` and in `z`, and `C_l⁻² φ̃(1 - C_l y, C_l x)` is a rescaled stream function of `ω`.

It matters because the velocity near the wall needs a stream function before the vorticity is
known to be smooth, and the physical form carries the regularity that the lift to the cylinder
uses. Proof: the reflected vorticity is `C^{3n}` on the plane, its cell profile is compactly
supported and odd in `z`, and the stream function of the cylinder for that profile is rescaled. -/
theorem exists_physicalStream_of_contDiffOn {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n)
    {ω : ℝ^2 → ℝ} (hω : ContDiffOn ℝ (3 * n : ℕ) ω {x | 0 ≤ x 1}) (hodd : IsTangentiallyOdd ω)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / (2 * c) ≤ ‖x‖ → ω x = 0) :
    ∃ φ : ℝ^2 → ℝ, ContDiff ℝ n φ ∧ (∀ p, φ (coordinateReflection 0 p) = -φ p) ∧
      (∀ p, φ (axialReflection p) = -φ p) ∧
      IsStreamFunction 2 (meridianVorticity (periodizeZ two_pos
        (cellProfile c (weightedReflectionFun 1 (3 * n) ω)))) φ ∧
      IsRescaledStream c ω (fun x ↦ φ (physicalPoint c x) / c ^ 2) := by
  set w := weightedReflectionFun 1 (3 * n) ω with hwdef
  have hw : ContDiff ℝ (3 * n : ℕ) w :=
    PDE.Analysis.contDiff_weightedReflectionFun 1 (by omega) hω
  have hwodd : ∀ x, w (coordinateReflection 0 x) = -w x :=
    weightedReflectionFun_reflect hodd (3 * n)
  have hw0 : ∀ y : ℝ^2, 1 / (2 * c) ≤ |y 0| ∨ 1 / (2 * c) ≤ |y 1| → w y = 0 := fun y hy ↦
    weightedReflectionFun_eq_zero hsupp (3 * n) hy
  have hwsupp : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / (2 * c) ≤ ‖x‖ → w x = 0 := fun x hx hn ↦ by
    have : w x = ω x := weightedReflectionFun_eq_of_nonneg 1 (3 * n) ω x hx
    rw [this]
    exact hsupp x hx hn
  have hdiv : ∀ t : ℝ, 1 / 2 ≤ |t| → 1 / (2 * c) ≤ |t / c| := fun t ht ↦ by
    rw [abs_div, abs_of_pos hc, le_div_iff₀ hc]
    have : 1 / (2 * c) * c = 1 / 2 := by field_simp
    linarith
  -- The profile and its symmetries.
  set P : ℝ^2 → ℝ := cellProfile c w ∘ pointPairEquiv with hPdef
  have hPeq : P ∘ pointPairEquiv.symm = cellProfile c w := by
    funext q
    simp [P]
  have hPapply : ∀ x : ℝ^2, P x = axialCellCutoff (x 1) * (axisCutoff (x 0) *
      w (WithLp.toLp 2 ![x 1 / c, (1 - Real.sqrt (x 0)) / c])) := fun x ↦ by
    simp [P, cellProfile]
  have hP : ContDiff ℝ (3 * n : ℕ) P :=
    (contDiff_cellProfile_of_contDiff c hw).comp pointPairEquiv.contDiff
  have hneg : ∀ s z, cellProfile c w (s, -z) = -cellProfile c w (s, z) := by
    intro s z
    simp only [cellProfile]
    have hv : (WithLp.toLp 2 ![-z / c, (1 - Real.sqrt s) / c] : ℝ^2) =
        coordinateReflection 0 (WithLp.toLp 2 ![z / c, (1 - Real.sqrt s) / c]) := by
      ext i
      fin_cases i <;>
        simp [coordinateReflection_apply_same, neg_div]
    rw [hv, hwodd, axialCellCutoff, axialCellCutoff, neg_sq]
    ring
  have hPodd : PDE.Common.IsOddUnderCoordinateReflection 1 P := fun x ↦ by
    have e : pointPairEquiv (coordinateReflection 1 x) =
        ((pointPairEquiv x).1, -(pointPairEquiv x).2) := by
      simp [coordinateReflection_apply_same]
    simp only [P, Function.comp_apply, e]
    exact hneg _ _
  have hPz : ∀ x : ℝ^2, 1 / 2 < |x 1| → P x = 0 := fun x hx ↦ by
    rw [hPapply, hw0 _ (Or.inl (by simpa using hdiv _ hx.le)), mul_zero, mul_zero]
  have hPbox : ∀ x : ℝ^2, P x ≠ 0 → 1 / 16 < x 0 ∧ x 0 < 9 / 4 ∧ |x 1| < 1 / 2 := by
    intro x hx
    rw [hPapply] at hx
    have hw' : w (WithLp.toLp 2 ![x 1 / c, (1 - Real.sqrt (x 0)) / c]) ≠ 0 := fun h ↦
      hx (by rw [h]; ring)
    have hη : axisCutoff (x 0) ≠ 0 := fun h ↦ hx (by rw [h]; ring)
    have h0 : 1 / 16 < x 0 := by
      by_contra h
      exact hη (by rw [axisCutoff, modeStep_of_le (by linarith), sub_self])
    have h1 : |x 1| < 1 / 2 := by
      by_contra h
      exact hw' (hw0 _ (Or.inl (by simpa using hdiv _ (not_lt.1 h))))
    have h2 : Real.sqrt (x 0) < 3 / 2 := by
      by_contra h
      refine hw' (hw0 _ (Or.inr ?_))
      have h' : 1 / 2 ≤ |1 - Real.sqrt (x 0)| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      simpa using hdiv _ h'
    refine ⟨h0, ?_, h1⟩
    have := Real.sq_sqrt (show 0 ≤ x 0 by linarith)
    nlinarith [Real.sqrt_nonneg (x 0)]
  have hPc : HasCompactSupport P := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) 3) fun x hx ↦ ?_
    by_contra hne
    obtain ⟨h0, h1, h2⟩ := hPbox x hne
    apply hx
    have h2' := abs_lt.1 h2
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left (by norm_num)]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  -- The physical stream function and its rescaling.
  obtain ⟨φ, hst, hφ, hφodd, Ψ₀, -, hΨ₀⟩ := exists_isStreamFunction_of_contDiff two_pos hn hP
    hPc hPodd (a := 1 / 2) (by norm_num) (by norm_num) hPz
  have hrad : ∀ p, φ (coordinateReflection 0 p) = -φ p := fun p ↦ by
    have hsq : squaredRadiusMap (coordinateReflection 0 p) = squaredRadiusMap p := by
      ext i
      fin_cases i <;> simp [squaredRadiusMap, coordinateReflection_apply_same]
    rw [hΨ₀, hΨ₀, hsq, coordinateReflection_apply_same]
    ring
  rw [hPeq] at hst
  refine ⟨φ, hφ, hrad, hφodd, hst, isRescaledStream_of_isStreamFunction hc hst
    (hφ.of_le (by exact_mod_cast hn)) hφodd fun x hx ↦ ?_⟩
  set p := physicalPoint c x
  have hpx : rescaledPoint c p = x := rescaledPoint_physicalPoint hc.ne' x
  have hp0 : p 0 = 1 - c * x 1 := by simp [p, physicalPoint]
  have hpD : p ∈ meridianDomain := by
    refine ⟨?_, ?_⟩ <;> rw [hp0]
    · have := hx.2.2
      rw [lt_div_iff₀ hc] at this
      linarith
    · have := mul_pos hc hx.2.1
      linarith
  have hpz : |p 1| < 1 := by
    simp only [p, physicalPoint]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_mul, abs_of_pos hc]
    have := hx.1
    rw [lt_div_iff₀ hc] at this
    linarith
  have hwr := radius_rescaledPoint hc.ne' p
  rw [hpx] at hwr
  have heval := cellProfile_eval hc (fun y _ ↦ hwodd y) hwsupp (g := cellProfile c w)
    (fun _ _ _ ↦ rfl) hpD hpz
  rw [hneg, hpx] at heval
  have hwx : w x = ω x := weightedReflectionFun_eq_of_nonneg 1 (3 * n) ω x hx.2.1.le
  have hC : cellProfile c w (p 0 ^ 2, p 1) = ω x := by linarith
  simp only [meridianVorticity]
  rw [periodizeZ_of_abs_lt two_pos (by linarith), hC, hwr]

/-- **Existence for vorticities of class `C⁶`.** For `C_l > 0` and a rescaled vorticity `ω` of
class `C⁶` within the closed upper half-plane, odd in `x` there and vanishing there outside the
disk `|x| < 1/(2 C_l)`, there is a rescaled stream function `φ` with `IsRescaledStream C_l ω φ`.
This is the starting point of the descent to lower regularity. Proof:
`exists_physicalStream_of_contDiffOn` for `n = 2`. -/
theorem exists_isRescaledStream_of_contDiffOn {c : ℝ} (hc : 0 < c) {ω : ℝ^2 → ℝ}
    (hω : ContDiffOn ℝ 6 ω {x | 0 ≤ x 1}) (hodd : IsTangentiallyOdd ω)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / (2 * c) ≤ ‖x‖ → ω x = 0) :
    ∃ φ : ℝ^2 → ℝ, IsRescaledStream c ω φ := by
  obtain ⟨φ, -, -, -, -, h⟩ := exists_physicalStream_of_contDiffOn hc le_rfl
    (n := 2) (by exact_mod_cast hω) hodd hsupp
  exact ⟨_, h⟩

open Classical in
/-- The stream function of the cell at the scale one: a rescaled stream function of `ω`, chosen
when one exists, and zero otherwise. -/
def cellStream (ω : ℝ^2 → ℝ) : ℝ^2 → ℝ :=
  if h : ∃ φ, IsRescaledStream 1 ω φ then h.choose else 0

/-- If `ω` has a rescaled stream function at the scale one, then `cellStream ω` is one. -/
theorem isRescaledStream_cellStream_of_exists {ω : ℝ^2 → ℝ}
    (h : ∃ φ, IsRescaledStream 1 ω φ) : IsRescaledStream 1 ω (cellStream ω) := by
  unfold cellStream
  split_ifs
  exact h.choose_spec

/-- **The stream function of the cell.** For a vorticity `ω` of class `C⁶` within the closed upper
half-plane, odd in `x` there and vanishing there outside the disk `|x| < 1/2`, `cellStream ω` is
a rescaled stream function of `ω` at the scale one. It matters because the velocity law of the
wall is a limit of velocities of `cellStream` of smooth vorticities, which this theorem covers.
Proof: the existence theorem at the scale one and the choice in the definition. -/
theorem isRescaledStream_cellStream {ω : ℝ^2 → ℝ} (hω : ContDiffOn ℝ 6 ω {x | 0 ≤ x 1})
    (hodd : IsTangentiallyOdd ω) (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / 2 ≤ ‖x‖ → ω x = 0) :
    IsRescaledStream 1 ω (cellStream ω) :=
  isRescaledStream_cellStream_of_exists (exists_isRescaledStream_of_contDiffOn one_pos hω hodd
    fun x hx hn ↦ hsupp x hx (by rwa [mul_one] at hn))

/-- The difference of rescaled stream functions of `ω₁` and `ω₂` is a rescaled stream function
of `ω₁ - ω₂`. Every estimate of a difference of two velocities starts from this. Proof: the
elliptic equation, the boundary values, the oddness and the period are linear conditions. -/
theorem IsRescaledStream.sub {c : ℝ} {ω₁ ω₂ φ₁ φ₂ : ℝ^2 → ℝ} (h₁ : IsRescaledStream c ω₁ φ₁)
    (h₂ : IsRescaledStream c ω₂ φ₂) : IsRescaledStream c (ω₁ - ω₂) (φ₁ - φ₂) := by
  refine ⟨h₁.contDiff.sub h₂.contDiff, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hφ₁ : ContDiffAt ℝ 2 φ₁ x := h₁.contDiff.contDiffAt
    have hφ₂ : ContDiffAt ℝ 2 φ₂ x := h₂.contDiff.contDiffAt
    change -laplacian (fun y ↦ φ₁ y - φ₂ y) x +
        c / radius c x * (∂[(1 : Fin 2)] (fun y ↦ φ₁ y - φ₂ y)) x +
        c ^ 2 / radius c x ^ 2 * (φ₁ x - φ₂ x) = radius c x * (ω₁ x - ω₂ x)
    rw [laplacian_sub φ₁ φ₂ _ hφ₁ hφ₂,
      partialDeriv_sub (hφ₁.differentiableAt two_ne_zero) (hφ₂.differentiableAt two_ne_zero)]
    linear_combination h₁.equation x hx - h₂.equation x hx
  · simp [h₁.boundary x hx, h₂.boundary x hx]
  · simp only [Pi.sub_apply]
    rw [h₁.odd x hx, h₂.odd x hx]
    ring
  · simp [h₁.periodic x, h₂.periodic x]

/-- The sum of rescaled stream functions of `ω₁` and `ω₂` is a rescaled stream function of
`ω₁ + ω₂`. -/
theorem IsRescaledStream.add {c : ℝ} {ω₁ ω₂ φ₁ φ₂ : ℝ^2 → ℝ} (h₁ : IsRescaledStream c ω₁ φ₁)
    (h₂ : IsRescaledStream c ω₂ φ₂) : IsRescaledStream c (ω₁ + ω₂) (φ₁ + φ₂) := by
  refine ⟨h₁.contDiff.add h₂.contDiff, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hφ₁ : ContDiffAt ℝ 2 φ₁ x := h₁.contDiff.contDiffAt
    have hφ₂ : ContDiffAt ℝ 2 φ₂ x := h₂.contDiff.contDiffAt
    change -laplacian (fun y ↦ φ₁ y + φ₂ y) x +
        c / radius c x * (∂[(1 : Fin 2)] (fun y ↦ φ₁ y + φ₂ y)) x +
        c ^ 2 / radius c x ^ 2 * (φ₁ x + φ₂ x) = radius c x * (ω₁ x + ω₂ x)
    rw [laplacian_add φ₁ φ₂ _ hφ₁ hφ₂,
      partialDeriv_add (hφ₁.differentiableAt two_ne_zero) (hφ₂.differentiableAt two_ne_zero)]
    linear_combination h₁.equation x hx + h₂.equation x hx
  · simp [h₁.boundary x hx, h₂.boundary x hx]
  · simp only [Pi.add_apply]
    rw [h₁.odd x hx, h₂.odd x hx]
    ring
  · simp [h₁.periodic x, h₂.periodic x]

/-- A constant multiple of a rescaled stream function of `ω` is a rescaled stream function of the
same multiple of `ω`. -/
theorem IsRescaledStream.const_smul {c : ℝ} {ω φ : ℝ^2 → ℝ} (A : ℝ)
    (h : IsRescaledStream c ω φ) : IsRescaledStream c (A • ω) (A • φ) := by
  refine ⟨contDiff_const.smul h.contDiff, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x ↦ ?_⟩
  · change -laplacian (fun y ↦ A * φ y) x +
        c / radius c x * (∂[(1 : Fin 2)] (fun y ↦ A * φ y)) x +
        c ^ 2 / radius c x ^ 2 * (A * φ x) = radius c x * (A * ω x)
    have hd : (∂[(1 : Fin 2)] (fun y ↦ A * φ y)) x = A * (∂[(1 : Fin 2)] φ) x := by
      simpa [smul_eq_mul] using partialDeriv_const_smul (i := (1 : Fin 2)) (f := φ) (x := x) A
    rw [laplacian_const_smul, hd]
    linear_combination A * h.equation x hx
  · simp [h.boundary x hx]
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [h.odd x hx]
    ring
  · simp [h.periodic x]

/-- The zero function is the rescaled stream function of the zero vorticity. -/
theorem IsRescaledStream.zero (c : ℝ) : IsRescaledStream c 0 0 := by
  refine ⟨contDiff_const, fun x _ ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ by simp, fun _ ↦ rfl⟩
  change -laplacian (fun _ : ℝ^2 ↦ (0 : ℝ)) x +
      c / radius c x * (∂[(1 : Fin 2)] (fun _ : ℝ^2 ↦ (0 : ℝ))) x +
      c ^ 2 / radius c x ^ 2 * 0 = radius c x * 0
  rw [laplacian_const, partialDeriv_const]
  ring

/-- A finite sum of rescaled stream functions is a rescaled stream function of the sum of the
vorticities. -/
theorem IsRescaledStream.sum {c : ℝ} {ι : Type*} (s : Finset ι) {ω φ : ι → ℝ^2 → ℝ}
    (h : ∀ i ∈ s, IsRescaledStream c (ω i) (φ i)) :
    IsRescaledStream c (∑ i ∈ s, ω i) (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsRescaledStream.zero c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end

end Euler.BoundaryBlowup
