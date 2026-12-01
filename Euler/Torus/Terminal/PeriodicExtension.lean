/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalPeriodicExtension.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.PeriodicLift
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A smooth extension away from the lattice can be made periodic

Averaging the lattice translates of a field with smooth weights makes it periodic, without changing
it where it equals a periodic field. By `TorusEuler.exists_spatiallyPeriodic_contDiffOn_extension`,
if `g` is smooth on `J × (ℝ³ ∖ ℤ³)`, `J` open, and equals a periodic `f` on `A × (ℝ³ ∖ ℤ³)`, then
some `G` has both properties and is periodic at every time. `Euler.Torus.Terminal.SeeleyExtension`
uses it with `J = ℝ` and `A = [0, T)` to make the extension of the solution through the final time
periodic.

## Motivation

The auxiliary theorem on terminal smoothness asks for a smooth extension of the velocity
through the singular time, away from the origin of the torus. In this library a field on the
torus is a periodic field on `ℝ³`, and the origin of the torus is the lattice `ℤ³`. The extension
that Section 3 of the auxiliary note obtains by local extensions and a partition of unity is
built here on `ℝ × (ℝ³ ∖ ℤ³)`, and nothing makes it periodic. Can it be replaced by a periodic
field without changing it where it agrees with the solution? This module proves that it can.
On the torus itself the question does not arise, so the note has no such step.

## The idea

Take a smooth bump function `φ` on `ℝ³` that equals one on a ball containing the cube
`[-1/2, 1/2]³` and vanishes outside a larger ball. The translates `w_k(x) = φ(x - k)`, `k ∈ ℤ³`,
are locally finite, and their sum `d(x)` is positive everywhere, because every point has a
translate in the cube. Average the translates of the given field `g` with these weights:
`G(t, x) = d(x)⁻¹ ∑_k w_k(x) g(t, x - k)`. The complement of the lattice is invariant under the
translations, so `G` is smooth where `g` is. A translation of `x` by a lattice vector permutes
the terms of both sums, so `G` is periodic. At a time where `g` equals a periodic field `f`,
every term `g(t, x - k)` equals `f(t, x)`, so `G = f` there.

## Main results

* **lemma** `TorusEuler.exists_spatiallyPeriodic_contDiffOn_extension`: let `J` be an open set of
  times, `A` a set of times, and `g` a field with values in a normed space that is smooth on
  `J × (ℝ³ ∖ ℤ³)` and equal on `A × (ℝ³ ∖ ℤ³)` to a field `f` that is periodic in space at every
  time of `A`. Then there is `G`, smooth on `J × (ℝ³ ∖ ℤ³)`, equal to `f` on `A × (ℝ³ ∖ ℤ³)`, and
  periodic in space at every time.

## Relations

The module uses the cube and the lattice of `Euler.Torus.Flow.PeriodicLift`
(`TorusEuler.exists_sub_latticeVector_mem_centeredCell`, `TorusEuler.isCompact_centeredCell`,
`TorusEuler.isOpen_offOrigin`) and Mathlib's smooth bump functions and locally finite sums of
smooth functions. The lemma is used once, in
`TorusEuler.IsEulerSolution.hasSmoothOffOriginExtension`, with `J = ℝ` and `A = [0, T)`: it turns
the extension of `TorusEuler.exists_smoothExtensionOfClosedTimeSlab` into the periodic field
that `TorusEuler.HasSmoothOffOriginExtension` asks for.

## What stays open

Nothing of interest. The lemma does not produce the extension `g`; that is the work of
`Euler.Torus.Terminal.SeeleyExtension`. The periodic field `G` is one choice; it depends on the
bump function, and no uniqueness is claimed.
-/

@[expose] public section

noncomputable section

open Filter Function Set Metric
open scoped ContDiff Manifold Topology

namespace TorusEuler

local notation "LatticeIndex" => Fin 3 → ℤ

private theorem latticeVector_sub_extension (k l : LatticeIndex) :
    latticeVector (k - l) = latticeVector k - latticeVector l := by
  apply PiLp.ext
  intro i
  change (((k i) - (l i) : ℤ) : ℝ) = (k i : ℝ) - (l i : ℝ)
  exact Int.cast_sub _ _

private theorem sub_latticeVector_mem_offOrigin {x : Vec3} (hx : x ∈ offOrigin) (k : LatticeIndex) :
    x - latticeVector k ∈ offOrigin := by
  rintro ⟨l, hl⟩
  apply hx
  exact ⟨l + k, by rw [latticeVector_add, hl, sub_add_cancel]⟩

private theorem latticeVector_norm_le_finite (R : ℝ) :
    {k : LatticeIndex | ‖latticeVector k‖ ≤ R}.Finite := by
  let M : ℤ := ⌈R⌉
  refine (Set.Finite.pi (t := fun _ : Fin 3 => Icc (-M) M) (fun _ => finite_Icc _ _)).subset ?_
  intro k hk i _
  have hz : |(k i : ℝ)| ≤ R :=
    ((PiLp.norm_apply_le (latticeVector k) i : ‖(k i : ℝ)‖ ≤ ‖latticeVector k‖).trans hk)
  have htop : (k i : ℝ) ≤ (M : ℝ) := (abs_le.mp hz).2.trans (Int.le_ceil _)
  have hbot : -(M : ℝ) ≤ (k i : ℝ) := (neg_le_neg (Int.le_ceil R)).trans (abs_le.mp hz).1
  exact ⟨by exact_mod_cast hbot, by exact_mod_cast htop⟩

private theorem locallyFinite_latticeTranslateSupport (φ : ContDiffBump (0 : Vec3)) :
    LocallyFinite (fun k : LatticeIndex => support (fun x => φ (x - latticeVector k))) := by
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one,
    (latticeVector_norm_le_finite (‖x‖ + 1 + φ.rOut)).subset ?_⟩
  rintro k ⟨y, hyφ, hyx⟩
  have hyφ' : y - latticeVector k ∈ support (φ : Vec3 → ℝ) := hyφ
  rw [φ.support_eq] at hyφ'
  have hdy : ‖y - latticeVector k‖ < φ.rOut := by
    simpa only [dist_zero_right] using mem_ball.mp hyφ'
  have hxy : ‖y - x‖ < 1 := by simpa only [dist_eq_norm] using mem_ball.mp hyx
  have hy : ‖y‖ ≤ ‖x‖ + 1 := calc
    ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
    _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl hxy.le
  calc
    ‖latticeVector k‖ = ‖y - (y - latticeVector k)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖y‖ + ‖y - latticeVector k‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hy hdy.le

private theorem latticeTranslate_reindex (x : Vec3) (k j : LatticeIndex) :
    (x + latticeVector k) - latticeVector j = x - latticeVector ((Equiv.subRight k) j) := by
  change (x + latticeVector k) - latticeVector j = x - latticeVector (j - k)
  rw [latticeVector_sub_extension]
  abel

/-- A smooth field on the punctured Euclidean lift can be periodized by a
locally finite weighted lattice sum. The periodization preserves equality
with a periodic field on any specified time set. In detail: let `J` be an open set of times,
`A` any set of times, and `g` a field with values in a normed space that is smooth on
`J × (ℝ³ ∖ ℤ³)`. Assume that `g = f` on `A × (ℝ³ ∖ ℤ³)` for a field `f` that is periodic in space at
every time of `A`. Then there is a field `G` that is smooth on `J × (ℝ³ ∖ ℤ³)`, equal to `f` on
`A × (ℝ³ ∖ ℤ³)`, and periodic in space at every time. It makes the smooth extension of the
velocity through the final time periodic (`IsEulerSolution.hasSmoothOffOriginExtension`). The
proof takes `G(t, x) = d(x)⁻¹ ∑ w_k(x) g(t, x - k)` over the lattice vectors `k`, with
`w_k(x) = φ(x - k)` for a bump function `φ` that equals one on a ball containing the cube
`[-1/2, 1/2]³`, and `d` the sum of the `w_k`. -/
theorem exists_spatiallyPeriodic_contDiffOn_extension
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J A : Set ℝ} (hJ : IsOpen J) {f g : ℝ × Vec3 → F}
    (hg : ContDiffOn ℝ ∞ g (J ×ˢ offOrigin))
    (hagree : EqOn g f (A ×ˢ offOrigin))
    (hf : ∀ t ∈ A, SpatiallyPeriodic (fun x => f (t, x))) :
    ∃ G : ℝ × Vec3 → F, ContDiffOn ℝ ∞ G (J ×ˢ offOrigin) ∧
      EqOn G f (A ×ˢ offOrigin) ∧ ∀ t, SpatiallyPeriodic (fun x => G (t, x)) := by
  classical
  -- a bump function `φ` that equals one on a ball containing the cube `[-1/2, 1/2]³`
  obtain ⟨R, hR, hcover⟩ := isCompact_centeredCell.isBounded.subset_closedBall_lt 0 0
  let φ : ContDiffBump (0 : Vec3) := ⟨R, R + 1, hR, lt_add_one R⟩
  -- the weights `w k`, their sum `d`, and the weighted average `G` of the translates of `g`
  let w (k : LatticeIndex) (x : Vec3) : ℝ := φ (x - latticeVector k)
  let d (x : Vec3) : ℝ := ∑ᶠ k, w k x
  let shift (k : LatticeIndex) (z : ℝ × Vec3) : ℝ × Vec3 := (z.1, z.2 - latticeVector k)
  let N (z : ℝ × Vec3) : F := ∑ᶠ k, w k z.2 • g (shift k z)
  let G (z : ℝ × Vec3) : F := (d z.2)⁻¹ • N z
  have hw : LocallyFinite (fun k => support (w k)) := locallyFinite_latticeTranslateSupport φ
  -- `d` is positive: every point has a translate in the cube, where the weight is one
  have hpos (x : Vec3) : 0 < d x := by
    obtain ⟨k, hk⟩ := exists_sub_latticeVector_mem_centeredCell x
    have h1 : w k x = 1 := φ.one_of_mem_closedBall (hcover hk)
    have hle : w k x ≤ d x := single_le_finsum k (hw.point_finite x) (fun j => φ.nonneg)
    rw [h1] at hle
    exact zero_lt_one.trans_le hle
  have hwSmooth (k : LatticeIndex) : ContDiff ℝ ∞ (w k) :=
    φ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hdSmooth (x : Vec3) : ContDiffAt ℝ ∞ d x :=
    contMDiffAt_iff_contDiffAt.mp
      (contMDiffAt_finsum hw fun k => (hwSmooth k).contDiffAt.contMDiffAt)
  have hshiftSmooth (k : LatticeIndex) : ContDiff ℝ ∞ (shift k) :=
    contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  -- the numerator is a locally finite sum of smooth terms on `J × (ℝ³ ∖ ℤ³)`
  have hN (z : ℝ × Vec3) (hz : z ∈ J ×ˢ offOrigin) : ContDiffAt ℝ ∞ N z := by
    have hLoc : LocallyFinite (fun k => support (fun y : ℝ × Vec3 => w k y.2 • g (shift k y))) :=
      (hw.preimage_continuous (continuous_snd : Continuous (Prod.snd : ℝ × Vec3 → Vec3))).subset
        (fun k y hh hw0 => hh (show w k y.2 • g (shift k y) = 0 by rw [hw0, zero_smul]))
    have hs (k : LatticeIndex) : shift k z ∈ J ×ˢ offOrigin :=
      ⟨hz.1, sub_latticeVector_mem_offOrigin hz.2 k⟩
    refine contMDiffAt_iff_contDiffAt.mp (contMDiffAt_finsum hLoc fun k => ?_)
    exact ((((hwSmooth k).contDiffAt.comp z contDiffAt_snd).smul
      (((hg (shift k z) (hs k)).contDiffAt ((hJ.prod isOpen_offOrigin).mem_nhds (hs k))).comp z
        (hshiftSmooth k).contDiffAt))).contMDiffAt
  refine ⟨G, ?_, ?_, ?_⟩
  -- `G` is smooth
  · intro z hz
    exact ((((hdSmooth z.2).comp z contDiffAt_snd).inv (hpos z.2).ne').smul
      (hN z hz)).contDiffWithinAt
  -- `G = f` where `g = f` and `f` is periodic: every translate of `g` equals `f` there
  · intro z hz
    have hNf : N z = ∑ᶠ k, w k z.2 • f z := by
      apply finsum_congr
      intro k
      have hmem : shift k z ∈ A ×ˢ offOrigin := ⟨hz.1, sub_latticeVector_mem_offOrigin hz.2 k⟩
      rw [hagree hmem]
      have hper := hf z.1 hz.1 k (z.2 - latticeVector k)
      change f (z.1, z.2 - latticeVector k + latticeVector k) = f (shift k z) at hper
      rw [sub_add_cancel] at hper
      rw [← hper]
    change (d z.2)⁻¹ • N z = f z
    rw [hNf, ← finsum_smul]
    change (d z.2)⁻¹ • (d z.2 • f z) = f z
    rw [smul_smul, inv_mul_cancel₀ (hpos z.2).ne', one_smul]
  -- `G` is periodic: a translation by a lattice vector permutes the terms of both sums
  · intro t k x
    have hDper : d (x + latticeVector k) = d x :=
      finsum_eq_of_bijective _ (Equiv.subRight k).bijective fun j => by
        simp only [w, latticeTranslate_reindex x k j]
    have hNper : N (t, x + latticeVector k) = N (t, x) :=
      finsum_eq_of_bijective _ (Equiv.subRight k).bijective fun j => by
        simp only [w, shift, latticeTranslate_reindex x k j]
    change (d (x + latticeVector k))⁻¹ • N (t, x + latticeVector k) = (d x)⁻¹ • N (t, x)
    rw [hDper, hNper]

end TorusEuler
