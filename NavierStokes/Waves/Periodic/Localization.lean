/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.ProblemStatement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import PDE.Common.Euclidean

/-!
# Spatial periodization in physical Euclidean three-space

The periodization `U(x, t) = ∑ₖ u(x + k, t)` of Corollary 10.6 is the sum over
integer lattice translations. A fixed spatial support bound makes this family
locally finite, uniformly in time, so every smoothness order is preserved. The
periodization agrees with the original field on an explicit cube whenever the
other translates vanish there.

## Main definitions

* `periodize`: the lattice periodization of a field.
* `innerCube`: the cube on which the periodization agrees with one copy.

## Main results

* `contDiff_periodize`: periodization preserves smoothness.
* `unitSpatialPeriodsOn_periodize`: the periodization has unit spatial periods.
* `periodize_eq_on_innerCube`: the periodization agrees with the field on the inner cube.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Corollary 10.6, second paragraph: the periodization `U(x, t) = ∑ₖ ũ(x + k, t)`.
-/

noncomputable section

namespace NavierStokes.PeriodicLocalization

open ProblemStatement Set Filter
open scoped BigOperators ContDiff Topology

/-- Integer lattice vectors `k ∈ ℤ³`. -/
abbrev Lattice := Fin 3 → ℤ

/-- The integer lattice embedded in the Euclidean space of the PDE statement. -/
def lattice (n : Lattice) : ℝ^3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ (n i : ℝ))

@[simp] private theorem lattice_zero : lattice 0 = 0 := by
  ext i
  simp [lattice]

@[simp] private theorem lattice_add (m n : Lattice) :
    lattice (m + n) = lattice m + lattice n := by
  ext i
  simp [lattice]

@[simp] private theorem lattice_single (i : Fin 3) :
    lattice (Pi.single i 1) = coordinateVector i := by
  ext j
  simp [lattice, coordinateVector, Pi.single_apply]

variable {V : Type*} [NormedAddCommGroup V]

/-- A spatial support bound, uniform over all physical times. -/
def SupportedInCube (r : ℝ) (f : SpaceTime → V) : Prop :=
  ∀ z, f z ≠ 0 → ∀ i : Fin 3, |z.2 i| ≤ r

/-- Translate only in space; physical time is unchanged. -/
def translate (f : SpaceTime → V) (n : Lattice) (z : SpaceTime) : V :=
  f (z.1, z.2 - lattice n)

/-- The lattice sum, rather than an assumed periodic extension. -/
def periodize (f : SpaceTime → V) (z : SpaceTime) : V :=
  ∑' n : Lattice, translate f n z

/-- The finite lattice box `{n | ∀ i, |n i| ≤ N}`. -/
def latticeBox (N : ℕ) : Finset Lattice :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) N

/-- Near any spacetime point the lattice sum is a finite sum over one fixed box:
the translates outside it vanish near that point, whatever the nearby times. -/
private theorem periodize_locally_eq_sum {r : ℝ} {f : SpaceTime → V}
    (hf : SupportedInCube r f) (z : SpaceTime) :
    ∃ N : ℕ, periodize f =ᶠ[𝓝 z] fun w ↦ ∑ n ∈ latticeBox N, translate f n w := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z.2‖ + 1 + r)
  have hU : {w : SpaceTime | ‖w.2‖ < ‖z.2‖ + 1} ∈ 𝓝 z :=
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds (by simp)
  refine ⟨N, ?_⟩
  filter_upwards [hU] with w hw
  refine tsum_eq_sum fun n hn ↦ ?_
  by_contra hne
  apply hn
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi : |w.2 i - (n i : ℝ)| ≤ r := by
    simpa [translate, lattice] using hf (w.1, w.2 - lattice n) hne i
  have hx : |w.2 i| ≤ ‖w.2‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w.2 i
  obtain ⟨h1, h2⟩ := abs_le.1 hi
  obtain ⟨h3, h4⟩ := abs_le.1 (hx.trans hw.le)
  exact ⟨by exact_mod_cast (show -(N : ℝ) ≤ n i by linarith),
    by exact_mod_cast (show (n i : ℝ) ≤ N by linarith)⟩

section Regularity

variable [NormedSpace ℝ V]

/-- Spatial periodization preserves every given differentiability order,
in particular `m = ∞`, through locally finite sums. -/
theorem contDiff_periodize {r : ℝ} {f : SpaceTime → V} {m : WithTop ℕ∞}
    (hs : SupportedInCube r f) (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (periodize f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨N, hN⟩ := periodize_locally_eq_sum hs z
  have ht (n : Lattice) : ContDiff ℝ m (translate f n) :=
    hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  exact (ContDiff.sum fun n _ ↦ ht n).contDiffAt.congr_of_eventuallyEq hN

/-- Periodization also preserves relative smoothness at time boundaries,
including the closed initial-time boundary in the PDE specification. -/
theorem contDiffOn_periodize {r : ℝ} {f : SpaceTime → V} {m : WithTop ℕ∞}
    {times : Set ℝ} (hs : SupportedInCube r f)
    (hf : ContDiffOn ℝ m f (times ×ˢ (univ : Set ℝ^3))) :
    ContDiffOn ℝ m (periodize f) (times ×ˢ (univ : Set ℝ^3)) := by
  intro z hz
  obtain ⟨N, hN⟩ := periodize_locally_eq_sum hs z
  have ht (n : Lattice) : ContDiffOn ℝ m (translate f n) (times ×ˢ (univ : Set ℝ^3)) :=
    hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
      fun z hz ↦ ⟨hz.1, mem_univ _⟩
  exact ((ContDiffOn.sum fun n _ ↦ ht n) z hz).congr_of_eventuallyEq
    (hN.filter_mono nhdsWithin_le_nhds) hN.self_of_nhds

end Regularity

/-- Reindexing the sum gives every integer lattice period. -/
theorem periodize_add_lattice (f : SpaceTime → V) (t : ℝ) (x : ℝ^3) (m : Lattice) :
    periodize f (t, x + lattice m) = periodize f (t, x) := by
  unfold periodize translate
  calc
    (∑' n : Lattice, f (t, x + lattice m - lattice n)) =
        ∑' n : Lattice, f (t, x + lattice m - lattice (n + m)) :=
      ((Equiv.addRight m).tsum_eq _).symm
    _ = ∑' n : Lattice, f (t, x - lattice n) := by norm_num

/-- The periods are the exact coordinate periods in the PDE specification. -/
theorem unitSpatialPeriodsOn_periodize (f : SpaceTime → V) (times : Set ℝ) :
    UnitSpatialPeriodsOn times (periodize f) := by
  intro t _ x i
  simpa only [lattice_single] using periodize_add_lattice f t x (Pi.single i 1)

/-- The open spatial cube on which other copies are excluded. -/
def innerCube (r : ℝ) : Set ℝ^3 := {x | ∀ i : Fin 3, |x i| < 1 - r}

/-- On the inner cube only the zero translate is nonzero, so the periodization
equals the original field there, uniformly over time. -/
theorem periodize_eq_on_innerCube {r : ℝ} {f : SpaceTime → V}
    (hf : SupportedInCube r f) {x : ℝ^3} (hx : x ∈ innerCube r) (t : ℝ) :
    periodize f (t, x) = f (t, x) := by
  suffices h : ∀ n ≠ 0, translate f n (t, x) = 0 by
    simpa only [periodize, translate, lattice_zero, sub_zero] using
      tsum_eq_single (L := SummationFilter.unconditional Lattice) (0 : Lattice) h
  intro n hn
  by_contra hne
  apply hn
  funext i
  have hi : |x i - (n i : ℝ)| ≤ r := by
    simpa [translate, lattice] using hf (t, x - lattice n) hne i
  obtain ⟨h1, h2⟩ := abs_le.1 hi
  obtain ⟨h3, h4⟩ := abs_lt.1 (hx i)
  have hlo : (-1 : ℤ) < n i := by exact_mod_cast (show (-1 : ℝ) < n i by linarith)
  have hhi : n i < 1 := by exact_mod_cast (show (n i : ℝ) < 1 by linarith)
  change n i = 0
  omega

/-- The inner cube is open. -/
theorem isOpen_innerCube (r : ℝ) : IsOpen (innerCube r) := by
  change IsOpen {x : ℝ^3 | ∀ i : Fin 3, |x i| < 1 - r}
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const

/-- Equality holds on a neighborhood of every point in the inner cube, so
local derivatives of the periodization also agree with those of the original. -/
theorem periodize_eventuallyEq {r : ℝ} {f : SpaceTime → V}
    (hf : SupportedInCube r f) {z : SpaceTime} (hz : z.2 ∈ innerCube r) :
    periodize f =ᶠ[𝓝 z] f := by
  have hU : Prod.snd ⁻¹' innerCube r ∈ 𝓝 z :=
    ((isOpen_innerCube r).preimage continuous_snd).mem_nhds hz
  filter_upwards [hU] with w hw
  exact periodize_eq_on_innerCube hf hw w.1

/-- For support strictly inside the fundamental cube, equality holds on the
whole closed fundamental cube, including its boundary. -/
theorem periodize_eq_on_unitCube {r : ℝ} {f : SpaceTime → V}
    (hf : SupportedInCube r f) (hr : r < 1 / 2) {x : ℝ^3}
    (hx : ∀ i : Fin 3, |x i| ≤ 1 / 2) (t : ℝ) :
    periodize f (t, x) = f (t, x) := by
  apply periodize_eq_on_innerCube hf (t := t)
  intro i
  have := hx i
  linarith

/-- Spatial periodization preserves every zero time slice. -/
theorem periodize_eq_zero_of_timeSlice {f : SpaceTime → V} {t : ℝ}
    (hf : ∀ x : ℝ^3, f (t, x) = 0) (x : ℝ^3) : periodize f (t, x) = 0 := by
  simp only [periodize, translate, hf, tsum_zero]

/-- In particular, the common future time-support endpoint is preserved. -/
theorem compactFutureTimeSupport_periodize {f : VelocityField}
    (hf : CompactFutureTimeSupport f) : CompactFutureTimeSupport (periodize f) := by
  obtain ⟨T, hT, hzero⟩ := hf
  exact ⟨T, hT, fun t ht x ↦ periodize_eq_zero_of_timeSlice (hzero t ht) x⟩

end NavierStokes.PeriodicLocalization
