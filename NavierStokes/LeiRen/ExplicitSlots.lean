/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Waves
import NavierStokes.Robustness.SlotRadius
import Questions.NavierStokes

/-!
# An explicit radius for the pulse slots

## Motivation

How large can the common radius of the pulse slots be taken, as a number? Lemma 6.1 of the paper
gives every wave label a rectangle (a slot) on the auxiliary torus, all of one common radius,
with disjoint rectangles for adjacent labels. The default library obtains the radius from three
existence statements: `SlotGeometry.exists_common_radius` (sup-norm rectangles around the
explicit centres, from the openness of a finite intersection of conditions),
`SlotGeometry.exists_oriented_slots` (rectangles along two directions) and
`PartitionedCovariance.exists_slotSystem` (all labels). So the radius has no numerical value, and
`SlotRadius.radius_lt` bounds it only from above. This module proves the three statements for an
explicit radius. It serves question `zoom` (Hou's fifth question, thought experiment `depth`):
the slot radius `r₀` enters the scales of the first pulse band through the bound
`1 / (2 r₀) ≤ M` of the prepared data, which `NavierStokes.LeiRen.SlotDepth` evaluates.

## The idea

The centres of the slots are rational points with one common denominator, and the covering matrix
has integer entries. So the image of a centre under a power of the matrix, minus another centre,
has coordinates that are multiples of one over the denominator. It is not a point of the integer
lattice, except for the power zero and equal centres. Hence its distance to the lattice is at
least one over the denominator. A power of the matrix enlarges sup norms by at most the same
power of six. So for a small explicit radius no point of the rectangle around one centre is
mapped to a point of the rectangle around another centre modulo the lattice.

In Lean the centres are `c_i = ((i + 1) / N, 0)` with `N = (m + 1) 6^D`, and for `n ≤ D` the
point `J_g^n c_i - c_j` is not in `ℤ²` unless `n = 0` and `i = j`
(`SlotGeometry.centers_avoid_covering`). `separation` gives the distance `1 / N`, and with
`‖J_g^n x‖ ≤ 6^n ‖x‖` (`SlotGeometry.norm_cover_pow_le`) `common_radius` gives the radius
`1 / (4 N (1 + 6^D))`. `IsCommonRadius.isSlotRadius` passes to rectangles along two directions
`a`, `b` at the cost of the factor `1 + ‖a‖ + ‖b‖`: if `R` has the property
`IsCommonRadius m D R`, then `R / (1 + ‖a‖ + ‖b‖)` has the property `IsSlotRadius m D a b`.
`IsSlotRadius.slotSystem` builds the slot system of all labels. These statements hold for every
number `m` of centres, every gap `D`, all directions and all `h ≥ 0`. The numerical values are
for `0 ≤ h ≤ 1/4`, where `nativeGap h = 5`, and for the two directions of the construction,
which have sup norm `1` (`norm_vector`).

## Main results

* **definition** `NavierStokes.LeiRen.ExplicitSlots.IsCommonRadius`,
  `NavierStokes.LeiRen.ExplicitSlots.IsSlotRadius`: `IsCommonRadius m D r` and
  `IsSlotRadius m D a b r` are the conclusions of `SlotGeometry.exists_common_radius` and of
  `SlotGeometry.exists_oriented_slots`, as properties of the radius `r`.
* **definition** `NavierStokes.LeiRen.ExplicitSlots.IsSlotRadius.slotSystem`: the slot system of
  a positive radius with the second property. `NavierStokes.LeiRen.ExplicitSlots.shrink`: the
  slot system with a smaller positive radius. `NavierStokes.LeiRen.ExplicitSlots.radii`:
  `radii D h vr vt` is the set of the radii of the slot systems `SlotSystem D h vr vt`; it is an
  initial segment of the positive numbers.
* **definition** `NavierStokes.LeiRen.ExplicitSlots.explicitSlotSystem`:
  `explicitSlotSystem D h hh vr vt` is the slot system with the radius
  `1 / (4 N (1 + 6^G) (1 + ‖vr‖ + ‖vt‖))`, where `G = nativeGap h` and `N = 2251 · 6^G`, for
  `h ≥ 0`, every `D` and all directions.
* **general lemma** `NavierStokes.LeiRen.ExplicitSlots.separation`: for all `m` and `D`, for
  `n ≤ D`, and `0 < n` or `i ≠ j`, every `z ∈ ℤ²` has `‖J_g^n c_i - c_j - z‖ ≥ 1 / N`.
* **general lemma** `NavierStokes.LeiRen.ExplicitSlots.common_radius`: for all `m` and `D`, every
  `r ≤ 1 / (4 N (1 + 6^D))` has the property `IsCommonRadius m D r`. The centres are those of
  the default library.
* **general lemma** `NavierStokes.LeiRen.ExplicitSlots.oriented_slots`: for all `m`, `D` and all
  directions `a`, `b`, every `r ≤ 1 / (4 N (1 + 6^D) (1 + ‖a‖ + ‖b‖))` has the property
  `IsSlotRadius m D a b r`.
* **general lemma** `NavierStokes.LeiRen.ExplicitSlots.nativeGap_eq_five`: `nativeGap h = 5` for
  `0 ≤ h ≤ 1/4`, so `N = 17,503,776` there.
* **one example** `NavierStokes.LeiRen.ExplicitSlots.explicitSlotSystem_radius_eq`: for
  `0 ≤ h ≤ 1/4`, every `D` and the directions `v_r = (1, 1 - √2)`, `v_t = (√2 - 1, 1)` of the
  construction, the radius of `explicitSlotSystem` is
  `1 / (12 · 17,503,776 · 7777) = 1 / 1,633,522,391,424`. This is one slot system for each `h`
  and `D`; the construction of the default library uses another one, fixed by a choice.
* **one example** `NavierStokes.LeiRen.ExplicitSlots.explicitSlotSystem_radius_numeral`,
  `NavierStokes.LeiRen.ExplicitSlots.exists_slotSystem_radius_eq`: the two instances of the line
  before that the texts quote. The radius lies between `6.12 × 10⁻¹³` and `6.13 × 10⁻¹³`, and a
  slot system with the radius `1 / 1,633,522,391,424` exists.
* **general lemma** `NavierStokes.LeiRen.ExplicitSlots.Ioc_subset_radii_subset_Ioo`: for
  `0 ≤ h ≤ 1/4`, every `D` and these directions, the set of the radii of all slot systems contains
  the interval `(0, 1 / 1,633,522,391,424]` and lies in the interval
  `(0, 9 / (17,503,776 (16 - 8 √2)))`, whose right end is below `1.0973 × 10⁻⁷`. Neither end is
  claimed to be sharp.

## Relations

* The three existence statements of the default library follow from this module:
  `SlotGeometry.exists_common_radius` from `common_radius`, `SlotGeometry.exists_oriented_slots`
  from `oriented_slots` and `PartitionedCovariance.exists_slotSystem` from `explicitSlotSystem`.
  The last section checks this with three `example`s whose statements are those of the default
  library. Two more `example`s check that `IsCommonRadius` and `IsSlotRadius` are the
  conclusions of the first two statements.
* Inside the module, `separation` uses `SlotGeometry.centers_avoid_covering`, `common_radius`
  uses `separation` and `SlotGeometry.norm_cover_pow_le`, `oriented_slots` is `common_radius`
  with `IsCommonRadius.isSlotRadius`, and `explicitSlotSystem` is `oriented_slots` with
  `IsSlotRadius.slotSystem`. `explicitSlotSystem_radius_numeral`, `exists_slotSystem_radius_eq`
  and the first inclusion of `Ioc_subset_radii_subset_Ioo` are corollaries of
  `explicitSlotSystem_radius_eq`, the inclusion with `Ioc_subset_radii`.
* The second inclusion of `Ioc_subset_radii_subset_Ioo` is `SlotRadius.radius_lt` of
  `NavierStokes/Robustness`, the upper bound for the radius of every slot system.
  `nativeGap_eq_five` uses `SlotRadius.five_le_nativeGap`.
* `NavierStokes.LeiRen.SlotDepth` evaluates the scales of the pulse bands at the explicit radius:
  `NavierStokes.LeiRen.SlotDepth.prepared_M_ge` uses `explicitSlotSystem_radius_eq`.
  `NavierStokes.Experiments.Margins.centre_spacing_lost_iff` uses `denominator_nativeGap`.

## What stays open

* The radius is not optimized. It is what the separation `1 / N` of the explicit centres and the
  crude bound `‖J_g^n‖ ≤ 6^n` give (the proof of `common_radius` gives away a factor `2`, and the
  expanding eigenvalue of `J_g` is `4 + √2`, not `6`). The two ends in
  `Ioc_subset_radii_subset_Ioo` differ by a factor of about `1.8 × 10⁵`, and the supremum of the
  radii of the slot systems is not determined.
* The construction is not rerun with the explicit slot system. The construction of the default
  library uses `PartitionedCovariance.constructedSlotSystem`, a choice from
  `PartitionedCovariance.exists_slotSystem`. For the two directions of the construction its
  radius is not known beyond the upper bound `SlotRadius.radius_lt`. If the slot system of the
  construction (`CorrectionInitialization.SelectedPrimary.slots`) were defined as
  `explicitSlotSystem`, its radius would be the explicit one. This module does not make that
  change and does not check that the rest of the construction compiles with it.
* The statements are for the centres of the default library, not for the lemma of the paper,
  which takes any rational centres that satisfy (6.15). The number is not an evaluation of the
  separation `ε₀` of Lei and Ren (see the implementation notes).

## Implementation notes

The letter `D` has two meanings, as in the default library. In `denominator m D`,
`IsCommonRadius m D r` and `IsSlotRadius m D a b r` it is the gap, a natural number. In
`SlotSystem D h vr vt` and `explicitSlotSystem D h hh vr vt` it is a real number, the axial
exponent of the charts in the label graph of the colouring (`Adj D` in
`NavierStokes/Torus/Coloring.lean`); "every `D`" in the statements on slot systems refers to
it, and the radius does not depend on it.

The range `0 ≤ h ≤ 1/4` of the numerical statements contains the exterior exponents of the
default library, which satisfy `0 < h < 1/20` (`OutgoingTail.TailData.h_pos`,
`OutgoingTail.TailData.h_small` and `OutgoingSchedule.Parameters.lam_lt`; this file does not
import them).

Lei and Ren (Part II, Proposition 2.4 and its proof) choose their centres by excluding finitely
many points, which gives a separation `ε₀ > 0` that is existential, and then take any radius
`r₀ < min {1 / (4 √2), ε₀ / (2 √2 (1 + Λ_t²))}`, their (2.29): an admissible range, not a
number. In the default library the centres are explicit rational points with the common
denominator `N`, so the separation can be evaluated: it is at least `1 / N`. The number of this
file is for the centres, the gaps and the enlarged closed rectangles of the default library; it
is not an evaluation of the `ε₀` of Lei and Ren.

`IsCommonRadius.isSlotRadius` and `IsSlotRadius.slotSystem` repeat the arguments of
`SlotGeometry.exists_oriented_slots` and `PartitionedCovariance.exists_slotSystem` for a given
radius. A call does not suffice, because those theorems hide their radius, and this library
leaves the default modules unchanged.

This file uses these lemmas of `NavierStokes.Torus`: `lattice_norm_lt_one` (a point of `ℤ²` of
sup norm below `1` is `0`), `cover_pow_injective` (`J_g^n` is injective), `cover_pow_torusEq`
(`J_g^n` preserves equality modulo `ℤ²`), `torusEq_trans` (equality modulo `ℤ²` is transitive)
and `denominator_pos` (`N > 0`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*, Lemma 6.1 and Steps 2 and 3 of its proof: the
  constraints (6.15) on the centres, the rectangles (6.10) and their disjointness (6.13).
* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part II*,
  arXiv:2611.06869, Proposition 2.4: the radius of the rectangles in terms of the separation of
  the centres.
-/

noncomputable section

namespace NavierStokes.LeiRen.ExplicitSlots

open SlotGeometry SlotColoring PartitionedCovariance

/-! ## The integer lattice -/

/-- The difference of two points of the lattice `ℤ²` is a point of the lattice. -/
theorem sub_mem_lattice {x y : Plane} (hx : x ∈ lattice) (hy : y ∈ lattice) :
    x - y ∈ lattice := by
  rcases hx with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases hy with ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
  exact ⟨⟨a - c, by rw [Int.cast_sub, ha, hc, Prod.fst_sub]⟩,
    ⟨b - d, by rw [Int.cast_sub, hb, hd, Prod.snd_sub]⟩⟩

/-- A multiple of a point of the lattice `ℤ²` by a natural number is a point of the lattice. -/
theorem natCast_smul_mem_lattice (N : ℕ) {z : Plane} (hz : z ∈ lattice) :
    (N : ℝ) • z ∈ lattice := by
  rcases hz with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact ⟨⟨N * a, by rw [Int.cast_mul, Int.cast_natCast, ha, Prod.smul_fst, smul_eq_mul]⟩,
    ⟨N * b, by rw [Int.cast_mul, Int.cast_natCast, hb, Prod.smul_snd, smul_eq_mul]⟩⟩

/-- The powers of the covering matrix `J_g` map the lattice `ℤ²` into itself. -/
theorem cover_pow_mem_lattice (n : ℕ) {x : Plane} (hx : x ∈ lattice) :
    (cover ^ n) x ∈ lattice := by
  have h0 : TorusEq x 0 := by
    change x - 0 ∈ lattice
    rwa [sub_zero]
  have h := cover_pow_torusEq n h0
  change (cover ^ n) x - (cover ^ n) 0 ∈ lattice at h
  rwa [map_zero, sub_zero] at h

/-- The common denominator `N = (m + 1) 6^D` of the centres is a natural number. -/
theorem denominator_eq_natCast (m D : ℕ) :
    denominator m D = (((m + 1) * 6 ^ D : ℕ) : ℝ) := by
  simp [denominator]

/-- `1 ≤ N` for the common denominator `N = (m + 1) 6^D` of the centres. -/
theorem one_le_denominator (m D : ℕ) : 1 ≤ denominator m D := by
  unfold denominator
  exact one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    (one_le_pow₀ (by norm_num))

/-- The multiple `N c_i` of the centre `c_i` by the common denominator `N` is a point of the
lattice `ℤ²`. (It is the point `(i + 1, 0)`; the proof uses this.) -/
theorem denominator_smul_center_mem_lattice (m D : ℕ) (i : Fin m) :
    denominator m D • center m D i ∈ lattice := by
  refine ⟨⟨(i.val : ℤ) + 1, ?_⟩, ⟨0, ?_⟩⟩
  · change (((i.val : ℤ) + 1 : ℤ) : ℝ) =
      denominator m D * (((i.val : ℝ) + 1) / denominator m D)
    rw [mul_div_cancel₀ _ (denominator_pos m D).ne']
    push_cast
    rfl
  · change ((0 : ℤ) : ℝ) = denominator m D * 0
    rw [Int.cast_zero, mul_zero]

/-! ## The separation of the centres -/

/-- **The separation of the centres.** Let `N = (m + 1) 6^D` be the common denominator of the
centres `c_i`. For `n ≤ D`, and `0 < n` or `i ≠ j`, the point `J_g^n c_i - c_j` has sup-norm
distance at least `1 / N` to every point `z` of the lattice `ℤ²`.

Why it matters: this is the number behind the explicit radius. The default library uses only
that the point is not in the lattice (`SlotGeometry.centers_avoid_covering`).
Proof idea: `N` times the point `J_g^n c_i - c_j - z` is a lattice point. If its sup norm were
below `1` it would be zero, so `J_g^n c_i - c_j` would be the lattice point `z`. -/
theorem separation (m D : ℕ) {n : ℕ} (hn : n ≤ D) {i j : Fin m} (hij : 0 < n ∨ i ≠ j)
    {z : Plane} (hz : z ∈ lattice) :
    1 / denominator m D ≤ ‖(cover ^ n) (center m D i) - center m D j - z‖ := by
  have hN := denominator_pos m D
  by_contra hlt
  rw [not_le] at hlt
  have hs : (cover ^ n) (denominator m D • center m D i) =
      denominator m D • (cover ^ n) (center m D i) := map_smul _ _ _
  have hmem : denominator m D • ((cover ^ n) (center m D i) - center m D j - z) ∈ lattice := by
    rw [smul_sub, smul_sub, ← hs]
    refine sub_mem_lattice (sub_mem_lattice (cover_pow_mem_lattice n
      (denominator_smul_center_mem_lattice m D i)) (denominator_smul_center_mem_lattice m D j)) ?_
    rw [denominator_eq_natCast]
    exact natCast_smul_mem_lattice _ hz
  have hnorm : ‖denominator m D • ((cover ^ n) (center m D i) - center m D j - z)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hN.le]
    calc
      denominator m D * ‖(cover ^ n) (center m D i) - center m D j - z‖ <
          denominator m D * (1 / denominator m D) := mul_lt_mul_of_pos_left hlt hN
      _ = 1 := mul_one_div_cancel hN.ne'
  have h0 := (smul_eq_zero.1 (lattice_norm_lt_one hmem hnorm)).resolve_left hN.ne'
  refine centers_avoid_covering m D i j n hn hij ?_
  change (cover ^ n) (center m D i) - center m D j ∈ lattice
  rw [sub_eq_zero.1 h0]
  exact hz

/-! ## The common radius -/

/-- The common-radius property of a radius `r`, for the `m` centres with the common denominator
`(m + 1) 6^D`: the two conclusions of `SlotGeometry.exists_common_radius`. For every `n ≤ D`,
`J_g^n` maps no point of the sup-norm rectangle of radius `2 r` around the centre `i` to a point
of the one around the centre `j` modulo `ℤ²`, unless `n = 0` and `i = j`; and `J_g^n` is
injective modulo `ℤ²` on each of these rectangles. -/
def IsCommonRadius (m D : ℕ) (r : ℝ) : Prop :=
  (∀ n ≤ D, ∀ i j : Fin m, 0 < n ∨ i ≠ j →
    ∀ x ∈ rectangle (center m D i) (2 * r),
    ∀ y ∈ rectangle (center m D j) (2 * r), ¬ TorusEq ((cover ^ n) x) y) ∧
  (∀ n ≤ D, ∀ i : Fin m,
    ∀ x ∈ rectangle (center m D i) (2 * r),
    ∀ y ∈ rectangle (center m D i) (2 * r),
      TorusEq ((cover ^ n) x) ((cover ^ n) y) → x = y)

/-- **An explicit common radius.** Let `N = (m + 1) 6^D`. Every `r ≤ 1 / (4 N (1 + 6^D))` has the
common-radius property `IsCommonRadius m D r`, for all `m` and `D`. For `r < 0` the rectangles
are empty. `SlotGeometry.exists_common_radius` is the corollary that some `r > 0` has the
property; here `r = 1 / (4 N (1 + 6^D))` is such a radius. The value is not optimized: it comes
from the separation `1 / N` of the centres and the crude bound `‖J_g^n x‖ ≤ 6^n ‖x‖`.

Why it matters: the radius of the slots gets a value. The default library obtains a radius from
the openness of finitely many conditions, with no value.
Proof idea: if `J_g^n` mapped a point `x` near `c_i` to a point `y` near `c_j` modulo `ℤ²`, the
lattice point `J_g^n x - y` would lie within `2 r (1 + 6^D) < 1 / N` of `J_g^n c_i - c_j`, against
`separation`. Two points of one rectangle have images at distance below `1`, so their images
agree modulo `ℤ²` only if they are equal, and `J_g^n` is injective. -/
@[answers zoom : lemma]
theorem common_radius (m D : ℕ) {r : ℝ} (hr : r ≤ 1 / (4 * denominator m D * (1 + 6 ^ D))) :
    IsCommonRadius m D r := by
  have hN := denominator_pos m D
  have hN1 := one_le_denominator m D
  have h6 : (0 : ℝ) < 6 ^ D := by positivity
  have hρ : r * (4 * denominator m D * (1 + 6 ^ D)) ≤ 1 := by
    rwa [le_div_iff₀ (mul_pos (mul_pos (by norm_num) hN) (by positivity))] at hr
  refine ⟨fun n hn i j hij x hx y hy hT ↦ ?_, fun n hn i x hx y hy hT ↦ ?_⟩
  -- Separation: `x` near `c_i`, `y` near `c_j` and `J_g^n x ≡ y` modulo `ℤ²` are impossible.
  · have hx' : ‖x - center m D i‖ ≤ 2 * r := hx
    have hy' : ‖y - center m D j‖ ≤ 2 * r := hy
    have h6n : (6 : ℝ) ^ n ≤ 6 ^ D := pow_le_pow_right₀ (by norm_num) hn
    -- The lattice point `J_g^n x - y` is at distance at least `1 / N` from `J_g^n c_i - c_j`.
    have hsep := separation m D hn hij (z := (cover ^ n) x - y) hT
    have heq : (cover ^ n) (center m D i) - center m D j - ((cover ^ n) x - y) =
        (y - center m D j) - (cover ^ n) (x - center m D i) := by
      rw [map_sub]
      abel
    rw [heq] at hsep
    -- The same distance is at most `2 r + 6^D (2 r)`, which is below `1 / N`.
    have hle : ‖(y - center m D j) - (cover ^ n) (x - center m D i)‖ ≤
        2 * r + 6 ^ D * (2 * r) :=
      (norm_sub_le _ _).trans (add_le_add hy' ((norm_cover_pow_le n _).trans
        (mul_le_mul h6n hx' (norm_nonneg _) h6.le)))
    have h1 : 1 ≤ (2 * r + 6 ^ D * (2 * r)) * denominator m D := by
      rw [← div_le_iff₀ hN]
      exact hsep.trans hle
    linarith
  -- Injectivity: two points of one rectangle with the same image modulo `ℤ²` are equal.
  · have hx' : ‖x - center m D i‖ ≤ 2 * r := hx
    have hy' : ‖y - center m D i‖ ≤ 2 * r := hy
    have hr0 : 0 ≤ r := by linarith [norm_nonneg (x - center m D i)]
    have h6n : (6 : ℝ) ^ n ≤ 6 ^ D := pow_le_pow_right₀ (by norm_num) hn
    -- The points are at distance at most `4 r`, so their images are at distance below `1`.
    have hxy : ‖x - y‖ ≤ 4 * r := by
      calc
        ‖x - y‖ = ‖(x - center m D i) - (y - center m D i)‖ := by
          rw [sub_sub_sub_cancel_right]
        _ ≤ ‖x - center m D i‖ + ‖y - center m D i‖ := norm_sub_le _ _
        _ ≤ 4 * r := by linarith
    have h4 : 4 * r * (1 + 6 ^ D) ≤ 1 :=
      (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) hr0) (by positivity))
        hN1).trans (by linarith)
    have hnorm : ‖(cover ^ n) x - (cover ^ n) y‖ < 1 := by
      rw [← map_sub]
      calc
        ‖(cover ^ n) (x - y)‖ ≤ 6 ^ n * ‖x - y‖ := norm_cover_pow_le n _
        _ ≤ 6 ^ D * (4 * r) := mul_le_mul h6n hxy (norm_nonneg _) h6.le
        _ < 1 := by nlinarith [mul_le_mul_of_nonneg_left h4 h6.le, h6]
    exact cover_pow_injective n (sub_eq_zero.mp (lattice_norm_lt_one hT hnorm))

/-! ## Rectangles along two directions -/

/-- The oriented-slots property of a radius `r`, for the `m` centres with the common denominator
`(m + 1) 6^D` and two directions `a`, `b`: the two conclusions of
`SlotGeometry.exists_oriented_slots`. The lifted supports of the rectangles `c + ξ a + η b`,
`|ξ|, |η| ≤ 2 r`, around the centres `i` and `j` at the covering levels `k` and `k + n`, `n ≤ D`,
are disjoint unless `n = 0` and `i = j`; and each `J_g^n`, `n ≤ D`, is injective modulo `ℤ²` on
each rectangle. -/
def IsSlotRadius (m D : ℕ) (a b : Plane) (r : ℝ) : Prop :=
  (∀ level n, n ≤ D → ∀ i j : Fin m, 0 < n ∨ i ≠ j →
    Disjoint (liftedSupport level (orientedRectangle (center m D i) a b (2 * r)))
      (liftedSupport (level + n) (orientedRectangle (center m D j) a b (2 * r)))) ∧
  (∀ n ≤ D, ∀ i : Fin m,
    ∀ x ∈ orientedRectangle (center m D i) a b (2 * r),
    ∀ y ∈ orientedRectangle (center m D i) a b (2 * r),
      TorusEq ((cover ^ n) x) ((cover ^ n) y) → x = y)

/-- If `R` has the common-radius property `IsCommonRadius m D R`, then `r = R / (1 + ‖a‖ + ‖b‖)`
has the oriented-slots property for the directions `a`, `b`, for all `a` and `b`: the rectangle
`c + ξ a + η b`, `|ξ|, |η| ≤ 2 r`, lies in the sup-norm rectangle of radius `2 R` around `c`.
This is the step from `SlotGeometry.exists_common_radius` to
`SlotGeometry.exists_oriented_slots` in the default library, for a given radius; the proof
adapts the body of that theorem, which hides its radius. -/
theorem IsCommonRadius.isSlotRadius {m D : ℕ} {R : ℝ} (hR : IsCommonRadius m D R)
    (a b : Plane) : IsSlotRadius m D a b (R / (1 + ‖a‖ + ‖b‖)) := by
  have hpos : 0 < 1 + ‖a‖ + ‖b‖ := by positivity
  have hsub (i : Fin m) :
      orientedRectangle (center m D i) a b (2 * (R / (1 + ‖a‖ + ‖b‖))) ⊆
        rectangle (center m D i) (2 * R) := by
    rintro _ ⟨ξ, η, hξ, hη, rfl⟩
    change ‖center m D i + ξ • a + η • b - center m D i‖ ≤ 2 * R
    rw [show center m D i + ξ • a + η • b - center m D i = ξ • a + η • b by abel]
    have hq : 2 * (R / (1 + ‖a‖ + ‖b‖)) * (1 + ‖a‖ + ‖b‖) = 2 * R := by
      field_simp
    calc
      ‖ξ • a + η • b‖ ≤ |ξ| * ‖a‖ + |η| * ‖b‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (ξ • a) (η • b)
      _ ≤ 2 * (R / (1 + ‖a‖ + ‖b‖)) * (1 + ‖a‖ + ‖b‖) := by
        linarith [mul_le_mul_of_nonneg_right hξ (norm_nonneg a),
          mul_le_mul_of_nonneg_right hη (norm_nonneg b), abs_nonneg ξ]
      _ = 2 * R := hq
  refine ⟨fun level n hn i j hij ↦ Set.disjoint_left.mpr ?_,
    fun n hn i x hx y hy ↦ hR.2 n hn i x (hsub i hx) y (hsub i hy)⟩
  rintro Y ⟨x, hx, hYx⟩ ⟨y, hy, hYy⟩
  have hcover := cover_pow_torusEq n hYx
  have hp : (cover ^ n) ((cover ^ level) Y) = (cover ^ (level + n)) Y := by
    rw [Nat.add_comm level n, pow_add, _root_.mul_apply_eq_comp]
  rw [hp] at hcover
  exact hR.1 n hn i j hij x (hsub i hx) y (hsub j hy)
    (torusEq_trans (torusEq_symm hcover) hYy)

/-- The explicit bound `1 / (4 N (1 + 6^D) (1 + ‖a‖ + ‖b‖))` for the slot radius is positive. -/
theorem slotBound_pos (m D : ℕ) (a b : Plane) :
    0 < 1 / (4 * denominator m D * (1 + 6 ^ D) * (1 + ‖a‖ + ‖b‖)) :=
  one_div_pos.2 (mul_pos (mul_pos (mul_pos (by norm_num) (denominator_pos m D)) (by positivity))
    (by positivity))

/-- **An explicit radius for the oriented slots.** Let `N = (m + 1) 6^D`. Every
`r ≤ 1 / (4 N (1 + 6^D) (1 + ‖a‖ + ‖b‖))` has the oriented-slots property
`IsSlotRadius m D a b r`, for all `m`, `D` and all directions `a`, `b`.
`SlotGeometry.exists_oriented_slots` is the corollary that some `r > 0` has the property; the
right-hand side is the radius `R / (1 + ‖a‖ + ‖b‖)` of its proof for `R = 1 / (4 N (1 + 6^D))`.
For `r < 0` the rectangles are empty.

Why it matters: the slots of the construction are rectangles along the two torus directions, so
this is the form of the radius that a slot system needs.
Proof idea: `r (1 + ‖a‖ + ‖b‖)` is a common radius by `common_radius`, and
`IsCommonRadius.isSlotRadius` divides it by `1 + ‖a‖ + ‖b‖` again. -/
theorem oriented_slots (m D : ℕ) (a b : Plane) {r : ℝ}
    (hr : r ≤ 1 / (4 * denominator m D * (1 + 6 ^ D) * (1 + ‖a‖ + ‖b‖))) :
    IsSlotRadius m D a b r := by
  have hpos : 0 < 1 + ‖a‖ + ‖b‖ := by positivity
  have hR : r * (1 + ‖a‖ + ‖b‖) ≤ 1 / (4 * denominator m D * (1 + 6 ^ D)) := by
    rw [← div_div] at hr
    exact (le_div_iff₀ hpos).1 hr
  have h := (common_radius m D hR).isSlotRadius a b
  rwa [mul_div_cancel_right₀ r hpos.ne'] at h

/-! ## The slot system -/

/-- The slot system of a positive radius `r` with the oriented-slots property for the `2250`
colours, the gap `nativeGap h`, `h ≥ 0`, and the directions `vr`, `vt`: its radius is `r`. This
is the step from `SlotGeometry.exists_oriented_slots` to
`PartitionedCovariance.exists_slotSystem` in the default library, for a given radius; the proof
adapts the body of that theorem, which hides its radius. -/
def IsSlotRadius.slotSystem {h : ℝ} {vr vt : Plane} {r : ℝ}
    (hs : IsSlotRadius (Fintype.card Palette) (nativeGap h) vr vt r) (D : ℝ) (hh : 0 ≤ h)
    (hr : 0 < r) : SlotSystem D h vr vt where
  radius := r
  radius_pos := hr
  injective L x hx y hy hxy :=
    hs.2 0 (Nat.zero_le _) (color L) x hx y hy (by simpa using quotient_eq_torusEq hxy)
  disjoint L M hLM := by
    have key (L M : Label) (hc : color L ≠ color M)
        (hle : nativeIndex h L.1 ≤ nativeIndex h M.1)
        (hgap : nativeIndex h M.1 ≤ nativeIndex h L.1 + nativeGap h) :
        Disjoint (liftedSupport (nativeIndex h L.1) (slotSet h r vr vt L))
          (liftedSupport (nativeIndex h M.1) (slotSet h r vr vt M)) := by
      have he := hs.1 (nativeIndex h L.1) (nativeIndex h M.1 - nativeIndex h L.1) (by omega)
        (color L) (color M) (Or.inr hc)
      have hsum : nativeIndex h L.1 + (nativeIndex h M.1 - nativeIndex h L.1) =
          nativeIndex h M.1 := by omega
      simpa only [hsum, slotSet, slotCenter] using he
    have hc := color_proper D hLM
    have hd := nativeIndex_gap h hh hLM.left_positive hLM.right_positive hLM.left_level_le
      hLM.right_level_le
    rcases le_total (nativeIndex h L.1) (nativeIndex h M.1) with hle | hle
    · exact key L M hc hle hd.2
    · exact (key M L hc.symm hle hd.1).symm

/-- **The explicit slot system.** For `h ≥ 0`, every `D` and all directions `vr`, `vt`: the slot
system with the radius `1 / (4 N (1 + 6^G) (1 + ‖vr‖ + ‖vt‖))`, where `G = nativeGap h` and
`N = 2251 · 6^G` is the common denominator of the `2250` centres
(`explicitSlotSystem_radius`). `PartitionedCovariance.exists_slotSystem` is the corollary that a
slot system exists. The radius is not optimized. The construction of the default library does
not use this system: it uses `PartitionedCovariance.constructedSlotSystem`, a choice. For the
two directions of the construction the radius of that choice is below the bound
`SlotRadius.radius_lt`; for arbitrary directions no upper bound is asserted. -/
def explicitSlotSystem (D h : ℝ) (hh : 0 ≤ h) (vr vt : Plane) : SlotSystem D h vr vt :=
  (oriented_slots (Fintype.card Palette) (nativeGap h) vr vt le_rfl).slotSystem D hh
    (slotBound_pos _ _ vr vt)

/-- The radius of the explicit slot system is `1 / (4 N (1 + 6^G) (1 + ‖vr‖ + ‖vt‖))`, where
`G = nativeGap h` and `N = 2251 · 6^G`. -/
theorem explicitSlotSystem_radius (D h : ℝ) (hh : 0 ≤ h) (vr vt : Plane) :
    (explicitSlotSystem D h hh vr vt).radius =
      1 / (4 * denominator (Fintype.card Palette) (nativeGap h) * (1 + 6 ^ nativeGap h) *
        (1 + ‖vr‖ + ‖vt‖)) :=
  rfl

/-! ## The set of the radii -/

/-- The rectangles `c + ξ a + η b`, `|ξ|, |η| ≤ r`, grow with `r`. -/
theorem orientedRectangle_mono (c a b : Plane) {r R : ℝ} (h : r ≤ R) :
    orientedRectangle c a b r ⊆ orientedRectangle c a b R := by
  rintro _ ⟨ξ, η, hξ, hη, rfl⟩
  exact ⟨ξ, η, hξ.trans h, hη.trans h, rfl⟩

/-- The lifted support of a slot grows with the slot. -/
theorem liftedSupport_mono (level : ℕ) {S T : Set Plane} (h : S ⊆ T) :
    liftedSupport level S ⊆ liftedSupport level T := by
  rintro Y ⟨x, hx, hY⟩
  exact ⟨x, h hx, hY⟩

/-- A slot system with a smaller radius: for a slot system `sys` and `0 < r ≤ sys.radius`, the
slot system with the radius `r`. Its slots lie in the slots of `sys`, so they are injective
modulo `ℤ²` and their lifted supports are disjoint for adjacent labels. -/
def shrink {D h : ℝ} {vr vt : Plane} (sys : SlotSystem D h vr vt) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ sys.radius) : SlotSystem D h vr vt where
  radius := r
  radius_pos := hr
  injective L := (sys.injective L).mono (orientedRectangle_mono _ vr vt (by linarith))
  disjoint L M hLM := (sys.disjoint L M hLM).mono
    (liftedSupport_mono _ (orientedRectangle_mono _ vr vt (by linarith)))
    (liftedSupport_mono _ (orientedRectangle_mono _ vr vt (by linarith)))

/-- The set of the radii of the slot systems `SlotSystem D h vr vt`. -/
def radii (D h : ℝ) (vr vt : Plane) : Set ℝ :=
  Set.range fun sys : SlotSystem D h vr vt ↦ sys.radius

/-- Every positive number up to the radius of a slot system is the radius of a slot system: the
set of the radii is an initial segment of the positive numbers. -/
theorem Ioc_subset_radii {D h : ℝ} {vr vt : Plane} (sys : SlotSystem D h vr vt) :
    Set.Ioc 0 sys.radius ⊆ radii D h vr vt :=
  fun _ hr ↦ ⟨shrink sys hr.1 hr.2, rfl⟩

/-! ## The numbers for the directions of the construction -/

/-- The two directions `v_r = (1, 1 - √2)` and `v_t = (√2 - 1, 1)` of the construction have sup
norm `1`. -/
theorem norm_vector (d : TorusInverse.Direction) : ‖TorusInverse.vector d‖ = 1 := by
  have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have habs : |Real.sqrt 2 - 1| ≤ |(1 : ℝ)| := by
    rw [abs_one, abs_le]
    constructor <;> linarith
  cases d
  · change max |(1 : ℝ)| |1 - Real.sqrt 2| = 1
    rw [abs_sub_comm 1 (Real.sqrt 2), max_eq_left habs, abs_one]
  · change max |Real.sqrt 2 - 1| |(1 : ℝ)| = 1
    rw [max_eq_right habs, abs_one]

/-- For the directions `v_r = (1, 1 - √2)`, `v_t = (√2 - 1, 1)` of the construction, `h ≥ 0` and
every `D`, the radius of the explicit slot system is `1 / (12 N (1 + 6^G))`, where
`G = nativeGap h` and `N = 2251 · 6^G`. -/
theorem explicitSlotSystem_radius_vector (D h : ℝ) (hh : 0 ≤ h) :
    (explicitSlotSystem D h hh (TorusInverse.vector .radial)
      (TorusInverse.vector .temporal)).radius =
      1 / (12 * denominator (Fintype.card Palette) (nativeGap h) * (1 + 6 ^ nativeGap h)) := by
  rw [explicitSlotSystem_radius, norm_vector, norm_vector]
  congr 1
  ring

/-- `nativeGap h = 5` for `0 ≤ h ≤ 1/4`: the gap budget
`(4 (1 + h) log 2 + 2 log 5) / log T_g` is above `3` (`SlotRadius.five_le_nativeGap`) and at most
`4`, because `2⁵ · 5² = 800 ≤ (4 + √2)⁴`.

Why it matters: the gap fixes the common denominator of the centres, so it turns the radius of
the explicit slot system into a number.
Proof idea: the lower bound is `SlotRadius.five_le_nativeGap`. For the upper bound,
`log 800 ≤ 4 log (4 + √2)` bounds the gap budget by `4` when `h ≤ 1/4`. -/
theorem nativeGap_eq_five {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 4) : nativeGap h = 5 := by
  refine le_antisymm ?_ (SlotRadius.five_le_nativeGap h0)
  have hs : (141 / 100 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hT : (541 / 100 : ℝ) ≤ coverGrowth := by
    unfold coverGrowth
    linarith
  have hlog : 0 < Real.log coverGrowth := Real.log_pos (by linarith)
  have hpow : (800 : ℝ) ≤ coverGrowth ^ 4 :=
    calc
      (800 : ℝ) ≤ (541 / 100 : ℝ) ^ 4 := by norm_num
      _ ≤ coverGrowth ^ 4 := pow_le_pow_left₀ (by norm_num) hT 4
  have h800 : Real.log 800 = 5 * Real.log 2 + 2 * Real.log 5 := by
    rw [show (800 : ℝ) = 2 ^ 5 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h4 : 5 * Real.log 2 + 2 * Real.log 5 ≤ 4 * Real.log coverGrowth := by
    rw [← h800]
    have := Real.log_le_log (by norm_num) hpow
    rwa [Real.log_pow] at this
  have hbudget : nativeGapBudget h ≤ 4 := by
    unfold nativeGapBudget
    rw [div_le_iff₀ hlog]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hceil : ⌈nativeGapBudget h⌉₊ ≤ 4 := Nat.ceil_le.2 (by exact_mod_cast hbudget)
  unfold nativeGap
  omega

/-- For `0 ≤ h ≤ 1/4` the common denominator of the `2250` centres is
`2251 · 6⁵ = 17,503,776`. -/
theorem denominator_nativeGap {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 4) :
    denominator (Fintype.card Palette) (nativeGap h) = 17503776 := by
  rw [nativeGap_eq_five h0 h1, denominator, palette_card]
  norm_num

/-- **The radius of the explicit slot system for the directions of the construction.** For
`0 ≤ h ≤ 1/4`, every `D` and the directions `v_r = (1, 1 - √2)`, `v_t = (√2 - 1, 1)`, the radius
of the explicit slot system is `1 / (12 · 17,503,776 · 7777) = 1 / 1,633,522,391,424`. The
construction of the default library does not use this system.

Why it matters: a slot system for the directions of the construction exists with a radius that
is a number, about `6.12 × 10⁻¹³`. `NavierStokes.LeiRen.SlotDepth` evaluates the scales of the
pulse bands at this radius.
Proof idea: the two directions have sup norm `1`, so the factor `1 + ‖v_r‖ + ‖v_t‖` is `3`; the
gap is `5` (`nativeGap_eq_five`), so `N = 2251 · 6⁵ = 17,503,776` and `1 + 6⁵ = 7777`. -/
@[answers zoom : example]
theorem explicitSlotSystem_radius_eq (D : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 4) :
    (explicitSlotSystem D h h0 (TorusInverse.vector .radial)
      (TorusInverse.vector .temporal)).radius = 1 / 1633522391424 := by
  rw [explicitSlotSystem_radius_vector, denominator_nativeGap h0 h1, nativeGap_eq_five h0 h1]
  norm_num

/-- The radius of the explicit slot system for the directions of the construction as a decimal
number, for reading: it lies between `6.12 × 10⁻¹³` and `6.13 × 10⁻¹³`, for `0 ≤ h ≤ 1/4` and
every `D`.

Why it matters: this is the decimal value that the texts quote for the explicit radius.
Proof idea: the radius is `1 / 1,633,522,391,424` by `explicitSlotSystem_radius_eq`; the two
inequalities are arithmetic. -/
theorem explicitSlotSystem_radius_numeral (D : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 4) :
    612 / 10 ^ 15 < (explicitSlotSystem D h h0 (TorusInverse.vector .radial)
        (TorusInverse.vector .temporal)).radius ∧
      (explicitSlotSystem D h h0 (TorusInverse.vector .radial)
        (TorusInverse.vector .temporal)).radius < 613 / 10 ^ 15 := by
  rw [explicitSlotSystem_radius_eq D h0 h1]
  constructor <;> norm_num

/-- For `0 ≤ h ≤ 1/4`, every `D` and the directions `v_r`, `v_t` of the construction there is a
slot system with the radius `1 / 1,633,522,391,424`.

Why it matters: this is the existence statement that the texts quote. It does not name the
explicit system, so it can be read without the definitions of this module.
Proof idea: the explicit slot system is a witness, by `explicitSlotSystem_radius_eq`. -/
theorem exists_slotSystem_radius_eq (D : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 4) :
    ∃ sys : SlotSystem D h (TorusInverse.vector .radial) (TorusInverse.vector .temporal),
      sys.radius = 1 / 1633522391424 :=
  ⟨_, explicitSlotSystem_radius_eq D h0 h1⟩

/-- **The attainable radii of slot systems, from both sides.** For `0 ≤ h ≤ 1/4`, every `D`,
the fixed centres of the library and the directions `v_r = (1, 1 - √2)`, `v_t = (√2 - 1, 1)` of
the construction, the set of the radii of the slot systems contains the interval
`(0, 1 / 1,633,522,391,424]` and lies in the interval `(0, 9 / (17,503,776 (16 - 8 √2)))`. So
every positive radius up to the explicit value is attained; this is not a lower bound for the
radius of every slot system, and it says nothing about the radius of the system that the
construction chooses beyond the upper bound, which is `SlotRadius.radius_lt`. The two ends are
about `6.12 × 10⁻¹³` and `1.0972 × 10⁻⁷`; neither is claimed to be sharp.

Why it matters: it places the supremum of the radii of the slot systems between two numbers.
The radius of the system that the construction chooses is below the right end, and every radius
up to `1 / 1,633,522,391,424` is available.
Proof idea: the first inclusion shrinks the explicit slot system (`Ioc_subset_radii` with
`explicitSlotSystem_radius_eq`); the second is `SlotRadius.radius_lt`. -/
@[answers zoom : lemma]
theorem Ioc_subset_radii_subset_Ioo (D : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 4) :
    Set.Ioc 0 (1 / 1633522391424) ⊆
        radii D h (TorusInverse.vector .radial) (TorusInverse.vector .temporal) ∧
      radii D h (TorusInverse.vector .radial) (TorusInverse.vector .temporal) ⊆
        Set.Ioo 0 (9 / (17503776 * (16 - 8 * Real.sqrt 2))) := by
  refine ⟨?_, ?_⟩
  · rw [← explicitSlotSystem_radius_eq D h0 h1]
    exact Ioc_subset_radii _
  · rintro _ ⟨sys, rfl⟩
    exact ⟨sys.radius_pos, SlotRadius.radius_lt h0 sys⟩

/-! ## The existence statements of the default library

The first two examples check that `IsCommonRadius` and `IsSlotRadius` are the conclusions of
`SlotGeometry.exists_common_radius` and `SlotGeometry.exists_oriented_slots`. The last three
prove the statements of the three existence results of the default library from this file. -/

example (m D : ℕ) : ∃ r : ℝ, 0 < r ∧ IsCommonRadius m D r := exists_common_radius m D

example (m D : ℕ) (a b : Plane) : ∃ r : ℝ, 0 < r ∧ IsSlotRadius m D a b r :=
  exists_oriented_slots m D a b

example : type_of% exists_common_radius := fun m D ↦
  ⟨1 / (4 * denominator m D * (1 + 6 ^ D)),
    one_div_pos.2 (mul_pos (mul_pos (by norm_num) (denominator_pos m D)) (by positivity)),
    common_radius m D le_rfl⟩

example : type_of% exists_oriented_slots := fun m D a b ↦
  ⟨_, slotBound_pos m D a b, oriented_slots m D a b le_rfl⟩

example : type_of% exists_slotSystem := fun D h hh vr vt ↦ ⟨explicitSlotSystem D h hh vr vt⟩

end NavierStokes.LeiRen.ExplicitSlots

end
