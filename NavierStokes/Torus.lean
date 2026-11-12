/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Tactic.Positivity
public import Core.Geometry.EuclideanNotation
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Section 6: the auxiliary torus and separated oscillatory supports

Section 6 of the paper builds the geometry that holds the waves of Section 7. We add a periodic
variable `Y ∈ T² = ℝ²/ℤ²` and read fields along the evaluation map `Y = v_r r^{d_r} + v_t t`
(mod `ℤ²`) of (6.3), where `v_r, v_t` are the eigenvectors of the covering matrix
`J_g = [[3, 1], [1, 5]]` for its eigenvalues `Λ_g = 4 - √2 < T_g = 4 + √2` (6.2). On the dyadic
charts of §6.1, §6.2 gives each label a slow cutoff and an auxiliary rectangle, with rectangles
disjoint whenever the slow supports meet (Lemma 6.1); §6.3 reads overlapping bands on one common
torus (Lemma 6.2) and bounds the labels met at a point (Lemma 6.3); and §6.4 defines the
coefficient classes and their product and derivative rules (Definitions 6.4 and 6.5,
Proposition 6.6). Section 7 solves its pulse equations in these rectangles and measures its waves
in these classes, and Section 8 inverts the two torus directions to build the mean corrections.

## How it works

We work in dyadic charts in which `q` is comparable to a fixed scale `Q`. Along the evaluation map a
time derivative becomes a fast derivative along `v_t`, while a radial derivative picks up a much
smaller multiple of the derivative along `v_r`. The reason is that the covering matrix stretches its
two eigenvectors at different rates: a band-dependent power of it makes the fast time factor
comparable to `1/S*`, and the radial factor then costs only the small power `ε^{-κ_s}`. To keep
distinct waves from interacting, we join two labels when their slow supports meet, color this graph
of bounded degree with finitely many colors, choose one center per color so that bounded covering
powers never map a center onto a center apart from the identity on each center, and take one radius
so small that the enlarged rectangles stay disjoint after every relevant covering. Products of waves
with distinct labels then vanish identically, so only the harmonics of one label survive the
averages of Section 7. Overlapping bands differ by a bounded number of covering powers, so their
fields can all be read on the torus of the coarsest band, with bounded derivative factors and the
same Haar averages. Finally, the classes measure a coefficient by a power of `ε`, polynomial losses
in `S*` and in the inverse distance to the shell edges, and the flat edge weight `ζ` (for waves,
`√ζ` times the pulse envelope); products add the exponents, and among the normalized derivatives
only the radial one loses, by `κ_s`.

## Main definitions

* `cover`: the covering matrix `J_g` of (6.2), acting on the plane `ℝ²`.
* `center`: the color centers `((i+1)/((m+1)6^D), 0)` of Step 2 of the proof of Lemma 6.1.
* `TorusEq`: equality modulo `ℤ²`.
* `rectangle`, `orientedRectangle`: closed rectangles in the sup norm and along two given
  directions, such as `v_r, v_t` in (6.10).
* `liftedSupport`: the preimage of a slot under a covering power, as `R_γ^{abs}` in (6.10).

## Main results

§6.1, charts and derivatives after phase evaluation:

* `ChartScales.timeCoefficient_bounds`, `ChartScales.radialCoefficient_bounds`: the comparisons
  `c_i ≍ S*^{-1}` and `M_i ≍ ε^{-κ_s} S*^{-ρ_g}` of (6.6), with explicit constants.
* `DiophantineGraph.radial_reciprocal_bound`, `DiophantineGraph.time_reciprocal_bound`: the
  small-divisor bounds (6.7) for `v_r` and `v_t`.

§6.2, slow cutoffs and disjoint auxiliary rectangles:

* `SquaredPartition.dyadicMask_sum_sq`, `SquaredPartition.physicalSlowMask_sum_sq`: the squared
  partitions from which the slow cutoffs (6.9) are built.
* `SlotColoring.nativeIndex_gap`, `SlotColoring.color_proper`: Steps 1 and 2 of the proof of
  Lemma 6.1, the bound `Δ_max` of (6.14) and a proper coloring of the graph with 2250 colors.
* `centers_avoid_covering`: Step 2, the constraints (6.15) for the explicit centers.
* `exists_common_radius`, `exists_oriented_slots`: Step 3, one radius for which the enlarged
  rectangles satisfy (6.13) and are injectively parametrized.
* `PartitionedCovariance.exists_slotSystem`: Lemma 6.1 for all labels at once, slots of one
  radius, injective modulo `ℤ²`, with disjoint lifted supports for adjacent labels.
* `PartitionedCovariance.SlotSystem.wave_cross_zero`: waves of distinct labels carrying their slow
  cutoffs and supported on their slots have vanishing products, the identity after Lemma 6.1.

§6.3, a common torus for overlapping bands:

* `PhysicalWaveSum.downLift_jet_bound`, `PhysicalWaveSum.common_stripped_physical_bound`: the
  bounded derivative factors of Lemma 6.2 for a change of cover, and the physical jets they give.
* `TorusAverages.squareAverage_covering_iterate`: the agreement (6.19) of Haar averages.
* `CommonCoverSolve.LinearData.copySolve_deck`: for a periodic source, a solve along the path
  (6.21) is unchanged by a deck translation that reindexes the copy, so it descends to the common
  torus.
* `LabelSumBounds.finite_sum_jet_bound`, `PhysicalWaveSum.waveRegion_card_le`: the pointwise
  count of Lemma 6.3 in the form used: the jets of a label sum are at most `2250` times the largest
  jet bound, and at most `2250(2H + 1)` wave indices have a region containing a given point.

§6.4, coefficient bounds and their algebra:

* `WeightedClasses.MeanClass`, `WeightedClasses.WaveClass`: the classes `M_α` of
  Definition 6.4, (6.24), and `W_α` of Definition 6.5, (6.29).
* `WeightedClasses.MemClass.bilinear`, `WeightedClasses.MeanClass.bilinear`: the product rules
  (6.30) of Proposition 6.6.
* `WeightedClasses.MemClass.graphDerivative`: the loss `κ_s` of the radial derivative in (6.32).
* `HarmonicFields.angularMean_product`: the angular average of a product within one label,
  Step 2 of the proof of Proposition 6.6.

## Layout

§6.1:

* `NavierStokes.Torus.Charts`: the chart scales (6.1)–(6.6), the bounds (6.7), the radial speed
  of (6.3), the slot phase of (7.3) in slot coordinates, four polar charts, and gluing of
  compatible band formulas.
* `NavierStokes.Torus.Coordinates`: jets of the evaluation map (6.3) with the graph losses
  (9.19), and the angular coordinate of the averages in Proposition 8.1.
* `NavierStokes.Torus.Residual`: the Navier–Stokes residual of a scaled graph pullback, in the
  normalization of §6.1 and in both orders of the slow coordinates.
* `NavierStokes.Torus.Inverse`: smooth Fourier series on `T²` and inversion of the derivatives
  along `v_r` and `v_t` on zero-mean functions, for Lemmas 8.2 and 8.6.
* `NavierStokes.Torus.FourierAliasBounds`: uniform seminorm bounds for exact Fourier aliases,
  from the finite loss of the inverse, for the flatness (8.8) of the cutoff remainder.

§6.2:

* `NavierStokes.Torus.Patches`: the squared partitions in `q` and on the slow-coordinate grids,
  and the chart `C_ℓ`.
* `NavierStokes.Torus.Coloring`: the labels (6.8), their graph and explicit coloring, and the
  bound (6.14).

§6.3:

* `NavierStokes.Torus.Averages`: Haar averages under the covering, (6.19), and the covariance
  column (7.27) of a periodized slot field.
* `NavierStokes.Torus.CommonCover`: the path `H_w` of (6.21)–(6.22), uniform jets on a common
  cover, and slot solves that descend to it.
* `NavierStokes.Torus.FourierAlias`: the normalized torus mean and its commutation with radial
  integrals.

§6.4:

* `NavierStokes.Torus.Harmonics`: finite integer-harmonic fields and their calculus, angular
  averages of products within one label (Step 2 of the proof of Proposition 6.6), the grouping
  of the residual by label and harmonic, and its change under mean and wave updates.
* `NavierStokes.Torus.Labels`: preservation of the wave support convention that closes §6.4.

## Implementation notes

The paper colors the graph of Step 1 greedily and picks rational centers in an open dense set.
We make both choices explicit. A label is colored by its band modulo 9, its grid coordinates
modulo 5 and its sign, which gives 2250 colors. The centers `((i+1)/((m+1)6^D), 0)` lie on the
first axis. Since `‖J_g x‖ ≤ 6‖x‖` in the sup norm and `J_g` keeps the first coordinate positive
and the second nonnegative, every image `J_g^n c_i` with `n ≤ D` lies in `(0, 1) × [0, 1)`,
where equality modulo `ℤ²` is equality. The centers are distinct, and `J_g^n` with `n ≥ 1` moves
them off the first axis, which gives (6.15). Continuity of the finitely many constraints at the
centers then gives one radius for sup-norm rectangles, and rectangles along any two directions
`a, b` follow with the radius divided by `1 + ‖a‖ + ‖b‖`.

Our bound on the covering indices is `Δ_max = ⌈(4(1+h) log 2 + 2 log 5)/log T_g⌉ + 1`, valid
for all bands `ℓ ≥ 1` at distance at most four: the term `2 log 5` bounds the change of
`2 log ℓ`, where the paper uses the mean value theorem and `8/ℓ₀`.

The count `14^Δ` of lifts in Lemma 6.2 is not stated: solves on the common torus use the deck
translations directly, and the agreement of Haar averages is proved for continuous periodic
fields from the covering being a surjective homomorphism of the torus. Of Lemma 6.3 we prove the
pointwise count, in the form used for sums; the counts `C_B S_ℓ^9` and `C_{I_R} S_ℓ^3` are not
stated. The classes of `WeightedClasses` record smoothness on an open strip and the bounds of all
orders, with one common degree for `S*` and `δ⁻¹`; the support, descent (6.20) and angular
conditions of Definitions 6.4 and 6.5 are not part of them.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Sections 6.1 to 6.4: Lemmas 6.1 to 6.3, Definitions 6.4 and 6.5 and Proposition 6.6, with Steps 2
  and 3 of the proof of Lemma 6.1 for the centers of (6.15) and the disjointness (6.13).
-/

public section

noncomputable section

namespace NavierStokes.SlotGeometry

open Set
open scoped Topology

/-- The covering matrix `J_g = [[3, 1], [1, 5]]` of (6.2). -/
def cover : Plane →L[ℝ] Plane :=
  (3 • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ + 5 • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- `J_g(x₁, x₂) = (3x₁ + x₂, x₁ + 5x₂)`. -/
@[simp] theorem cover_apply (x : Plane) :
    cover x = (3 * x.1 + x.2, x.1 + 5 * x.2) := by
  simp [cover]

/-- Every power of `J_g` is injective. -/
private theorem cover_pow_injective (n : ℕ) :
    Function.Injective (cover ^ n : Plane →L[ℝ] Plane) := by
  induction n with
  | zero => simpa using Function.injective_id
  | succ n ih =>
      intro x y h
      rw [pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp] at h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [cover_apply] at h1 h2
      exact ih (Prod.ext (by linarith) (by linarith))

/-- `‖J_g^n x‖ ≤ 6ⁿ‖x‖`. -/
theorem norm_cover_pow_le (n : ℕ) (x : Plane) :
    ‖(cover ^ n) x‖ ≤ (6 : ℝ) ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, pow_succ']
      calc
        ‖cover ((cover ^ n) x)‖ ≤ 6 * ‖(cover ^ n) x‖ := by
          set y := (cover ^ n) x
          have hx : |y.1| ≤ ‖y‖ := le_max_left _ _
          have hy : |y.2| ≤ ‖y‖ := le_max_right _ _
          rw [cover_apply]
          refine max_le ((abs_add_le _ _).trans ?_) ((abs_add_le _ _).trans ?_) <;>
            rw [abs_mul] <;> norm_num <;> linarith [norm_nonneg y]
        _ ≤ 6 * ((6 : ℝ) ^ n * ‖x‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by ring

/-- `J_g^n` maps `{x₁ > 0, x₂ ≥ 0}` into itself. -/
private theorem cover_pow_positive (n : ℕ) (x : Plane) (hx : 0 < x.1) (hy : 0 ≤ x.2) :
    0 < ((cover ^ n) x).1 ∧ 0 ≤ ((cover ^ n) x).2 := by
  induction n with
  | zero => simpa using And.intro hx hy
  | succ n ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, cover_apply]
      dsimp
      constructor <;> linarith [ih.1, ih.2]

/-- The common denominator `(m + 1)6^D` of the centers. -/
def denominator (m D : ℕ) : ℝ := ((m : ℝ) + 1) * (6 : ℝ) ^ D

/-- The denominator is positive. -/
private theorem denominator_pos (m D : ℕ) : 0 < denominator m D := by cas

/-- Explicit rational centers: they lie on the horizontal line `Y₂ = 0`. -/
def center (m D : ℕ) (i : Fin m) : Plane :=
  (((i.val : ℝ) + 1) / denominator m D, 0)

/-- The centers have positive first coordinate. -/
private theorem center_first_pos (m D : ℕ) (i : Fin m) : 0 < (center m D i).1 := by
  exact div_pos (by positivity) (denominator_pos m D)

/-- The integer lattice `ℤ²` in `ℝ²`. -/
@[expose]
def lattice : Set Plane := (Set.range (Int.cast : ℤ → ℝ)) ×ˢ (Set.range (Int.cast : ℤ → ℝ))

/-- Equality on the torus, stated on its universal cover. -/
@[expose] def TorusEq (x y : Plane) : Prop := x - y ∈ lattice

/-- The only lattice point of sup norm less than 1 is `0`. -/
private theorem lattice_norm_lt_one {x : Plane} (hx : x ∈ lattice) (hn : ‖x‖ < 1) : x = 0 := by
  rcases hx with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have h1 : |(a : ℝ)| < 1 := by rw [ha]; exact (le_max_left _ _).trans_lt hn
  have h2 : |(b : ℝ)| < 1 := by rw [hb]; exact (le_max_right _ _).trans_lt hn
  have ha0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h1)
  have hb0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h2)
  exact Prod.ext (by simp [← ha, ha0]) (by simp [← hb, hb0])

/-- `‖J_g^n c_i‖ < 1` for `n ≤ D`. -/
private theorem cover_center_norm_lt_one (m D : ℕ) (i : Fin m) (n : ℕ) (hn : n ≤ D) :
    ‖(cover ^ n) (center m D i)‖ < 1 := by
  calc
    ‖(cover ^ n) (center m D i)‖ ≤ (6 : ℝ) ^ n * ‖center m D i‖ := norm_cover_pow_le _ _
    _ ≤ (6 : ℝ) ^ D * ‖center m D i‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (norm_nonneg _)
    _ = ((i.val : ℝ) + 1) / ((m : ℝ) + 1) := by
      have h0 := center_first_pos m D i
      change _ * max |(center m D i).1| |(0 : ℝ)| = _
      rw [abs_zero, abs_of_pos h0, max_eq_left h0.le]
      unfold center denominator
      dsimp
      field_simp
    _ < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.add_lt_add_right i.isLt 1)

/-- The centers satisfy (6.15): `J_g^n c_i ≢ c_j (mod ℤ²)` for `n ≤ D` unless `n = 0` and
`i = j`. -/
theorem centers_avoid_covering (m D : ℕ) (i j : Fin m) (n : ℕ) (hn : n ≤ D)
    (hij : 0 < n ∨ i ≠ j) : ¬ TorusEq ((cover ^ n) (center m D i)) (center m D j) := by
  intro h
  have hi := cover_pow_positive n (center m D i) (center_first_pos m D i) le_rfl
  have hx := cover_center_norm_lt_one m D i n hn
  have hy : ‖center m D j‖ < 1 := by
    simpa using cover_center_norm_lt_one m D j 0 (Nat.zero_le D)
  have hj0 := center_first_pos m D j
  have hx1 : ((cover ^ n) (center m D i)).1 < 1 :=
    lt_of_le_of_lt (le_trans (le_abs_self _) (le_max_left _ _)) hx
  have hx2 : ((cover ^ n) (center m D i)).2 < 1 :=
    lt_of_le_of_lt (le_trans (le_abs_self _) (le_max_right _ _)) hx
  have hy1 : (center m D j).1 < 1 := lt_of_le_of_lt (le_trans (le_abs_self _) (le_max_left _ _)) hy
  have heq : (cover ^ n) (center m D i) = center m D j := by
    refine sub_eq_zero.mp (lattice_norm_lt_one h ?_)
    change max |_ - _| |_ - (0 : ℝ)| < 1
    rw [max_lt_iff, abs_lt, abs_lt]
    constructor <;> constructor <;> dsimp only [center] at * <;> linarith [hi.1, hi.2]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine hij.resolve_left (lt_irrefl 0) (Fin.ext ?_)
    have h1 := congrArg Prod.fst heq
    simp only [pow_zero, one_apply_eq_self, center] at h1
    exact_mod_cast add_right_cancel ((div_left_inj' (denominator_pos m D).ne').mp h1)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hp := cover_pow_positive k (center m D i) (center_first_pos m D i) le_rfl
    rw [pow_succ', _root_.mul_apply_eq_comp] at heq
    have h2 := congrArg Prod.snd heq
    rw [cover_apply] at h2
    change _ = (0 : ℝ) at h2
    linarith [hp.1, hp.2]

/-- Closed rectangles in the product supremum norm. -/
def rectangle (c : Plane) (r : ℝ) : Set Plane := {x | ‖x - c‖ ≤ r}

/-- Perturbations `(e₁, e₂)` of two centers that keep the constraint (6.15) for `(n, i, j)`. -/
private def separationOffsets (m D : ℕ) (n : Fin (D + 1)) (i j : Fin m) :
    Set (Plane × Plane) :=
  if 0 < n.val ∨ i ≠ j then
    {e | ¬ TorusEq ((cover ^ n.val) (center m D i + e.1)) (center m D j + e.2)}
  else Set.univ

/-- Pairs of perturbations whose difference has `‖J_g^n(e₁ - e₂)‖ < 1`. -/
private def injectiveOffsets (n : ℕ) : Set (Plane × Plane) :=
  {e | ‖(cover ^ n) (e.1 - e.2)‖ < 1}

/-- Perturbation pairs satisfying all the constraints for `n ≤ D` and all colors. -/
private def safeOffsets (m D : ℕ) : Set (Plane × Plane) :=
  (⋂ n : Fin (D + 1), injectiveOffsets n.val) ∩
    (⋂ n : Fin (D + 1), ⋂ i : Fin m, ⋂ j : Fin m, separationOffsets m D n i j)

/-- Lemma 6.1, Step 3 of its proof, for the explicit centers: there is one `r > 0` such that, for
every `n ≤ D`, `J_g^n` maps no point of the sup-norm rectangle of radius `2r` around center `i`
into the one around center `j` modulo `ℤ²` unless `n = 0` and `i = j`, and `J_g^n` is injective
modulo `ℤ²` on each of these rectangles. Through `exists_oriented_slots` they give the disjointness
(6.13) of the enlarged rectangles and the injectivity of their parametrization. -/
theorem exists_common_radius (m D : ℕ) :
    ∃ r : ℝ, 0 < r ∧
      (∀ n ≤ D, ∀ i j : Fin m, 0 < n ∨ i ≠ j →
        ∀ x ∈ rectangle (center m D i) (2 * r),
        ∀ y ∈ rectangle (center m D j) (2 * r), ¬ TorusEq ((cover ^ n) x) y) ∧
      (∀ n ≤ D, ∀ i : Fin m,
        ∀ x ∈ rectangle (center m D i) (2 * r),
        ∀ y ∈ rectangle (center m D i) (2 * r),
          TorusEq ((cover ^ n) x) ((cover ^ n) y) → x = y) := by
  have hsep (n : Fin (D + 1)) (i j : Fin m) : IsOpen (separationOffsets m D n i j) := by
    unfold separationOffsets
    split_ifs
    · have hc : Continuous (fun e : Plane × Plane ↦
          (cover ^ n.val) (center m D i + e.1) - (center m D j + e.2)) :=
        (((cover ^ n.val).continuous).comp (continuous_const.add continuous_fst)).sub
          (continuous_const.add continuous_snd)
      exact ((Int.isClosedEmbedding_coe_real.isClosed_range.prod
        Int.isClosedEmbedding_coe_real.isClosed_range).preimage hc).isOpen_compl
    · exact isOpen_univ
  have hopen : IsOpen (safeOffsets m D) :=
    (isOpen_iInter_of_finite fun n : Fin (D + 1) ↦
      isOpen_lt ((cover ^ n.val).continuous.comp (continuous_fst.sub continuous_snd)).norm
        continuous_const).inter
    (isOpen_iInter_of_finite fun n ↦ isOpen_iInter_of_finite fun i ↦
      isOpen_iInter_of_finite fun j ↦ hsep n i j)
  have hzero : (0 : Plane × Plane) ∈ safeOffsets m D := by
    refine ⟨mem_iInter.mpr fun n ↦ by simp [injectiveOffsets],
      mem_iInter.mpr fun n ↦ mem_iInter.mpr fun i ↦ mem_iInter.mpr fun j ↦ ?_⟩
    unfold separationOffsets
    split_ifs with hh
    · simpa only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, add_zero] using
        centers_avoid_covering m D i j n.val (Nat.le_of_lt_succ n.isLt) hh
    · exact mem_univ _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  have hoffsets (e : Plane × Plane) (h1 : ‖e.1‖ ≤ 2 * (ε / 4)) (h2 : ‖e.2‖ ≤ 2 * (ε / 4)) :
      e ∈ safeOffsets m D := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_zero, Prod.norm_def]
    exact max_lt (by linarith) (by linarith)
  refine ⟨ε / 4, by linarith, ?_, ?_⟩
  · intro n hn i j hij x hx y hy
    let n' : Fin (D + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
    have he := hoffsets (x - center m D i, y - center m D j) hx hy
    have hs := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp he.2 n') i) j
    change (x - center m D i, y - center m D j) ∈
      separationOffsets m D n' i j at hs
    have hcx : center m D i + (x - center m D i) = x := by abel
    have hcy : center m D j + (y - center m D j) = y := by abel
    simpa only [separationOffsets, n', hij, ite_eq_left, Set.mem_ofPred_eq, hcx, hcy] using hs
  · intro n hn i x hx y hy hxy
    let n' : Fin (D + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
    have he := hoffsets (x - center m D i, y - center m D i) hx hy
    have hi := mem_iInter.mp he.1 n'
    change ‖(cover ^ n) ((x - center m D i) - (y - center m D i))‖ < 1 at hi
    have hsub : (x - center m D i) - (y - center m D i) = x - y := by abel
    rw [hsub, map_sub] at hi
    exact cover_pow_injective n (sub_eq_zero.mp (lattice_norm_lt_one hxy hi))

/-- Torus equality is symmetric. -/
theorem torusEq_symm {x y : Plane} (h : TorusEq x y) : TorusEq y x := by
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact ⟨⟨-a, by rw [Int.cast_neg, ha, Prod.fst_sub, Prod.fst_sub, neg_sub]⟩,
    ⟨-b, by rw [Int.cast_neg, hb, Prod.snd_sub, Prod.snd_sub, neg_sub]⟩⟩

/-- Torus equality is transitive. -/
private theorem torusEq_trans {x y z : Plane} (hxy : TorusEq x y) (hyz : TorusEq y z) :
    TorusEq x z := by
  rcases hxy with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases hyz with ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
  exact ⟨⟨a + c, by rw [Int.cast_add, ha, hc, ← Prod.fst_add, sub_add_sub_cancel]⟩,
    ⟨b + d, by rw [Int.cast_add, hb, hd, ← Prod.snd_add, sub_add_sub_cancel]⟩⟩

/-- Powers of `J_g` preserve torus equality. -/
private theorem cover_pow_torusEq (n : ℕ) {x y : Plane} (h : TorusEq x y) :
    TorusEq ((cover ^ n) x) ((cover ^ n) y) := by
  have hc {x y : Plane} (h : TorusEq x y) : TorusEq (cover x) (cover y) := by
    rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨3 * a + b, ?_⟩, ⟨a + 5 * b, ?_⟩⟩ <;>
    · push_cast
      simp only [Prod.fst_sub, Prod.snd_sub, cover_apply]
      dsimp at ha hb ⊢
      linarith
  induction n with
  | zero => simpa using h
  | succ n ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
      exact hc ih

/-- All periodically reindexed copies of a native slot, on the absolute lift. -/
@[expose] def liftedSupport (level : ℕ) (slot : Set Plane) : Set Plane :=
  {Y | ∃ x ∈ slot, TorusEq ((cover ^ level) Y) x}

/-- A rectangle in any two prescribed auxiliary directions. -/
@[expose] def orientedRectangle (c a b : Plane) (r : ℝ) : Set Plane :=
  {x | ∃ ξ η : ℝ, |ξ| ≤ r ∧ |η| ≤ r ∧ x = c + ξ • a + η • b}

/-- The separation of `exists_common_radius` for rectangles `c + ξa + ηb`, `|ξ|, |η| ≤ 2r`,
along any two directions, in particular `v_r, v_t` of (6.2): the lifted supports around centers
`i` and `j` at covering levels `k` and `k + n`, `n ≤ D`, are disjoint unless `n = 0` and `i = j`,
as in (6.13) for the rectangles (6.10), and each `J_g^n`, `n ≤ D`, is injective modulo `ℤ²` on
each rectangle. One radius works for all colors and levels. -/
theorem exists_oriented_slots (m D : ℕ) (a b : Plane) :
    ∃ r : ℝ, 0 < r ∧
      (∀ level n, n ≤ D → ∀ i j : Fin m, 0 < n ∨ i ≠ j →
        Disjoint (liftedSupport level (orientedRectangle (center m D i) a b (2 * r)))
          (liftedSupport (level + n) (orientedRectangle (center m D j) a b (2 * r)))) ∧
      (∀ n ≤ D, ∀ i : Fin m,
        ∀ x ∈ orientedRectangle (center m D i) a b (2 * r),
        ∀ y ∈ orientedRectangle (center m D i) a b (2 * r),
          TorusEq ((cover ^ n) x) ((cover ^ n) y) → x = y) := by
  obtain ⟨R, hR, hsep, hinj⟩ := exists_common_radius m D
  let r := R / (1 + ‖a‖ + ‖b‖)
  have hr : 0 < r := div_pos hR (by positivity)
  have hsub (i : Fin m) : orientedRectangle (center m D i) a b (2 * r) ⊆
      rectangle (center m D i) (2 * R) := by
    rintro _ ⟨ξ, η, hξ, hη, rfl⟩
    change ‖center m D i + ξ • a + η • b - center m D i‖ ≤ 2 * R
    rw [show center m D i + ξ • a + η • b - center m D i = ξ • a + η • b by abel]
    have hq : 2 * r * (1 + ‖a‖ + ‖b‖) = 2 * R := by
      simp only [r]; field_simp
    calc
      ‖ξ • a + η • b‖ ≤ |ξ| * ‖a‖ + |η| * ‖b‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (ξ • a) (η • b)
      _ ≤ 2 * r * (1 + ‖a‖ + ‖b‖) := by
        nlinarith [mul_le_mul_of_nonneg_right hξ (norm_nonneg a),
          mul_le_mul_of_nonneg_right hη (norm_nonneg b)]
      _ = 2 * R := hq
  refine ⟨r, hr, fun level n hn i j hij ↦ Set.disjoint_left.mpr ?_,
    fun n hn i x hx y hy ↦ hinj n hn i x (hsub i hx) y (hsub i hy)⟩
  rintro Y ⟨x, hx, hYx⟩ ⟨y, hy, hYy⟩
  have hcover := cover_pow_torusEq n hYx
  have hp : (cover ^ n) ((cover ^ level) Y) = (cover ^ (level + n)) Y := by
    rw [Nat.add_comm level n, pow_add, _root_.mul_apply_eq_comp]
  rw [hp] at hcover
  exact hsep n hn i j hij x (hsub i hx) y (hsub j hy) (torusEq_trans (torusEq_symm hcover) hYy)

end NavierStokes.SlotGeometry
