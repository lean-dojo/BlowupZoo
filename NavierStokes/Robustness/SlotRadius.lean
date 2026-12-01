/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Waves
import Questions.NavierStokes

/-!
# The common radius of a slot system is below `1.1 × 10⁻⁷`

## Motivation

Question `zoom` (Hou's fifth question): what would a simulation that keeps the symmetry and
zooms into the blowup have to resolve? One part of the answer is how deep the first band of
waves lies (thought experiment `depth`). That depth depends on a small number of the
construction: the common radius `r₀` of the rectangles that keep overlapping waves apart. This
module asks: how small must `r₀` be, for the centres that this library chooses?

## The idea

Waves that overlap in space are kept apart in an auxiliary plane: each gets a rectangle, and
adjacent waves get disjoint rectangles. All rectangles have the same half-size, a multiple of
the common radius, and their centres lie on one line at spacings that the number of colours
fixes. So two adjacent waves whose centres are close force the radius to be small, because
rectangles that are too large around close centres meet.

In the paper and in this library: Lemma 6.1 of the Navier–Stokes paper separates overlapping
wave labels on an auxiliary torus. Every label gets a rectangle of half-size `2 r₀` along
`v_r = (1, 1 - √2)` and `v_t = (√2 - 1, 1)` around a centre that depends on its colour, and
adjacent labels get disjoint rectangles. The paper colours the labels greedily and takes any
rational centres that satisfy (6.15). This library makes both choices explicit: `2250` colours,
and the centre `((c + 1) / (2251 · 6^Δ), 0)` for the colour `c < 2250`, with `Δ = nativeGap h`
(`PartitionedCovariance.SlotSystem`). The common radius `r₀` comes from an existence statement
(finitely many open conditions at the centres) and is not numerically specified. This module
bounds it from above, for every slot system with these centres and directions.

The proof: among the ten colours `0, …, 9` two have the same band residue modulo `9`, by the
pigeonhole principle. Two labels of one band with these colours and grid points in
`{0, …, 4}³` are adjacent: their enlarged boxes share the midpoint of the two grid points. Their
slots are disjoint, because the lifted supports at a common level are disjoint and the covering
matrix `J_g` is onto. The two centres lie on the horizontal axis at distance
`δ ≤ 9 / 17,503,776`, and the rectangles of half-size `2 r₀` around them share the midpoint as
soon as `δ ≤ r₀ (16 - 8 √2)`.

## Main results

* **family** `NavierStokes.SlotRadius.five_le_nativeGap`: `5 ≤ nativeGap h` for every `h ≥ 0`, so
  the centres are multiples of `1 / 17,503,776` or finer.
* **family** `NavierStokes.SlotRadius.exists_adj_close`: for every `D` there are two adjacent
  labels of one band whose colours `c < c'` satisfy `c' ≤ c + 9`.
* **family** `NavierStokes.SlotRadius.radius_lt`: for `h ≥ 0` and every `D`, every slot system
  `SlotSystem D h v_r v_t` with the `2250` colours, the centres and the directions of this
  library has `radius < 9 / (17,503,776 · (16 - 8 √2))`.
* **family** `NavierStokes.SlotRadius.radius_lt_numeral`: this number is less than
  `1.0973 × 10⁻⁷`, so `radius < 1.0973 × 10⁻⁷`.

## Relations

* Uses the colouring and the slot systems of the default library (`SlotColoring`,
  `PartitionedCovariance.SlotSystem`, module `NavierStokes.Waves`).
* Inside the module: `radius_lt_numeral` is a corollary of `radius_lt`. `radius_lt` uses
  `exists_adj_close`, `disjoint_of_liftedSupport`, `rectangle_inter_nonempty` and
  `five_le_nativeGap`.
* Used later: `NavierStokes.FirstBand.M_lower_of_slots` turns `radius_lt` into the lower bound
  `4,557,000` for the constant `M` of the prepared geometry. From it follow
  `NavierStokes.FirstBand.firstBand_lower` (every pulse band is at least `5 × 10⁶⁹`), the rest
  time of `NavierStokesR3.breakdown_refined` and
  `NavierStokes.SlotScale.selected_lam_mul_length_ge`.
  `NavierStokes.Experiments.Orders.selected_slot_ratio_le` uses `radius_lt`.
  `NavierStokes.LeiRen.ExplicitSlots.Ioc_subset_radii_subset_Ioo` uses `radius_lt`, and
  `NavierStokes.LeiRen.ExplicitSlots.nativeGap_eq_five` uses `five_le_nativeGap`.

## What stays open

The bound is not claimed to be sharp, and no lower bound for the radius is proved here. The
radius itself is not computed: it exists by `SlotGeometry.exists_oriented_slots`. The bound
belongs to the centres of this library, not to the lemma of the paper: for other centres that
satisfy (6.15), and for other directions, nothing is proved.

## Implementation notes

The colour of a label is its palette entry under `Fintype.equivFin`, an unspecified bijection
with `Fin 2250`; the argument uses only that it is a bijection. `cover_pow_surjective` could also
be read off `CommonCoverSolve.coverPower`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 6.1 and its proof: the colouring, the centres with the constraints (6.15) and the
  rectangles.
-/

noncomputable section

open Set

namespace NavierStokes.SlotRadius

open SlotColoring SlotGeometry PartitionedCovariance

/-! ## The covering index gap -/

/-- `5 ≤ nativeGap h` for `h ≥ 0`: the gap budget `(4 (1 + h) log 2 + 2 log 5) / log T_g` exceeds
`3`, because `(4 + √2)³ < 400`.

Why it matters: the centres of the slots have the denominator `2251 · 6^(nativeGap h)`, so they
are multiples of `1 / 17,503,776` or finer. -/
theorem five_le_nativeGap {h : ℝ} (hh : 0 ≤ h) : 5 ≤ nativeGap h := by
  have hs : Real.sqrt 2 ≤ 14143 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hT0 : (0 : ℝ) < coverGrowth := by
    unfold coverGrowth
    positivity
  have hT1 : (1 : ℝ) < coverGrowth := by
    unfold coverGrowth
    linarith [Real.sqrt_nonneg (2 : ℝ)]
  have hlog : 0 < Real.log coverGrowth := Real.log_pos hT1
  have hcube : coverGrowth ^ 3 < 400 := by
    have hle : coverGrowth ≤ 54143 / 10000 := by
      unfold coverGrowth
      linarith
    calc
      coverGrowth ^ 3 ≤ (54143 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ hT0.le hle 3
      _ < 400 := by norm_num
  have h400 : Real.log 400 = 4 * Real.log 2 + 2 * Real.log 5 := by
    rw [show (400 : ℝ) = 2 ^ 4 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h3 : 3 * Real.log coverGrowth < 4 * Real.log 2 + 2 * Real.log 5 := by
    rw [← h400]
    have := Real.log_lt_log (pow_pos hT0 3) hcube
    rwa [Real.log_pow] at this
  have hbudget : (3 : ℝ) < nativeGapBudget h := by
    unfold nativeGapBudget
    rw [lt_div_iff₀ hlog]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hceil : 3 < ⌈nativeGapBudget h⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hbudget)
  unfold nativeGap
  omega

/-! ## Two adjacent labels with close colours -/

/-- A label with a given palette entry: band `b + 9`, grid point in `{0, …, 4}³`. -/
def labelOf (π : Palette) : Label :=
  (π.1.val + 9, (fun j ↦ ((π.2.1 j).val : ℤ), π.2.2))

/-- The palette entry of `labelOf π` is `π`. -/
theorem colorData_labelOf (π : Palette) : colorData (labelOf π) = π := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (funext fun j ↦ Fin.ext ?_) rfl)
  · change (π.1.val + 9) % 9 = π.1.val
    have := π.1.isLt
    omega
  · change ((((π.2.1 j).val : ℤ)) % 5).toNat = (π.2.1 j).val
    have := (π.2.1 j).isLt
    omega

/-- Two labels `labelOf π ≠ labelOf π'` with the same band residue are adjacent, for every `D`. -/
theorem adj_labelOf (D : ℝ) {π π' : Palette} (hne : π ≠ π') (hband : π.1 = π'.1) :
    Adj D (labelOf π) (labelOf π') := by
  have hb : (labelOf π).1 = (labelOf π').1 := by
    change π.1.val + 9 = π'.1.val + 9
    rw [hband]
  refine ⟨Nat.le_add_left 1 _ |>.trans (by change 1 ≤ π.1.val + 9; omega),
    by change 1 ≤ π'.1.val + 9; omega, fun he ↦ hne ?_, by omega, by omega, ?_⟩
  · rw [← colorData_labelOf π, ← colorData_labelOf π', he]
  · -- The midpoint of the two grid points lies in both enlarged boxes.
    refine ⟨fun j ↦ width D j (labelOf π).1 *
      ((((π.2.1 j).val : ℝ) + ((π'.2.1 j).val : ℝ)) / 2), fun j ↦ ?_, fun j ↦ ?_⟩
    · have hw := (width_pos D j (n := (labelOf π).1) (by change 1 ≤ π.1.val + 9; omega)).le
      have h1 : ((π.2.1 j).val : ℝ) ≤ 4 := by
        have := (π.2.1 j).isLt
        exact_mod_cast (by omega : (π.2.1 j).val ≤ 4)
      have h2 : ((π'.2.1 j).val : ℝ) ≤ 4 := by
        have := (π'.2.1 j).isLt
        exact_mod_cast (by omega : (π'.2.1 j).val ≤ 4)
      have h3 : (0 : ℝ) ≤ (π.2.1 j).val := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ (π'.2.1 j).val := Nat.cast_nonneg _
      change |width D j (labelOf π).1 * ((((π.2.1 j).val : ℝ) + ((π'.2.1 j).val : ℝ)) / 2) -
        width D j (labelOf π).1 * (((π.2.1 j).val : ℤ) : ℝ)| ≤ 2 * width D j (labelOf π).1
      rw [Int.cast_natCast, ← mul_sub, abs_mul, abs_of_nonneg hw, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hw
    · rw [← hb]
      have hw := (width_pos D j (n := (labelOf π).1) (by change 1 ≤ π.1.val + 9; omega)).le
      have h1 : ((π.2.1 j).val : ℝ) ≤ 4 := by
        have := (π.2.1 j).isLt
        exact_mod_cast (by omega : (π.2.1 j).val ≤ 4)
      have h2 : ((π'.2.1 j).val : ℝ) ≤ 4 := by
        have := (π'.2.1 j).isLt
        exact_mod_cast (by omega : (π'.2.1 j).val ≤ 4)
      have h3 : (0 : ℝ) ≤ (π.2.1 j).val := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ (π'.2.1 j).val := Nat.cast_nonneg _
      change |width D j (labelOf π).1 * ((((π.2.1 j).val : ℝ) + ((π'.2.1 j).val : ℝ)) / 2) -
        width D j (labelOf π).1 * (((π'.2.1 j).val : ℤ) : ℝ)| ≤ 2 * width D j (labelOf π).1
      rw [Int.cast_natCast, ← mul_sub, abs_mul, abs_of_nonneg hw, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hw

/-- **Two adjacent labels with close colours.** For every `D` there are adjacent labels `L`, `M`
of one band whose colours satisfy `color L < color M ≤ color L + 9`.

Why it matters: such labels have close centres, and their rectangles must still be disjoint.
Proof idea: among the ten colours `0, …, 9` two have the same band residue modulo `9`
(pigeonhole). The labels `labelOf` of these two palette entries lie in one band and are
adjacent (`adj_labelOf`). -/
theorem exists_adj_close (D : ℝ) :
    ∃ L M : Label, Adj D L M ∧ L.1 = M.1 ∧ (color L).val < (color M).val ∧
      (color M).val ≤ (color L).val + 9 := by
  have hcard : 10 ≤ Fintype.card Palette := by
    rw [palette_card]
    norm_num
  let e := Fintype.equivFin Palette
  let idx : Fin 10 → Fin (Fintype.card Palette) := fun i ↦ ⟨i.val, by omega⟩
  -- Two of the ten colours `0, …, 9` have the same band residue.
  obtain ⟨i, i', hne, hres⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin 10 ↦ (e.symm (idx i)).1) (by simp)
  have key : ∀ i i' : Fin 10, i.val < i'.val → (e.symm (idx i)).1 = (e.symm (idx i')).1 →
      ∃ L M : Label, Adj D L M ∧ L.1 = M.1 ∧ (color L).val < (color M).val ∧
        (color M).val ≤ (color L).val + 9 := by
    intro i i' hlt hres
    have hπ : e.symm (idx i) ≠ e.symm (idx i') := by
      intro heq
      have := congrArg Fin.val (e.symm.injective heq)
      change i.val = i'.val at this
      omega
    have hcol (k : Fin 10) : (color (labelOf (e.symm (idx k)))).val = k.val := by
      change (e (colorData (labelOf (e.symm (idx k))))).val = k.val
      rw [colorData_labelOf, Equiv.apply_symm_apply]
    refine ⟨labelOf (e.symm (idx i)), labelOf (e.symm (idx i')), adj_labelOf D hπ hres, ?_, ?_,
      ?_⟩
    · change (e.symm (idx i)).1.val + 9 = (e.symm (idx i')).1.val + 9
      rw [hres]
    · rw [hcol i, hcol i']
      exact hlt
    · rw [hcol i, hcol i']
      have := i'.isLt
      omega
  rcases lt_or_gt_of_ne (fun h : i.val = i'.val ↦ hne (Fin.ext h)) with hlt | hgt
  · exact key i i' hlt hres
  · exact key i' i hgt hres.symm

/-! ## Slots at a common level -/

/-- The covering matrix `J_g = [[3, 1], [1, 5]]` and its powers are onto. -/
theorem cover_pow_surjective (n : ℕ) : Function.Surjective ⇑(cover ^ n) := by
  induction n with
  | zero => exact fun y ↦ ⟨y, by simp⟩
  | succ n ih =>
    intro y
    obtain ⟨z, hz⟩ : ∃ z : Plane, cover z = y := by
      refine ⟨((5 * y.1 - y.2) / 14, (3 * y.2 - y.1) / 14), ?_⟩
      rw [cover_apply]
      refine Prod.ext ?_ ?_ <;> simp only <;> ring
    obtain ⟨x, hx⟩ := ih z
    refine ⟨x, ?_⟩
    rw [pow_succ']
    change cover ((cover ^ n) x) = y
    rw [hx, hz]

/-- Slots whose lifted supports at a common level are disjoint are disjoint. -/
theorem disjoint_of_liftedSupport {n : ℕ} {S T : Set Plane}
    (h : Disjoint (liftedSupport n S) (liftedSupport n T)) : Disjoint S T := by
  rw [Set.disjoint_left] at h ⊢
  intro x hxS hxT
  obtain ⟨Y, hY⟩ := cover_pow_surjective n x
  have hself : TorusEq ((cover ^ n) Y) x := by
    rw [hY]
    change x - x ∈ lattice
    rw [sub_self]
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  exact h ⟨x, hxS, hself⟩ ⟨x, hxT, hself⟩

/-- **Two rectangles on the horizontal axis.** Rectangles of half-size `R ≥ 0` along
`v_r = (1, 1 - √2)` and `v_t = (√2 - 1, 1)` around `(c₁, 0)` and `(c₂, 0)` with
`0 ≤ c₂ - c₁ ≤ 2 R (4 - 2 √2)` have a common point. -/
theorem rectangle_inter_nonempty {c₁ c₂ R : ℝ} (hc : c₁ ≤ c₂)
    (hδ : c₂ - c₁ ≤ 2 * R * (4 - 2 * Real.sqrt 2)) :
    (orientedRectangle (c₁, 0) (TorusInverse.vector .radial) (TorusInverse.vector .temporal) R ∩
      orientedRectangle (c₂, 0) (TorusInverse.vector .radial) (TorusInverse.vector .temporal)
        R).Nonempty := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3 : Real.sqrt 2 < 2 := by nlinarith
  set s : ℝ := Real.sqrt 2 with hs
  have hden : 0 < 4 - 2 * s := by linarith
  set ξ : ℝ := (c₂ - c₁) / (2 * (4 - 2 * s)) with hξ
  have hξ0 : 0 ≤ ξ := div_nonneg (by linarith) (by positivity)
  have hξR : ξ ≤ R := by
    rw [hξ, div_le_iff₀ (by positivity)]
    linarith
  have hη0 : 0 ≤ ξ * (s - 1) := mul_nonneg hξ0 (by linarith)
  have hηR : ξ * (s - 1) ≤ R := (mul_le_of_le_one_right hξ0 (by linarith)).trans hξR
  have hmid : ξ * (4 - 2 * s) = (c₂ - c₁) / 2 := by
    rw [hξ]
    field_simp
  refine ⟨(c₁, 0) + ξ • TorusInverse.vector .radial + (ξ * (s - 1)) • TorusInverse.vector
    .temporal, ⟨ξ, ξ * (s - 1), by rwa [abs_of_nonneg hξ0], by rwa [abs_of_nonneg hη0], rfl⟩,
    ⟨-ξ, -(ξ * (s - 1)), by rwa [abs_neg, abs_of_nonneg hξ0],
      by rwa [abs_neg, abs_of_nonneg hη0], ?_⟩⟩
  refine Prod.ext ?_ ?_
  · simp only [TorusInverse.vector, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith
  · simp only [TorusInverse.vector, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

/-! ## The radius -/

/-- **The common radius of a slot system.** For `h ≥ 0` and every `D`, every slot system with the
directions `v_r = (1, 1 - √2)`, `v_t = (√2 - 1, 1)` has
`radius < 9 / (17,503,776 · (16 - 8 √2))`. The slot systems are those of this library: `2250`
colours and the centres `((c + 1) / (2251 · 6^(nativeGap h)), 0)`.

Why it matters: with `1 / (2 r₀) ≤ M` this gives `M ≥ 4,557,000`
(`NavierStokes.FirstBand.M_lower_of_slots`), the source of the depth `5 × 10⁶⁹` of the first
band of waves.
Proof idea: the two labels of `exists_adj_close` have disjoint slots, and their centres are at
distance at most `9 / 17,503,776`. If the radius were at least the bound, the two rectangles
would share a point (`rectangle_inter_nonempty`). -/
@[answers zoom : family]
theorem radius_lt {D h : ℝ} (hh : 0 ≤ h)
    (sys : SlotSystem D h (TorusInverse.vector .radial) (TorusInverse.vector .temporal)) :
    sys.radius < 9 / (17503776 * (16 - 8 * Real.sqrt 2)) := by
  have hs : Real.sqrt 2 < 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hpos : 0 < 16 - 8 * Real.sqrt 2 := by linarith
  -- two adjacent labels of one band with close colours; their slots are disjoint
  obtain ⟨L, M, hadj, hband, hlt, hle⟩ := exists_adj_close D
  have hdis := sys.disjoint L M hadj
  rw [← hband] at hdis
  have hslots := disjoint_of_liftedSupport hdis
  -- suppose that the radius is at least the bound
  by_contra hcon
  have hr : 9 / (17503776 * (16 - 8 * Real.sqrt 2)) ≤ sys.radius := le_of_not_gt hcon
  -- The denominator of the centres is at least `17,503,776`.
  have hden : (17503776 : ℝ) ≤ denominator (Fintype.card Palette) (nativeGap h) := by
    unfold denominator
    rw [palette_card]
    have h6 : (7776 : ℝ) ≤ (6 : ℝ) ^ nativeGap h :=
      calc
        (7776 : ℝ) = 6 ^ 5 := by norm_num
        _ ≤ (6 : ℝ) ^ nativeGap h := pow_le_pow_right₀ (by norm_num) (five_le_nativeGap hh)
    calc
      (17503776 : ℝ) = (((2250 : ℕ) : ℝ) + 1) * 7776 := by norm_num
      _ ≤ (((2250 : ℕ) : ℝ) + 1) * (6 : ℝ) ^ nativeGap h :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
  have hden0 : 0 < denominator (Fintype.card Palette) (nativeGap h) := by linarith
  -- the two centres are ordered, and their distance is at most `r₀ (16 - 8 √2)`
  have hc1 : (((color L).val : ℝ) + 1) / denominator (Fintype.card Palette) (nativeGap h) ≤
      (((color M).val : ℝ) + 1) / denominator (Fintype.card Palette) (nativeGap h) := by
    apply div_le_div_of_nonneg_right _ hden0.le
    have : ((color L).val : ℝ) ≤ (color M).val := Nat.cast_le.2 hlt.le
    linarith
  have hgap : (((color M).val : ℝ) + 1) / denominator (Fintype.card Palette) (nativeGap h) -
      (((color L).val : ℝ) + 1) / denominator (Fintype.card Palette) (nativeGap h) ≤
      2 * (2 * sys.radius) * (4 - 2 * Real.sqrt 2) := by
    have hnum : ((color M).val : ℝ) - (color L).val ≤ 9 := by
      have h1 : ((color M).val : ℝ) ≤ (((color L).val + 9 : ℕ) : ℝ) := Nat.cast_le.2 hle
      have h9 : ((9 : ℕ) : ℝ) = 9 := by norm_num
      rw [Nat.cast_add, h9] at h1
      linarith
    have h9 : (9 : ℝ) / 17503776 ≤ sys.radius * (16 - 8 * Real.sqrt 2) := by
      rw [div_le_iff₀ (by positivity)] at hr
      rw [div_le_iff₀ (by norm_num)]
      linarith
    calc
      _ = (((color M).val : ℝ) - (color L).val) /
          denominator (Fintype.card Palette) (nativeGap h) := by ring
      _ ≤ 9 / denominator (Fintype.card Palette) (nativeGap h) :=
        div_le_div_of_nonneg_right hnum hden0.le
      _ ≤ 9 / 17503776 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
      _ ≤ sys.radius * (16 - 8 * Real.sqrt 2) := h9
      _ = 2 * (2 * sys.radius) * (4 - 2 * Real.sqrt 2) := by ring
  -- so the two rectangles share a point, against the disjointness of the slots
  obtain ⟨x, hx1, hx2⟩ := rectangle_inter_nonempty hc1 hgap
  exact Set.disjoint_left.1 hslots hx1 hx2

/-- The common radius of a slot system is below `1.0973 × 10⁻⁷`, for `h ≥ 0` and every `D`.

Why it matters: it is the bound of `radius_lt` as a decimal number.
Proof idea: `radius_lt` and `√2 ≤ 1.41422`. -/
theorem radius_lt_numeral {D h : ℝ} (hh : 0 ≤ h)
    (sys : SlotSystem D h (TorusInverse.vector .radial) (TorusInverse.vector .temporal)) :
    sys.radius < 10973 / 100000000000 := by
  have hs : Real.sqrt 2 ≤ 141422 / 100000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine (radius_lt hh sys).trans_le ?_
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith

end NavierStokes.SlotRadius
