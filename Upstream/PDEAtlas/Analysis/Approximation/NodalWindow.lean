module

public import Upstream.PDEAtlas.Analysis.Approximation.NodalTensor

/-!
# First and last cells of two finite spline grids

## Motivation
Which finite knot checks give both a first square and a common exterior?

## The idea
List only knots reached by a stored term. Their nonzero absolute values bound the first
cell away from zero. Their maximum bounds the support: on the reflected side the divided
difference vanishes beyond distinct knots; on the ordinary side every numerator vanishes.

## Main results
* `Reconstruction.exists_joint_window` (family): simultaneous separation and exterior support.
* `Reconstruction.exists_family_window` (family): one window for all modes of a finite list.

## Relations
Uses `truncatedPowerBSpline_eq_zero_of_le_knots` and `Reconstruction.Separated`.
The physical two-grid Poisson error uses the resulting common square.

## What stays open
The Boolean check on an actual reflected knot list is a separate data obligation.
-/

@[expose] public section

namespace CAS.Numerics.TensorSpline

/-- Knots touched by the active terms of one coordinate. -/
def modeKnots (n : ℕ) (K : ℕ → ℚ) (modes : ℕ → List Term) (count : ℕ) : List ℚ :=
  (List.range count).flatMap fun j ↦ (modes j).flatMap fun term ↦
    (List.finRange (n + 3)).map fun t : Fin (n + 3) ↦ K (term.index + t)

/-- The knots reached in either coordinate of any active level. -/
def Reconstruction.activeKnots {T : Type*} (d : Reconstruction T) : List ℚ :=
  (List.finRange d.count).flatMap fun i ↦ (List.range (d.depth i)).flatMap fun m ↦
    let lv := d.level i m
    modeKnots (d.orderIndex i) lv.xKnots lv.xModes lv.rows ++
      modeKnots (d.orderIndex i) lv.yKnots lv.yModes lv.cols

private theorem modeKnots_mem {n count j : ℕ} {K : ℕ → ℚ} {modes : ℕ → List Term}
    (hj : j < count) {term : Term} (hm : term ∈ modes j) (t : Fin (n + 3)) :
    K (term.index + t) ∈ modeKnots n K modes count := by
  exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_flatMap.mpr
    ⟨term, hm, List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩⟩⟩

private theorem Reconstruction.levelKnots_subset {T : Type*} (d : Reconstruction T)
    (i : Fin d.count)
    {m : ℕ} (hm : m < d.depth i) {q : ℚ} :
    let lv := d.level i m
    q ∈ modeKnots (d.orderIndex i) lv.xKnots lv.xModes lv.rows ∨
      q ∈ modeKnots (d.orderIndex i) lv.yKnots lv.yModes lv.cols → q ∈ d.activeKnots := by
  intro lv h
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_flatMap.mpr ⟨m, List.mem_range.mpr hm, List.mem_append.mpr h⟩⟩

private theorem exists_knot_window (knots : List ℚ) (base : ℚ) :
    ∃ r Y : ℚ, 0 < r ∧ base ≤ Y ∧ ∀ q ∈ knots, (q = 0 ∨ r ≤ |q|) ∧ |q| ≤ Y := by
  induction knots with
  | nil => exact ⟨1, base, zero_lt_one, le_rfl, by simp⟩
  | cons a rest ih =>
    obtain ⟨r, Y, hr, hb, h⟩ := ih
    let v := if a = 0 then r else |a|
    have hv : 0 < v := by dsimp [v]; split_ifs with ha <;> simp_all [abs_pos]
    refine ⟨min r v, max Y |a|, lt_min hr hv, hb.trans (le_max_left ..), ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hrest
    · exact ⟨(eq_or_ne q 0).imp_right (fun hq ↦ by simp [v, hq]),
        le_max_right ..⟩
    · exact ⟨(h q hrest).1.imp_right ((min_le_left ..).trans ·),
        (h q hrest).2.trans (le_max_left ..)⟩

private theorem Term.separated_vanishesFrom_of_knot_window {n : ℕ} (term : Term) (K : ℕ → ℚ)
    {r Y : ℚ}
    (h : ∀ t : Fin (n + 3), let q := K (term.index + t); (q = 0 ∨ r ≤ |q|) ∧ |q| ≤ Y) :
    term.Separated n K 0 r ∧ term.vanishesFrom n K Y = true := by
  unfold Term.Separated Term.vanishesFrom
  rw [List.all_eq_true]
  cases term.reflect <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  all_goals constructor
  · intro t
    rcases (h t).1 with hz | hw
    · exact Or.inl (by simp [hz])
    · rcases le_or_gt (K (term.index + t)) 0 with hn | hp
      · exact Or.inl (by exact_mod_cast hn)
      · rw [abs_of_pos hp] at hw; exact Or.inr (by exact_mod_cast hw)
  · intro t _; exact (abs_le.mp (h t).2).2
  · intro t
    rcases (h t).1 with hz | hw
    · exact Or.inr (by simp [hz])
    · rcases le_or_gt 0 (K (term.index + t)) with hp | hn
      · exact Or.inr (by simpa using (show (0 : ℝ) ≤ K (term.index + t) by exact_mod_cast hp))
      · rw [abs_of_neg hn] at hw
        exact Or.inl (by exact_mod_cast (show K (term.index + t) ≤ -r by linarith))
  · intro t _; exact (abs_le.mp (h t).2).1

open CAS.Splines

/-- An ordinary term needs no distinctness test; a reflected term uses only its own knots. -/
def Term.reflectedKnotsOK (term : Term) (n : ℕ) (K : ℕ → ℚ) : Bool :=
  !term.reflect || decide (List.ofFn (fun t : Fin (n + 3) ↦ K (term.index + t))).Nodup

/-- Beyond the window the ordinary numerators or the reflected divided difference vanish. -/
theorem Term.eval_eq_zero_of_finite_window (term : Term) {n : ℕ} (K : ℕ → ℚ) {Y : ℚ}
    (hK : term.reflectedKnotsOK n K = true) (hwin : term.vanishesFrom n K Y = true)
    {x : ℝ} (hx : (Y : ℝ) ≤ x) : term.eval n K x = 0 := by
  have ht := List.all_eq_true.mp hwin
  unfold Term.eval raw
  cases hr : term.reflect
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [truncatedPowerBSpline_eq_zero_of_knots_le n _ (fun t ↦ ?_), mul_zero]
    change (K (term.index + t) : ℝ) ≤ x
    exact le_trans (by exact_mod_cast (show K (term.index + t) ≤ Y by
      simpa [hr] using ht t (List.mem_finRange t))) hx
  · have hinj : Function.Injective (fun t : Fin (n + 3) ↦ K (term.index + t)) := by
      apply List.nodup_ofFn.mp; simpa [Term.reflectedKnotsOK, hr] using hK
    have hinj' : Function.Injective (knots n K term.index) := by
      intro i j hij
      apply hinj
      change (K (term.index + i) : ℝ) = K (term.index + j) at hij
      exact_mod_cast hij
    simp only [↓reduceIte]
    rw [truncatedPowerBSpline_eq_zero_of_le_knots n _ hinj' (fun t ↦ ?_), mul_zero]
    have hlo : -Y ≤ K (term.index + t) := by simpa [hr] using ht t (List.mem_finRange t)
    change -x ≤ (K (term.index + t) : ℝ)
    exact (neg_le_neg hx).trans (by exact_mod_cast hlo)

private theorem mode_zero_of_finite_window {n : ℕ} {K : ℕ → ℚ} {terms : List Term} {Y : ℚ}
    (h : ∀ term ∈ terms, term.reflectedKnotsOK n K = true ∧ term.vanishesFrom n K Y = true)
    {x : ℝ} (hx : (Y : ℝ) ≤ x) : mode n K terms x = 0 := by
  have : ∀ term ∈ terms, term.eval n K x = 0 := fun t ht ↦
    t.eval_eq_zero_of_finite_window K (h t ht).1 (h t ht).2 hx
  simp [mode, List.map_congr_left this]

/-- Test a predicate in both coordinates, only on the listed terms of active levels. -/
def Reconstruction.EachActiveTerm {T : Type*} (d : Reconstruction T)
    (p : ℕ → (ℕ → ℚ) → Term → Prop) : Prop := ∀ i, ∀ m < d.depth i,
  (∀ j < (d.level i m).rows, ∀ t ∈ (d.level i m).xModes j,
    p (d.orderIndex i) (d.level i m).xKnots t) ∧
  (∀ j < (d.level i m).cols, ∀ t ∈ (d.level i m).yModes j,
    p (d.orderIndex i) (d.level i m).yKnots t)

private theorem Reconstruction.eval_zero_of_finite_window {T : Type*} (d : Reconstruction T) (t : T)
    {Y : ℚ} {x y : ℝ} (hout : (Y : ℝ) ≤ x ∨ (Y : ℝ) ≤ y)
    (hall : d.EachActiveTerm fun n K term ↦
      term.reflectedKnotsOK n K = true ∧ term.vanishesFrom n K Y = true) :
    d.eval t x y = 0 := by
  unfold Reconstruction.eval field
  apply Finset.sum_eq_zero
  intro i _
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun m hm ↦
    Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
  obtain ⟨hX, hY⟩ := hall i m (Finset.mem_range.mp hm)
  rcases hout with hx | hy
  · simp [mode_zero_of_finite_window (hX a (Finset.mem_range.mp ha)) hx]
  · simp [mode_zero_of_finite_window (hY b (Finset.mem_range.mp hb)) hy]

private theorem Reconstruction.geometry_of_finite_knots {T : Type*} (d : Reconstruction T) {r Y : ℚ}
    (hw : ∀ q ∈ d.activeKnots, (q = 0 ∨ r ≤ |q|) ∧ |q| ≤ Y)
    (hd : d.EachActiveTerm fun n K t ↦ t.reflectedKnotsOK n K = true) :
    d.Separated 0 r 0 r ∧ d.VanishesOutside Y Y := by
  have split : d.EachActiveTerm fun n K t ↦ t.Separated n K 0 r ∧ t.vanishesFrom n K Y = true := by
    intro i m hm
    exact ⟨fun j hj t ht ↦ t.separated_vanishesFrom_of_knot_window _
      (fun k ↦ hw _ (d.levelKnots_subset i hm (Or.inl (modeKnots_mem hj ht k)))),
      fun j hj t ht ↦ t.separated_vanishesFrom_of_knot_window _
      (fun k ↦ hw _ (d.levelKnots_subset i hm (Or.inr (modeKnots_mem hj ht k))))⟩
  refine ⟨fun i m hm ↦ ⟨fun j hj t ht ↦ ((split i m hm).1 j hj t ht).1,
    fun j hj t ht ↦ ((split i m hm).2 j hj t ht).1⟩, ?_⟩
  intro t x y hout
  exact d.eval_zero_of_finite_window t hout fun i m hm ↦
    ⟨fun j hj t ht ↦ ⟨(hd i m hm).1 j hj t ht, ((split i m hm).1 j hj t ht).2⟩,
     fun j hj t ht ↦ ⟨(hd i m hm).2 j hj t ht, ((split i m hm).2 j hj t ht).2⟩⟩

/-- Executable conjunction over the finite active terms in both coordinates. -/
def Reconstruction.checkTerms {T : Type*} (d : Reconstruction T)
    (p : ℕ → (ℕ → ℚ) → Term → Bool) : Bool :=
  (List.finRange d.count).all fun i ↦ (List.range (d.depth i)).all fun m ↦
    let lv := d.level i m
    ((List.range lv.rows).all fun j ↦ (lv.xModes j).all (p (d.orderIndex i) lv.xKnots)) &&
      ((List.range lv.cols).all fun j ↦ (lv.yModes j).all (p (d.orderIndex i) lv.yKnots))

/-- The finite Boolean traversal checks exactly the active-term predicate. -/
theorem Reconstruction.checkTerms_eq_true {T : Type*} (d : Reconstruction T)
    (p : ℕ → (ℕ → ℚ) → Term → Bool) :
    d.checkTerms p = true ↔ d.EachActiveTerm fun n K term ↦ p n K term = true := by
  simp [checkTerms, EachActiveTerm, List.all_eq_true]

/-- Two grids passing the reflected-knot test share a first cell and a support square.
The outer bound can be enlarged to include any prescribed rational cutoff. -/
theorem Reconstruction.exists_joint_window {T S : Type*} (d : Reconstruction T)
    (e : Reconstruction S) (base : ℚ)
    (hd : d.checkTerms (fun n K term ↦ term.reflectedKnotsOK n K) = true)
    (he : e.checkTerms (fun n K term ↦ term.reflectedKnotsOK n K) = true) :
    ∃ r Y : ℚ, 0 < r ∧ base ≤ Y ∧ d.Separated 0 r 0 r ∧ e.Separated 0 r 0 r ∧
      d.VanishesOutside Y Y ∧ e.VanishesOutside Y Y := by
  obtain ⟨r, Y, hr, hbase, hwin⟩ := exists_knot_window (d.activeKnots ++ e.activeKnots) base
  have hv := d.geometry_of_finite_knots (fun q hq ↦ hwin q (List.mem_append_left _ hq))
    ((d.checkTerms_eq_true _).mp hd)
  have hs := e.geometry_of_finite_knots (fun q hq ↦ hwin q (List.mem_append_right _ hq))
    ((e.checkTerms_eq_true _).mp he)
  exact ⟨r, Y, hr, hbase, hv.1, hs.1, hv.2, hs.2⟩

/-- One first square and one outer cutoff work for every grid on the finite list. -/
theorem Reconstruction.exists_family_window {T : Type*} (ds : List (Reconstruction T)) (base : ℚ)
    (hd : ∀ d ∈ ds, d.checkTerms (fun n K term ↦ term.reflectedKnotsOK n K) = true) :
    ∃ r Y : ℚ, 0 < r ∧ base ≤ Y ∧ ∀ d ∈ ds, d.Separated 0 r 0 r ∧ d.VanishesOutside Y Y := by
  obtain ⟨r, Y, hr, hb, h⟩ := exists_knot_window (ds.flatMap Reconstruction.activeKnots) base
  exact ⟨r, Y, hr, hb, fun d hmem ↦ d.geometry_of_finite_knots
    (fun q hq ↦ h q (List.mem_flatMap.mpr ⟨d, hmem, hq⟩))
      ((d.checkTerms_eq_true _).mp (hd d hmem))⟩

end CAS.Numerics.TensorSpline
