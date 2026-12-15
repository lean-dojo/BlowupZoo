/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.ShearConstantCells
public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.ShearCostTails

/-!
# `C_out(m₀)` by a walk over slabs from `p = m₀`

## Motivation

The constant `C₄(τ)` of Part I, Lemma 3.5 of Chen and Hou is bounded on windows `m₀ ≤ m ≤ m₁`
(`shearVerticalConstant_div_pi_le_of_windows`), and each window needs a bound of
`C_out(m₀) = 4 ∫_{t > 0} ∫_{p > m₀} shearColumnDensity p t` (`shearVerticalOuterCost_eq`).
PDEAtlas's walk over slabs (`shearOuterWalk`) covers `p > 1` only. Its slabs start their cells at
`p = 1`.

## The idea

The slab `[t₀, t₁]` of `shearSlabFrom ρ m₀` starts its cells at `p = m₀` instead. Above
`p_b ≈ h⁺(t₁)` the density vanishes, so `p > m₀` is covered by the cells from `m₀` to
`p_a ≈ h⁺(t₀)` (none when `p_a ≤ m₀`) and the strip from `p_a` to `p_b`. Below a height `a` with
`h⁺(a) ≤ m₀` the density vanishes for `p > m₀` (`lintegral_shearColumnDensity_bottom_eq_zero`),
so the walk starts at `a`. Above `R` the tail `232/√R` of PDEAtlas holds for `p > 0`.

## Main definitions

* `shearSlabFrom ρ m₀ t₀ t₁`: the value of the slab `[t₀, t₁]` to the right of `p = m₀`.
* `shearOuterWalkFrom ρ ρt m₀ tA tB`: the walk over slabs from `t_A` to `t_B`.

## Main results

* `lintegral_le_shearSlabFrom`, `lintegral_le_shearOuterWalkFrom`: their soundness.
* `shearVerticalOuterCost_le_of_walk`: `C_out(m₀) ≤ 4 (N/2^64 + 232/√R)` from a walk from `a`
  to `R`.
-/

@[expose] public section

open Set MeasureTheory PDE.Analysis
open scoped ENNReal

namespace IncompressibleFlow.SharpHolder

/-- **The slab** `[t₀, t₁]` to the right of `p = m₀`: the cells from `p = m₀` to `p_a ≈ h⁺(t₀)`,
with the ratio `ρ` (none when `p_a ≤ m₀`), and the strip from `p_a` to `p_b ≈ h⁺(t₁)`. -/
def shearSlabFrom (ρ m₀ t₀ t₁ : ℚ) : Option ℤ :=
  let pa := roundDownRel (1 + shearUpperGap t₀ * (1 - 1 / 2 ^ 12))
  let pb := roundUpRel (1 + shearUpperGap t₁ * (1 + 1 / 2 ^ 12))
  if decide (0 ≤ m₀) && decide (0 < t₀) && decide (t₀ ≤ t₁) && decide (1 ≤ pa) &&
      decide (pa ≤ pb) && decide (t₁ ^ 2 + 1 ≤ pa ^ 2) && decide (0 ≤ shearQuarticRat pb t₁) then
    match shearStripRight t₀ t₁ pa pb with
    | none => none
    | some v =>
      match cellWalk (shearNextRight ρ t₀) (shearCellRight t₀ t₁) 100000 m₀ pa 0 with
      | some n => if 0 ≤ v then some (ceilScaled 64 v + n) else none
      | none => none
  else none

/-- **Soundness of the slab from `m₀`.** -/
theorem lintegral_le_shearSlabFrom {ρ m₀ t₀ t₁ : ℚ} {N : ℤ}
    (h : shearSlabFrom ρ m₀ t₀ t₁ = some N) :
    ∫⁻ t in Ioc (t₀ : ℝ) t₁, ∫⁻ p in Ioi (m₀ : ℝ), shearColumnDensity p t ≤
      ENNReal.ofReal (N / 2 ^ 64) := by
  unfold shearSlabFrom at h
  dsimp only at h
  split_ifs at h with hck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨hm₀, ht₀⟩, ht⟩, hpa⟩, hab⟩, hpa2⟩, hQb⟩ := hck
  set pa := roundDownRel (1 + shearUpperGap t₀ * (1 - 1 / 2 ^ 12))
  set pb := roundUpRel (1 + shearUpperGap t₁ * (1 + 1 / 2 ^ 12))
  split at h
  · simp at h
  rename_i v hv
  split at h
  · rename_i n hn
    split_ifs at h with hv0
    simp only [Option.some.injEq] at h
    subst h
    have ht₀' : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
    have hpa' : (1 : ℝ) ≤ pa := by exact_mod_cast hpa
    have hab' : (pa : ℝ) ≤ pb := by exact_mod_cast hab
    have hpb2 : (t₁ : ℝ) ^ 2 + 1 ≤ (pb : ℝ) ^ 2 := by
      have h1 : (t₁ ^ 2 + 1 : ℚ) ≤ pb ^ 2 :=
        hpa2.trans (pow_le_pow_left₀ (by linarith) hab 2)
      exact_mod_cast h1
    have hQb' : 0 ≤ shearQuartic pb t₁ := by
      rw [← cast_shearQuarticRat]
      exact_mod_cast hQb
    -- `p > m₀` is covered by `(m₀, p_a]`, `(p_a, p_b]` and `p > p_b`, where the density vanishes
    have hsplit : ∀ t ∈ Ioc (t₀ : ℝ) t₁, ∫⁻ p in Ioi (m₀ : ℝ), shearColumnDensity p t ≤
        (∫⁻ p in Ioc (m₀ : ℝ) pa, shearColumnDensity p t) +
          ∫⁻ p in Ioc (pa : ℝ) pb, shearColumnDensity p t := by
      intro t ht'
      have ht0 : 0 ≤ t := (ht₀'.trans ht'.1).le
      have h0 : ∫⁻ p in Ioi (pb : ℝ), shearColumnDensity p t = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun p hp ↦
          shearColumnDensity_eq_zero ht0 (hQb'.trans (shearQuartic_le_of_right hpb2
            (by linarith) (le_of_lt hp) ht0 ht'.2))]
        simp
      have hcover : Ioi (m₀ : ℝ) ⊆ Ioc (m₀ : ℝ) pa ∪ (Ioc (pa : ℝ) pb ∪ Ioi (pb : ℝ)) := by
        intro p hp
        rcases le_or_gt p pa with h1 | h1
        · exact Or.inl ⟨hp, h1⟩
        rcases le_or_gt p pb with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2)
      refine (lintegral_mono_set hcover).trans ((lintegral_union_le _ _ _).trans
        (add_le_add le_rfl ?_))
      exact (lintegral_union_le _ _ _).trans_eq (by rw [h0, add_zero])
    -- the walk of cells
    have hwalk := le_of_cellWalk_of_subadditive
      (Φ := fun a b ↦ ∫⁻ t in Ioc (t₀ : ℝ) t₁, ∫⁻ p in Ioc a b, shearColumnDensity p t)
      (g := fun q : ℚ ↦ (q : ℝ)) (K := 64)
      (fun a ha b hb hab ↦ by simp only; exact_mod_cast hab)
      (fun _ _ _ _ _ ↦ lintegral_shearColumnDensity_le_add _)
      (fun a b hba ↦ by simp [Ioc_eq_empty (not_lt.2 hba)])
      (fun l u m hl hlu hm ↦ lintegral_le_shearCellRight hm) hm₀ (by linarith) hn
    have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast le_of_cellWalk hn
    have hv1 : (0 : ℝ) ≤ (ceilScaled 64 v : ℝ) / 2 ^ 64 :=
      (by exact_mod_cast hv0 : (0 : ℝ) ≤ v).trans (le_ceilScaled_real 64 v)
    calc ∫⁻ t in Ioc (t₀ : ℝ) t₁, ∫⁻ p in Ioi (m₀ : ℝ), shearColumnDensity p t
        ≤ ∫⁻ t in Ioc (t₀ : ℝ) t₁, ((∫⁻ p in Ioc (m₀ : ℝ) pa, shearColumnDensity p t) +
            ∫⁻ p in Ioc (pa : ℝ) pb, shearColumnDensity p t) :=
          setLIntegral_mono' measurableSet_Ioc hsplit
      _ = (∫⁻ t in Ioc (t₀ : ℝ) t₁, ∫⁻ p in Ioc (m₀ : ℝ) pa, shearColumnDensity p t) +
            ∫⁻ t in Ioc (t₀ : ℝ) t₁, ∫⁻ p in Ioc (pa : ℝ) pb, shearColumnDensity p t :=
          lintegral_add_left (measurable_lintegral_shearColumnDensity _) _
      _ ≤ ENNReal.ofReal (((n : ℝ) - ((0 : ℤ) : ℝ)) / 2 ^ 64) +
            ENNReal.ofReal ((ceilScaled 64 v : ℝ) / 2 ^ 64) := by
          refine add_le_add (by simpa using hwalk) ?_
          exact (lintegral_le_shearStripRight ht₀ ht hpa hab hpa2 hv).trans
            (ENNReal.ofReal_le_ofReal (le_ceilScaled_real 64 v))
      _ = ENNReal.ofReal (((ceilScaled 64 v + n : ℤ) : ℝ) / 2 ^ 64) := by
          rw [← ENNReal.ofReal_add (by simpa using div_nonneg hn0 (by positivity)) hv1]
          congr 1
          push_cast
          ring
  · simp at h

/-- **The walk over slabs from `p = m₀`**, from `t_A` to `t_B`, with the ratios `ρ` in `p` and
`ρ_t` in `t`. -/
def shearOuterWalkFrom (ρ ρt m₀ tA tB : ℚ) : Option ℤ :=
  cellWalk (shearNextHeight ρt) (shearSlabFrom ρ m₀) 100000 tA tB 0

/-- **Soundness of the walk over slabs from `m₀`**: for `0 ≤ t_A, t_B`, a walk value `N` bounds
`∫_{(t_A, t_B]} ∫_{p > m₀} shearColumnDensity p t` by `N/2^64`. -/
theorem lintegral_le_shearOuterWalkFrom {ρ ρt m₀ tA tB : ℚ} {N : ℤ} (hA : 0 ≤ tA) (hB : 0 ≤ tB)
    (h : shearOuterWalkFrom ρ ρt m₀ tA tB = some N) :
    ∫⁻ t in Ioc (tA : ℝ) tB, ∫⁻ p in Ioi (m₀ : ℝ), shearColumnDensity p t ≤
      ENNReal.ofReal (N / 2 ^ 64) := by
  have := lintegral_le_of_cellWalk (F := fun t ↦ ∫⁻ p in Ioi (m₀ : ℝ), shearColumnDensity p t)
    (g := fun q : ℚ ↦ (q : ℝ)) (K := 64)
    (fun a ha b hb hab ↦ by simp only; exact_mod_cast hab)
    (fun l u m hl hlu hm ↦ lintegral_le_shearSlabFrom hm) hA hB h
  simpa using this

/-- Below a height `a` with `a² + 1 ≤ m₀²` and `0 ≤ shearQuartic m₀ a` (that is `h⁺(a) ≤ m₀`) the
column density vanishes for `p > m₀`. -/
theorem lintegral_shearColumnDensity_bottom_eq_zero {m₀ a : ℝ} (hm : a ^ 2 + 1 ≤ m₀ ^ 2)
    (hm0 : 0 ≤ m₀) (hQ : 0 ≤ shearQuartic m₀ a) :
    ∫⁻ t in Ioc 0 a, ∫⁻ p in Ioi m₀, shearColumnDensity p t = 0 := by
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 0) fun t ht ↦ ?_]
  · simp
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun p hp ↦
    shearColumnDensity_eq_zero ht.1.le (hQ.trans (shearQuartic_le_of_right hm hm0
      (le_of_lt hp) ht.1.le ht.2))]
  simp

/-- **`C_out(m₀)` from the walk over slabs from `m₀`.** For `0 ≤ a ≤ R`, `3 ≤ R`, `0 ≤ m₀` with
`a² + 1 ≤ m₀²` and `0 ≤ shearQuartic m₀ a`, a value `N` of the walk from `a` to `R` gives
`C_out(m₀) ≤ 4 (N/2^64 + 232/√R)`. -/
theorem shearVerticalOuterCost_le_of_walk {ρ ρt m₀ a R : ℚ} {N : ℤ} (ha : 0 ≤ a) (haR : a ≤ R)
    (hR : 3 ≤ R) (hm : a ^ 2 + 1 ≤ m₀ ^ 2) (hm0 : 0 ≤ m₀) (hQ : 0 ≤ shearQuarticRat m₀ a)
    (h : shearOuterWalkFrom ρ ρt m₀ a R = some N) :
    shearVerticalOuterCost m₀ ≤ 4 * (ENNReal.ofReal (N / 2 ^ 64) +
      ENNReal.ofReal (232 / Real.sqrt R)) := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have haR' : (a : ℝ) ≤ R := by exact_mod_cast haR
  have hR' : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hm' : (a : ℝ) ^ 2 + 1 ≤ (m₀ : ℝ) ^ 2 := by exact_mod_cast hm
  have hm0' : (0 : ℝ) ≤ m₀ := by exact_mod_cast hm0
  have hQ' : 0 ≤ shearQuartic m₀ a := by
    rw [← cast_shearQuarticRat]
    exact_mod_cast hQ
  rw [shearVerticalOuterCost_eq]
  gcongr
  set F : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ p in Ioi (m₀ : ℝ), shearColumnDensity p t
  have htop : ∫⁻ t in Ioi (R : ℝ), F t ≤ ENNReal.ofReal (232 / Real.sqrt R) :=
    (lintegral_mono fun t ↦ lintegral_mono_set (Ioi_subset_Ioi hm0')).trans
      (lintegral_shearColumnDensity_top_le hR')
  calc ∫⁻ t in Ioi 0, F t
      = ∫⁻ t in Ioc 0 (a : ℝ) ∪ (Ioc (a : ℝ) R ∪ Ioi (R : ℝ)), F t := by
        rw [Ioc_union_Ioi_eq_Ioi haR', Ioc_union_Ioi_eq_Ioi ha']
    _ ≤ (∫⁻ t in Ioc 0 (a : ℝ), F t) + ((∫⁻ t in Ioc (a : ℝ) R, F t) + ∫⁻ t in Ioi (R : ℝ), F t) :=
        (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ ≤ _ := by
        rw [lintegral_shearColumnDensity_bottom_eq_zero hm' hm0' hQ', zero_add]
        exact add_le_add (lintegral_le_shearOuterWalkFrom ha (ha.trans haR) h) htop

end IncompressibleFlow.SharpHolder
