/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

public import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.Basic
public import Mathlib.Order.CompletePartialOrder
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Dyadic cubes and the Calderón-Zygmund decomposition

Dyadic cubes `dcube k m` of side `2^(-k)` in `ℝ^n`: the cube of each generation containing a point
(`dcubeIdx`), nesting, volume and centres. At a height `t > 0`, the Calderón-Zygmund cubes
`czCubes f t` of a bounded compactly supported `f` are the maximal dyadic cubes on which the average
of `|f|` exceeds `t`. They are disjoint, the average of `|f|` on each is at most `2^n t`, their
total volume is at most `|f|_{L^1} / t`, and `|f| ≤ t` almost everywhere off their union, by
Lebesgue differentiation along dyadic cubes (`ae_tendsto_average_dcube`). The decomposition
`f = czGood f t + Σ czBad f t i` has a good part bounded by `2^n t` with
`|czGood|_{L^2}^2 ≤ 2^n t |f|_{L^1}` and bad parts of mean zero supported on the cubes with total
`L^1` norm at most `2 |f|_{L^1}`.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  Mathematical Series 30, Princeton University Press, 1970,
  [doi:10.1515/9781400883882](https://doi.org/10.1515/9781400883882). Chapter I, which introduces
  the decomposition and covering lemmas.
-/

public section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution

noncomputable section

namespace BoussinesqBlowup.Lit.CalderonZygmund

variable {n : ℕ}

/-- The index of the dyadic cube of generation `k` that contains `x`, `⌊xᵢ 2^k⌋` in each
coordinate. -/
def dcubeIdx (k : ℤ) (x : En n) : Fin n → ℤ := fun i ↦ ⌊x i * (2 : ℝ) ^ k⌋

/-- `x` lies in `dcube k m` exactly when `mᵢ = ⌊xᵢ 2^k⌋` for every coordinate. -/
private theorem mem_dcube_iff (k : ℤ) (m : Fin n → ℤ) (x : En n) :
    x ∈ dcube k m ↔ ∀ i : Fin n, m i = ⌊x i * (2 : ℝ) ^ k⌋ := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  simp only [dcube, Set.mem_ofPred_eq, zpow_neg]
  refine forall_congr' fun i ↦ ?_
  rw [eq_comm, Int.floor_eq_iff, mul_inv_le_iff₀ h2, lt_mul_inv_iff₀ h2]

/-- Every point lies in its dyadic cube of each generation. -/
private theorem mem_dcube_dcubeIdx (k : ℤ) (x : En n) : x ∈ dcube k (dcubeIdx k x) := by
  exact (mem_dcube_iff k _ x).2 fun i ↦ rfl

/-- `⌊a 2^k⌋ = ⌊a 2^k'⌋ / 2^(k' - k)` for `k ≤ k'`. -/
private theorem dcube_subset_of_mem_aux (a : ℝ) {k k' : ℤ} (hk : k ≤ k') :
    ⌊a * (2 : ℝ) ^ k⌋ = ⌊a * (2 : ℝ) ^ k'⌋ / ((2 ^ (k' - k).toNat : ℕ) : ℤ) := by
  rw [← Int.floor_div_natCast]
  congr 1
  have h2 : (2 : ℝ) ^ k' = (2 : ℝ) ^ k * (2 : ℝ) ^ (k' - k) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  have h3 : ((2 ^ (k' - k).toNat : ℕ) : ℝ) = (2 : ℝ) ^ (k' - k) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [h3, h2, ← mul_assoc, mul_div_assoc, div_self (by positivity), mul_one]

/-- Dyadic cubes nest: a cube of a later generation that meets an earlier cube lies inside it. -/
private theorem dcube_subset_of_mem {k k' : ℤ} (hk : k ≤ k') {m m' : Fin n → ℤ} {x : En n}
    (hx : x ∈ dcube k m) (hx' : x ∈ dcube k' m') : dcube k' m' ⊆ dcube k m := by
  intro y hy
  rw [mem_dcube_iff] at hx hx' hy ⊢
  intro i
  rw [hx i, dcube_subset_of_mem_aux (x i) hk, dcube_subset_of_mem_aux (y i) hk, ← hx' i, ← hy i]

/-- Dyadic cubes are measurable. -/
private theorem dcube_measurableSet (k : ℤ) (m : Fin n → ℤ) :
    MeasurableSet (dcube (n := n) k m) := by
  have hmeas : ∀ i : Fin n, Measurable fun x : En n ↦ x i := fun i ↦
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))
  simp only [dcube, Set.ofPred_forall, Set.ofPred_and]
  exact MeasurableSet.iInter fun i ↦
    (measurableSet_le measurable_const (hmeas i)).inter
      (measurableSet_lt (hmeas i) measurable_const)

/-- The cube of generation `k` has volume `2^(-n k)`. -/
theorem volume_dcube (k : ℤ) (m : Fin n → ℤ) :
    volume (dcube (n := n) k m) = ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ) * k)) := by
  have hpre : dcube k m = (WithLp.ofLp : En n → (Fin n → ℝ)) ⁻¹'
      Set.pi univ (fun i ↦ Ico ((m i : ℝ) * (2 : ℝ) ^ (-k))
        (((m i : ℝ) + 1) * (2 : ℝ) ^ (-k))) := by
    ext x; simp [dcube, Set.mem_pi, Set.mem_Ico]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-k) := by positivity
  simp_rw [show ∀ i : Fin n, ((m i : ℝ) + 1) * (2 : ℝ) ^ (-k) - (m i : ℝ) * (2 : ℝ) ^ (-k)
      = (2 : ℝ) ^ (-k) from fun i ↦ by ring]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow h2,
    ← zpow_natCast, ← zpow_mul]
  congr 2
  ring

/-- Dyadic cubes have positive volume. -/
private theorem volume_dcube_ne_zero (k : ℤ) (m : Fin n → ℤ) : volume (dcube (n := n) k m) ≠ 0 := by
  rw [volume_dcube]
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- Dyadic cubes have finite volume. -/
private theorem volume_dcube_ne_top (k : ℤ) (m : Fin n → ℤ) : volume (dcube (n := n) k m) ≠ ⊤ := by
  rw [volume_dcube]
  exact ENNReal.ofReal_ne_top

/-- The centre of `dcube k m`, with coordinates `(mᵢ + 1/2) 2^(-k)`. -/
@[expose] def dcubeCenter (k : ℤ) (m : Fin n → ℤ) : En n :=
  WithLp.toLp 2 fun i ↦ ((m i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k)

/-- Each coordinate of a point of a cube is within half the side of the centre. -/
private theorem abs_sub_dcubeCenter_le {k : ℤ} {m : Fin n → ℤ} {x : En n} (hx : x ∈ dcube k m)
    (i : Fin n) :
    |x i - dcubeCenter k m i| ≤ (2 : ℝ) ^ (-k) / 2 := by
  obtain ⟨h1, h2⟩ := hx i
  have hc : dcubeCenter k m i = ((m i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k) := rfl
  rw [hc, abs_sub_le_iff]
  constructor <;> linarith

/-- The centre of a cube lies in it. -/
private theorem dcubeCenter_mem (k : ℤ) (m : Fin n → ℤ) : dcubeCenter k m ∈ dcube (n := n) k m := by
  have hs : (0 : ℝ) < (2 : ℝ) ^ (-k) := by positivity
  intro i
  change _ ≤ ((m i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k) ∧ ((m i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k) < _
  constructor <;> linarith

/-- A point of a cube of generation `k` is within `√n / 2 · 2^(-k)` of its centre. -/
theorem norm_sub_center_le {k : ℤ} {m : Fin n → ℤ} {x : En n} (hx : x ∈ dcube k m) :
    ‖x - dcubeCenter k m‖ ≤ Real.sqrt n / 2 * 2 ^ (-k) := by
  rw [EuclideanSpace.norm_eq]
  have hs : (0 : ℝ) ≤ (2 : ℝ) ^ (-k) / 2 := by positivity
  have hb : ∀ i : Fin n, ‖(x - dcubeCenter k m) i‖ ^ 2 ≤ ((2 : ℝ) ^ (-k) / 2) ^ 2 := fun i ↦ by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_dcubeCenter_le hx i) 2
  calc √(∑ i, ‖(x - dcubeCenter k m) i‖ ^ 2)
      ≤ √(∑ _i : Fin n, ((2 : ℝ) ^ (-k) / 2) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hb i)
    _ = Real.sqrt n / 2 * 2 ^ (-k) := by cas

/-- A cube is bad at height `t` when the integral of `|f|` over it exceeds `t` times its volume. -/
def IsCZBad (f : En n → ℂ) (t : ℝ) (i : ℤ × (Fin n → ℤ)) : Prop :=
  t * (volume (dcube i.1 i.2)).toReal < ∫ x in dcube i.1 i.2, ‖f x‖

/-- The Calderón-Zygmund cubes at height `t`: the bad cubes contained in no bad cube of an earlier
generation, so the maximal bad dyadic cubes. -/
def czCubes (f : En n → ℂ) (t : ℝ) : Set (ℤ × (Fin n → ℤ)) :=
  {i | IsCZBad f t i ∧ ∀ j : ℤ × (Fin n → ℤ), j.1 < i.1 →
    dcube i.1 i.2 ⊆ dcube j.1 j.2 → ¬ IsCZBad f t j}

/-- For `t > 0` and bounded compactly supported `f`, no cube of a low enough generation is bad,
since large cubes have small averages. -/
private theorem exists_gen_good {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ}
    (ht : 0 < t) (hn : 0 < n) :
    ∃ k₀ : ℤ, ∀ k ≤ k₀, ∀ m : Fin n → ℤ, ¬ IsCZBad f t (k, m) := by
  have hI : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨-⌈(∫ x, ‖f x‖) / t⌉, fun k hk m hbad ↦ ?_⟩
  unfold IsCZBad at hbad
  dsimp only at hbad
  rw [volume_dcube, ENNReal.toReal_ofReal (by positivity)] at hbad
  have h1 : ∫ x in dcube k m, ‖f x‖ ≤ ∫ x, ‖f x‖ :=
    setIntegral_le_integral hf.integrable.norm (ae_of_all _ fun x ↦ norm_nonneg _)
  have h2 : (∫ x, ‖f x‖) / t ≤ -(k : ℝ) := by
    have hc := Int.le_ceil ((∫ x, ‖f x‖) / t)
    have hk' : (k : ℝ) ≤ -(⌈(∫ x, ‖f x‖) / t⌉ : ℝ) := by exact_mod_cast hk
    linarith
  have hk0 : 0 ≤ -k := by
    have : (0 : ℝ) ≤ -(k : ℝ) := (div_nonneg hI ht.le).trans h2
    have : (k : ℝ) ≤ 0 := by linarith
    exact neg_nonneg.2 (by exact_mod_cast this)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (-k : ℤ) = j := ⟨(-k).toNat, (Int.toNat_of_nonneg hk0).symm⟩
  have hjr : (-(k : ℝ)) = (j : ℝ) := by exact_mod_cast hj
  have h3 : (j : ℝ) ≤ (2 : ℝ) ^ (-(n : ℤ) * k) := by
    have e : -(n : ℤ) * k = ((n * j : ℕ) : ℤ) := by push_cast; rw [← hj]; ring
    rw [e, zpow_natCast]
    calc (j : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (n * j) := pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left j hn)
  have h4 : ∫ x, ‖f x‖ ≤ t * (2 : ℝ) ^ (-(n : ℤ) * k) := by
    calc ∫ x, ‖f x‖ = t * ((∫ x, ‖f x‖) / t) := by field_simp
      _ ≤ t * (-(k : ℝ)) := by gcongr
      _ = t * j := by rw [hjr]
      _ ≤ t * (2 : ℝ) ^ (-(n : ℤ) * k) := by gcongr
  linarith

/-- Every bad cube lies in a Calderón-Zygmund cube. -/
private theorem exists_czCubes_superset {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ}
    (ht : 0 < t) (hn : 0 < n)
    {i : ℤ × (Fin n → ℤ)} (hi : IsCZBad f t i) :
    ∃ j ∈ czCubes f t, dcube i.1 i.2 ⊆ dcube j.1 j.2 := by
  obtain ⟨k, m⟩ := i
  obtain ⟨k₀, hk₀⟩ := exists_gen_good hf ht hn
  have hc : m = dcubeIdx k (dcubeCenter k m) :=
    funext fun l ↦ (mem_dcube_iff k m _).1 (dcubeCenter_mem k m) l
  obtain ⟨k₁, ⟨hk₁k, hbad₁⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun k' ↦ k' ≤ k ∧ IsCZBad f t (k', dcubeIdx k' (dcubeCenter k m)))
    ⟨k₀ + 1, fun z hz ↦ by grind⟩
    ⟨k, le_rfl, by rw [← hc]; exact hi⟩
  refine ⟨(k₁, dcubeIdx k₁ (dcubeCenter k m)), ⟨hbad₁, fun j hj hsub hbadj ↦ ?_⟩, ?_⟩
  · have hcj : dcubeCenter k m ∈ dcube j.1 j.2 := hsub (mem_dcube_dcubeIdx k₁ _)
    have hj2 : j.2 = dcubeIdx j.1 (dcubeCenter k m) :=
      funext fun l ↦ (mem_dcube_iff j.1 j.2 _).1 hcj l
    have hle := hmin j.1 ⟨by dsimp only at hj; omega, by rw [← hj2]; exact hbadj⟩
    dsimp only at hj
    omega
  · exact dcube_subset_of_mem hk₁k (mem_dcube_dcubeIdx k₁ _) (dcubeCenter_mem k m)

/-- Distinct Calderón-Zygmund cubes are disjoint. -/
theorem czCubes_disjoint {f : En n → ℂ} {t : ℝ} {i j : ℤ × (Fin n → ℤ)} (hi : i ∈ czCubes f t)
    (hj : j ∈ czCubes f t) (hij : i ≠ j) : Disjoint (dcube i.1 i.2) (dcube j.1 j.2) := by
  by_contra hd
  obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.1 hd
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · exact hj.2 i h (dcube_subset_of_mem h.le hx hx') hi.1
  · apply hij
    refine Prod.ext h (funext fun l ↦ ?_)
    rw [(mem_dcube_iff _ _ _).1 hx l, (mem_dcube_iff _ _ _).1 hx' l, h]
  · exact hi.2 j h (dcube_subset_of_mem h.le hx' hx) hj.1

/-- The average of `|f|` on a Calderón-Zygmund cube is at most `2^n t`, since its parent is good. -/
private theorem czCubes_avg_le {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ}
    {i : ℤ × (Fin n → ℤ)} (hi : i ∈ czCubes f t) :
    ∫ x in dcube i.1 i.2, ‖f x‖ ≤ 2 ^ n * t * (volume (dcube i.1 i.2)).toReal := by
  obtain ⟨k, m⟩ := i
  have hsub : dcube k m ⊆ dcube (k - 1) (dcubeIdx (k - 1) (dcubeCenter k m)) :=
    dcube_subset_of_mem (by omega) (mem_dcube_dcubeIdx (k - 1) _) (dcubeCenter_mem k m)
  have hgood : ¬ IsCZBad f t (k - 1, dcubeIdx (k - 1) (dcubeCenter k m)) :=
    hi.2 _ (by dsimp only; omega) hsub
  simp only [IsCZBad, not_lt] at hgood
  have hvol : (volume (dcube (n := n) (k - 1) (dcubeIdx (k - 1) (dcubeCenter k m)))).toReal
      = 2 ^ n * (volume (dcube (n := n) k m)).toReal := by
    rw [volume_dcube, volume_dcube, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  have hmono : ∫ x in dcube k m, ‖f x‖ ≤
      ∫ x in dcube (k - 1) (dcubeIdx (k - 1) (dcubeCenter k m)), ‖f x‖ :=
    setIntegral_mono_set hf.integrable.norm.integrableOn (ae_of_all _ fun x ↦ norm_nonneg _)
      hsub.eventuallySubset
  calc ∫ x in dcube k m, ‖f x‖ ≤ _ := hmono
    _ ≤ _ := hgood
    _ = 2 ^ n * t * (volume (dcube k m)).toReal := by rw [hvol]; ring

/-- A sum over the Calderón-Zygmund cubes of integrals over them is the integral over their union.
-/
private theorem czCubes_tsum_volume_aux (f : En n → ℂ) (t : ℝ) (g : En n → ℝ≥0∞) :
    ∑' i : czCubes f t, ∫⁻ x in dcube i.val.1 i.val.2, g x
      = ∫⁻ x in ⋃ i ∈ czCubes f t, dcube i.1 i.2, g x := by
  rw [Set.biUnion_eq_iUnion, lintegral_iUnion (fun i ↦ dcube_measurableSet _ _)]
  intro i j hij
  exact czCubes_disjoint i.property j.property fun h ↦ hij (Subtype.ext h)

/-- At positive height, the maximal bad cubes of any function have total volume at most
`t⁻¹ ∫⁻ x, ‖f x‖ₑ`. -/
theorem czCubes_tsum_volume {f : En n → ℂ} {t : ℝ} (ht : 0 < t) :
    ∑' i : czCubes f t, volume (dcube i.val.1 i.val.2) ≤ ENNReal.ofReal t⁻¹ * ∫⁻ x, ‖f x‖ₑ := by
  have hle : ∀ i : czCubes f t, volume (dcube i.val.1 i.val.2)
      ≤ ENNReal.ofReal t⁻¹ * ∫⁻ x in dcube i.val.1 i.val.2, ‖f x‖ₑ := by
    intro i
    have hbad := i.property.1
    unfold IsCZBad at hbad
    have hvt := volume_dcube_ne_top (n := n) i.val.1 i.val.2
    have hpos : 0 < ∫ x in dcube i.val.1 i.val.2, ‖f x‖ :=
      (mul_nonneg ht.le ENNReal.toReal_nonneg).trans_lt hbad
    -- A positive Bochner integral forces integrability of the norm on this cube.
    have hint := Integrable.of_integral_ne_zero hpos.ne'
    have heq := ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ norm_nonneg (f x))
    simp only [ofReal_norm] at heq
    rw [← heq, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le), ← ENNReal.ofReal_toReal hvt]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_inv_mul, le_div_iff₀ ht]
    linarith
  calc ∑' i : czCubes f t, volume (dcube i.val.1 i.val.2)
      ≤ ∑' i : czCubes f t, ENNReal.ofReal t⁻¹ * ∫⁻ x in dcube i.val.1 i.val.2, ‖f x‖ₑ :=
        tsum_le_tsum hle
    _ = ENNReal.ofReal t⁻¹ * ∫⁻ x in ⋃ i ∈ czCubes f t, dcube i.1 i.2, ‖f x‖ₑ := by
        rw [ENNReal.tsum_mul_left, czCubes_tsum_volume_aux]
    _ ≤ ENNReal.ofReal t⁻¹ * ∫⁻ x, ‖f x‖ₑ := by
        gcongr
        exact Measure.restrict_le_self

/-- The Calderón-Zygmund cubes all lie in one ball. -/
private theorem czCubes_bounded {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ} (ht : 0 < t) :
    ∃ R : ℝ, ∀ i ∈ czCubes f t, dcube i.1 i.2 ⊆ ball (0 : En n) R := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : En n)).1
      hf.cpt.isCompact.isBounded
  refine ⟨R₀ + 2 * (Real.sqrt n * max 1 ((∫ x, ‖f x‖) / t)) + 1, fun i hi y hy ↦ ?_⟩
  obtain ⟨k, m⟩ := i
  dsimp only at hy ⊢
  have hbad := hi.1
  unfold IsCZBad at hbad
  dsimp only at hbad
  have hpos : 0 < ∫ x in dcube k m, ‖f x‖ := lt_of_le_of_lt (by positivity) hbad
  obtain ⟨x, hxQ, hfx⟩ : ∃ x ∈ dcube k m, f x ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∫ x in dcube k m, ‖f x‖ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [h x hx, norm_zero]
    linarith
  have hxR : ‖x‖ ≤ R₀ := by simpa using hR₀ (subset_tsupport f hfx)
  have hL1 : (1 : ℝ) ≤ max 1 ((∫ x, ‖f x‖) / t) := le_max_left _ _
  have hside : Real.sqrt n * (2 : ℝ) ^ (-k) ≤ Real.sqrt n * max 1 ((∫ x, ‖f x‖) / t) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · gcongr
      by_cases hk : 0 ≤ k
      · exact (zpow_le_one_of_nonpos₀ one_le_two (by omega)).trans hL1
      · have h1 : ∫ x in dcube k m, ‖f x‖ ≤ ∫ x, ‖f x‖ :=
          setIntegral_le_integral hf.integrable.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
        rw [volume_dcube, ENNReal.toReal_ofReal (by positivity)] at hbad
        have h2 : (2 : ℝ) ^ (-(n : ℤ) * k) < (∫ x, ‖f x‖) / t := by
          rw [lt_div_iff₀ ht]
          linarith
        have hnk : -k ≤ -(n : ℤ) * k := by nlinarith
        calc (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-(n : ℤ) * k) := zpow_le_zpow_right₀ one_le_two hnk
          _ ≤ (∫ x, ‖f x‖) / t := h2.le
          _ ≤ _ := le_max_right _ _
  have hyc := norm_sub_center_le hy
  have hxc := norm_sub_center_le hxQ
  have h3 : ‖y‖ ≤ ‖x‖ + (‖y - dcubeCenter k m‖ + ‖x - dcubeCenter k m‖) := by
    calc ‖y‖ = ‖x + ((y - dcubeCenter k m) - (x - dcubeCenter k m))‖ := by congr 1; abel
      _ ≤ ‖x‖ + ‖(y - dcubeCenter k m) - (x - dcubeCenter k m)‖ := norm_add_le _ _
      _ ≤ ‖x‖ + (‖y - dcubeCenter k m‖ + ‖x - dcubeCenter k m‖) := by
          gcongr
          exact norm_sub_le _ _
  have hsq : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
  rw [mem_ball_zero_iff]
  nlinarith

/-- `√n 2^(-k) → 0⁺` as `k → ∞`. -/
private theorem ae_tendsto_average_dcube_aux1 (hn : 0 < n) :
    Tendsto (fun k : ℤ ↦ Real.sqrt n * (2 : ℝ) ^ (-k)) atTop (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun k ↦ by simp only [Set.mem_Ioi]; positivity⟩
  rw [← mul_zero (Real.sqrt n)]
  refine Tendsto.const_mul _ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  calc (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-(N : ℤ)) := zpow_le_zpow_right₀ one_le_two (by omega)
    _ = (1 / 2) ^ N := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    _ < ε := hN

/-- The average over the dyadic cube of `x` differs from `g x` by at most a dimensional constant
times the average of `|g y - g x|` over the ball of radius `√n 2^(-k)` about `x`. -/
private theorem ae_tendsto_average_dcube_aux2 {g : En n → ℝ}
    (hg : LocallyIntegrable g volume) (k : ℤ)
    (x : En n) :
    ‖(⨍ y in dcube k (dcubeIdx k x), g y) - g x‖ ≤
      (Real.sqrt n ^ n * (volume (ball (0 : En n) 1)).toReal) *
        ⨍ y in closedBall x (Real.sqrt n * (2 : ℝ) ^ (-k)), ‖g y - g x‖ := by
  have hxQ : x ∈ dcube k (dcubeIdx k x) := mem_dcube_dcubeIdx k x
  have hQB : dcube k (dcubeIdx k x) ⊆ closedBall x (Real.sqrt n * (2 : ℝ) ^ (-k)) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm]
    have h1 := norm_sub_center_le hy
    have h2 := norm_sub_center_le hxQ
    calc ‖y - x‖ = ‖(y - dcubeCenter k (dcubeIdx k x)) - (x - dcubeCenter k (dcubeIdx k x))‖ := by
          norm_num
      _ ≤ ‖y - dcubeCenter k (dcubeIdx k x)‖ + ‖x - dcubeCenter k (dcubeIdx k x)‖ := norm_sub_le _ _
      _ ≤ Real.sqrt n / 2 * 2 ^ (-k) + Real.sqrt n / 2 * 2 ^ (-k) := add_le_add h1 h2
      _ = Real.sqrt n * (2 : ℝ) ^ (-k) := by ring
  have hv0 := volume_dcube_ne_zero (n := n) k (dcubeIdx k x)
  have hvt := volume_dcube_ne_top (n := n) k (dcubeIdx k x)
  have hVQ : 0 < (volume : Measure (En n)).real (dcube k (dcubeIdx k x)) :=
    ENNReal.toReal_pos hv0 hvt
  have hB : IsCompact (closedBall x (Real.sqrt n * (2 : ℝ) ^ (-k))) := isCompact_closedBall _ _
  have hgB : IntegrableOn g (closedBall x (Real.sqrt n * (2 : ℝ) ^ (-k))) volume :=
    hg.integrableOn_isCompact hB
  have hgQ : IntegrableOn g (dcube k (dcubeIdx k x)) volume := hgB.mono_set hQB
  have hBt : volume (closedBall x (Real.sqrt n * (2 : ℝ) ^ (-k))) ≠ ⊤ := hB.measure_lt_top.ne
  have hω : 0 < (volume (ball (0 : En n) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hVB : (volume : Measure (En n)).real (closedBall x (Real.sqrt n * (2 : ℝ) ^ (-k)))
      = Real.sqrt n ^ n * (volume (ball (0 : En n) 1)).toReal *
        (volume : Measure (En n)).real (dcube k (dcubeIdx k x)) := by
    have e : (2 : ℝ) ^ (-(n : ℤ) * k) = ((2 : ℝ) ^ (-k)) ^ n := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
    rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall volume x (by positivity),
      volume_dcube, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), e, mul_pow]
    ring
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hsub : ((volume : Measure (En n)).real (dcube k (dcubeIdx k x)))⁻¹ *
        (∫ y in dcube k (dcubeIdx k x), g y) - g x
      = ((volume : Measure (En n)).real (dcube k (dcubeIdx k x)))⁻¹ *
        ∫ y in dcube k (dcubeIdx k x), (g y - g x) := by
    rw [integral_sub hgQ (integrableOn_const hvt), setIntegral_const, smul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hVQ.ne', one_mul]
  rw [hsub, norm_mul, norm_inv, Real.norm_of_nonneg hVQ.le]
  have hint : ‖∫ y in dcube k (dcubeIdx k x), (g y - g x)‖
      ≤ ∫ y in closedBall x (Real.sqrt n * (2 : ℝ) ^ (-k)), ‖g y - g x‖ :=
    (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_set (hgB.sub (integrableOn_const hBt)).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _) hQB.eventuallySubset)
  rw [hVB]
  calc ((volume : Measure (En n)).real (dcube k (dcubeIdx k x)))⁻¹ *
        ‖∫ y in dcube k (dcubeIdx k x), (g y - g x)‖
      ≤ ((volume : Measure (En n)).real (dcube k (dcubeIdx k x)))⁻¹ *
        ∫ y in closedBall x (Real.sqrt n * (2 : ℝ) ^ (-k)), ‖g y - g x‖ := by gcongr
    _ = Real.sqrt n ^ n * (volume (ball (0 : En n) 1)).toReal *
        ((Real.sqrt n ^ n * (volume (ball (0 : En n) 1)).toReal *
          (volume : Measure (En n)).real (dcube k (dcubeIdx k x)))⁻¹ *
        ∫ y in closedBall x (Real.sqrt n * (2 : ℝ) ^ (-k)), ‖g y - g x‖) := by
        field_simp

/-- Lebesgue differentiation along dyadic cubes: for locally integrable `g`, the averages over the
dyadic cubes containing `x` tend to `g x` for almost every `x`. -/
private theorem ae_tendsto_average_dcube (hn : 0 < n) (g : En n → ℝ)
    (hg : LocallyIntegrable g volume) :
    ∀ᵐ x ∂volume, Tendsto (fun k : ℤ ↦ ⨍ y in dcube k (dcubeIdx k x), g y) atTop (𝓝 (g x)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume) hg 1] with x hx
  have h0 : Tendsto (fun k : ℤ ↦ ⨍ y in closedBall x (Real.sqrt n * (2 : ℝ) ^ (-k)), ‖g y - g x‖)
      atTop (𝓝 0) :=
    hx (fun _ ↦ x) _ (ae_tendsto_average_dcube_aux1 hn)
      (Eventually.of_forall fun k ↦ by rw [one_mul]; exact mem_closedBall_self (by positivity))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ae_tendsto_average_dcube_aux2 hg k x) ?_
  simpa using h0.const_mul (Real.sqrt n ^ n * (volume (ball (0 : En n) 1)).toReal)

/-- `|f| ≤ t` almost everywhere off the union of the Calderón-Zygmund cubes. -/
private theorem norm_le_off_czCubes {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ}
    (ht : 0 < t) (hn : 0 < n) :
    ∀ᵐ x ∂volume, x ∉ (⋃ i ∈ czCubes f t, dcube i.1 i.2) → ‖f x‖ ≤ t := by
  have hli : LocallyIntegrable (fun x ↦ ‖f x‖) volume := hf.integrable.norm.locallyIntegrable
  filter_upwards [ae_tendsto_average_dcube hn (fun x ↦ ‖f x‖) hli] with x hx hxU
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk⟩ := (hx.eventually (lt_mem_nhds hlt)).exists
  have hv0 := volume_dcube_ne_zero (n := n) k (dcubeIdx k x)
  have hvt := volume_dcube_ne_top (n := n) k (dcubeIdx k x)
  have hr : 0 < (volume : Measure (En n)).real (dcube k (dcubeIdx k x)) :=
    ENNReal.toReal_pos hv0 hvt
  have hbad : IsCZBad f t (k, dcubeIdx k x) := by
    unfold IsCZBad
    dsimp only
    rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, lt_div_iff₀ hr, measureReal_def] at hk
    exact hk
  obtain ⟨j, hj, hsub⟩ := exists_czCubes_superset hf ht hn hbad
  exact hxU (Set.mem_biUnion hj (hsub (mem_dcube_dcubeIdx k x)))

/-- The average of `f` over a dyadic cube. -/
def czAvg (f : En n → ℂ) (i : ℤ × (Fin n → ℤ)) : ℂ := ⨍ x in dcube i.1 i.2, f x

open Classical in
/-- The good part: the average of `f` on each Calderón-Zygmund cube and `f` itself off them. -/
def czGood (f : En n → ℂ) (t : ℝ) : En n → ℂ := fun x ↦
  if h : ∃ i ∈ czCubes f t, x ∈ dcube i.1 i.2 then czAvg f h.choose else f x

open Classical in
/-- The bad part on a Calderón-Zygmund cube: `f - czGood f t` restricted to the cube, and zero for
other indices. -/
@[expose] def czBad (f : En n → ℂ) (t : ℝ) (i : ℤ × (Fin n → ℤ)) : En n → ℂ :=
  if i ∈ czCubes f t then (dcube i.1 i.2).indicator (f - czGood f t) else 0

/-- On a Calderón-Zygmund cube the good part is the average of `f`. -/
private theorem czGood_eq_of_mem {f : En n → ℂ} {t : ℝ} {i : ℤ × (Fin n → ℤ)}
    (hi : i ∈ czCubes f t) {x : En n}
    (hx : x ∈ dcube i.1 i.2) : czGood f t x = czAvg f i := by
  classical
  have h : ∃ j ∈ czCubes f t, x ∈ dcube j.1 j.2 := ⟨i, hi, hx⟩
  simp only [czGood, dite_eq_left h]
  congr 1
  by_contra hne
  exact Set.disjoint_left.1 (czCubes_disjoint h.choose_spec.1 hi hne) h.choose_spec.2 hx

/-- Off the Calderón-Zygmund cubes the good part is `f`. -/
theorem czGood_eq_off {f : En n → ℂ} {t : ℝ} {x : En n}
    (hx : x ∉ ⋃ i ∈ czCubes f t, dcube i.1 i.2) :
    czGood f t x = f x := by
  classical
  have h : ¬ ∃ j ∈ czCubes f t, x ∈ dcube j.1 j.2 := by
    simpa only [Set.mem_iUnion, exists_prop] using hx
  simp only [czGood, dite_eq_right h]

/-- An average of a function bounded by `M` is bounded by `M`. -/
private theorem norm_czAvg_le_of_bound {f : En n → ℂ} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (i : ℤ × (Fin n → ℤ)) :
    ‖czAvg f i‖ ≤ M := by
  have hv0 : volume (dcube (n := n) i.1 i.2) ≠ 0 := volume_dcube_ne_zero _ _
  have hvt : volume (dcube (n := n) i.1 i.2) ≠ ⊤ := volume_dcube_ne_top _ _
  have hr : 0 < (volume : Measure (En n)).real (dcube i.1 i.2) :=
    ENNReal.toReal_pos hv0 hvt
  unfold czAvg
  rw [setAverage_eq, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
  have hint : ‖∫ x in dcube i.1 i.2, f x‖ ≤ M * (volume : Measure (En n)).real (dcube i.1 i.2) :=
    norm_setIntegral_le_of_norm_le_const hvt.lt_top fun x _ ↦ hM x
  calc ((volume : Measure (En n)).real (dcube i.1 i.2))⁻¹ * ‖∫ x in dcube i.1 i.2, f x‖
      ≤ ((volume : Measure (En n)).real (dcube i.1 i.2))⁻¹ *
        (M * (volume : Measure (En n)).real (dcube i.1 i.2)) := by
        cas
    _ = M := by field_simp

/-- The average of `f` on a Calderón-Zygmund cube is at most `2^n t`. -/
private theorem norm_czAvg_le {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ}
    {i : ℤ × (Fin n → ℤ)} (hi : i ∈ czCubes f t) :
    ‖czAvg f i‖ ≤ 2 ^ n * t := by
  have hv0 : volume (dcube (n := n) i.1 i.2) ≠ 0 := volume_dcube_ne_zero _ _
  have hvt : volume (dcube (n := n) i.1 i.2) ≠ ⊤ := volume_dcube_ne_top _ _
  have hr : 0 < (volume : Measure (En n)).real (dcube i.1 i.2) :=
    ENNReal.toReal_pos hv0 hvt
  unfold czAvg
  rw [setAverage_eq, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
  have h1 : ‖∫ x in dcube i.1 i.2, f x‖ ≤ ∫ x in dcube i.1 i.2, ‖f x‖ :=
    norm_integral_le_integral_norm _
  have h2 := czCubes_avg_le hf hi
  rw [inv_mul_le_iff₀ hr]
  calc ‖∫ x in dcube i.1 i.2, f x‖ ≤ _ := h1
    _ ≤ _ := h2
    _ = (volume : Measure (En n)).real (dcube i.1 i.2) * (2 ^ n * t) := by cas

/-- The constant average integrates over the cube to at most the integral of `|f|`. -/
private theorem lintegral_enorm_czAvg_le {f : En n → ℂ} (hf : BoundedCompactSupport f)
    (i : ℤ × (Fin n → ℤ)) :
    ∫⁻ _ in dcube i.1 i.2, ‖czAvg f i‖ₑ ≤ ∫⁻ x in dcube i.1 i.2, ‖f x‖ₑ := by
  have hv0 := volume_dcube_ne_zero (n := n) i.1 i.2
  have hvt := volume_dcube_ne_top (n := n) i.1 i.2
  have hr : 0 < (volume : Measure (En n)).real (dcube i.1 i.2) := ENNReal.toReal_pos hv0 hvt
  rw [setLIntegral_const,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hf.integrable.integrableOn (s := dcube i.1 i.2)),
    ← ofReal_norm, ← ENNReal.ofReal_toReal hvt, ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold czAvg
  rw [setAverage_eq, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, measureReal_def]
  calc ((volume (dcube i.1 i.2)).toReal)⁻¹ * ‖∫ x in dcube i.1 i.2,
        f x‖ * (volume (dcube i.1 i.2)).toReal
      = ‖∫ x in dcube i.1 i.2, f x‖ := by
        rw [measureReal_def] at hr
        field_simp
    _ ≤ ∫ x in dcube i.1 i.2, ‖f x‖ := norm_integral_le_integral_norm _

/-- The good part is a.e. strongly measurable. -/
private theorem czGood_aestronglyMeasurable {f : En n → ℂ} (hf : BoundedCompactSupport f) (t : ℝ) :
    AEStronglyMeasurable (czGood f t) volume := by
  have hU : MeasurableSet (⋃ i ∈ czCubes f t, dcube i.1 i.2) :=
    MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ dcube_measurableSet _ _
  have h1 : AEStronglyMeasurable (czGood f t)
      (volume.restrict (⋃ i ∈ czCubes f t, dcube i.1 i.2)ᶜ) :=
    hf.aesm.restrict.congr ((ae_restrict_mem hU.compl).mono fun x hx ↦ (czGood_eq_off hx).symm)
  have h2 : AEStronglyMeasurable (czGood f t)
      (volume.restrict (⋃ i ∈ czCubes f t, dcube i.1 i.2)) := by
    rw [Set.biUnion_eq_iUnion]
    exact AEStronglyMeasurable.iUnion fun i ↦ aestronglyMeasurable_const.congr
      ((ae_restrict_mem (dcube_measurableSet _ _)).mono fun x hx ↦
        (czGood_eq_of_mem i.property hx).symm)
  have h := aestronglyMeasurable_union_iff.2 ⟨h2, h1⟩
  rwa [Set.union_compl_self, Measure.restrict_univ] at h

/-- The good part is bounded and compactly supported. -/
theorem czGood_bcs {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ} (ht : 0 < t) :
    BoundedCompactSupport (czGood f t) := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨R, hR⟩ := czCubes_bounded hf ht
  refine ⟨czGood_aestronglyMeasurable hf t, ⟨M, fun x ↦ ?_⟩, ?_⟩
  · by_cases h : ∃ i ∈ czCubes f t, x ∈ dcube i.1 i.2
    · obtain ⟨i, hi, hxi⟩ := h
      rw [czGood_eq_of_mem hi hxi]
      exact norm_czAvg_le_of_bound hM i
    · have hx' : x ∉ ⋃ i ∈ czCubes f t, dcube i.1 i.2 := by
        simpa only [Set.mem_iUnion, exists_prop] using h
      rw [czGood_eq_off hx']
      exact hM x
  · refine HasCompactSupport.intro (hf.cpt.isCompact.union (isCompact_closedBall (0 : En n) R))
      fun x hx ↦ ?_
    rw [Set.mem_union, not_or] at hx
    have hx' : x ∉ ⋃ i ∈ czCubes f t, dcube i.1 i.2 := by
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro i hi hxi
      exact hx.2 (ball_subset_closedBall (hR i hi hxi))
    rw [czGood_eq_off hx']
    exact image_eq_zero_of_notMem_tsupport hx.1

/-- The bad part vanishes for indices that are not Calderón-Zygmund cubes. -/
theorem czBad_eq_zero_of_not_mem {f : En n → ℂ} {t : ℝ} {i : ℤ × (Fin n → ℤ)}
    (hi : i ∉ czCubes f t) : czBad f t i = 0 := by
  classical
  simp only [czBad, ite_eq_right hi]

/-- `f - czGood f t` is bounded and compactly supported. -/
theorem czBad_sum_bcs {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ} (ht : 0 < t) :
    BoundedCompactSupport (f - czGood f t) := by
  exact hf.sub (czGood_bcs hf ht)

/-- Each bad part is bounded and compactly supported. -/
theorem czBad_bcs {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ} (ht : 0 < t)
    (i : ℤ × (Fin n → ℤ)) :
    BoundedCompactSupport (czBad f t i) := by
  classical
  by_cases hi : i ∈ czCubes f t
  · simp only [czBad, ite_eq_left hi]
    exact (czBad_sum_bcs hf ht).indicator (dcube_measurableSet _ _)
  · rw [czBad_eq_zero_of_not_mem hi]
    exact ⟨aestronglyMeasurable_const, ⟨0, fun x ↦ by simp⟩, HasCompactSupport.zero⟩

/-- The good part is at most `2^n t` almost everywhere. -/
private theorem norm_czGood_le {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ}
    (ht : 0 < t) (hn : 0 < n) :
    ∀ᵐ x ∂volume, ‖czGood f t x‖ ≤ 2 ^ n * t := by
  filter_upwards [norm_le_off_czCubes hf ht hn] with x hx
  by_cases h : ∃ i ∈ czCubes f t, x ∈ dcube i.1 i.2
  · obtain ⟨i, hi, hxi⟩ := h
    rw [czGood_eq_of_mem hi hxi]
    exact norm_czAvg_le hf hi
  · have hx' : x ∉ ⋃ i ∈ czCubes f t, dcube i.1 i.2 := by
      simpa only [Set.mem_iUnion, exists_prop] using h
    rw [czGood_eq_off hx']
    calc ‖f x‖ ≤ t := hx hx'
      _ ≤ 2 ^ n * t := le_mul_of_one_le_left ht.le (one_le_pow₀ one_le_two)

/-- `|czGood f t|_{L^1} ≤ |f|_{L^1}`. -/
private theorem eLpNorm_one_czGood_le {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ} :
    eLpNorm (czGood f t) 1 volume ≤ eLpNorm f 1 volume := by
  have hU : MeasurableSet (⋃ i ∈ czCubes f t, dcube i.1 i.2) :=
    MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ dcube_measurableSet _ _
  rw [eLpNorm_one_eq_lintegral_eNorm (czGood_aestronglyMeasurable hf t),
    eLpNorm_one_eq_lintegral_eNorm hf.aesm,
    ← lintegral_add_compl (fun x ↦ ‖czGood f t x‖ₑ) hU, ← lintegral_add_compl (fun x ↦ ‖f x‖ₑ) hU]
  have hc : ∫⁻ x in (⋃ i ∈ czCubes f t, dcube i.1 i.2)ᶜ, ‖czGood f t x‖ₑ
      = ∫⁻ x in (⋃ i ∈ czCubes f t, dcube i.1 i.2)ᶜ, ‖f x‖ₑ :=
    setLIntegral_congr_fun hU.compl fun x hx ↦ by rw [czGood_eq_off hx]
  have hUle : ∫⁻ x in ⋃ i ∈ czCubes f t, dcube i.1 i.2, ‖czGood f t x‖ₑ
      ≤ ∫⁻ x in ⋃ i ∈ czCubes f t, dcube i.1 i.2, ‖f x‖ₑ := by
    rw [← czCubes_tsum_volume_aux f t (fun x ↦ ‖czGood f t x‖ₑ),
      ← czCubes_tsum_volume_aux f t (fun x ↦ ‖f x‖ₑ)]
    refine tsum_le_tsum fun i ↦ ?_
    calc ∫⁻ x in dcube i.val.1 i.val.2, ‖czGood f t x‖ₑ
        = ∫⁻ _ in dcube i.val.1 i.val.2, ‖czAvg f i‖ₑ :=
          setLIntegral_congr_fun (dcube_measurableSet _ _) fun x hx ↦ by
            rw [czGood_eq_of_mem i.property hx]
      _ ≤ _ := lintegral_enorm_czAvg_le hf i
  rw [hc]
  gcongr

/-- `|czGood f t|_{L^2}^2 ≤ 2^n t |f|_{L^1}`. -/
theorem eLpNorm_two_czGood_sq_le {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ}
    (ht : 0 < t) (hn : 0 < n) :
    eLpNorm (czGood f t) 2 volume ^ 2 ≤ ENNReal.ofReal (2 ^ n * t) * eLpNorm f 1 volume := by
  have h2 : eLpNorm (czGood f t) 2 volume ^ 2 = ∫⁻ x, ‖czGood f t x‖ₑ ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (czGood_aestronglyMeasurable hf t), ENNReal.toReal_ofNat, ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul]
    norm_num
  rw [h2]
  have hC : ENNReal.ofReal (2 ^ n * t) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ∫⁻ x, ‖czGood f t x‖ₑ ^ 2 ≤ ∫⁻ x, ENNReal.ofReal (2 ^ n * t) * ‖czGood f t x‖ₑ := by
        refine lintegral_mono_ae ?_
        filter_upwards [norm_czGood_le hf ht hn] with x hx
        rw [sq]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hx
    _ = ENNReal.ofReal (2 ^ n * t) * ∫⁻ x, ‖czGood f t x‖ₑ := lintegral_const_mul' _ _ hC
    _ ≤ ENNReal.ofReal (2 ^ n * t) * eLpNorm f 1 volume := by
        rw [← eLpNorm_one_eq_lintegral_eNorm (czGood_aestronglyMeasurable hf t)]
        gcongr
        exact eLpNorm_one_czGood_le hf

/-- Each bad part has mean zero. -/
theorem integral_czBad {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ} {i : ℤ × (Fin n → ℤ)}
    (hi : i ∈ czCubes f t) :
    ∫ x, czBad f t i x = 0 := by
  classical
  have hQ := dcube_measurableSet (n := n) i.1 i.2
  have hvt := volume_dcube_ne_top (n := n) i.1 i.2
  have hv0 := volume_dcube_ne_zero (n := n) i.1 i.2
  simp only [czBad, ite_eq_left hi]
  rw [integral_indicator hQ]
  have hcongr : ∫ x in dcube i.1 i.2, (f - czGood f t) x = ∫ x in dcube i.1 i.2,
      (f x - czAvg f i) :=
    setIntegral_congr_fun hQ fun x hx ↦ by simp only [Pi.sub_apply, czGood_eq_of_mem hi hx]
  rw [hcongr, integral_sub hf.integrable.integrableOn (integrableOn_const hvt), setIntegral_const]
  unfold czAvg
  rw [setAverage_eq, smul_smul, measureReal_def, mul_inv_cancel₀ (ENNReal.toReal_pos hv0 hvt).ne',
    one_smul, sub_self]

/-- The `L^1` norm of a bad part is at most twice the integral of `|f|` over its cube. -/
private theorem eLpNorm_one_czBad_le {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ}
    {i : ℤ × (Fin n → ℤ)}
    (hi : i ∈ czCubes f t) :
    ∫⁻ x, ‖czBad f t i x‖ₑ ≤ 2 * ∫⁻ x in dcube i.1 i.2, ‖f x‖ₑ := by
  classical
  have hQ := dcube_measurableSet (n := n) i.1 i.2
  simp only [czBad, ite_eq_left hi, eNorm_indicator_eq_indicator_eNorm]
  rw [lintegral_indicator hQ]
  calc ∫⁻ x in dcube i.1 i.2, ‖(f - czGood f t) x‖ₑ
      = ∫⁻ x in dcube i.1 i.2, ‖f x - czAvg f i‖ₑ :=
        setLIntegral_congr_fun hQ fun x hx ↦ by simp only [Pi.sub_apply, czGood_eq_of_mem hi hx]
    _ ≤ ∫⁻ x in dcube i.1 i.2, (‖f x‖ₑ + ‖czAvg f i‖ₑ) := lintegral_mono fun x ↦ eNorm_sub_le
    _ = (∫⁻ x in dcube i.1 i.2, ‖f x‖ₑ) + ∫⁻ _ in dcube i.1 i.2, ‖czAvg f i‖ₑ :=
        lintegral_add_right' _ aemeasurable_const
    _ ≤ (∫⁻ x in dcube i.1 i.2, ‖f x‖ₑ) + ∫⁻ x in dcube i.1 i.2, ‖f x‖ₑ := by
        gcongr (∫⁻ x in dcube i.1 i.2, ‖f x‖ₑ) + ?_
        exact lintegral_enorm_czAvg_le hf i
    _ = 2 * ∫⁻ x in dcube i.1 i.2, ‖f x‖ₑ := (two_mul _).symm

/-- The bad parts have total `L^1` norm at most `2 |f|_{L^1}`. -/
theorem tsum_eLpNorm_one_czBad_le {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ} :
    ∑' i : czCubes f t, ∫⁻ x, ‖czBad f t i x‖ₑ ≤ 2 * ∫⁻ x, ‖f x‖ₑ := by
  calc ∑' i : czCubes f t, ∫⁻ x, ‖czBad f t i x‖ₑ
      ≤ ∑' i : czCubes f t, 2 * ∫⁻ x in dcube i.val.1 i.val.2, ‖f x‖ₑ :=
        tsum_le_tsum fun i ↦ eLpNorm_one_czBad_le hf i.property
    _ = 2 * ∫⁻ x in ⋃ i ∈ czCubes f t, dcube i.1 i.2, ‖f x‖ₑ := by
        rw [ENNReal.tsum_mul_left, czCubes_tsum_volume_aux]
    _ ≤ 2 * ∫⁻ x, ‖f x‖ₑ := by
        gcongr
        exact Measure.restrict_le_self

end BoussinesqBlowup.Lit.CalderonZygmund
