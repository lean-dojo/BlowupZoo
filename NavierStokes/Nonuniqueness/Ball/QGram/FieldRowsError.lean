/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.FieldRowsData
public import NavierStokes.Nonuniqueness.Ball.QGram.TrigVectors
public import NavierStokes.Nonuniqueness.Ball.QMatrix.ModeBounds
public import NavierStokes.Nonuniqueness.Ball.RadialBounds
public import NavierStokes.Nonuniqueness.Ball.Eigenfunctions
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The error of the frame components of the fields at a node

At a node `s = u / v` of `[0, 1]` the Gram kernel computes, for every field `a` and frame
component `I`, a two-sided row of `199` coefficients on the grid `2 ^ (-56)` (`psiCoeff`): the
rounded radial combinations `û_g = zShift 152 (∑_{k ∈ g} n_k N_{k a} w_k)` of the groups, with
node values `n_k` on the grid `2 ^ (-48)`, eigenvector numerators `N_{k a}` on `2 ^ (-96)` and
weights `w_k = wfixOf` on `2 ^ (-64)`, times the rounded angular rows of the degree of the group,
summed and rounded once more. `abs_trigSum_oddPsi_sub_le` and `abs_trigSum_evenPsi_sub_le` bound
the two-sided sum of that row, uniformly in the polar angle, against `psiScale` times frame
component `I` of the approximate eigenfunction `ψ̄_a` at radius `32 s` (`oddFrame`,
`evenFrame`), by `oddPsiError ≤ 10 ^ (-13)` and `evenPsiError ≤ 4 · 10 ^ (-13)`.

The exact two-sided rows `angExact` of `S_l` and `S_l'` sum to the angular factors
(`trigSum_angExact_false`, `trigSum_angExact_true`), have coefficients of absolute sum `1` and at
most `l`, and the rounded rows differ from them by at most `(l + 1) 2 ^ (-57)` in the sum of
their slots (`sum_abs_angCoeff56_sub_le`). Per mode, the node value is within
`nodeEta · 2 ^ (-48)` of the reduced radial factor, `nodeEta ≤ 0.7746` for perturbation
constants at most `2 ^ 14`, and the weight is within `2 ^ (-63)` of the frame weight over
`√(2 / π)` (`abs_wfixOf_sub_le`: exact for the meridional modes, from the integer square root
for the azimuthal ones and from a decimal enclosure of `π` for `e_z`). The amplitude bounds of
`oddAmp` bound the exact combinations that multiply the rounding of the angular rows.

The error is `199 · 2 ^ (-57)` for the last rounding, `2 ^ (-57) ∑_g (l_g + (l_g + 1) 2 ^ (-57))`
for the rounding of the groups, and a sum over the modes (`abs_trigSum_groups_sub_le`), which the
field sums of `NavierStokes.Nonuniqueness.Ball.QGram.FieldRowsData` bound.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics PDE.Analysis PDE.Analysis.SpecialFunctions
open CAS.Analysis.SpecialFunctions
open PDE.Fluid.Stokes.Ball

/-! ### Two-sided sums -/

/-- A centered window splits into its central slot and pairs at equal positive and negative
distances. The identity includes the zero-width window. -/
theorem sum_range_two_sided_slots {M : Type*} [AddCommMonoid M] (K : ℕ) (F : ℕ → M) :
    ∑ q ∈ range (2 * K + 1), F q = F K + ∑ f ∈ range K, (F (K + 1 + f) + F (K - 1 - f)) := by
  rw [show 2 * K + 1 = (K + 1) + K by ring, sum_range_add, sum_range_succ,
    ← sum_range_reflect F K, sum_add_distrib]
  abel

/-- Cosine synthesis combines the coefficients at opposite frequencies by addition, retaining the
central coefficient as the constant term. -/
theorem trigSum_false_eq_pairs (K : ℕ) (v : ℕ → ℝ) (θ : ℝ) :
    trigSum K v false θ =
      v K + ∑ f ∈ range K, (v (K + 1 + f) + v (K - 1 - f)) * cos ((f + 1 : ℕ) * θ) := by
  unfold trigSum
  rw [sum_range_two_sided_slots]
  congr 1
  · simp [trigFun, trigArg]
  · refine sum_congr rfl fun f hf ↦ ?_
    rw [mem_range] at hf
    simp only [trigFun, Bool.false_eq_true, ↓reduceIte, trigArg]
    have h1 : ((K + 1 + f : ℕ) : ℝ) - K = ((f + 1 : ℕ) : ℝ) := by push_cast; ring
    have h2 : ((K - 1 - f : ℕ) : ℝ) - K = -((f + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, h2, neg_mul, cos_neg]
    ring

/-- Sine synthesis combines opposite frequencies by subtraction; the central coefficient contributes
zero. -/
theorem trigSum_true_eq_pairs (K : ℕ) (v : ℕ → ℝ) (θ : ℝ) :
    trigSum K v true θ =
      ∑ f ∈ range K, (v (K + 1 + f) - v (K - 1 - f)) * sin ((f + 1 : ℕ) * θ) := by
  unfold trigSum
  rw [sum_range_two_sided_slots]
  have h0 : v K * trigFun true (trigArg K K θ) = 0 := by simp [trigFun, trigArg]
  rw [h0, zero_add]
  refine sum_congr rfl fun f hf ↦ ?_
  rw [mem_range] at hf
  simp only [trigFun, ↓reduceIte, trigArg]
  have h1 : ((K + 1 + f : ℕ) : ℝ) - K = ((f + 1 : ℕ) : ℝ) := by push_cast; ring
  have h2 : ((K - 1 - f : ℕ) : ℝ) - K = -((f + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [h1, h2, neg_mul, sin_neg]
  ring

/-- Subtracting coefficient rows subtracts their trigonometric syntheses with the same center and
type. -/
theorem trigSum_sub_rows (K : ℕ) (v w : ℕ → ℝ) (s : Bool) (θ : ℝ) :
    trigSum K (fun q ↦ v q - w q) s θ = trigSum K v s θ - trigSum K w s θ := by
  unfold trigSum
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun q _ ↦ by ring

/-- Synthesizing a list of weighted coefficient rows equals the same weighted list sum of their
syntheses, with repetitions retained. -/
theorem trigSum_psiList_sum {ι : Type*} (L : List ι) (K : ℕ) (c : ι → ℝ) (v : ι → ℕ → ℝ)
    (s : Bool) (θ : ℝ) :
    trigSum K (fun q ↦ (L.map fun g ↦ c g * v g q).sum) s θ =
      (L.map fun g ↦ c g * trigSum K (v g) s θ).sum := by
  induction L with
  | nil => simp [trigSum]
  | cons g L ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    unfold trigSum
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun q _ ↦ by ring

/-! ### Sums over lists of groups -/

/-- The difference of two group-list sums is the sum of the corresponding pointwise differences. -/
theorem psiList_sum_sub {ι : Type*} (L : List ι) (f h : ι → ℝ) :
    (L.map fun g ↦ f g - h g).sum = (L.map f).sum - (L.map h).sum := by
  induction L with
  | nil => simp
  | cons g L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- **The error of a combination of rounded rows.** The rows `out` approximate the combination
`∑_g Û_g A_g` within `ρ` per slot; the error against `∑_g U_g a_g` in a two-sided sum is at
most `199 ρ` plus, per group, the error of `Û_g` times the sum of `|A_g|` and `|U_g|` times the
sum of `|A_g - a_g|`. -/
theorem abs_trigSum_combination_sub_le {ι : Type*} (L : List ι) (out : ℕ → ℝ)
    (Uh U : ι → ℝ) (A a : ι → ℕ → ℝ) (s : Bool) (θ ρ : ℝ)
    (hout : ∀ q < 199, |out q - (L.map fun g ↦ Uh g * A g q).sum| ≤ ρ) :
    |trigSum 99 out s θ - (L.map fun g ↦ U g * trigSum 99 (a g) s θ).sum| ≤
      199 * ρ + (L.map fun g ↦ |Uh g - U g| * ∑ q ∈ range 199, |A g q| +
        |U g| * ∑ q ∈ range 199, |A g q - a g q|).sum := by
  rw [← trigSum_psiList_sum, ← trigSum_sub_rows]
  refine (abs_trigSum_le_sum_abs _ _ _ _).trans ?_
  have hq : ∀ q ∈ range (2 * 99 + 1), |out q - (L.map fun g ↦ U g * a g q).sum| ≤
      ρ + (L.map fun g ↦ |Uh g - U g| * |A g q| + |U g| * |A g q - a g q|).sum := by
    intro q hq
    rw [mem_range] at hq
    have e : out q - (L.map fun g ↦ U g * a g q).sum = (out q - (L.map fun g ↦ Uh g * A g q).sum) +
        (L.map fun g ↦ (Uh g - U g) * A g q + U g * (A g q - a g q)).sum := by
      have : (L.map fun g ↦ (Uh g - U g) * A g q + U g * (A g q - a g q)).sum =
          (L.map fun g ↦ Uh g * A g q - U g * a g q).sum :=
        congrArg List.sum (List.map_congr_left fun g _ ↦ by ring)
      rw [this, psiList_sum_sub]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (hout q (by omega)) ?_)
    refine (List.le_sum_of_subadditive (abs : ℝ → ℝ) abs_zero.le abs_add_le _).trans ?_
    rw [List.map_map]
    refine List.sum_le_sum fun g _ ↦ ?_
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul]
  have e2 : ∀ g, ∑ q ∈ range (2 * 99 + 1), (|Uh g - U g| * |A g q| + |U g| * |A g q - a g q|) =
      |Uh g - U g| * ∑ q ∈ range 199, |A g q| + |U g| * ∑ q ∈ range 199, |A g q - a g q| :=
    fun g ↦ by rw [sum_add_distrib, mul_sum, mul_sum]
  refine (sum_le_sum hq).trans (le_of_eq ?_)
  have hc := Multiset.sum_map_sum (m := (L : Multiset ι)) (s := range (2 * 99 + 1))
    (f := fun g q ↦ |Uh g - U g| * |A g q| + |U g| * |A g q - a g q|)
  simp only [Multiset.map_coe, Multiset.sum_coe] at hc
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← hc]
  simp only [e2]
  norm_num

/-! ### The exact angular rows -/

/-- The frequency `|q - 99|` of slot `q` of a two-sided row. -/
def slotFreq (q : ℕ) : ℕ := if 99 ≤ q then q - 99 else 99 - q

/-- The exact coefficient at slot `q` of the two-sided row of `S_l` (`isSin = false`) or of
`S_l'` (`isSin = true`), the values that `angCoeff56` rounds. -/
def angExact (isSin : Bool) (l q : ℕ) : ℝ :=
  if slotFreq q % 2 ≠ l % 2 ∨ l < slotFreq q then 0 else
    if isSin then
      (if slotFreq q = 0 then 0 else (if 99 ≤ q then -1 else 1) *
        (angularSinCoeff l ((slotFreq q - l % 2) / 2) : ℝ) / (2 * 4 ^ l))
    else if slotFreq q = 0 then (angularCoeff l ((slotFreq q - l % 2) / 2) : ℝ) / 4 ^ l
      else (angularCoeff l ((slotFreq q - l % 2) / 2) : ℝ) / (2 * 4 ^ l)

/-- The coefficient of `cos (F θ)` in `S_l`. -/
def angFreqCos (l F : ℕ) : ℝ :=
  if F % 2 = l % 2 ∧ F ≤ l then (angularCoeff l ((F - l % 2) / 2) : ℝ) / 4 ^ l else 0

/-- The coefficient of `-sin (F θ)` in `S_l'`. -/
def angFreqSin (l F : ℕ) : ℝ :=
  if F % 2 = l % 2 ∧ F ≤ l then (angularSinCoeff l ((F - l % 2) / 2) : ℝ) / 4 ^ l else 0

/-- The central angular slot has frequency zero. -/
theorem slotFreq_center : slotFreq 99 = 0 := rfl

/-- Above the angular center 99, slot distance is the positive frequency. -/
theorem slotFreq_up (f : ℕ) : slotFreq (99 + 1 + f) = f + 1 := by
  unfold slotFreq; rw [ite_eq_left (by omega)]; omega

/-- Below the angular center 99, the reflected slot has the same positive frequency as its partner
above the center. -/
theorem slotFreq_down {f : ℕ} (hf : f < 99) : slotFreq (99 - 1 - f) = f + 1 := by
  unfold slotFreq; rw [ite_eq_right (by omega)]; omega

/-- The one-sided cosine coefficients of the zonal harmonic are nonnegative, including the zero
extension outside the degree and parity constraints. -/
theorem angFreqCos_nonneg (l F : ℕ) : 0 ≤ angFreqCos l F := by
  unfold angFreqCos; split_ifs <;> positivity

/-- The magnitudes of the one-sided differentiated angular coefficients are nonnegative; the
derivative sign is inserted separately. -/
theorem angFreqSin_nonneg (l F : ℕ) : 0 ≤ angFreqSin l F := by
  unfold angFreqSin; split_ifs <;> positivity

/-- The differentiated angular row has no constant-frequency term. -/
theorem angFreqSin_zero (l : ℕ) : angFreqSin l 0 = 0 := by
  unfold angFreqSin angularSinCoeff
  split_ifs with h
  · rw [show (0 - l % 2) / 2 = 0 by omega, ← h.1]
    simp
  · rfl

/-- At the central slot the exact cosine row contains its full constant coefficient, while the exact
sine row vanishes. -/
theorem angExact_center (isSin : Bool) (l : ℕ) :
    angExact isSin l 99 = if isSin then 0 else angFreqCos l 0 := by
  unfold angExact angFreqCos
  rw [slotFreq_center]
  cases isSin <;> split_ifs <;> first | rfl | (exfalso; omega)

/-- Each nonzero-frequency cosine coefficient is divided equally between the positive and negative
frequency slots of the centered row. -/
theorem angExact_pair_false (l : ℕ) {f : ℕ} (hf : f < 99) :
    angExact false l (99 + 1 + f) = angFreqCos l (f + 1) / 2 ∧
      angExact false l (99 - 1 - f) = angFreqCos l (f + 1) / 2 := by
  unfold angExact angFreqCos
  rw [slotFreq_up, slotFreq_down hf]
  by_cases hc : (f + 1) % 2 = l % 2 ∧ f + 1 ≤ l
  · have hc' : ¬((f + 1) % 2 ≠ l % 2 ∨ l < f + 1) := by omega
    rw [ite_eq_left hc]
    simp only [hc', Bool.false_eq_true, ↓reduceIte, Nat.add_one_ne_zero]
    constructor <;> ring
  · have hc' : (f + 1) % 2 ≠ l % 2 ∨ l < f + 1 := by omega
    rw [ite_eq_right hc]
    simp only [hc', ↓reduceIte, zero_div, and_self]

/-- The exact derivative row divides each frequency magnitude equally between opposite slots, with
the negative sign on the positive-frequency slot. -/
theorem angExact_pair_true (l : ℕ) {f : ℕ} (hf : f < 99) :
    angExact true l (99 + 1 + f) = -(angFreqSin l (f + 1) / 2) ∧
      angExact true l (99 - 1 - f) = angFreqSin l (f + 1) / 2 := by
  unfold angExact angFreqSin
  rw [slotFreq_up, slotFreq_down hf]
  have h1 : 99 ≤ 99 + 1 + f := by omega
  have h2 : ¬99 ≤ 99 - 1 - f := by omega
  by_cases hc : (f + 1) % 2 = l % 2 ∧ f + 1 ≤ l
  · have hc' : ¬((f + 1) % 2 ≠ l % 2 ∨ l < f + 1) := by omega
    rw [ite_eq_left hc]
    simp only [hc', h1, h2, ↓reduceIte, Nat.add_one_ne_zero]
    constructor <;> ring
  · have hc' : (f + 1) % 2 ≠ l % 2 ∨ l < f + 1 := by omega
    rw [ite_eq_right hc]
    simp only [hc', ↓reduceIte, zero_div, neg_zero, and_self]

/-- Collecting a sum over the frequencies `F < 100` of the parity of `l` and at most `l` along
the index `j` of `F = 2j + l mod 2`. -/
theorem sum_freq_eq {l : ℕ} (hl : l ≤ 99) (g φ : ℕ → ℝ) :
    ∑ F ∈ range 100, (if F % 2 = l % 2 ∧ F ≤ l then g ((F - l % 2) / 2) else 0) * φ F =
      ∑ j ∈ range (l / 2 + 1), g j * φ (2 * j + l % 2) := by
  have hinj : Set.InjOn (fun j ↦ 2 * j + l % 2) (range (l / 2 + 1)) := fun a _ b _ h ↦ by
    simp only at h
    omega
  have hsub : (range (l / 2 + 1)).image (fun j ↦ 2 * j + l % 2) ⊆ range 100 := by
    intro F hF
    simp only [mem_image, mem_range] at hF ⊢
    obtain ⟨j, hj, rfl⟩ := hF
    omega
  rw [← sum_subset hsub ?_, sum_image hinj]
  · refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [ite_eq_left (show (2 * j + l % 2) % 2 = l % 2 ∧ 2 * j + l % 2 ≤ l by omega),
      show (2 * j + l % 2 - l % 2) / 2 = j by omega]
  · intro F _ hF
    simp only [mem_image, mem_range, not_exists, not_and] at hF
    rw [ite_eq_right ?_, zero_mul]
    rintro ⟨h1, h2⟩
    exact hF ((F - l % 2) / 2) (by omega) (by omega)

/-- Through degree 99, the integer cosine coefficients sum to `4^l`, the value obtained by
evaluating the zonal harmonic at angle zero. -/
theorem sum_angularCoeff_eq {l : ℕ} (hl : l ≤ 99) :
    ∑ j ∈ range (l / 2 + 1), (angularCoeff l j : ℝ) = 4 ^ l := by
  have h := four_pow_mul_zonalHarmonic hl 0
  simp only [mul_zero, Real.cos_zero, mul_one] at h
  rw [← h, zonalHarmonic, Real.cos_zero, legendre_eval_one, mul_one]

/-- For degree at most 99, the 199-slot exact cosine row synthesizes the zonal harmonic at every
real angle. -/
theorem trigSum_angExact_false {l : ℕ} (hl : l ≤ 99) (θ : ℝ) :
    trigSum 99 (angExact false l) false θ = zonalHarmonic l θ := by
  rw [trigSum_false_eq_pairs, angExact_center]
  have hpair : ∀ f ∈ range 99, (angExact false l (99 + 1 + f) + angExact false l (99 - 1 - f)) *
      cos ((f + 1 : ℕ) * θ) = angFreqCos l (f + 1) * cos ((f + 1 : ℕ) * θ) := fun f hf ↦ by
    obtain ⟨h1, h2⟩ := angExact_pair_false l (mem_range.mp hf)
    rw [h1, h2]
    ring
  rw [sum_congr rfl hpair]
  have h100 : ∑ F ∈ range 100, angFreqCos l F * cos ((F : ℕ) * θ) =
      ∑ f ∈ range 99, angFreqCos l (f + 1) * cos ((f + 1 : ℕ) * θ) + angFreqCos l 0 := by
    rw [sum_range_succ']
    simp
  have hS : zonalHarmonic l θ = ∑ j ∈ range (l / 2 + 1),
      (angularCoeff l j : ℝ) / 4 ^ l * cos ((2 * j + l % 2 : ℕ) * θ) := by
    have h := four_pow_mul_zonalHarmonic hl θ
    have e : ∑ j ∈ range (l / 2 + 1), (angularCoeff l j : ℝ) / 4 ^ l *
        cos ((2 * j + l % 2 : ℕ) * θ) = (∑ j ∈ range (l / 2 + 1), (angularCoeff l j : ℝ) *
          cos ((2 * j + l % 2 : ℕ) * θ)) / 4 ^ l := by
      rw [sum_div]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [e, ← h]
    field_simp
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [add_comm, ← h100, hS]
  have := sum_freq_eq hl (fun j ↦ (angularCoeff l j : ℝ) / 4 ^ l) (fun F ↦ cos ((F : ℕ) * θ))
  rw [← this]
  refine sum_congr rfl fun F _ ↦ ?_
  unfold angFreqCos
  split_ifs <;> simp

/-- For degree at most 99, the 199-slot exact sine row synthesizes the angular derivative of the
zonal harmonic, including its derivative sign. -/
theorem trigSum_angExact_true {l : ℕ} (hl : l ≤ 99) (θ : ℝ) :
    trigSum 99 (angExact true l) true θ = zonalHarmonicDeriv l θ := by
  rw [trigSum_true_eq_pairs]
  have hpair : ∀ f ∈ range 99, (angExact true l (99 + 1 + f) - angExact true l (99 - 1 - f)) *
      sin ((f + 1 : ℕ) * θ) = -(angFreqSin l (f + 1) * sin ((f + 1 : ℕ) * θ)) := fun f hf ↦ by
    obtain ⟨h1, h2⟩ := angExact_pair_true l (mem_range.mp hf)
    rw [h1, h2]
    ring
  rw [sum_congr rfl hpair, sum_neg_distrib]
  have h100 : ∑ F ∈ range 100, angFreqSin l F * sin ((F : ℕ) * θ) =
      ∑ f ∈ range 99, angFreqSin l (f + 1) * sin ((f + 1 : ℕ) * θ) := by
    rw [sum_range_succ']
    simp
  have hD : zonalHarmonicDeriv l θ = -∑ j ∈ range (l / 2 + 1),
      (angularSinCoeff l j : ℝ) / 4 ^ l * sin ((2 * j + l % 2 : ℕ) * θ) := by
    have h := four_pow_mul_zonalHarmonicDeriv hl θ
    have e : ∑ j ∈ range (l / 2 + 1), (angularSinCoeff l j : ℝ) / 4 ^ l *
        sin ((2 * j + l % 2 : ℕ) * θ) = (∑ j ∈ range (l / 2 + 1), (angularSinCoeff l j : ℝ) *
          sin ((2 * j + l % 2 : ℕ) * θ)) / 4 ^ l := by
      rw [sum_div]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [e, ← neg_div, ← h]
    field_simp
  rw [← h100, hD]
  congr 1
  have := sum_freq_eq hl (fun j ↦ (angularSinCoeff l j : ℝ) / 4 ^ l) (fun F ↦ sin ((F : ℕ) * θ))
  rw [← this]
  refine sum_congr rfl fun F _ ↦ ?_
  unfold angFreqSin
  split_ifs <;> simp

/-- The exact two-sided cosine row has absolute coefficient mass one through degree 99. Its
nonnegative one-sided coefficients are normalized by their sum `4^l`. -/
theorem sum_abs_angExact_false {l : ℕ} (hl : l ≤ 99) :
    ∑ q ∈ range 199, |angExact false l q| = 1 := by
  rw [show (199 : ℕ) = 2 * 99 + 1 from rfl, sum_range_two_sided_slots, angExact_center]
  have hpair : ∀ f ∈ range 99, |angExact false l (99 + 1 + f)| + |angExact false l (99 - 1 - f)| =
      angFreqCos l (f + 1) * 1 := fun f hf ↦ by
    obtain ⟨h1, h2⟩ := angExact_pair_false l (mem_range.mp hf)
    rw [h1, h2, abs_of_nonneg (by have := angFreqCos_nonneg l (f + 1); positivity)]
    ring
  rw [sum_congr rfl hpair]
  simp only [Bool.false_eq_true, ↓reduceIte, abs_of_nonneg (angFreqCos_nonneg l 0)]
  have h100 : ∑ F ∈ range 100, angFreqCos l F * 1 =
      ∑ f ∈ range 99, angFreqCos l (f + 1) * 1 + angFreqCos l 0 := by
    rw [sum_range_succ', mul_one]
  rw [add_comm, ← h100]
  have := sum_freq_eq hl (fun j ↦ (angularCoeff l j : ℝ) / 4 ^ l) (fun _ ↦ 1)
  rw [show ∑ F ∈ range 100, angFreqCos l F * 1 = ∑ F ∈ range 100,
      (if F % 2 = l % 2 ∧ F ≤ l then (fun j ↦ (angularCoeff l j : ℝ) / 4 ^ l) ((F - l % 2) / 2)
        else 0) * 1 from sum_congr rfl fun F _ ↦ rfl, this]
  simp only [mul_one]
  rw [← sum_div, sum_angularCoeff_eq hl, div_self (by positivity)]

/-- The exact derivative row has absolute coefficient mass at most its degree through degree 99,
since every differentiated frequency is at most that degree. -/
theorem sum_abs_angExact_true_le {l : ℕ} (hl : l ≤ 99) :
    ∑ q ∈ range 199, |angExact true l q| ≤ l := by
  rw [show (199 : ℕ) = 2 * 99 + 1 from rfl, sum_range_two_sided_slots, angExact_center]
  have hpair : ∀ f ∈ range 99, |angExact true l (99 + 1 + f)| + |angExact true l (99 - 1 - f)| =
      angFreqSin l (f + 1) * 1 := fun f hf ↦ by
    obtain ⟨h1, h2⟩ := angExact_pair_true l (mem_range.mp hf)
    rw [h1, h2, abs_neg, abs_of_nonneg (by have := angFreqSin_nonneg l (f + 1); positivity)]
    ring
  rw [sum_congr rfl hpair]
  simp only [↓reduceIte, abs_zero, zero_add]
  have h100 : ∑ F ∈ range 100, angFreqSin l F * 1 =
      ∑ f ∈ range 99, angFreqSin l (f + 1) * 1 := by
    rw [sum_range_succ', angFreqSin_zero, mul_one, add_zero]
  rw [← h100]
  have := sum_freq_eq hl (fun j ↦ (angularSinCoeff l j : ℝ) / 4 ^ l) (fun _ ↦ 1)
  rw [show ∑ F ∈ range 100, angFreqSin l F * 1 = ∑ F ∈ range 100,
      (if F % 2 = l % 2 ∧ F ≤ l then (fun j ↦ (angularSinCoeff l j : ℝ) / 4 ^ l)
        ((F - l % 2) / 2) else 0) * 1 from sum_congr rfl fun F _ ↦ rfl, this]
  simp only [mul_one]
  have hle : ∀ j ∈ range (l / 2 + 1), (angularSinCoeff l j : ℝ) / 4 ^ l ≤
      l * ((angularCoeff l j : ℝ) / 4 ^ l) := fun j hj ↦ by
    rw [mem_range] at hj
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold angularSinCoeff
    push_cast
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 2 * j + l % 2 ≤ l := by omega
    exact_mod_cast this
  refine (sum_le_sum hle).trans (le_of_eq ?_)
  rw [← mul_sum, ← sum_div, sum_angularCoeff_eq hl, div_self (by positivity), mul_one]

/-! ### The rounding of the angular rows -/

/-- Whether slot `q` of a row of degree `l` carries a coefficient. -/
def angOn (l q : ℕ) : Bool := slotFreq q % 2 == l % 2 && Nat.ble (slotFreq q) l

/-- Rounding an angular numerator to 56 fractional bits incurs normalized error at most `2^-57` for
any positive denominator exponent. -/
theorem abs_roundShift_div_sub_le {g : ℕ} (hg : 1 ≤ g) (c : ℕ) :
    |((roundShift g ((c : ℤ) * 2 ^ 56) : ℤ) : ℝ) / 2 ^ 56 - (c : ℝ) / 2 ^ g| ≤ 1 / 2 ^ 57 := by
  have h := abs_roundShift_sub_le g hg ((c : ℤ) * 2 ^ 56)
  have hc : (((c : ℤ) * 2 ^ 56 : ℤ) : ℝ) = (c : ℝ) * 2 ^ 56 := by push_cast; ring
  rw [hc] at h
  set r : ℝ := ((roundShift g ((c : ℤ) * 2 ^ 56) : ℤ) : ℝ)
  have e : r / 2 ^ 56 - (c : ℝ) / 2 ^ g = (r - (c : ℝ) * 2 ^ 56 / 2 ^ g) / 2 ^ 56 := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 56)]
  calc _ ≤ (1 / 2) / (2 : ℝ) ^ 56 := div_le_div_of_nonneg_right h (by positivity)
    _ = 1 / 2 ^ 57 := by norm_num

/-- The rounding error of an angular coefficient: at most `2 ^ (-57)` on the slots that carry a
coefficient, none elsewhere. -/
theorem abs_angCoeff56_sub_angExact_le (isSin : Bool) {l : ℕ} (hl1 : 1 ≤ l) (q : ℕ) :
    |(angCoeff56 isSin l q : ℝ) / 2 ^ 56 - angExact isSin l q| ≤
      if angOn l q then 1 / 2 ^ 57 else 0 := by
  have h4 : (4 : ℝ) ^ l = 2 ^ (2 * l) := by rw [pow_mul]; norm_num
  have h4' : (2 : ℝ) * 4 ^ l = 2 ^ (2 * l + 1) := by rw [pow_succ, pow_mul]; norm_num; ring
  unfold angCoeff56 angExact angOn slotFreq
  simp only []
  generalize (if 99 ≤ q then q - 99 else 99 - q) = f
  by_cases hc : f % 2 ≠ l % 2 ∨ l < f
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hon : (f % 2 == l % 2 && Nat.ble f l) = false := by
      rw [Bool.eq_false_iff]
      simp only [ne_eq, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
      omega
    simp [hon]
  · rw [ite_eq_right hc, ite_eq_right hc]
    have hon : (f % 2 == l % 2 && Nat.ble f l) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
      omega
    simp only [hon, ↓reduceIte]
    cases isSin
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hf : f = 0
      · simp only [hf, ↓reduceIte]
        rw [h4]
        exact abs_roundShift_div_sub_le (by omega) _
      · simp only [hf, ↓reduceIte]
        rw [h4']
        exact abs_roundShift_div_sub_le (by omega) _
    · simp only [↓reduceIte]
      by_cases hf : f = 0
      · simp [hf]
      · simp only [hf, ↓reduceIte]
        have hr := abs_roundShift_div_sub_le (g := 2 * l + 1) (by omega)
          (angularSinCoeff l ((f - l % 2) / 2))
        rw [← h4'] at hr
        by_cases hq : 99 ≤ q
        · simp only [hq, ↓reduceIte, Int.cast_neg]
          rw [show -((roundShift (2 * l + 1) ((angularSinCoeff l ((f - l % 2) / 2) : ℤ) *
              2 ^ 56) : ℤ) : ℝ) / 2 ^ 56 - -1 * (angularSinCoeff l ((f - l % 2) / 2) : ℝ) /
                (2 * 4 ^ l) = -(((roundShift (2 * l + 1) ((angularSinCoeff l
                  ((f - l % 2) / 2) : ℤ) * 2 ^ 56) : ℤ) : ℝ) / 2 ^ 56 -
                    (angularSinCoeff l ((f - l % 2) / 2) : ℝ) / (2 * 4 ^ l)) by ring, abs_neg]
          exact hr
        · simp only [hq, ↓reduceIte, one_mul]
          exact hr

/-- A degree below 100 activates at most `l+1` positions of the 199-slot parity-restricted angular
row, so its total half-unit rounding allowance is `(l+1)*2^-57`. -/
theorem sum_angOn_le {l : ℕ} (hl : l < 100) :
    ∑ q ∈ range 199, (if angOn l q then (1 : ℝ) / 2 ^ 57 else 0) ≤ ((l : ℝ) + 1) / 2 ^ 57 := by
  have hc : ∀ m < 100, natSum 199 (fun q ↦ if angOn m q then 1 else 0) ≤ m + 1 := by
    decide +kernel
  have h := hc l hl
  rw [natSum_eq_sum] at h
  have h' : ((∑ q ∈ range 199, if angOn l q then 1 else 0 : ℕ) : ℝ) ≤ l + 1 := by
    exact_mod_cast h
  push_cast [Nat.cast_ite] at h'
  rw [show ∑ q ∈ range 199, (if angOn l q then (1 : ℝ) / 2 ^ 57 else 0) =
      (∑ q ∈ range 199, if angOn l q then (1 : ℝ) else 0) / 2 ^ 57 by
    rw [sum_div]; exact sum_congr rfl fun q _ ↦ by split_ifs <;> simp]
  exact div_le_div_of_nonneg_right h' (by positivity)

/-- The rounded angular row of degree `l` differs from the exact one by at most `(l + 1)`
times `2 ^ (-57)` in the sum of the slots. -/
theorem sum_abs_angCoeff56_sub_le (isSin : Bool) {l : ℕ} (hl1 : 1 ≤ l) (hl : l ≤ 99) :
    ∑ q ∈ range 199, |(angCoeff56 isSin l q : ℝ) / 2 ^ 56 - angExact isSin l q| ≤
      ((l : ℝ) + 1) / 2 ^ 57 :=
  (sum_le_sum fun q _ ↦ abs_angCoeff56_sub_angExact_le isSin hl1 q).trans
    (sum_angOn_le (by omega))

/-- The sum of the slots of a rounded angular row of degree `l`: at most `l + (l + 1) 2 ^ (-57)`. -/
theorem sum_abs_angCoeff56_le (isSin : Bool) {l : ℕ} (hl1 : 1 ≤ l) (hl : l ≤ 99) :
    ∑ q ∈ range 199, |(angCoeff56 isSin l q : ℝ) / 2 ^ 56| ≤ (l : ℝ) + ((l : ℝ) + 1) / 2 ^ 57 := by
  have hex : ∑ q ∈ range 199, |angExact isSin l q| ≤ l := by
    cases isSin
    · rw [sum_abs_angExact_false hl]; exact_mod_cast hl1
    · exact sum_abs_angExact_true_le hl
  have htri : ∀ q ∈ range 199, |(angCoeff56 isSin l q : ℝ) / 2 ^ 56| ≤ |angExact isSin l q| +
      |(angCoeff56 isSin l q : ℝ) / 2 ^ 56 - angExact isSin l q| := fun q _ ↦ by
    have := abs_add_le (angExact isSin l q) ((angCoeff56 isSin l q : ℝ) / 2 ^ 56 -
      angExact isSin l q)
    rwa [add_sub_cancel] at this
  refine (sum_le_sum htri).trans ?_
  rw [sum_add_distrib]
  exact add_le_add hex (sum_abs_angCoeff56_sub_le isSin hl1 hl)

/-! ### The weights of the modes -/

/-- Whether the modes of kind `k` enter frame component `I`: the meridional ones the components
`0` and `1`, the azimuthal ones the component `2`. -/
def entersB (k : ModeKind) (I : Fin 3) : Bool := if I = 2 then k == .azimuthal else k == .meridional

/-- The component of the node rows behind frame component `I`. -/
def compRow (I : Fin 3) : ℕ := if I = 1 then 1 else 0

/-- For a mode kind that contributes to a frame component, the reduced radial row is row 1 only for
the polar component and row 0 otherwise. -/
theorem radialFrameComponent_of_enters {k : ModeKind} {I : Fin 3} (h : entersB k I = true) :
    radialFrameComponent k I = compRow I := by
  unfold entersB at h
  unfold compRow
  cases k <;> fin_cases I <;> simp_all [radialFrameComponent]

/-- Meridional modes contribute only to the radial and polar frame components. -/
theorem ne_two_of_enters {I : Fin 3} (h : entersB .meridional I = true) : I ≠ 2 := by
  intro hI; subst hI; simp [entersB] at h

/-- Azimuthal modes contribute only to the azimuthal frame component. -/
theorem eq_two_of_enters {I : Fin 3} (h : entersB .azimuthal I = true) : I = 2 := by
  by_contra hI; simp [entersB, hI] at h

/-- The numerator of a mode is `0` only for the meridional zero mode, and is otherwise at
least `2 ^ 64`. -/
theorem radialModeCheck_numerator {md : RadialMode}
    (h : radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount md =
      true) : (md.numerator = 0 → md.kind = .meridional) ∧
      (md.numerator ≠ 0 → 2 ^ 64 ≤ md.numerator) ∧ 1 ≤ md.degree ∧ md.degree ≤ 96 := by
  unfold radialModeCheck at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, h.1.1.1.1, h.1.1.1.2⟩
  · have h2 := h.2
    rw [ite_eq_left h0] at h2
    cases hm : md.kind with
    | meridional => rfl
    | azimuthal => rw [hm] at h2; exact absurd h2 (by decide)
  · have h2 := h.2
    rw [ite_eq_right h0] at h2
    simp only [Bool.and_eq_true, Nat.ble_eq] at h2
    exact h2.1.1.1.1.1.1.1

/-- If the first nonnegative square-root argument is at least one, its square-root perturbation is
bounded by the argument perturbation. Factoring the difference of squares gives a denominator at
least one. -/
theorem abs_sqrt_sub_sqrt_le {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) : |√x - √y| ≤ |x - y| := by
  have hsx : 1 ≤ √x := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hx
  have hsy : 0 ≤ √y := Real.sqrt_nonneg y
  have e : x - y = (√x - √y) * (√x + √y) := by
    rw [show (√x - √y) * (√x + √y) = √x ^ 2 - √y ^ 2 by ring, Real.sq_sqrt (by linarith),
      Real.sq_sqrt hy]
  rw [e, abs_mul, abs_of_pos (by linarith : 0 < √x + √y)]
  have : 0 ≤ |√x - √y| := abs_nonneg _
  nlinarith

/-- The zero-mode normalization `√(π/2)` lies between the two adjacent stored 64-bit grid points,
using the decimal enclosure of π. -/
theorem sqrt_pi_div_two_mem :
    23119565135021103461 / (2 : ℝ) ^ 64 ≤ √(π / 2) ∧ √(π / 2) ≤ 23119565135021103462 / 2 ^ 64 := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith
  · rw [show 23119565135021103462 / (2 : ℝ) ^ 64 = √((23119565135021103462 / 2 ^ 64) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)

/-- The stored weight `wfixOf md` of a mode against its frame weight relative to `√(2 / π)`,
at an exact root `α` within `2 ^ (-64)` of the stored one. -/
theorem abs_wfixOf_sub_le {md : RadialMode}
    (hmd : radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount md =
      true) {α : ℝ} (hroot : md.numerator ≠ 0 → |α - md.root radialRootExponent| < radialRootError)
    (hzero : md.numerator = 0 → α = 0) {I : Fin 3} (hI : entersB md.kind I = true) :
    |(wfixOf md : ℝ) / 2 ^ 64 - radialFrameWeight md.kind α I / √(2 / π)| ≤ 1 / 2 ^ 63 ∧
      (md.numerator ≠ 0 → md.kind = .meridional →
        (wfixOf md : ℝ) / 2 ^ 64 - radialFrameWeight md.kind α I / √(2 / π) = 0) := by
  obtain ⟨hz, hpos, -, -⟩ := radialModeCheck_numerator hmd
  have hs : (0 : ℝ) < √(2 / π) := Real.sqrt_pos.mpr (by positivity)
  by_cases h0 : md.numerator = 0
  · have hk := hz h0
    have hα := hzero h0
    rw [hk] at hI ⊢
    have hI2 := ne_two_of_enters hI
    refine ⟨?_, fun h ↦ absurd h0 h⟩
    have hw : wfixOf md = 23119565135021103461 := by unfold wfixOf; simp [hk, h0]
    rw [hw, hα]
    simp only [radialFrameWeight, hI2, ↓reduceIte]
    have hpi : 1 / √(2 / π) = √(π / 2) := by
      rw [one_div, ← Real.sqrt_inv, inv_div]
    rw [hpi]
    obtain ⟨h1, h2⟩ := sqrt_pi_div_two_mem
    rw [abs_le]
    constructor <;> push_cast <;> linarith [show (1 : ℝ) / 2 ^ 63 = 2 / 2 ^ 64 by norm_num,
      show (23119565135021103462 : ℝ) / 2 ^ 64 = 23119565135021103461 / 2 ^ 64 + 1 / 2 ^ 64 by
        norm_num]
  · have hN := hpos h0
    have hα₀ : (1 : ℝ) ≤ md.root radialRootExponent := by
      unfold RadialMode.root
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast hN
    have hr := hroot h0
    have hαpos : 0 < α := by
      have := (abs_lt.mp hr).1
      have : radialRootError < 1 := by norm_num [radialRootError]
      linarith
    cases hk : md.kind with
    | meridional =>
      rw [hk] at hI
      have hI2 := ne_two_of_enters hI
      have hw : wfixOf md = 2 ^ 64 := by unfold wfixOf; simp [hk, h0]
      have e : (wfixOf md : ℝ) / 2 ^ 64 - radialFrameWeight .meridional α I / √(2 / π) = 0 := by
        rw [hw]
        simp only [radialFrameWeight, hI2, hαpos.ne', ↓reduceIte]
        rw [div_self hs.ne']
        norm_num
      exact ⟨by rw [e, abs_zero]; positivity, fun _ _ ↦ e⟩
    | azimuthal =>
      rw [hk] at hI
      have hI2 := eq_two_of_enters hI
      refine ⟨?_, fun _ h ↦ absurd h (by simp)⟩
      have hw : wfixOf md = Nat.sqrt (md.numerator * 2 ^ 64) := by unfold wfixOf; simp [hk]
      subst hI2
      simp only [radialFrameWeight, ↓reduceIte]
      have hω : √(2 * α / π) / √(2 / π) = √α := by
        rw [show 2 * α / π = α * (2 / π) by ring, Real.sqrt_mul hαpos.le, mul_div_assoc,
          div_self hs.ne', mul_one]
      rw [hω, hw]
      set M := md.numerator * 2 ^ 64
      have h64 : √((2 : ℝ) ^ 64) = 2 ^ 32 := by
        rw [show (2 : ℝ) ^ 64 = (2 ^ 32) ^ 2 by norm_num]
        exact Real.sqrt_sq (by positivity)
      have hMc : ((M : ℕ) : ℝ) = (md.numerator : ℝ) * 2 ^ 64 := by
        simp only [M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hM : √(M : ℝ) / 2 ^ 64 = √(md.root radialRootExponent) := by
        rw [hMc, Real.sqrt_mul (Nat.cast_nonneg _), h64]
        unfold RadialMode.root
        rw [Real.sqrt_div' _ (by positivity), show ((2 : ℝ) ^ radialRootExponent) = 2 ^ 64 from rfl,
          h64]
        field_simp
      have h1 : |(Nat.sqrt M : ℝ) / 2 ^ 64 - √(M : ℝ) / 2 ^ 64| ≤ 1 / 2 ^ 64 := by
        have hl := Real.nat_sqrt_le_real_sqrt (a := M)
        have hu := Real.real_sqrt_lt_nat_sqrt_succ (a := M)
        rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [abs_le]
        constructor <;> linarith
      have h2 : |√(md.root radialRootExponent) - √α| ≤ 1 / 2 ^ 64 := by
        refine (abs_sqrt_sub_sqrt_le hα₀ hαpos.le).trans ?_
        rw [abs_sub_comm]
        exact hr.le
      rw [hM] at h1
      calc |(Nat.sqrt M : ℝ) / 2 ^ 64 - √α|
          ≤ |(Nat.sqrt M : ℝ) / 2 ^ 64 - √(md.root radialRootExponent)| +
            |√(md.root radialRootExponent) - √α| := abs_sub_le _ _ _
        _ ≤ 1 / 2 ^ 64 + 1 / 2 ^ 64 := add_le_add h1 h2
        _ = 1 / 2 ^ 63 := by norm_num

/-- Every mode passing the radial check has normalized stored weight at least one, including the
special meridional zero mode. -/
theorem one_le_wfixOf {md : RadialMode}
    (hmd : radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount md =
      true) : (1 : ℝ) ≤ (wfixOf md : ℝ) / 2 ^ 64 := by
  rw [le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast le_wfixOf_of_check hmd

/-- The node error `1/2 + (E + 2 ^ 312 · 2 ^ (-64) · 2 ^ 14) / 2 ^ 264` of the rounded radial
values for perturbation constants at most `2 ^ 14`, in units of `2 ^ (-48)`. -/
def nodeEta : ℝ :=
  1 / 2 + (radialNodeError + 2 ^ (radialPowerBits + radialCoeffBits) * (radialRootError * 2 ^ 14)) /
    2 ^ radialNodeShift

set_option exponentiation.threshold 512 in
/-- The common radial node error allowance is at most 0.7746 in units of a 48-bit numerator, with
the root perturbation constant bounded by `2^14`. -/
theorem nodeEta_le : nodeEta ≤ 7746 / 10000 := by
  unfold nodeEta radialNodeError
  norm_num [radialCoeffMagnitude, radialPowerCount, radialPowerBits, radialTermsMax,
    radialCoeffBits, radialTailBits, radialRootError, radialNodeShift]

/-- **The error of one mode in a radial combination.** For a node value `n` within `nodeEta` of
`2 ^ 48` times the reduced factor and a numerator `N` (`C = N / 2 ^ 96`), the term
`n N w / 2 ^ 208` of the kernel against `C` times the frame coefficient over `√(2 / π)`. -/
theorem abs_modeTerm_sub_le {md : RadialMode}
    (hmd : radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount md =
      true) {α : ℝ} (hroot : md.numerator ≠ 0 → |α - md.root radialRootExponent| < radialRootError)
    (hzero : md.numerator = 0 → α = 0) {I : Fin 3} (hI : entersB md.kind I = true) {n N : ℤ}
    {s : ℝ}
    (hnode : |(n : ℝ) - 2 ^ 48 * radialFactorReduced md α (compRow I) s| ≤ nodeEta) :
    |(n : ℝ) * ((N * (wfixOf md : ℤ) : ℤ) : ℝ) / 2 ^ 208 - (N : ℝ) / 2 ^ 96 *
        (radialFrameWeight md.kind α I * radialFactorReduced md α (compRow I) s / √(2 / π))| ≤
      |(N : ℝ) / 2 ^ 96| * ((wfixOf md : ℝ) / 2 ^ 64) * (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) := by
  obtain ⟨hw, hw0⟩ := abs_wfixOf_sub_le hmd hroot hzero hI
  set R := radialFactorReduced md α (compRow I) s
  set w : ℝ := (wfixOf md : ℝ) / 2 ^ 64
  set ω := radialFrameWeight md.kind α I / √(2 / π)
  have hw1 : 1 ≤ w := one_le_wfixOf hmd
  have hRw : |R| * |w - ω| ≤ 1 / 2 ^ 63 := by
    obtain ⟨hz, -, -, -⟩ := radialModeCheck_numerator hmd
    by_cases h0 : md.numerator = 0
    · have hR : R = 1 := by
        simp only [R, radialFactorReduced, hz h0, h0, ↓reduceIte]
      rw [hR, abs_one, one_mul]
      exact hw
    · cases hk : md.kind with
      | meridional => rw [hw0 h0 hk, abs_zero, mul_zero]; positivity
      | azimuthal =>
        have hR : |R| ≤ 1 := by
          simp only [R, radialFactorReduced, hk]
          split_ifs
          · exact abs_sphericalBesselJ_le_one _ _
          · simp
        calc |R| * |w - ω| ≤ 1 * (1 / 2 ^ 63) := mul_le_mul hR hw (abs_nonneg _) zero_le_one
          _ = 1 / 2 ^ 63 := one_mul _
  have hnR : |(n : ℝ) / 2 ^ 48 - R| ≤ nodeEta / 2 ^ 48 := by
    rw [show (n : ℝ) / 2 ^ 48 - R = ((n : ℝ) - 2 ^ 48 * R) / 2 ^ 48 by field_simp, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    exact div_le_div_of_nonneg_right hnode (by positivity)
  have e : (n : ℝ) * ((N * (wfixOf md : ℤ) : ℤ) : ℝ) / 2 ^ 208 - (N : ℝ) / 2 ^ 96 *
      (radialFrameWeight md.kind α I * R / √(2 / π)) =
        (N : ℝ) / 2 ^ 96 * (((n : ℝ) / 2 ^ 48 - R) * w + R * (w - ω)) := by
    simp only [w, ω]
    push_cast
    field_simp
    ring
  rw [e, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hη : 0 ≤ nodeEta := by unfold nodeEta radialNodeError; positivity
  calc |((n : ℝ) / 2 ^ 48 - R) * w + R * (w - ω)|
      ≤ |(n : ℝ) / 2 ^ 48 - R| * w + |R| * |w - ω| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < w)]
    _ ≤ nodeEta / 2 ^ 48 * w + 1 / 2 ^ 63 := add_le_add (by gcongr) hRw
    _ ≤ w * (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) := by nlinarith

/-- **The size of one mode in a radial combination.** The frame coefficient over `√(2 / π)`
is at most the stored weight over `2 ^ 64`, up to `1 + 2 ^ (-63)`, times the amplitude bound. -/
theorem abs_frameRadial_div_le {md : RadialMode}
    (hmd : radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount md =
      true) {α : ℝ} (hroot : md.numerator ≠ 0 → |α - md.root radialRootExponent| < radialRootError)
    (hzero : md.numerator = 0 → α = 0) (hnum : md.numerator ≠ 0 → 1 < md.numerator) {amp : ℕ}
    (hamp : radialAmpBound md ≤ (amp : ℚ) / 2 ^ 20) {I : Fin 3} (hI : entersB md.kind I = true)
    {r : ℝ} (hr : r ∈ Set.Icc 0 32) :
    |basisFrameRadial 32 md.kind md.degree α r I| / √(2 / π) ≤
      (wfixOf md : ℝ) / 2 ^ 64 * (1 + 1 / 2 ^ 63) * ((amp : ℝ) / 2 ^ 20) := by
  obtain ⟨hw, -⟩ := abs_wfixOf_sub_le hmd hroot hzero hI
  obtain ⟨-, -, hl1, -⟩ := radialModeCheck_numerator hmd
  have hs : (0 : ℝ) < √(2 / π) := Real.sqrt_pos.mpr (by positivity)
  have h0 := iteratedDerivBoundOn_basisFrameRadial (R := 32) (by norm_num) md.kind md.degree α I 0
    r hr
  simp only [iteratedDeriv_zero, pow_zero, mul_one] at h0
  have hsum : basisRadialAmplitude md.kind md.degree α I ≤
      ∑ i, basisRadialAmplitude md.kind md.degree α i :=
    single_le_sum (f := fun i ↦ basisRadialAmplitude md.kind md.degree α i)
      (fun i _ ↦ basisRadialAmplitude_nonneg _ _ _ i) (mem_univ I)
  have hstored : (storedRootQ md : ℝ) = md.root radialRootExponent := by
    rw [storedRootQ, RadialMode.root]; push_cast; rfl
  have hA := sum_basisRadialAmplitude_le hl1 (α := α)
    (fun h ↦ ⟨by rw [hstored]; exact (hroot h).le, hnum h⟩) hzero
    (if md.kind = .meridional then 0 else 2) rfl
  have hj : radialFrameWeight md.kind α (if md.kind = .meridional then 0 else 2) =
      radialFrameWeight md.kind α I := by
    cases hk : md.kind with
    | meridional =>
      rw [hk] at hI
      simp [radialFrameWeight, ne_two_of_enters hI]
    | azimuthal =>
      rw [hk] at hI
      rw [eq_two_of_enters hI]
      simp
  rw [hj] at hA
  have hamp' : (radialAmpBound md : ℝ) ≤ (amp : ℝ) / 2 ^ 20 := by
    have := (Rat.cast_le (K := ℝ)).mpr hamp
    push_cast at this
    exact this
  have hW0 : 0 ≤ radialFrameWeight md.kind α I := by
    cases md.kind <;> simp only [radialFrameWeight] <;> split_ifs <;> positivity
  have hωle : radialFrameWeight md.kind α I / √(2 / π) ≤
      (wfixOf md : ℝ) / 2 ^ 64 * (1 + 1 / 2 ^ 63) := by
    have := (abs_le.mp hw).1
    have hw1 := one_le_wfixOf hmd
    nlinarith
  calc |basisFrameRadial 32 md.kind md.degree α r I| / √(2 / π)
      ≤ radialFrameWeight md.kind α I * ((amp : ℝ) / 2 ^ 20) / √(2 / π) := by
        refine div_le_div_of_nonneg_right (h0.trans (hsum.trans (hA.trans ?_))) hs.le
        exact mul_le_mul_of_nonneg_left hamp' hW0
    _ = radialFrameWeight md.kind α I / √(2 / π) * ((amp : ℝ) / 2 ^ 20) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hωle (by positivity)

/-! ### Assembly over the groups -/

/-- The sum over a group list of two contributions separates into the sums of each contribution,
retaining repeated groups. -/
theorem psiList_sum_add {ι : Type*} (L : List ι) (f h : ι → ℝ) :
    (L.map fun g ↦ f g + h g).sum = (L.map f).sum + (L.map h).sum := by
  induction L with
  | nil => simp
  | cons g L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- **The error of the frame components from the errors of the groups.** For groups that tile
the modes `0, …, n - 1`, with the rounded combinations `Û_g` within `2 ^ (-57) + ∑ E₁` of the
exact ones `U_g`, these at most `∑ E₂`, and output rows within `2 ^ (-57)` of `∑_g Û_g A_g`, the
error is the rounding of the outputs and of the groups plus a sum over the modes. -/
theorem abs_trigSum_groups_sub_le {L : List ModeGroup} {n : ℕ} (hT : groupsTile L 0 n = true)
    (hdeg : ∀ g ∈ L, 1 ≤ g.degree ∧ g.degree ≤ 99) (out : ℕ → ℝ) (Uh U : ModeGroup → ℝ)
    (isSin : Bool) (θ : ℝ) (E1 E2 : ℕ → ℝ) (deg : ℕ → ℕ)
    (hdegk : ∀ g ∈ L, ∀ j < g.size, deg (g.start + j) = g.degree)
    (hout : ∀ q < 199,
      |out q - (L.map fun g ↦ Uh g * ((angCoeff56 isSin g.degree q : ℝ) / 2 ^ 56)).sum| ≤
        1 / 2 ^ 57)
    (hUh : ∀ g ∈ L, |Uh g - U g| ≤ 1 / 2 ^ 57 + ∑ j ∈ range g.size, E1 (g.start + j))
    (hU : ∀ g ∈ L, |U g| ≤ ∑ j ∈ range g.size, E2 (g.start + j)) :
    |trigSum 99 out isSin θ -
        (L.map fun g ↦ U g * trigSum 99 (angExact isSin g.degree) isSin θ).sum| ≤
      199 / 2 ^ 57 +
        (L.map fun g ↦ ((g.degree : ℝ) + ((g.degree : ℝ) + 1) / 2 ^ 57) / 2 ^ 57).sum +
        ∑ k ∈ range n, (E1 k * ((deg k : ℝ) + ((deg k : ℝ) + 1) / 2 ^ 57) +
          E2 k * (((deg k : ℝ) + 1) / 2 ^ 57)) := by
  set lam : ℕ → ℝ := fun l ↦ (l : ℝ) + ((l : ℝ) + 1) / 2 ^ 57
  set Wt : ℕ → ℝ := fun k ↦ E1 k * lam (deg k) + E2 k * (((deg k : ℝ) + 1) / 2 ^ 57)
  have h := abs_trigSum_combination_sub_le L out Uh U
    (fun g q ↦ (angCoeff56 isSin g.degree q : ℝ) / 2 ^ 56) (fun g ↦ angExact isSin g.degree)
    isSin θ (1 / 2 ^ 57) hout
  refine h.trans ?_
  have hg : ∀ g ∈ L, |Uh g - U g| * ∑ q ∈ range 199, |(angCoeff56 isSin g.degree q : ℝ) / 2 ^ 56| +
      |U g| * ∑ q ∈ range 199, |(angCoeff56 isSin g.degree q : ℝ) / 2 ^ 56 -
        angExact isSin g.degree q| ≤
      lam g.degree / 2 ^ 57 + ∑ j ∈ range g.size, Wt (g.start + j) := by
    intro g hgL
    obtain ⟨hl1, hl⟩ := hdeg g hgL
    have hA := sum_abs_angCoeff56_le isSin hl1 hl
    have hd := sum_abs_angCoeff56_sub_le isSin hl1 hl
    have h1 := hUh g hgL
    have h2 := hU g hgL
    have e : ∑ j ∈ range g.size, Wt (g.start + j) =
        (∑ j ∈ range g.size, E1 (g.start + j)) * lam g.degree +
          (∑ j ∈ range g.size, E2 (g.start + j)) * (((g.degree : ℝ) + 1) / 2 ^ 57) := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      simp only [Wt, hdegk g hgL j (mem_range.mp hj)]
    rw [e]
    calc |Uh g - U g| * ∑ q ∈ range 199, |(angCoeff56 isSin g.degree q : ℝ) / 2 ^ 56| +
          |U g| * ∑ q ∈ range 199, |(angCoeff56 isSin g.degree q : ℝ) / 2 ^ 56 -
            angExact isSin g.degree q|
        ≤ (1 / 2 ^ 57 + ∑ j ∈ range g.size, E1 (g.start + j)) * lam g.degree +
          (∑ j ∈ range g.size, E2 (g.start + j)) * (((g.degree : ℝ) + 1) / 2 ^ 57) := by
          refine add_le_add (mul_le_mul h1 hA (sum_nonneg fun _ _ ↦ abs_nonneg _)
            ((abs_nonneg _).trans h1)) (mul_le_mul h2 hd (sum_nonneg fun _ _ ↦ abs_nonneg _)
            ((abs_nonneg _).trans h2))
      _ = _ := by ring
  rw [add_assoc]
  refine add_le_add (le_of_eq (by ring)) ((List.sum_le_sum hg).trans (le_of_eq ?_))
  rw [psiList_sum_add, sum_groups_eq hT Wt, Nat.Ico_zero_eq_range]

/-- The group-rounding allowance depends only on the sum of group degrees and the number of groups;
the nested half-unit correction contributes once per degree and once per group. -/
theorem list_sum_degree_eq (L : List ModeGroup) :
    (L.map fun g ↦ ((g.degree : ℝ) + ((g.degree : ℝ) + 1) / 2 ^ 57) / 2 ^ 57).sum =
      ((((L.map (·.degree)).sum : ℕ) : ℝ) +
        ((((L.map (·.degree)).sum : ℕ) : ℝ) + (L.length : ℝ)) / 2 ^ 57) / 2 ^ 57 := by
  induction L with
  | nil => simp
  | cons g L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

/-! ### The kernel terms -/

/-- A group contributes its rounded radial combination times the angular row exactly when its mode
kind enters the chosen frame component; the polar component selects radial row 1. -/
theorem psiTerm_eq (F row0 row1 : ℕ) (cwOf : ModeGroup → ℕ → ℤ) (g : ModeGroup) (I : Fin 3)
    (a q : ℕ) : psiTerm F row0 row1 cwOf angA0Of angA1Of g I a q =
      if entersB g.kind I then uRound (if I = 1 then row1 else row0) F (cwOf g) g a *
        angCoeff56 (compIsSin I) g.degree q else 0 := by
  unfold psiTerm entersB compIsSin angA0Of angA1Of
  cases g.kind <;> fin_cases I <;> simp

/-- Casting an integer group sum to the reals commutes with summing its list entries. -/
theorem cast_psiList_sum {ι : Type*} (L : List ι) (f : ι → ℤ) :
    (((L.map f).sum : ℤ) : ℝ) = (L.map fun g ↦ (f g : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons g L ih => simp [ih]

/-- After normalization to `m` fractional bits, a positive-bit signed rounding has error at most
`2^-(m+1)` relative to the unrounded value. -/
theorem abs_zShift_div_sub_le {g : ℕ} (hg : 1 ≤ g) (m : ℕ) (c : ℤ) :
    |(zShift g c : ℝ) / 2 ^ m - (c : ℝ) / 2 ^ (g + m)| ≤ 1 / 2 ^ (m + 1) := by
  have h := abs_roundShift_sub_le g hg c
  rw [← zShift_eq_roundShift] at h
  have e : (zShift g c : ℝ) / 2 ^ m - (c : ℝ) / 2 ^ (g + m) =
      ((zShift g c : ℝ) - (c : ℝ) / 2 ^ g) / 2 ^ m := by
    rw [pow_add]; field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m), pow_succ]
  calc _ ≤ (1 / 2) / (2 : ℝ) ^ m := div_le_div_of_nonneg_right h (by positivity)
    _ = 1 / (2 ^ m * 2) := by field_simp

/-- The angular factor of a mode of kind `k` and degree `l ≤ 99` in frame component `I` as a
two-sided sum of its exact row. -/
theorem basisFrameAngular_eq_trigSum (k : ModeKind) {l : ℕ} (hl : l ≤ 99) (θ : ℝ) (I : Fin 3) :
    basisFrameAngular k l θ I =
      if entersB k I then trigSum 99 (angExact (compIsSin I) l) (compIsSin I) θ else 0 := by
  unfold entersB compIsSin
  cases k <;> fin_cases I <;>
    simp [basisFrameAngular, trigSum_angExact_false hl, trigSum_angExact_true hl]

/-- A node bound with perturbation constant at most `2 ^ 14` is at most `nodeEta`. -/
theorem le_nodeEta {md : RadialMode} {c : ℕ} (hL : radialLipschitzQ md c ≤ 2 ^ 14) {x : ℝ}
    (h : x ≤ 1 / 2 + (radialNodeError + 2 ^ (radialPowerBits + radialCoeffBits) *
      (radialRootError * radialRootLipschitz md (md.root radialRootExponent) radialRootError c)) /
        2 ^ radialNodeShift) : x ≤ nodeEta := by
  have hL' : radialRootLipschitz md (md.root radialRootExponent) radialRootError c ≤ 2 ^ 14 := by
    have e : radialRootLipschitz md (md.root radialRootExponent) radialRootError c =
        (radialLipschitzQ md c : ℝ) := by rw [radialLipschitzQ_eq]
    rw [e]
    exact_mod_cast hL
  refine h.trans ?_
  unfold nodeEta
  gcongr

/-- The kernel output rows against the sum of the rounded group combinations times the angular
rows, for group data built from a list of groups with the rows `angA0Of`, `angA1Of`. -/
theorem abs_zShift_psiCoeff_sub_le (L : List ModeGroup) (rowOf : ModeGroup → ℤ × ℤ × ℤ)
    (F row0 row1 : ℕ) (cwOf : ModeGroup → ℕ → ℤ) (I : Fin 3) (a q : ℕ) :
    |(zShift 56 (psiCoeff (L.map fun g ↦ (g, rowOf g)) F row0 row1 cwOf angA0Of angA1Of I a q) : ℝ)
        / 2 ^ 56 - (L.map fun g ↦ (if entersB g.kind I then
          (uRound (if I = 1 then row1 else row0) F (cwOf g) g a : ℝ) / 2 ^ 56 else 0) *
            ((angCoeff56 (compIsSin I) g.degree q : ℝ) / 2 ^ 56)).sum| ≤ 1 / 2 ^ 57 := by
  have hP : ((psiCoeff (L.map fun g ↦ (g, rowOf g)) F row0 row1 cwOf angA0Of angA1Of I a q : ℤ) :
      ℝ) / 2 ^ (56 + 56) = (L.map fun g ↦ (if entersB g.kind I then
        (uRound (if I = 1 then row1 else row0) F (cwOf g) g a : ℝ) / 2 ^ 56 else 0) *
          ((angCoeff56 (compIsSin I) g.degree q : ℝ) / 2 ^ 56)).sum := by
    unfold psiCoeff
    rw [List.map_map, cast_psiList_sum, div_eq_mul_inv, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun g _ ↦ ?_
    simp only [Function.comp_apply, psiTerm_eq]
    by_cases hE : entersB g.kind I = true
    · simp only [hE, ↓reduceIte]
      push_cast
      ring
    · simp [hE]
  rw [← hP]
  exact abs_zShift_div_sub_le (by norm_num) 56 _

/-! ### The odd sector -/

/-- The frame component `I` of the odd field `a`, `ψ̄_a`, at radius `r` and polar angle `θ`. -/
def oddFrame (a : Fin 25) (r θ : ℝ) (I : Fin 3) : ℝ :=
  ∑ k : Fin 1260, eigenvectorNormalization * oddEigenvectors k a *
    (basisFrameRadial 32 (oddMode k).kind (oddMode k).degree (oddRoot k) r I *
      basisFrameAngular (oddMode k).kind (oddMode k).degree θ I)

/-- The scale `1 / ((4π)^(-1/2) √(2 / π))` of the frame components of the kernel. -/
def psiScale : ℝ := 1 / (eigenvectorNormalization * √(2 / π))

/-- Multiplying by the eigenvector normalization cancels that factor in `psiScale`, leaving the
reciprocal radial frame normalization `1/√(2/π)`. -/
theorem psiScale_mul : psiScale * eigenvectorNormalization = 1 / √(2 / π) := by
  have h := eigenvectorNormalization_pos
  have hs : (0 : ℝ) < √(2 / π) := Real.sqrt_pos.mpr (by positivity)
  unfold psiScale
  field_simp

/-- Every odd mode carries the checked radial data, the correct kind and degree, an amplitude bound
and two root-sensitivity bounds. The zero-root branch is recorded separately from strict
localization of nonzero roots. -/
theorem oddMode_data {k : ℕ} (hk : k < 1260) :
    radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount
        (oddRadialMode k) = true ∧
      ((oddRadialMode k).numerator ≠ 0 →
        |oddRoot ⟨k, hk⟩ - (oddRadialMode k).root radialRootExponent| < radialRootError) ∧
      ((oddRadialMode k).numerator = 0 → oddRoot ⟨k, hk⟩ = 0) ∧
      (oddRadialMode k).kind = (oddMode ⟨k, hk⟩).kind ∧
      (oddRadialMode k).degree = (oddMode ⟨k, hk⟩).degree ∧
      radialAmpBound (oddRadialMode k) ≤ (oddAmp k : ℚ) / 2 ^ 20 ∧
      radialLipschitzQ (oddRadialMode k) 0 ≤ 2 ^ 14 ∧
      radialLipschitzQ (oddRadialMode k) 1 ≤ 2 ^ 14 ∧
      ((oddRadialMode k).numerator ≠ 0 → 1 < (oddRadialMode k).numerator) := by
  obtain ⟨hk1, hd, hr, h0⟩ := oddRadialMode_spec ⟨k, hk⟩
  have hc := oddModeCheck_all ⟨k, hk⟩
  have hc' := hc
  simp only [oddModeCheck, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hc
  simp only [oddModeCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq,
    Nat.blt_eq, Nat.beq_eq] at hc'
  refine ⟨oddRadialMode_check ⟨k, hk⟩, fun hn ↦ (hr fun h ↦ hn (h0 h)).1, fun hn ↦ ?_, hk1, hd,
    hc.1.1.1.1.1, hc.1.1.1.1.2, hc.1.1.1.2, fun hn ↦ hc'.2.resolve_left hn⟩
  by_cases hk0 : (⟨k, hk⟩ : Fin 1260) = 0
  · rw [hk0]; exact oddRoot_zero
  · exact absurd hn (hr hk0).2

/-- At a rational radius in the ball, each valid odd mode value approximates its reduced radial
factor within `nodeEta` numerator units. The frame component determines which of the two node
rows is used. -/
theorem abs_oddNode_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) {k : ℕ} (hk : k < 1260)
    (I : Fin 3) :
    |(nodeValue (oddRadialValueAt (compRow I) u v) k : ℝ) - 2 ^ 48 *
        radialFactorReduced (oddRadialMode k) (oddRoot ⟨k, hk⟩) (compRow I) ((u : ℝ) / v)| ≤
      nodeEta := by
  obtain ⟨-, -, -, -, -, -, hL0, hL1, -⟩ := oddMode_data hk
  have hc : compRow I ≤ 1 := by unfold compRow; split_ifs <;> omega
  have hL : radialLipschitzQ (oddRadialMode k) (compRow I) ≤ 2 ^ 14 := by
    unfold compRow; split_ifs
    · exact hL1
    · exact hL0
  exact le_nodeEta hL (abs_oddRadialValueAt_sub_le hc hv huv ⟨k, hk⟩)

/-- The term of mode `k` of the exact radial combination of the odd field `a`: `C_{k a}` times
the frame coefficient `I` of mode `k` at radius `r` over `√(2 / π)`. -/
def oddModeVal (a : Fin 25) (r : ℝ) (I : Fin 3) (k : ℕ) : ℝ :=
  if h : k < 1260 then (oddEigenvectors ⟨k, h⟩ a : ℝ) *
    (basisFrameRadial 32 (oddMode ⟨k, h⟩).kind (oddMode ⟨k, h⟩).degree (oddRoot ⟨k, h⟩) r I /
      √(2 / π)) else 0

/-- The error bound of mode `k` in a rounded radial combination of the odd field `a`. -/
def oddE1 (a : Fin 25) (k : ℕ) : ℝ :=
  if h : k < 1260 then |(oddEigenvectors ⟨k, h⟩ a : ℝ)| *
    ((wfixOf (oddRadialMode k) : ℝ) / 2 ^ 64) * (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) else 0

/-- The size bound of mode `k` in a radial combination of the odd field `a`. -/
def oddE2 (a : Fin 25) (k : ℕ) : ℝ :=
  if h : k < 1260 then |(oddEigenvectors ⟨k, h⟩ a : ℝ)| *
    ((wfixOf (oddRadialMode k) : ℝ) / 2 ^ 64) * (1 + 1 / 2 ^ 63) * ((oddAmp k : ℝ) / 2 ^ 20)
  else 0

/-- The common radial node error allowance is nonnegative. -/
theorem nodeEta_nonneg : 0 ≤ nodeEta := by
  unfold nodeEta radialNodeError; positivity

/-- Each odd-mode radial approximation error allowance is nonnegative, including its zero extension
outside the mode array. -/
theorem oddE1_nonneg (a : Fin 25) (k : ℕ) : 0 ≤ oddE1 a k := by
  have := nodeEta_nonneg
  unfold oddE1
  split_ifs <;> positivity

/-- Each odd-mode amplitude allowance is nonnegative, including its zero extension outside the mode
array. -/
theorem oddE2_nonneg (a : Fin 25) (k : ℕ) : 0 ≤ oddE2 a k := by
  unfold oddE2; split_ifs <;> positivity

/-- The real odd eigenvector coefficients are their signed stored numerators divided by `2^96`. -/
theorem oddEigenvectors_eq (k : Fin 1260) (a : Fin 25) :
    (oddEigenvectors k a : ℝ) = (oddEigenvectorNumerator k a : ℝ) / 2 ^ 96 := by
  rw [oddEigenvectors, FloatLib.Numerics.Interval.BinaryGrid.toRat_eq_div]
  push_cast
  rfl

/-- Every position within an odd group is a valid mode index with that group's kind and degree, so
the common angular factor can be taken outside the group sum. -/
theorem oddGroup_mode {g : ModeGroup} (hg : g ∈ oddGroupList) {j : ℕ} (hj : j < g.size) :
    ∃ h : g.start + j < 1260, (oddMode ⟨g.start + j, h⟩).kind = g.kind ∧
      (oddMode ⟨g.start + j, h⟩).degree = g.degree := by
  have hok := oddGroupList_ok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨-, -, -, h4, -, -, -⟩ := groupFactsOk_mem hok.2 hg
  refine ⟨by omega, ?_⟩
  have hb := blockPosition_of_groups hok.1.2 hok.1.1 hg hj
  rw [Nat.sub_zero] at hb
  have : oddMode ⟨g.start + j, by omega⟩ = blockPosition oddBlocks (g.start + j) := rfl
  rw [this, hb]
  exact ⟨rfl, rfl⟩

/-- At radius `32*u/v`, an active odd frame component factors into its root-dependent weight and the
reduced radial factor at `u/v`. A positive denominator suffices; no unit-interval restriction is
needed for this identity. -/
theorem oddFrameRadial_eq {k : ℕ} (hk : k < 1260) {I : Fin 3}
    (hI : entersB (oddRadialMode k).kind I = true) {u v : ℕ} (hv : 0 < v) :
    basisFrameRadial 32 (oddMode ⟨k, hk⟩).kind (oddMode ⟨k, hk⟩).degree (oddRoot ⟨k, hk⟩)
        (32 * u / v) I = radialFrameWeight (oddRadialMode k).kind (oddRoot ⟨k, hk⟩) I *
      radialFactorReduced (oddRadialMode k) (oddRoot ⟨k, hk⟩) (compRow I) ((u : ℝ) / v) := by
  obtain ⟨-, -, -, hk1, -⟩ := oddMode_data hk
  have h := basisFrameRadial_oddRoot_eq ⟨k, hk⟩ (32 * u / v) I
  have hI' : entersB (oddMode ⟨k, hk⟩).kind I = true := hk1 ▸ hI
  rw [radialFrameComponent_of_enters hI',
    show (32 * (u : ℝ) / v) / 32 = (u : ℝ) / v by field_simp] at h
  rw [h, hk1]

/-- **The rounded radial combination of an odd group.** -/
theorem abs_oddGroup_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin 25) (I : Fin 3)
    {g : ModeGroup} (hg : g ∈ oddGroupList) (hI : entersB g.kind I = true) :
    |(uRound (oddRadialValueAt (compRow I) u v) 25 (oddCwOf g) g a : ℝ) / 2 ^ 56 -
        ∑ j ∈ range g.size, oddModeVal a (32 * u / v) I (g.start + j)| ≤
      1 / 2 ^ 57 + ∑ j ∈ range g.size, oddE1 a (g.start + j) := by
  set row := oddRadialValueAt (compRow I) u v
  have hgs : groupSumCoeff row g.start g.size 25 (oddCwOf g) a =
      ∑ j ∈ range g.size, nodeValue row (g.start + j) * oddCw (g.start + j) a := by
    unfold groupSumCoeff oddCwOf groupCwCoeff
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    have ha := a.isLt
    have h1 : (25 * (g.size - 1 - j) + a) / 25 = g.size - 1 - j := by omega
    have h2 : (25 * (g.size - 1 - j) + a) % 25 = a := by omega
    rw [h1, h2, ite_eq_left ⟨by omega, ha⟩, show g.start + (g.size - 1 - (g.size - 1 - j)) =
      g.start + j by omega]
  have hround := abs_zShift_div_sub_le (g := 152) (by norm_num) 56
    (groupSumCoeff row g.start g.size 25 (oddCwOf g) a)
  rw [show (152 + 56 : ℕ) = 208 from rfl, show (56 + 1 : ℕ) = 57 from rfl] at hround
  unfold uRound
  have hterm : ∀ j ∈ range g.size, |(nodeValue row (g.start + j) : ℝ) *
      (oddCw (g.start + j) a : ℝ) / 2 ^ 208 - oddModeVal a (32 * u / v) I (g.start + j)| ≤
        oddE1 a (g.start + j) := by
    intro j hj
    obtain ⟨hk, hkind, -⟩ := oddGroup_mode hg (mem_range.mp hj)
    obtain ⟨hmd, hroot, hzero, hk1, -⟩ := oddMode_data hk
    have hI' : entersB (oddRadialMode (g.start + j)).kind I = true := by
      rw [hk1, hkind]; exact hI
    have hnode := abs_oddNode_sub_le hv huv hk I
    have hmt := abs_modeTerm_sub_le hmd hroot hzero hI' (n := nodeValue row (g.start + j))
      (N := oddEigenvectorNumerator ⟨g.start + j, hk⟩ a) hnode
    have hcw : oddCw (g.start + j) a = oddEigenvectorNumerator ⟨g.start + j, hk⟩ a *
        (wfixOf (oddRadialMode (g.start + j)) : ℤ) := by
      unfold oddCw
      rw [oddVNum_eq hk a.isLt]
    unfold oddModeVal oddE1
    simp only [hk, ↓reduceDIte]
    rw [hcw, oddEigenvectors_eq, oddFrameRadial_eq hk hI' hv]
    exact hmt
  calc |(zShift 152 (groupSumCoeff row g.start g.size 25 (oddCwOf g) a) : ℝ) / 2 ^ 56 -
        ∑ j ∈ range g.size, oddModeVal a (32 * u / v) I (g.start + j)|
      ≤ |(zShift 152 (groupSumCoeff row g.start g.size 25 (oddCwOf g) a) : ℝ) / 2 ^ 56 -
          (groupSumCoeff row g.start g.size 25 (oddCwOf g) a : ℝ) / 2 ^ 208| +
        |(groupSumCoeff row g.start g.size 25 (oddCwOf g) a : ℝ) / 2 ^ 208 -
          ∑ j ∈ range g.size, oddModeVal a (32 * u / v) I (g.start + j)| := abs_sub_le _ _ _
    _ ≤ 1 / 2 ^ 57 + ∑ j ∈ range g.size, oddE1 a (g.start + j) := by
        refine add_le_add hround ?_
        rw [hgs]
        push_cast
        rw [sum_div, ← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)

/-- **The size of the exact radial combination of an odd group.** -/
theorem abs_oddGroup_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin 25) (I : Fin 3)
    {g : ModeGroup} (hg : g ∈ oddGroupList) (hI : entersB g.kind I = true) :
    |∑ j ∈ range g.size, oddModeVal a (32 * u / v) I (g.start + j)| ≤
      ∑ j ∈ range g.size, oddE2 a (g.start + j) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
  obtain ⟨hk, hkind, -⟩ := oddGroup_mode hg (mem_range.mp hj)
  obtain ⟨hmd, hroot, hzero, hk1, hd1, hamp, -, -, hnum⟩ := oddMode_data hk
  have hI' : entersB (oddRadialMode (g.start + j)).kind I = true := by
    rw [hk1, hkind]; exact hI
  have hr : (32 * (u : ℝ) / v) ∈ Set.Icc (0 : ℝ) 32 := by
    have hv' : (0 : ℝ) < v := by exact_mod_cast hv
    have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
    constructor
    · positivity
    · rw [div_le_iff₀ hv']; linarith
  have hb := abs_frameRadial_div_le (md := oddRadialMode (g.start + j))
    (α := oddRoot ⟨g.start + j, hk⟩) (amp := oddAmp (g.start + j)) (I := I)
    (r := 32 * u / v) hmd hroot hzero hnum hamp hI' hr
  rw [hk1, hd1] at hb
  unfold oddModeVal oddE2
  simp only [hk, ↓reduceDIte]
  rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity) : (0 : ℝ) < √(2 / π))]
  calc |(oddEigenvectors ⟨g.start + j, hk⟩ a : ℝ)| *
        (|basisFrameRadial 32 (oddMode ⟨g.start + j, hk⟩).kind
          (oddMode ⟨g.start + j, hk⟩).degree (oddRoot ⟨g.start + j, hk⟩) (32 * u / v) I| /
            √(2 / π))
      ≤ |(oddEigenvectors ⟨g.start + j, hk⟩ a : ℝ)| *
        ((wfixOf (oddRadialMode (g.start + j)) : ℝ) / 2 ^ 64 * (1 + 1 / 2 ^ 63) *
          ((oddAmp (g.start + j) : ℝ) / 2 ^ 20)) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = _ := by ring

/-- The scaled odd frame is a sum over mode groups of exact radial combinations times their common
exact angular rows. Inactive mode kinds contribute zero to the chosen component. -/
theorem psiScale_mul_oddFrame (a : Fin 25) (r θ : ℝ) (I : Fin 3) :
    psiScale * oddFrame a r θ I = (oddGroupList.map fun g ↦ (if entersB g.kind I then
      ∑ j ∈ range g.size, oddModeVal a r I (g.start + j) else 0) *
        trigSum 99 (angExact (compIsSin I) g.degree) (compIsSin I) θ).sum := by
  set T : ℕ → ℝ := fun k ↦ if h : k < 1260 then oddModeVal a r I k *
    basisFrameAngular (oddMode ⟨k, h⟩).kind (oddMode ⟨k, h⟩).degree θ I else 0
  have hok := oddGroupList_ok
  simp only [Bool.and_eq_true] at hok
  have h1 : psiScale * oddFrame a r θ I = ∑ k ∈ range 1260, T k := by
    unfold oddFrame
    rw [mul_sum, Finset.sum_range]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [T, k.isLt, ↓reduceDIte, oddModeVal, Fin.eta]
    have := psiScale_mul
    rw [show psiScale * (eigenvectorNormalization * (oddEigenvectors k a : ℝ) *
      (basisFrameRadial 32 (oddMode k).kind (oddMode k).degree (oddRoot k) r I *
        basisFrameAngular (oddMode k).kind (oddMode k).degree θ I)) =
      psiScale * eigenvectorNormalization * (oddEigenvectors k a : ℝ) *
      (basisFrameRadial 32 (oddMode k).kind (oddMode k).degree (oddRoot k) r I *
        basisFrameAngular (oddMode k).kind (oddMode k).degree θ I) by ring, this]
    ring
  rw [h1, ← Nat.Ico_zero_eq_range, ← sum_groups_eq hok.1.1 T]
  congr 1
  refine List.map_congr_left fun g hg ↦ ?_
  obtain ⟨-, -, -, -, -, h6, h7⟩ := groupFactsOk_mem hok.2 hg
  have hB := basisFrameAngular_eq_trigSum g.kind h7 θ I
  have hj : ∀ j ∈ range g.size, T (g.start + j) = oddModeVal a r I (g.start + j) *
      basisFrameAngular g.kind g.degree θ I := fun j hj ↦ by
    obtain ⟨hk, hkind, hdeg⟩ := oddGroup_mode hg (mem_range.mp hj)
    simp only [T, hk, ↓reduceDIte, hkind, hdeg]
  rw [sum_congr rfl hj, ← sum_mul, hB]
  split_ifs <;> simp

/-- The absolute real odd eigenvector coefficient is the stored absolute numerator divided by
`2^96`, connecting the analytic weights to their checked integer sums. -/
theorem abs_oddVector_eq {k : ℕ} (hk : k < 1260) (a : Fin 25) :
    |(oddEigenvectors ⟨k, hk⟩ a : ℝ)| = (oddVAbs a k : ℝ) / 2 ^ 96 := by
  rw [oddEigenvectors_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 96)]
  unfold oddVAbs
  rw [oddVNum_eq hk a.isLt, Nat.cast_natAbs, Int.cast_abs]

/-- The error bound of the frame components of the odd fields: `199 · 2 ^ (-57)` for the last
rounding, `2 ^ (-57)` per group times the absolute sum of its angular row (`∑_g l_g = 4560` over
the `95` groups), the node and weight errors `nodeEta · 2 ^ (-48) + 2 ^ (-63)` times the field
sum `∑ₖ |C_{k a}| w_k l_k ≤ 10.07`, and the rounding `2 ^ (-57)` of the angular coefficients times
the field sum `∑ₖ |C_{k a}| w_k a_k (l_k + 1) ≤ 4566`. -/
def oddPsiError : ℝ :=
  199 / 2 ^ 57 + (4560 + (4560 + 95) / 2 ^ 57) / 2 ^ 57 +
    (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (1007 / 100) +
      (1 + 1 / 2 ^ 63) / 2 ^ 57 * 4566

/-- The complete odd field-row error budget, including node, weight, group, angular and final
rounding errors, is at most `10^-13`. -/
theorem oddPsiError_le : oddPsiError ≤ 1 / 10 ^ 13 := by
  have h := nodeEta_le
  have h1 : (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (1007 / 100) ≤
      ((7746 / 10000 : ℝ) / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (1007 / 100) := by gcongr
  unfold oddPsiError
  have h2 : (199 : ℝ) / 2 ^ 57 + (4560 + (4560 + 95) / 2 ^ 57) / 2 ^ 57 +
      ((7746 / 10000 : ℝ) / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (1007 / 100) +
        (1 + 1 / 2 ^ 63) / 2 ^ 57 * 4566 ≤ 1 / 10 ^ 13 := by norm_num
  linarith

/-- For each odd field, the checked weighted coefficient sums bound the accumulated mode errors and
angular-rounding errors. The stored degree weights account for the angular mass, and amplitude
weights account for its rounding defect. -/
theorem sum_oddWeights_le (a : Fin 25) :
    ∑ k ∈ range 1260, (oddE1 a k * (((oddRadialMode k).degree : ℝ) +
        (((oddRadialMode k).degree : ℝ) + 1) / 2 ^ 57) +
      oddE2 a k * ((((oddRadialMode k).degree : ℝ) + 1) / 2 ^ 57)) ≤
      (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (1007 / 100) +
        (1 + 1 / 2 ^ 63) / 2 ^ 57 * 4566 := by
  obtain ⟨hs1, hs2⟩ := oddFieldSums_le a
  set c1 : ℝ := (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56)
  set c2 : ℝ := (1 + 1 / 2 ^ 63) / 2 ^ 57
  have hc1 : 0 ≤ c1 := by have := nodeEta_nonneg; positivity
  have hterm : ∀ k ∈ range 1260, oddE1 a k * (((oddRadialMode k).degree : ℝ) +
      (((oddRadialMode k).degree : ℝ) + 1) / 2 ^ 57) +
        oddE2 a k * ((((oddRadialMode k).degree : ℝ) + 1) / 2 ^ 57) ≤
      c1 * ((oddVAbs a k * (oddWU k * (oddRadialMode k).degree) : ℕ) : ℝ) / 2 ^ 160 +
        c2 * ((oddVAbs a k * (oddWU k * oddAmp k * ((oddRadialMode k).degree + 1)) : ℕ) : ℝ) /
          2 ^ 180 := by
    intro k hk
    rw [mem_range] at hk
    obtain ⟨hw, -, -, -⟩ := oddWeight_spec hk
    obtain ⟨hmd, -⟩ := oddMode_data hk
    obtain ⟨-, -, hl1, -⟩ := radialModeCheck_numerator hmd
    have hw' : (wfixOf (oddRadialMode k) : ℝ) ≤ oddWU k := by exact_mod_cast hw
    have hl1' : (1 : ℝ) ≤ (oddRadialMode k).degree := by exact_mod_cast hl1
    unfold oddE1 oddE2
    simp only [hk, ↓reduceDIte]
    rw [abs_oddVector_eq hk]
    push_cast
    set V : ℝ := (oddVAbs a k : ℝ)
    set d : ℝ := ((oddRadialMode k).degree : ℝ)
    have hV : 0 ≤ V := Nat.cast_nonneg _
    have hA : 0 ≤ (oddAmp k : ℝ) := Nat.cast_nonneg _
    have hlam : d + (d + 1) / 2 ^ 57 ≤ d * (1 + 1 / 2 ^ 56) := by
      have h2d : d + 1 ≤ 2 * d := by linarith
      calc d + (d + 1) / 2 ^ 57 ≤ d + 2 * d / 2 ^ 57 := by gcongr
        _ = d * (1 + 1 / 2 ^ 56) := by ring
    have hη := nodeEta_nonneg
    have e1 : V / 2 ^ 96 * ((wfixOf (oddRadialMode k) : ℝ) / 2 ^ 64) *
        (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (d + (d + 1) / 2 ^ 57) ≤
        c1 * (V * ((oddWU k : ℝ) * d)) / 2 ^ 160 := by
      calc V / 2 ^ 96 * ((wfixOf (oddRadialMode k) : ℝ) / 2 ^ 64) *
            (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (d + (d + 1) / 2 ^ 57)
          ≤ V / 2 ^ 96 * ((oddWU k : ℝ) / 2 ^ 64) * (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) *
            (d * (1 + 1 / 2 ^ 56)) := by gcongr
        _ = c1 * (V * ((oddWU k : ℝ) * d)) / 2 ^ 160 := by simp only [c1]; ring
    have e2 : V / 2 ^ 96 * ((wfixOf (oddRadialMode k) : ℝ) / 2 ^ 64) * (1 + 1 / 2 ^ 63) *
        ((oddAmp k : ℝ) / 2 ^ 20) * ((d + 1) / 2 ^ 57) ≤
        c2 * (V * ((oddWU k : ℝ) * (oddAmp k : ℝ) * (d + 1))) / 2 ^ 180 := by
      calc V / 2 ^ 96 * ((wfixOf (oddRadialMode k) : ℝ) / 2 ^ 64) * (1 + 1 / 2 ^ 63) *
            ((oddAmp k : ℝ) / 2 ^ 20) * ((d + 1) / 2 ^ 57)
          ≤ V / 2 ^ 96 * ((oddWU k : ℝ) / 2 ^ 64) * (1 + 1 / 2 ^ 63) *
            ((oddAmp k : ℝ) / 2 ^ 20) * ((d + 1) / 2 ^ 57) := by gcongr
        _ = c2 * (V * ((oddWU k : ℝ) * (oddAmp k : ℝ) * (d + 1))) / 2 ^ 180 := by
            simp only [c2]; ring
    exact add_le_add e1 e2
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← sum_div, ← sum_div, ← mul_sum, ← mul_sum, ← Nat.cast_sum,
    ← Nat.cast_sum]
  have h1 : ((∑ k ∈ range 1260, oddVAbs a k * (oddWU k * (oddRadialMode k).degree) : ℕ) : ℝ) /
      2 ^ 160 ≤ 1007 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have : (100 : ℝ) * ((∑ k ∈ range 1260, oddVAbs a k * (oddWU k * (oddRadialMode k).degree) :
        ℕ) : ℝ) ≤ 1007 * 2 ^ 160 := by exact_mod_cast hs1
    linarith
  have h2 : ((∑ k ∈ range 1260, oddVAbs a k * (oddWU k * oddAmp k *
      ((oddRadialMode k).degree + 1)) : ℕ) : ℝ) / 2 ^ 180 ≤ 4566 := by
    rw [div_le_iff₀ (by positivity)]
    have : ((∑ k ∈ range 1260, oddVAbs a k * (oddWU k * oddAmp k *
        ((oddRadialMode k).degree + 1)) : ℕ) : ℝ) ≤ 4566 * 2 ^ 180 := by
      exact_mod_cast hs2
    linarith
  rw [mul_div_assoc, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hc1)
    (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- **The frame components of the odd fields from the Gram kernel.** At a node `s = u / v` of
`[0, 1]`, the rounded coefficient rows of frame component `I` of the odd field `a`, on the grid
`2 ^ (-56)`, give the two-sided sum that approximates `ψ̄_a` at radius `32 s` in component `I`,
scaled by `1 / ((4π)^(-1/2) √(2 / π))`, within `oddPsiError` (below `10 ^ (-13)`) at every polar
angle `θ`. -/
theorem abs_trigSum_oddPsi_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin 25) (I : Fin 3)
    (θ : ℝ) :
    |trigSum 99 (fun q ↦ (zShift 56 (psiCoeff oddGramGroupData 25 (oddRadialValueAt 0 u v)
        (oddRadialValueAt 1 u v) oddCwOf angA0Of angA1Of I a q) : ℝ) / 2 ^ 56) (compIsSin I) θ -
      psiScale * oddFrame a (32 * u / v) θ I| ≤ oddPsiError := by
  rw [psiScale_mul_oddFrame]
  have hok := oddGroupList_ok
  simp only [Bool.and_eq_true] at hok
  have hrow : (if I = 1 then oddRadialValueAt 1 u v else oddRadialValueAt 0 u v) =
      oddRadialValueAt (compRow I) u v := by unfold compRow; split_ifs <;> rfl
  have key := abs_trigSum_groups_sub_le hok.1.1 (fun g hg ↦ by
      obtain ⟨-, -, -, -, -, h6, h7⟩ := groupFactsOk_mem hok.2 hg
      exact ⟨h6, h7⟩)
    (fun q ↦ (zShift 56 (psiCoeff oddGramGroupData 25 (oddRadialValueAt 0 u v)
      (oddRadialValueAt 1 u v) oddCwOf angA0Of angA1Of I a q) : ℝ) / 2 ^ 56)
    (fun g ↦ if entersB g.kind I then
      (uRound (oddRadialValueAt (compRow I) u v) 25 (oddCwOf g) g a : ℝ) / 2 ^ 56 else 0)
    (fun g ↦ if entersB g.kind I then
      ∑ j ∈ range g.size, oddModeVal a (32 * u / v) I (g.start + j) else 0)
    (compIsSin I) θ (oddE1 a) (oddE2 a) (fun k ↦ (oddRadialMode k).degree)
    (fun g hg j hj ↦ by
      obtain ⟨hk, -, hdeg⟩ := oddGroup_mode hg hj
      obtain ⟨-, -, -, -, hd1, -⟩ := oddMode_data hk
      simp only [hd1, hdeg])
    (fun q _ ↦ by
      have h := abs_zShift_psiCoeff_sub_le oddGroupList (fun g ↦ (groupCwRow oddCw 25 25
        g.start g.size, angRowZ false g.degree, angRowZ true g.degree)) 25
        (oddRadialValueAt 0 u v) (oddRadialValueAt 1 u v) oddCwOf I a q
      rw [hrow] at h
      exact h)
    (fun g hg ↦ by
      by_cases hE : entersB g.kind I = true
      · simp only [hE, ↓reduceIte]
        exact abs_oddGroup_sub_le hv huv a I hg hE
      · simp only [hE, Bool.false_eq_true, ↓reduceIte, sub_self, abs_zero]
        exact add_nonneg (by positivity) (sum_nonneg fun j _ ↦ oddE1_nonneg a _))
    (fun g hg ↦ by
      by_cases hE : entersB g.kind I = true
      · simp only [hE, ↓reduceIte]
        exact abs_oddGroup_le hv huv a I hg hE
      · simp only [hE, Bool.false_eq_true, ↓reduceIte, abs_zero]
        exact sum_nonneg fun j _ ↦ oddE2_nonneg a _)
  refine key.trans ?_
  have hsum : (oddGroupList.map (·.degree)).sum = 4560 := by decide
  have hlen : oddGroupList.length = 95 := by decide
  rw [list_sum_degree_eq, hsum, hlen]
  have hw := sum_oddWeights_le a
  unfold oddPsiError
  push_cast
  linarith

/-! ### The even sector -/

/-- The frame component `I` of the even field `a`, `ψ̄_a`, at radius `r` and polar angle `θ`. -/
def evenFrame (a : Fin 19) (r θ : ℝ) (I : Fin 3) : ℝ :=
  ∑ k : Fin 1257, eigenvectorNormalization * evenEigenvectors k a *
    (basisFrameRadial 32 (evenMode k).kind (evenMode k).degree (evenRoot k) r I *
      basisFrameAngular (evenMode k).kind (evenMode k).degree θ I)

/-- Every even mode carries the checked radial data, the correct kind and degree, an amplitude bound
and two root-sensitivity bounds. The interface records both zero and nonzero branches, though
the even mode data exclude the zero root. -/
theorem evenMode_data {k : ℕ} (hk : k < 1257) :
    radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount
        (evenRadialMode k) = true ∧
      ((evenRadialMode k).numerator ≠ 0 →
        |evenRoot ⟨k, hk⟩ - (evenRadialMode k).root radialRootExponent| < radialRootError) ∧
      ((evenRadialMode k).numerator = 0 → evenRoot ⟨k, hk⟩ = 0) ∧
      (evenRadialMode k).kind = (evenMode ⟨k, hk⟩).kind ∧
      (evenRadialMode k).degree = (evenMode ⟨k, hk⟩).degree ∧
      radialAmpBound (evenRadialMode k) ≤ (evenAmp k : ℚ) / 2 ^ 20 ∧
      radialLipschitzQ (evenRadialMode k) 0 ≤ 2 ^ 14 ∧
      radialLipschitzQ (evenRadialMode k) 1 ≤ 2 ^ 14 ∧
      ((evenRadialMode k).numerator ≠ 0 → 1 < (evenRadialMode k).numerator) := by
  obtain ⟨hk1, hd, hr, hn0⟩ := evenRadialMode_spec ⟨k, hk⟩
  have hc := evenModeCheck_all ⟨k, hk⟩
  have hc' := hc
  simp only [evenModeCheck, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hc
  simp only [evenModeCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq,
    Nat.blt_eq, Nat.beq_eq] at hc'
  exact ⟨evenRadialMode_check ⟨k, hk⟩, fun _ ↦ hr, fun hn ↦ absurd hn hn0, hk1, hd,
    hc.1.1.1.1.1, hc.1.1.1.1.2, hc.1.1.1.2, fun hn ↦ hc'.2.resolve_left hn⟩

/-- At a rational radius in the ball, each valid even mode value approximates its reduced radial
factor within `nodeEta` numerator units, using the node row selected by the frame component. -/
theorem abs_evenNode_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) {k : ℕ} (hk : k < 1257)
    (I : Fin 3) :
    |(nodeValue (evenRadialValueAt (compRow I) u v) k : ℝ) - 2 ^ 48 *
        radialFactorReduced (evenRadialMode k) (evenRoot ⟨k, hk⟩) (compRow I) ((u : ℝ) / v)| ≤
      nodeEta := by
  obtain ⟨-, -, -, -, -, -, hL0, hL1, -⟩ := evenMode_data hk
  have hc : compRow I ≤ 1 := by unfold compRow; split_ifs <;> omega
  have hL : radialLipschitzQ (evenRadialMode k) (compRow I) ≤ 2 ^ 14 := by
    unfold compRow; split_ifs
    · exact hL1
    · exact hL0
  exact le_nodeEta hL (abs_evenRadialValueAt_sub_le hc hv huv ⟨k, hk⟩)

/-- The term of mode `k` of the exact radial combination of the even field `a`: `C_{k a}` times
the frame coefficient `I` of mode `k` at radius `r` over `√(2 / π)`. -/
def evenModeVal (a : Fin 19) (r : ℝ) (I : Fin 3) (k : ℕ) : ℝ :=
  if h : k < 1257 then (evenEigenvectors ⟨k, h⟩ a : ℝ) *
    (basisFrameRadial 32 (evenMode ⟨k, h⟩).kind (evenMode ⟨k, h⟩).degree (evenRoot ⟨k, h⟩) r I /
      √(2 / π)) else 0

/-- The error bound of mode `k` in a rounded radial combination of the even field `a`. -/
def evenE1 (a : Fin 19) (k : ℕ) : ℝ :=
  if h : k < 1257 then |(evenEigenvectors ⟨k, h⟩ a : ℝ)| *
    ((wfixOf (evenRadialMode k) : ℝ) / 2 ^ 64) * (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) else 0

/-- The size bound of mode `k` in a radial combination of the even field `a`. -/
def evenE2 (a : Fin 19) (k : ℕ) : ℝ :=
  if h : k < 1257 then |(evenEigenvectors ⟨k, h⟩ a : ℝ)| *
    ((wfixOf (evenRadialMode k) : ℝ) / 2 ^ 64) * (1 + 1 / 2 ^ 63) * ((evenAmp k : ℝ) / 2 ^ 20)
  else 0

/-- Each even-mode radial approximation error allowance is nonnegative, including its zero extension
outside the mode array. -/
theorem evenE1_nonneg (a : Fin 19) (k : ℕ) : 0 ≤ evenE1 a k := by
  have := nodeEta_nonneg
  unfold evenE1
  split_ifs <;> positivity

/-- Each even-mode amplitude allowance is nonnegative, including its zero extension outside the mode
array. -/
theorem evenE2_nonneg (a : Fin 19) (k : ℕ) : 0 ≤ evenE2 a k := by
  unfold evenE2; split_ifs <;> positivity

/-- The real even eigenvector coefficients are their signed stored numerators divided by `2^96`. -/
theorem evenEigenvectors_eq (k : Fin 1257) (a : Fin 19) :
    (evenEigenvectors k a : ℝ) = (evenEigenvectorNumerator k a : ℝ) / 2 ^ 96 := by
  rw [evenEigenvectors, FloatLib.Numerics.Interval.BinaryGrid.toRat_eq_div]
  push_cast
  rfl

/-- Every position within an even group is a valid mode index with that group's kind and degree,
permitting a common angular factor for the group. -/
theorem evenGroup_mode {g : ModeGroup} (hg : g ∈ evenGroupList) {j : ℕ} (hj : j < g.size) :
    ∃ h : g.start + j < 1257, (evenMode ⟨g.start + j, h⟩).kind = g.kind ∧
      (evenMode ⟨g.start + j, h⟩).degree = g.degree := by
  have hok := evenGroupList_ok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨-, -, -, h4, -, -, -⟩ := groupFactsOk_mem hok.2 hg
  refine ⟨by omega, ?_⟩
  have hb := blockPosition_of_groups hok.1.2 hok.1.1 hg hj
  rw [Nat.sub_zero] at hb
  have : evenMode ⟨g.start + j, by omega⟩ = blockPosition evenBlocks (g.start + j) := rfl
  rw [this, hb]
  exact ⟨rfl, rfl⟩

/-- At radius `32*u/v`, an active even frame component factors into its root-dependent weight and
the reduced radial factor at `u/v`, for any positive denominator. -/
theorem evenFrameRadial_eq {k : ℕ} (hk : k < 1257) {I : Fin 3}
    (hI : entersB (evenRadialMode k).kind I = true) {u v : ℕ} (hv : 0 < v) :
    basisFrameRadial 32 (evenMode ⟨k, hk⟩).kind (evenMode ⟨k, hk⟩).degree (evenRoot ⟨k, hk⟩)
        (32 * u / v) I = radialFrameWeight (evenRadialMode k).kind (evenRoot ⟨k, hk⟩) I *
      radialFactorReduced (evenRadialMode k) (evenRoot ⟨k, hk⟩) (compRow I) ((u : ℝ) / v) := by
  obtain ⟨-, -, -, hk1, -⟩ := evenMode_data hk
  have h := basisFrameRadial_evenRoot_eq ⟨k, hk⟩ (32 * u / v) I
  have hI' : entersB (evenMode ⟨k, hk⟩).kind I = true := hk1 ▸ hI
  rw [radialFrameComponent_of_enters hI',
    show (32 * (u : ℝ) / v) / 32 = (u : ℝ) / v by field_simp] at h
  rw [h, hk1]

/-- **The rounded radial combination of an even group.** -/
theorem abs_evenGroup_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin 19) (I : Fin 3)
    {g : ModeGroup} (hg : g ∈ evenGroupList) (hI : entersB g.kind I = true) :
    |(uRound (evenRadialValueAt (compRow I) u v) 20 (evenCwOf g) g a : ℝ) / 2 ^ 56 -
        ∑ j ∈ range g.size, evenModeVal a (32 * u / v) I (g.start + j)| ≤
      1 / 2 ^ 57 + ∑ j ∈ range g.size, evenE1 a (g.start + j) := by
  set row := evenRadialValueAt (compRow I) u v
  have hgs : groupSumCoeff row g.start g.size 20 (evenCwOf g) a =
      ∑ j ∈ range g.size, nodeValue row (g.start + j) * evenCw (g.start + j) a := by
    unfold groupSumCoeff evenCwOf groupCwCoeff
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    have ha := a.isLt
    have h1 : (20 * (g.size - 1 - j) + a) / 20 = g.size - 1 - j := by omega
    have h2 : (20 * (g.size - 1 - j) + a) % 20 = a := by omega
    rw [h1, h2, ite_eq_left ⟨by omega, ha⟩, show g.start + (g.size - 1 - (g.size - 1 - j)) =
      g.start + j by omega]
  have hround := abs_zShift_div_sub_le (g := 152) (by norm_num) 56
    (groupSumCoeff row g.start g.size 20 (evenCwOf g) a)
  rw [show (152 + 56 : ℕ) = 208 from rfl, show (56 + 1 : ℕ) = 57 from rfl] at hround
  unfold uRound
  have hterm : ∀ j ∈ range g.size, |(nodeValue row (g.start + j) : ℝ) *
      (evenCw (g.start + j) a : ℝ) / 2 ^ 208 - evenModeVal a (32 * u / v) I (g.start + j)| ≤
        evenE1 a (g.start + j) := by
    intro j hj
    obtain ⟨hk, hkind, -⟩ := evenGroup_mode hg (mem_range.mp hj)
    obtain ⟨hmd, hroot, hzero, hk1, -⟩ := evenMode_data hk
    have hI' : entersB (evenRadialMode (g.start + j)).kind I = true := by
      rw [hk1, hkind]; exact hI
    have hnode := abs_evenNode_sub_le hv huv hk I
    have hmt := abs_modeTerm_sub_le hmd hroot hzero hI' (n := nodeValue row (g.start + j))
      (N := evenEigenvectorNumerator ⟨g.start + j, hk⟩ a) hnode
    have hcw : evenCw (g.start + j) a = evenEigenvectorNumerator ⟨g.start + j, hk⟩ a *
        (wfixOf (evenRadialMode (g.start + j)) : ℤ) := by
      unfold evenCw
      rw [evenVNum_eq hk a.isLt]
    unfold evenModeVal evenE1
    simp only [hk, ↓reduceDIte]
    rw [hcw, evenEigenvectors_eq, evenFrameRadial_eq hk hI' hv]
    exact hmt
  calc |(zShift 152 (groupSumCoeff row g.start g.size 20 (evenCwOf g) a) : ℝ) / 2 ^ 56 -
        ∑ j ∈ range g.size, evenModeVal a (32 * u / v) I (g.start + j)|
      ≤ |(zShift 152 (groupSumCoeff row g.start g.size 20 (evenCwOf g) a) : ℝ) / 2 ^ 56 -
          (groupSumCoeff row g.start g.size 20 (evenCwOf g) a : ℝ) / 2 ^ 208| +
        |(groupSumCoeff row g.start g.size 20 (evenCwOf g) a : ℝ) / 2 ^ 208 -
          ∑ j ∈ range g.size, evenModeVal a (32 * u / v) I (g.start + j)| := abs_sub_le _ _ _
    _ ≤ 1 / 2 ^ 57 + ∑ j ∈ range g.size, evenE1 a (g.start + j) := by
        refine add_le_add hround ?_
        rw [hgs]
        push_cast
        rw [sum_div, ← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)

/-- **The size of the exact radial combination of an even group.** -/
theorem abs_evenGroup_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin 19) (I : Fin 3)
    {g : ModeGroup} (hg : g ∈ evenGroupList) (hI : entersB g.kind I = true) :
    |∑ j ∈ range g.size, evenModeVal a (32 * u / v) I (g.start + j)| ≤
      ∑ j ∈ range g.size, evenE2 a (g.start + j) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
  obtain ⟨hk, hkind, -⟩ := evenGroup_mode hg (mem_range.mp hj)
  obtain ⟨hmd, hroot, hzero, hk1, hd1, hamp, -, -, hnum⟩ := evenMode_data hk
  have hI' : entersB (evenRadialMode (g.start + j)).kind I = true := by
    rw [hk1, hkind]; exact hI
  have hr : (32 * (u : ℝ) / v) ∈ Set.Icc (0 : ℝ) 32 := by
    have hv' : (0 : ℝ) < v := by exact_mod_cast hv
    have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
    constructor
    · positivity
    · rw [div_le_iff₀ hv']; linarith
  have hb := abs_frameRadial_div_le (md := evenRadialMode (g.start + j))
    (α := evenRoot ⟨g.start + j, hk⟩) (amp := evenAmp (g.start + j)) (I := I)
    (r := 32 * u / v) hmd hroot hzero hnum hamp hI' hr
  rw [hk1, hd1] at hb
  unfold evenModeVal evenE2
  simp only [hk, ↓reduceDIte]
  rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity) : (0 : ℝ) < √(2 / π))]
  calc |(evenEigenvectors ⟨g.start + j, hk⟩ a : ℝ)| *
        (|basisFrameRadial 32 (evenMode ⟨g.start + j, hk⟩).kind
          (evenMode ⟨g.start + j, hk⟩).degree (evenRoot ⟨g.start + j, hk⟩) (32 * u / v) I| /
            √(2 / π))
      ≤ |(evenEigenvectors ⟨g.start + j, hk⟩ a : ℝ)| *
        ((wfixOf (evenRadialMode (g.start + j)) : ℝ) / 2 ^ 64 * (1 + 1 / 2 ^ 63) *
          ((evenAmp (g.start + j) : ℝ) / 2 ^ 20)) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = _ := by ring

/-- The scaled even frame is a sum over mode groups of exact radial combinations times their common
exact angular rows, with inactive mode kinds omitted in each component. -/
theorem psiScale_mul_evenFrame (a : Fin 19) (r θ : ℝ) (I : Fin 3) :
    psiScale * evenFrame a r θ I = (evenGroupList.map fun g ↦ (if entersB g.kind I then
      ∑ j ∈ range g.size, evenModeVal a r I (g.start + j) else 0) *
        trigSum 99 (angExact (compIsSin I) g.degree) (compIsSin I) θ).sum := by
  set T : ℕ → ℝ := fun k ↦ if h : k < 1257 then evenModeVal a r I k *
    basisFrameAngular (evenMode ⟨k, h⟩).kind (evenMode ⟨k, h⟩).degree θ I else 0
  have hok := evenGroupList_ok
  simp only [Bool.and_eq_true] at hok
  have h1 : psiScale * evenFrame a r θ I = ∑ k ∈ range 1257, T k := by
    unfold evenFrame
    rw [mul_sum, Finset.sum_range]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [T, k.isLt, ↓reduceDIte, evenModeVal, Fin.eta]
    have := psiScale_mul
    rw [show psiScale * (eigenvectorNormalization * (evenEigenvectors k a : ℝ) *
      (basisFrameRadial 32 (evenMode k).kind (evenMode k).degree (evenRoot k) r I *
        basisFrameAngular (evenMode k).kind (evenMode k).degree θ I)) =
      psiScale * eigenvectorNormalization * (evenEigenvectors k a : ℝ) *
      (basisFrameRadial 32 (evenMode k).kind (evenMode k).degree (evenRoot k) r I *
        basisFrameAngular (evenMode k).kind (evenMode k).degree θ I) by ring, this]
    ring
  rw [h1, ← Nat.Ico_zero_eq_range, ← sum_groups_eq hok.1.1 T]
  congr 1
  refine List.map_congr_left fun g hg ↦ ?_
  obtain ⟨-, -, -, -, -, h6, h7⟩ := groupFactsOk_mem hok.2 hg
  have hB := basisFrameAngular_eq_trigSum g.kind h7 θ I
  have hj : ∀ j ∈ range g.size, T (g.start + j) = evenModeVal a r I (g.start + j) *
      basisFrameAngular g.kind g.degree θ I := fun j hj ↦ by
    obtain ⟨hk, hkind, hdeg⟩ := evenGroup_mode hg (mem_range.mp hj)
    simp only [T, hk, ↓reduceDIte, hkind, hdeg]
  rw [sum_congr rfl hj, ← sum_mul, hB]
  split_ifs <;> simp

/-- The absolute real even eigenvector coefficient is the stored absolute numerator divided by
`2^96`, connecting the analytic weights to their checked integer sums. -/
theorem abs_evenVector_eq {k : ℕ} (hk : k < 1257) (a : Fin 19) :
    |(evenEigenvectors ⟨k, hk⟩ a : ℝ)| = (evenVAbs a k : ℝ) / 2 ^ 96 := by
  rw [evenEigenvectors_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 96)]
  unfold evenVAbs
  rw [evenVNum_eq hk a.isLt, Nat.cast_natAbs, Int.cast_abs]

/-- The error bound of the frame components of the even fields, as `oddPsiError` with the `96`
even groups (`∑_g l_g = 4656`) and the even field sums `55.14` and `19740`. -/
def evenPsiError : ℝ :=
  199 / 2 ^ 57 + (4656 + (4656 + 96) / 2 ^ 57) / 2 ^ 57 +
    (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (5514 / 100) +
      (1 + 1 / 2 ^ 63) / 2 ^ 57 * 19740

/-- The complete even field-row error budget, including node, weight, group, angular and final
rounding errors, is at most `4 * 10^-13`. -/
theorem evenPsiError_le : evenPsiError ≤ 4 / 10 ^ 13 := by
  have h := nodeEta_le
  have h1 : (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (5514 / 100) ≤
      ((7746 / 10000 : ℝ) / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (5514 / 100) := by gcongr
  unfold evenPsiError
  have h2 : (199 : ℝ) / 2 ^ 57 + (4656 + (4656 + 96) / 2 ^ 57) / 2 ^ 57 +
      ((7746 / 10000 : ℝ) / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (5514 / 100) +
        (1 + 1 / 2 ^ 63) / 2 ^ 57 * 19740 ≤ 4 / 10 ^ 13 := by norm_num
  linarith

/-- For each even field, the checked degree-weighted and amplitude-weighted coefficient sums bound
the accumulated radial approximation and angular-rounding errors. -/
theorem sum_evenWeights_le (a : Fin 19) :
    ∑ k ∈ range 1257, (evenE1 a k * (((evenRadialMode k).degree : ℝ) +
        (((evenRadialMode k).degree : ℝ) + 1) / 2 ^ 57) +
      evenE2 a k * ((((evenRadialMode k).degree : ℝ) + 1) / 2 ^ 57)) ≤
      (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (5514 / 100) +
        (1 + 1 / 2 ^ 63) / 2 ^ 57 * 19740 := by
  obtain ⟨hs1, hs2⟩ := evenFieldSums_le a
  set c1 : ℝ := (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56)
  set c2 : ℝ := (1 + 1 / 2 ^ 63) / 2 ^ 57
  have hc1 : 0 ≤ c1 := by have := nodeEta_nonneg; positivity
  have hterm : ∀ k ∈ range 1257, evenE1 a k * (((evenRadialMode k).degree : ℝ) +
      (((evenRadialMode k).degree : ℝ) + 1) / 2 ^ 57) +
        evenE2 a k * ((((evenRadialMode k).degree : ℝ) + 1) / 2 ^ 57) ≤
      c1 * ((evenVAbs a k * (evenWU k * (evenRadialMode k).degree) : ℕ) : ℝ) / 2 ^ 160 +
        c2 * ((evenVAbs a k * (evenWU k * evenAmp k * ((evenRadialMode k).degree + 1)) : ℕ) : ℝ) /
          2 ^ 180 := by
    intro k hk
    rw [mem_range] at hk
    obtain ⟨hw, -, -, -⟩ := evenWeight_spec hk
    obtain ⟨hmd, -⟩ := evenMode_data hk
    obtain ⟨-, -, hl1, -⟩ := radialModeCheck_numerator hmd
    have hw' : (wfixOf (evenRadialMode k) : ℝ) ≤ evenWU k := by exact_mod_cast hw
    have hl1' : (1 : ℝ) ≤ (evenRadialMode k).degree := by exact_mod_cast hl1
    unfold evenE1 evenE2
    simp only [hk, ↓reduceDIte]
    rw [abs_evenVector_eq hk]
    push_cast
    set V : ℝ := (evenVAbs a k : ℝ)
    set d : ℝ := ((evenRadialMode k).degree : ℝ)
    have hV : 0 ≤ V := Nat.cast_nonneg _
    have hA : 0 ≤ (evenAmp k : ℝ) := Nat.cast_nonneg _
    have hlam : d + (d + 1) / 2 ^ 57 ≤ d * (1 + 1 / 2 ^ 56) := by
      have h2d : d + 1 ≤ 2 * d := by linarith
      calc d + (d + 1) / 2 ^ 57 ≤ d + 2 * d / 2 ^ 57 := by gcongr
        _ = d * (1 + 1 / 2 ^ 56) := by ring
    have hη := nodeEta_nonneg
    have e1 : V / 2 ^ 96 * ((wfixOf (evenRadialMode k) : ℝ) / 2 ^ 64) *
        (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (d + (d + 1) / 2 ^ 57) ≤
        c1 * (V * ((evenWU k : ℝ) * d)) / 2 ^ 160 := by
      calc V / 2 ^ 96 * ((wfixOf (evenRadialMode k) : ℝ) / 2 ^ 64) *
            (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (d + (d + 1) / 2 ^ 57)
          ≤ V / 2 ^ 96 * ((evenWU k : ℝ) / 2 ^ 64) * (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) *
            (d * (1 + 1 / 2 ^ 56)) := by gcongr
        _ = c1 * (V * ((evenWU k : ℝ) * d)) / 2 ^ 160 := by simp only [c1]; ring
    have e2 : V / 2 ^ 96 * ((wfixOf (evenRadialMode k) : ℝ) / 2 ^ 64) * (1 + 1 / 2 ^ 63) *
        ((evenAmp k : ℝ) / 2 ^ 20) * ((d + 1) / 2 ^ 57) ≤
        c2 * (V * ((evenWU k : ℝ) * (evenAmp k : ℝ) * (d + 1))) / 2 ^ 180 := by
      calc V / 2 ^ 96 * ((wfixOf (evenRadialMode k) : ℝ) / 2 ^ 64) * (1 + 1 / 2 ^ 63) *
            ((evenAmp k : ℝ) / 2 ^ 20) * ((d + 1) / 2 ^ 57)
          ≤ V / 2 ^ 96 * ((evenWU k : ℝ) / 2 ^ 64) * (1 + 1 / 2 ^ 63) *
            ((evenAmp k : ℝ) / 2 ^ 20) * ((d + 1) / 2 ^ 57) := by gcongr
        _ = c2 * (V * ((evenWU k : ℝ) * (evenAmp k : ℝ) * (d + 1))) / 2 ^ 180 := by
            simp only [c2]; ring
    exact add_le_add e1 e2
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← sum_div, ← sum_div, ← mul_sum, ← mul_sum, ← Nat.cast_sum,
    ← Nat.cast_sum]
  have h1 : ((∑ k ∈ range 1257, evenVAbs a k * (evenWU k * (evenRadialMode k).degree) : ℕ) : ℝ) /
      2 ^ 160 ≤ 5514 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have : (100 : ℝ) * ((∑ k ∈ range 1257, evenVAbs a k * (evenWU k * (evenRadialMode k).degree) :
        ℕ) : ℝ) ≤ 5514 * 2 ^ 160 := by exact_mod_cast hs1
    linarith
  have h2 : ((∑ k ∈ range 1257, evenVAbs a k * (evenWU k * evenAmp k *
      ((evenRadialMode k).degree + 1)) : ℕ) : ℝ) / 2 ^ 180 ≤ 19740 := by
    rw [div_le_iff₀ (by positivity)]
    have : ((∑ k ∈ range 1257, evenVAbs a k * (evenWU k * evenAmp k *
        ((evenRadialMode k).degree + 1)) : ℕ) : ℝ) ≤ 19740 * 2 ^ 180 := by
      exact_mod_cast hs2
    linarith
  rw [mul_div_assoc, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hc1)
    (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- **The frame components of the even fields from the Gram kernel.** At a node `s = u / v` of
`[0, 1]`, the rounded coefficient rows of frame component `I` of the even field `a`, on the grid
`2 ^ (-56)`, give the two-sided sum that approximates `ψ̄_a` at radius `32 s` in component `I`,
scaled by `1 / ((4π)^(-1/2) √(2 / π))`, within `evenPsiError` (below `4 · 10 ^ (-13)`) at
every polar angle `θ`. -/
theorem abs_trigSum_evenPsi_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin 19) (I : Fin 3)
    (θ : ℝ) :
    |trigSum 99 (fun q ↦ (zShift 56 (psiCoeff evenGramGroupData 20 (evenRadialValueAt 0 u v)
        (evenRadialValueAt 1 u v) evenCwOf angA0Of angA1Of I a q) : ℝ) / 2 ^ 56) (compIsSin I) θ -
      psiScale * evenFrame a (32 * u / v) θ I| ≤ evenPsiError := by
  rw [psiScale_mul_evenFrame]
  have hok := evenGroupList_ok
  simp only [Bool.and_eq_true] at hok
  have hrow : (if I = 1 then evenRadialValueAt 1 u v else evenRadialValueAt 0 u v) =
      evenRadialValueAt (compRow I) u v := by unfold compRow; split_ifs <;> rfl
  have key := abs_trigSum_groups_sub_le hok.1.1 (fun g hg ↦ by
      obtain ⟨-, -, -, -, -, h6, h7⟩ := groupFactsOk_mem hok.2 hg
      exact ⟨h6, h7⟩)
    (fun q ↦ (zShift 56 (psiCoeff evenGramGroupData 20 (evenRadialValueAt 0 u v)
      (evenRadialValueAt 1 u v) evenCwOf angA0Of angA1Of I a q) : ℝ) / 2 ^ 56)
    (fun g ↦ if entersB g.kind I then
      (uRound (evenRadialValueAt (compRow I) u v) 20 (evenCwOf g) g a : ℝ) / 2 ^ 56 else 0)
    (fun g ↦ if entersB g.kind I then
      ∑ j ∈ range g.size, evenModeVal a (32 * u / v) I (g.start + j) else 0)
    (compIsSin I) θ (evenE1 a) (evenE2 a) (fun k ↦ (evenRadialMode k).degree)
    (fun g hg j hj ↦ by
      obtain ⟨hk, -, hdeg⟩ := evenGroup_mode hg hj
      obtain ⟨-, -, -, -, hd1, -⟩ := evenMode_data hk
      simp only [hd1, hdeg])
    (fun q _ ↦ by
      have h := abs_zShift_psiCoeff_sub_le evenGroupList (fun g ↦ (groupCwRow evenCw 20 19
        g.start g.size, angRowZ false g.degree, angRowZ true g.degree)) 20
        (evenRadialValueAt 0 u v) (evenRadialValueAt 1 u v) evenCwOf I a q
      rw [hrow] at h
      exact h)
    (fun g hg ↦ by
      by_cases hE : entersB g.kind I = true
      · simp only [hE, ↓reduceIte]
        exact abs_evenGroup_sub_le hv huv a I hg hE
      · simp only [hE, Bool.false_eq_true, ↓reduceIte, sub_self, abs_zero]
        exact add_nonneg (by positivity) (sum_nonneg fun j _ ↦ evenE1_nonneg a _))
    (fun g hg ↦ by
      by_cases hE : entersB g.kind I = true
      · simp only [hE, ↓reduceIte]
        exact abs_evenGroup_le hv huv a I hg hE
      · simp only [hE, Bool.false_eq_true, ↓reduceIte, abs_zero]
        exact sum_nonneg fun j _ ↦ evenE2_nonneg a _)
  refine key.trans ?_
  have hsum : (evenGroupList.map (·.degree)).sum = 4656 := by decide
  have hlen : evenGroupList.length = 96 := by decide
  rw [list_sum_degree_eq, hsum, hlen]
  have hw := sum_evenWeights_le a
  unfold evenPsiError
  push_cast
  linarith

end NavierStokes.Nonuniqueness.Ball
