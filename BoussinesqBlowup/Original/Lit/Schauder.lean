/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Lit.Schauder.SmoothedKernel

/-!
# The Schauder estimate

Proves the field `schauder` of `PotentialTheoryR2`: for `F` smooth and supported in the disc of
radius `R` and `0 < α < 1`, each `∂ⱼ NF` has `C^(k+1,α)` norm on the disc of radius `2R` at most a
constant times the `C^(k,α)` norm of `F`. The explicit form `real_schauder` applies the bounds for
the second derivatives to the partials `∂^w F` of the source. The smoothed kernels and the bounds
for `∂ᵢ∂ⱼ NF` are in `BoussinesqBlowup.Lit.Schauder.SmoothedKernel`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001,
  [doi:10.1007/978-3-642-61798-0](https://doi.org/10.1007/978-3-642-61798-0). Chapter 4, Poisson's
  Equation and the Newtonian Potential.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup.Lit

open PDE

/-- A finite `C^(k,α)` norm gives finite parts and the pointwise bounds by them: on the partials of
order at most `k` and on the Hölder quotients of those of order `k`. -/
private theorem cHolderNorm_toReal (k : ℕ) (α : ℝ) (F : R2 → ℝ)
    (hfin : cHolderNorm k α F ≠ ⊤) :
    Analysis.cnormOn univ k F ≠ ⊤ ∧
      (⨆ (w : List (Fin 2)) (_ : w.length = k),
        holderSeminormOn univ α (iteratedPartialDeriv w F)) ≠ ⊤ ∧
      (∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
        |iteratedPartialDeriv w F y| ≤ (Analysis.cnormOn univ k F).toReal) ∧
      (∀ w : List (Fin 2), w.length = k → ∀ y y' : R2,
        |iteratedPartialDeriv w F y - iteratedPartialDeriv w F y'| ≤
          (⨆ (w : List (Fin 2)) (_ : w.length = k),
              holderSeminormOn univ α (iteratedPartialDeriv w F)).toReal * ‖y - y'‖ ^ α) := by
  unfold cHolderNorm cHolderNormOn at hfin
  obtain ⟨hA, hB⟩ := ENNReal.add_ne_top.1 hfin
  refine ⟨hA, hB, fun w hw y ↦ ?_, fun w hw y y' ↦ ?_⟩
  · have hle : (‖iteratedPartialDeriv w F y‖₊ : ℝ≥0∞) ≤ Analysis.cnormOn univ k F := by
      unfold Analysis.cnormOn
      exact le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le y (le_iSup_of_le (mem_univ y) le_rfl)))
    have h := ENNReal.toReal_mono hA hle
    rwa [ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs] at h
  · by_cases hyy : y = y'
    · subst hyy
      rw [sub_self, abs_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    have hpos : 0 < ‖y - y'‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hyy)) α
    have hd0 : ENNReal.ofReal (‖y - y'‖ ^ α) ≠ 0 := (ENNReal.ofReal_pos.2 hpos).ne'
    have hdt : ENNReal.ofReal (‖y - y'‖ ^ α) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hle : (‖iteratedPartialDeriv w F y - iteratedPartialDeriv w F y'‖₊ : ℝ≥0∞) /
        ENNReal.ofReal (‖y - y'‖ ^ α) ≤
        ⨆ (w : List (Fin 2)) (_ : w.length = k),
          holderSeminormOn univ α (iteratedPartialDeriv w F) := by
      refine le_iSup_of_le w (le_iSup_of_le hw ?_)
      unfold holderSeminormOn
      exact le_iSup_of_le y (le_iSup_of_le (mem_univ y) (le_iSup_of_le y'
        (le_iSup_of_le (mem_univ y') (le_iSup_of_le hyy le_rfl))))
    rw [ENNReal.div_le_iff_le_mul (Or.inl hd0) (Or.inl hdt)] at hle
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hB hdt) hle
    rwa [ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hpos.le] at h

/-- A word with one more letter at the end also starts with some letter followed by a word of the
original length. -/
private theorem real_schauder_aux1 (w : List (Fin 2)) (j : Fin 2) :
    ∃ i u, w ++ [j] = i :: u ∧ u.length = w.length := by
  cases w with
  | nil => exact ⟨j, [], rfl, rfl⟩
  | cons i w' => exact ⟨i, w' ++ [j], rfl, by simp⟩

/-- A word of length `n + 1` with one more letter at the end starts with two letters followed by a
word of length `n`. -/
private theorem real_schauder_aux2 (w : List (Fin 2)) (j : Fin 2) (n : ℕ) (hw : w.length = n + 1) :
    ∃ i l u, w ++ [j] = i :: l :: u ∧ u.length = n := by
  obtain ⟨i, u, hu, hlen⟩ := real_schauder_aux1 w j
  cases u with
  | nil => simp at hlen; omega
  | cons l u' => exact ⟨i, l, u', hu, by simp at hlen; omega⟩

/-- `∂^w ∂ⱼ NF x = ∫ G y ∂^v F (x - y) dy` with `v = w ++ [j]`. -/
private theorem real_schauder_aux3 (F : R2 → ℝ) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (w v : List (Fin 2)) (j : Fin 2) (hv : w ++ [j] = v) (x : R2) :
    iteratedPartialDeriv w (pd j (newtonPotential F)) x = ∫ y,
      Gfun y * iteratedPartialDeriv v F (x - y) := by
  have h1 : iteratedPartialDeriv w (pd j (newtonPotential F)) =
      iteratedPartialDeriv (w ++ [j]) (newtonPotential F) := by
    rw [Analysis.iterPartial_append]
    rfl
  rw [h1, hv, iterPartial_newtonPotential F hF hFc]

/-- The Schauder estimate with explicit bounds: there is `C` such that for `F` smooth and supported
in `B_R`, with partials of order at most `k` bounded by `H0` and those of order `k` `α`-Hölder with
constant `H1`, each `∂ⱼ NF` has partials of order at most `k + 1` bounded by `C (H0 + H1)` on
`B_{2R}`, and those of order `k + 1` are `α`-Hölder there with constant `C (H0 + H1)`. -/
theorem real_schauder (R : ℝ) (hR : 0 < R) (k : ℕ) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : R2 → ℝ, IsSmoothSupportedIn (ball (0 : R2) R) F →
      ∀ H0 H1 : ℝ, 0 ≤ H0 → 0 ≤ H1 →
        (∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2, |iteratedPartialDeriv w F y| ≤ H0) →
        (∀ w : List (Fin 2), w.length = k → ∀ y y' : R2,
            |iteratedPartialDeriv w F y - iteratedPartialDeriv w F y'| ≤ H1 * ‖y - y'‖ ^ α) →
        ∀ j : Fin 2,
          (∀ w : List (Fin 2), w.length ≤ k + 1 → ∀ x ∈ ball (0 : R2) (2 * R),
              |iteratedPartialDeriv w (pd j (newtonPotential F)) x| ≤ C * (H0 + H1)) ∧
          (∀ w : List (Fin 2), w.length = k + 1 → ∀ x ∈ ball (0 : R2) (2 * R),
              ∀ x' ∈ ball (0 : R2) (2 * R),
              |iteratedPartialDeriv w (pd j (newtonPotential F)) x
                  - iteratedPartialDeriv w (pd j (newtonPotential F)) x'| ≤
                    C * (H0 + H1) * ‖x - x'‖ ^ α) := by
  have h1α : 0 < 1 - α := by linarith
  have hC2 : (0 : ℝ) ≤ 21 / α * R ^ α + 1 := by positivity
  have hC3 : (0 : ℝ) ≤ 36 / α + 1000 / (1 - α) + 8 * R ^ (-α) :=
    add_nonneg (add_nonneg (by positivity) (div_nonneg (by norm_num) h1α.le)) (by positivity)
  refine ⟨3 * R + (21 / α * R ^ α + 1) + (36 / α + 1000 / (1 - α) + 8 * R ^ (-α)),
    by positivity, ?_⟩
  intro F hF H0 H1 hH0 hH1 hb0 hb1 j
  obtain ⟨hFs, hFc, hFR⟩ := hF
  have hHH : 0 ≤ H0 + H1 := by positivity
  have hsup : ∀ u, IsSmoothSupportedIn (ball (0 : R2) R) (iteratedPartialDeriv u F) :=
    fun u ↦ iterPartial_supported _ F ⟨hFs, hFc, hFR⟩ u
  constructor
  · intro w hw x hx
    rcases Nat.lt_or_ge w.length (k + 1) with hlt | hge
    · obtain ⟨i, u, hu, hlen⟩ := real_schauder_aux1 w j
      rw [real_schauder_aux3 F hFs hFc w _ j hu x]
      have hb := first_order_bound R hR (iteratedPartialDeriv u F) (hsup u).1 (hsup u).2.1
          (hsup u).2.2 H0
        (hb0 u (by omega)) i x hx
      calc |∫ y, Gfun y * iteratedPartialDeriv (i :: u) F (x - y)|
          = |∫ y, Gfun y * pd i (iteratedPartialDeriv u F) (x - y)| := rfl
        _ ≤ 3 * R * H0 := hb
        _ ≤ (3 * R + (21 / α * R ^ α + 1) + (36 / α + 1000 / (1 - α) + 8 * R ^ (-α))) * (H0 + H1) :=
          mul_le_mul (by linarith) (by linarith) hH0 (by linarith)
    · have hwk : w.length = k + 1 := le_antisymm hw hge
      obtain ⟨i, l, u, hu, hlen⟩ := real_schauder_aux2 w j k hwk
      rw [real_schauder_aux3 F hFs hFc w _ j hu x]
      have hb := sup_bound R hR α hα hα1 i l (iteratedPartialDeriv u F) (hsup u).1
          (hsup u).2.1 (hsup u).2.2
        H0 H1 hH0 hH1 (hb0 u hlen.le) (hb1 u hlen) x hx
      calc |∫ y, Gfun y * iteratedPartialDeriv (i :: l :: u) F (x - y)|
          = |∫ y, Gfun y * pd i (pd l (iteratedPartialDeriv u F)) (x - y)| := rfl
        _ ≤ (21 / α * R ^ α + 1) * (H0 + H1) := hb
        _ ≤ (3 * R + (21 / α * R ^ α + 1) + (36 / α + 1000 / (1 - α) + 8 * R ^ (-α))) * (H0 + H1) :=
          mul_le_mul_of_nonneg_right (by linarith) hHH
  · intro w hw x hx x' hx'
    obtain ⟨i, l, u, hu, hlen⟩ := real_schauder_aux2 w j k hw
    rw [real_schauder_aux3 F hFs hFc w _ j hu x, real_schauder_aux3 F hFs hFc w _ j hu x']
    have hb := holder_bound R hR α hα hα1 i l (iteratedPartialDeriv u F) (hsup u).1
        (hsup u).2.1 (hsup u).2.2
      H0 H1 hH0 hH1 (hb0 u hlen.le) (hb1 u hlen) x x' hx hx'
    calc |(∫ y, Gfun y * iteratedPartialDeriv (i :: l :: u) F (x - y)) - ∫ y,
          Gfun y * iteratedPartialDeriv (i :: l :: u) F (x' - y)|
        = |(∫ y, Gfun y * pd i (pd l (iteratedPartialDeriv u F)) (x - y))
            - ∫ y, Gfun y * pd i (pd l (iteratedPartialDeriv u F)) (x' - y)| := rfl
      _ ≤ (36 / α + 1000 / (1 - α) + 8 * R ^ (-α)) * (H0 + H1) * ‖x - x'‖ ^ α := hb
      _ ≤ (3 * R + (21 / α * R ^ α + 1) + (36 / α + 1000 / (1 - α) + 8 * R ^ (-α))) * (H0 + H1)
            * ‖x - x'‖ ^ α := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
        exact mul_le_mul_of_nonneg_right (by linarith) hHH

/-- The Schauder estimate: `|∂ⱼ NF|_{C^(k+1,α)(B_{2R})} ≤ C |F|_{C^(k,α)}` for `F` smooth and
supported in `B_R`, with `C` depending on `R`, `k` and `α`. -/
theorem schauder : ∀ R : ℝ, 0 < R → ∀ k : ℕ, ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ≥0,
    ∀ F : R2 → ℝ, IsSmoothSupportedIn (ball (0 : R2) R) F → ∀ j : Fin 2,
      cHolderNormOn (ball (0 : R2) (2 * R)) (k + 1) α (pd j (newtonPotential F))
        ≤ C * cHolderNorm k α F := by
  intro R hR k α hα hα1
  obtain ⟨C, hC0, hC⟩ := real_schauder R hR k α hα hα1
  refine ⟨(max (2 * C) 1).toNNReal, fun F hF j ↦ ?_⟩
  have hC' : (((max (2 * C) 1).toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (max (2 * C) 1) := rfl
  have hC'0 : (((max (2 * C) 1).toNNReal : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
  by_cases hfin : cHolderNorm k α F = ⊤
  · rw [hfin, ENNReal.mul_top hC'0]
    exact le_top
  obtain ⟨hA, hB, h0, h1⟩ := cHolderNorm_toReal k α F hfin
  have hH0 : 0 ≤ (Analysis.cnormOn univ k F).toReal := ENNReal.toReal_nonneg
  have hH1 : 0 ≤ (⨆ (w : List (Fin 2)) (_ : w.length = k),
      holderSeminormOn univ α (iteratedPartialDeriv w F)).toReal := ENNReal.toReal_nonneg
  obtain ⟨ha, hb⟩ := hC F hF _ _ hH0 hH1 h0 h1 j
  have hsum : cHolderNorm k α F = ENNReal.ofReal (Analysis.cnormOn univ k F).toReal +
      ENNReal.ofReal (⨆ (w : List (Fin 2)) (_ : w.length = k),
        holderSeminormOn univ α (iteratedPartialDeriv w F)).toReal := by
    rw [ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal hB]
    rfl
  set A : ℝ := (Analysis.cnormOn univ k F).toReal
  set B : ℝ := (⨆ (w : List (Fin 2)) (_ : w.length = k),
      holderSeminormOn univ α (iteratedPartialDeriv w F)).toReal
  set K : ℝ := C * (A + B) with hKdef
  have hK : 0 ≤ K := by positivity
  have hsup : Analysis.cnormOn (ball (0 : R2) (2 * R)) (k + 1) (pd j (newtonPotential F)) ≤
      ENNReal.ofReal K := by
    unfold Analysis.cnormOn
    refine iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    rw [ENNReal.coe_nnreal_eq, coe_nnnorm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (ha w hw x hx)
  have hhol : (⨆ (w : List (Fin 2)) (_ : w.length = k + 1),
      holderSeminormOn (ball (0 : R2) (2 * R)) α
        (iteratedPartialDeriv w (pd j (newtonPotential F)))) ≤
      ENNReal.ofReal K := by
    refine iSup_le fun w ↦ iSup_le fun hw ↦ ?_
    unfold holderSeminormOn
    refine iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun x' ↦ iSup_le fun hx' ↦
      iSup_le fun _ ↦ ?_
    apply ENNReal.div_le_of_le_mul
    rw [ENNReal.coe_nnreal_eq, coe_nnnorm, Real.norm_eq_abs, ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hb w hw x hx x' hx')
  calc cHolderNormOn (ball (0 : R2) (2 * R)) (k + 1) α (pd j (newtonPotential F))
      = Analysis.cnormOn (ball (0 : R2) (2 * R)) (k + 1) (pd j (newtonPotential F)) +
          ⨆ (w : List (Fin 2)) (_ : w.length = k + 1),
            holderSeminormOn (ball (0 : R2) (2 * R)) α
              (iteratedPartialDeriv w (pd j (newtonPotential F))) := rfl
    _ ≤ ENNReal.ofReal K + ENNReal.ofReal K := add_le_add hsup hhol
    _ = ENNReal.ofReal (2 * C) * (ENNReal.ofReal A + ENNReal.ofReal B) := by
        rw [← ENNReal.ofReal_add hH0 hH1, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add hK hK, hKdef]
        congr 1
        ring
    _ ≤ (((max (2 * C) 1).toNNReal : ℝ≥0) : ℝ≥0∞) * cHolderNorm k α F := by
        rw [hsum, hC']
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _

end BoussinesqBlowup.Lit
