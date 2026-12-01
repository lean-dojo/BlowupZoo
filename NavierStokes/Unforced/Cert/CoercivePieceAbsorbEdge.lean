/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveNodes
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Order.MinMax
public import PDE.Analysis.Topology.Series
public import NavierStokes.Unforced.Cert.CoerciveStatementLemmas

/-!
# Young inequalities for sums over the modes of a piece and across its edge

In the absorption step the rest terms are products of two mode amplitudes, and some couple a mode of
a piece `T` with a mode outside `T` through a harmonic of the profile.
`Breakdown.Coercive.Internal.PieceAbsorb.edge_le` bounds these edge sums by weighted sums of
squares: `Σ_ι c p(ι) edgeSum(ι) ≤ Σ_ι [ι in the piece] A inward(ι) p(ι)² + Σ_ι Bc outward(ι) q(ι)²`.
It asks for `0 ≤ X_α ≤ B_α(y)`, square summable `p`, `q` and `A, Bc ≥ 0` with `c² ≤ 4 A Bc`.
`NavierStokes.Unforced.Cert.CoercivePieceAbsorbEps` and
`NavierStokes.Unforced.Cert.CoercivePieceAbsorbMu` use it.

## Motivation

In the absorption step the rest terms are products of two mode amplitudes. Some couple a mode
of a piece, that is of a set `T` of modes, with a mode outside `T` through a harmonic of the
profile. Others are products of two norms over the piece. This module bounds both kinds by
weighted sums of squares. It serves the coercive estimate of a certificate
(question `unforced`); the coercive and cell chains reach it.

## The idea

The basic inequality is `c p q ≤ A p² + B q²` for `A, B ≥ 0` with `c² ≤ 4 A B`. Let the
profile have finitely many harmonics `α` with amplitudes `X_α ≤ B_α(y)`. The edge sum at a
mode `ι` of the piece is `Σ_α X_α q(ι - α)` over the harmonics with `ι - α` outside `T`; for
`-ι` in `T` the mirrored sum is used. Each term `c p(ι) X_α q(ι - α)` is at most
`A X_α p(ι)² + B X_α q(ι - α)²`. The first parts add up to `A` times `inward(ι) p(ι)²`, where
`inward(ι)` is the sum of the bounds `B_α` over the harmonics that lead from `ι` out of the
piece. In the second parts one substitutes `κ = ι - α`; they add up to at most `B` times
`outward(κ) q(κ)²`, where `outward(κ)` sums the bounds over the harmonics that lead from `κ`
into the piece. The substitution needs `Σ q²` to be finite, which is why the amplitudes are
taken at a good point. For the block terms, `c ‖p‖_T ‖q‖_T ≤ A Σ_T p² + B Σ_T q²`.

## Main results

* **definition** `Breakdown.Coercive.Internal.PieceAbsorb.IsGoodPoint`: at `(σ, y)` the squares
  of the five amplitudes `secondDerivAmp`, `vortGradAmp`, `gradAmp`, `vortAmp` and `velAmp` are
  summable over the modes.
* **general lemma** `Breakdown.Coercive.Internal.PieceAbsorb.absorb_le`: `c p q ≤ A p² + B q²` if
  `A, B ≥ 0` and `c² ≤ 4 A B`.
* **general lemma** `Breakdown.Coercive.Internal.PieceAbsorb.edge_le`: for `0 ≤ X_α ≤ B_α(y)` on the
  harmonics, square summable `p`, `q` and `c² ≤ 4 A B`, the terms `c p(ι) edgeSum(ι)` are
  summable and their sum is at most
  `Σ_ι [ι in the piece] A inward(ι) p(ι)² + Σ_ι B outward(ι) q(ι)²`.
* **general lemma** `Breakdown.Coercive.Internal.PieceAbsorb.reindex_le`: the substitution step of
  the edge inequality.
* **general lemma** `Breakdown.Coercive.Internal.PieceAbsorb.block_le`,
  `Breakdown.Coercive.Internal.PieceAbsorb.pieceNorm_sq`: the block inequality, and
  `pieceNorm T g ² = Σ_κ [κ in the piece] g(κ)²`.
* **general lemma** `Breakdown.Coercive.Internal.PieceAbsorb.abs_inward_le`,
  `Breakdown.Coercive.Internal.PieceAbsorb.abs_outward_le`: `|inward| ≤ Σ_α |B_α|` and
  `|outward| ≤ 2 Σ_α |B_α|`.
* **general lemma** `Breakdown.Coercive.Internal.PieceAbsorb.summable_inward_term`,
  `Breakdown.Coercive.Internal.PieceAbsorb.summable_outward_term`,
  `Breakdown.Coercive.Internal.PieceAbsorb.summable_ind_term`, `PDE.Analysis.summable_mul_sq_of_abs_le`
  (in `PDE.Analysis.Topology.Series`): a bounded factor times a summable sequence of squares is
  summable, in the four forms that are used.
* **general lemma** `Breakdown.Coercive.Internal.PieceAbsorb.ind_nonneg`,
  `Breakdown.ModeWeights.ind_le_one` (in `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`): the
  indicator `ModeWeights.ind` of a proposition lies between `0` and `1`.

There are 9 further lemmas: the single terms of the edge inequality and the edge sum written
with conditions.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveNodes`; the sums `inward`, `outward`,
`edgeSum` and `pieceNorm` are defined in `NavierStokes.Unforced.Cert.CoerciveStatement` and
`NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`. The edge and block inequalities are used in
`NavierStokes.Unforced.Cert.CoercivePieceAbsorbEps`,
`NavierStokes.Unforced.Cert.CoercivePieceAbsorbMu`,
`NavierStokes.Unforced.Cert.ExtendedCoerciveAbsorbStep` and
`NavierStokes.Unforced.Cert.ExtendedCoerciveAbsorbStepMu`. `IsGoodPoint` is used in 6 other
modules.

## What stays open

Nothing: these are lemmas on real sequences indexed by `ℤ × ℤ`, proved in full generality as
stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.PieceAbsorb

/-- The condition that at `(σ, y)` the squares of the amplitudes `secondDerivAmp`, `vortGradAmp`,
`gradAmp`, `vortAmp` and `velAmp` are summable over the modes. The amplitudes are those of `H`, `H`,
`G`, `G` and `v`. -/
def IsGoodPoint (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (σ : ℝ) (y : Space) : Prop :=
  Summable (fun ι => secondDerivAmp H ι σ y ^ 2) ∧ Summable (fun ι => vortGradAmp H ι σ y ^ 2) ∧
    Summable (fun ι => gradAmp G ι σ y ^ 2) ∧ Summable (fun ι => vortAmp G ι σ y ^ 2) ∧
    Summable (fun ι => velAmp v ι σ y ^ 2)

/-- `c p q ≤ A p² + B q²` if `A, B ≥ 0` and `c² ≤ 4 A B`. -/
theorem absorb_le {c A B p q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : c ^ 2 ≤ 4 * A * B) :
    c * p * q ≤ A * p ^ 2 + B * q ^ 2 := by
  rcases hA.eq_or_lt with h | h
  · subst h
    have hc0 : c = 0 := by nlinarith [sq_nonneg c]
    subst hc0
    nlinarith [sq_nonneg q]
  · nlinarith [sq_nonneg (2 * A * p - c * q), mul_nonneg (sub_nonneg.2 hc) (sq_nonneg q), mul_pos h h]

theorem ind_nonneg (p : Prop) : 0 ≤ ModeWeights.ind p := by
  unfold ModeWeights.ind
  split_ifs <;> norm_num

open Classical in
theorem abs_inward_le (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (B : ℤ × ℤ → Space → ℝ) (ι : ℤ × ℤ) (y : Space) :
    |PieceWeights.inward h T B ι y| ≤ ∑ α ∈ h.harmonics, |B α y| := by
  have hb : ∀ κ : ℤ × ℤ, |PieceWeights.backSum h T B κ y| ≤ ∑ α ∈ h.harmonics, |B α y| := by
    intro κ
    unfold PieceWeights.backSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    split_ifs <;> simp
  unfold PieceWeights.inward
  split_ifs
  · exact hb ι
  · exact hb (-ι)
  · simpa using Finset.sum_nonneg fun α _ => abs_nonneg (B α y)

open Classical in
theorem abs_outward_le (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (B : ℤ × ℤ → Space → ℝ) (ι : ℤ × ℤ) (y : Space) :
    |PieceWeights.outward h T B ι y| ≤ 2 * ∑ α ∈ h.harmonics, |B α y| := by
  have hf : ∀ κ : ℤ × ℤ, |PieceWeights.fwdSum h T B κ y| ≤ ∑ α ∈ h.harmonics, |B α y| := by
    intro κ
    unfold PieceWeights.fwdSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    split_ifs <;> simp
  have h0 : 0 ≤ ∑ α ∈ h.harmonics, |B α y| := Finset.sum_nonneg fun α _ => abs_nonneg (B α y)
  unfold PieceWeights.outward
  refine (abs_add_le _ _).trans ?_
  have e1 : |(if ι ∈ T then 0 else PieceWeights.fwdSum h T B ι y)| ≤ ∑ α ∈ h.harmonics, |B α y| := by
    split_ifs
    · simpa using h0
    · exact hf ι
  have e2 : |(if -ι ∈ T then 0 else PieceWeights.fwdSum h T B (-ι) y)| ≤ ∑ α ∈ h.harmonics, |B α y| := by
    split_ifs
    · simpa using h0
    · exact hf (-ι)
  linarith

open Classical in
theorem edge_term_le {a b c' d : Prop} {x Bv pi q1 q2 c A Bc : ℝ} (hX : 0 ≤ x) (hXB : x ≤ Bv)
    (hA : 0 ≤ A) (hB : 0 ≤ Bc) (hc : c ^ 2 ≤ 4 * A * Bc) :
    c * pi * (if a then (if b then 0 else x * q1) else if c' then (if d then 0 else x * q2) else 0)
      ≤ ModeWeights.ind (a ∨ c') * A * (if a then (if b then 0 else Bv) else if c' then (if d then 0 else Bv) else 0)
          * pi ^ 2 + Bc * ((if a ∧ ¬ b then x * q1 ^ 2 else 0) + (if ¬ a ∧ c' ∧ ¬ d then x * q2 ^ 2 else 0)) := by
  have hA2 : 0 ≤ A * pi ^ 2 := mul_nonneg hA (sq_nonneg _)
  unfold ModeWeights.ind
  by_cases ha : a
  · by_cases hb : b
    · simp [ha, hb]
    · have k := absorb_le (p := pi) (q := q1) hA hB hc
      simp only [ha, hb, ite_true, ite_false, true_or, not_false_eq_true, and_self, not_true_eq_false,
        false_and, add_zero, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left k hX, mul_le_mul_of_nonneg_right hXB hA2]
  · by_cases hc' : c'
    · by_cases hd : d
      · simp [ha, hc', hd]
      · have k := absorb_le (p := pi) (q := q2) hA hB hc
        simp only [ha, hc', hd, ite_true, ite_false, or_true, not_false_eq_true, and_self, false_and, zero_add,
          one_mul]
        nlinarith [mul_le_mul_of_nonneg_left k hX, mul_le_mul_of_nonneg_right hXB hA2]
    · simp [ha, hc']

open Classical in
theorem edgeSum_eq (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (X q : ℤ × ℤ → ℝ) (ι : ℤ × ℤ) :
    edgeSum h T X q ι = ∑ α ∈ h.harmonics, (if ι ∈ T then (if ι - α ∈ T then 0 else X α * q (ι - α))
      else if -ι ∈ T then (if -ι - α ∈ T then 0 else X α * q (ι + α)) else 0) := by
  unfold edgeSum
  split_ifs <;> simp

open Classical in
theorem inward_eq (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (B : ℤ × ℤ → Space → ℝ) (ι : ℤ × ℤ) (y : Space) :
    PieceWeights.inward h T B ι y = ∑ α ∈ h.harmonics, (if ι ∈ T then (if ι - α ∈ T then 0 else B α y)
      else if -ι ∈ T then (if -ι - α ∈ T then 0 else B α y) else 0) := by
  unfold PieceWeights.inward PieceWeights.backSum
  split_ifs <;> simp

open Classical in
/-- The substitution step of the edge inequality: the sum over `ι` and `α` of the edge terms
`Bc X_α q(ι - α)²` is at most `Σ_ι Bc outward(ι) q(ι)²`. The term is taken for a mode `ι` in `T` and
a harmonic `α` with `ι - α` outside `T`, the mirrored term `Bc X_α q(ι + α)²` for `ι` outside `T`
with `-ι` in `T` and `-ι - α` outside `T`, and the sum over `ι` is summable. Here `0 ≤ X_α ≤ B_α(y)`
on the harmonics, `Σ q²` is finite, `Bc ≥ 0`, and `outward` is `PieceWeights.outward h T B`. -/
theorem reindex_le (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (X : ℤ × ℤ → ℝ) (B : ℤ × ℤ → Space → ℝ) (y : Space)
    (hX0 : ∀ α ∈ h.harmonics, 0 ≤ X α) (hXB : ∀ α ∈ h.harmonics, X α ≤ B α y)
    (q : ℤ × ℤ → ℝ) (hq : Summable fun ι => q ι ^ 2) {Bc : ℝ} (hB : 0 ≤ Bc) :
    (Summable fun ι => ∑ α ∈ h.harmonics, Bc * ((if ι ∈ T ∧ ¬ ι - α ∈ T then X α * q (ι - α) ^ 2 else 0)
        + (if ¬ ι ∈ T ∧ -ι ∈ T ∧ ¬ -ι - α ∈ T then X α * q (ι + α) ^ 2 else 0))) ∧
    ∑' ι, ∑ α ∈ h.harmonics, Bc * ((if ι ∈ T ∧ ¬ ι - α ∈ T then X α * q (ι - α) ^ 2 else 0)
        + (if ¬ ι ∈ T ∧ -ι ∈ T ∧ ¬ -ι - α ∈ T then X α * q (ι + α) ^ 2 else 0))
      ≤ ∑' ι, Bc * PieceWeights.outward h T B ι y * q ι ^ 2 := by
  have hq1 := summable_sq_comp_sub_right hq
  have hq2 := summable_sq_comp_add_right hq
  have hB0 : ∀ α ∈ h.harmonics, 0 ≤ B α y := fun α hα => (hX0 α hα).trans (hXB α hα)
  have sg1 : ∀ α ∈ h.harmonics, Summable fun ι => (if ι ∈ T ∧ ¬ ι - α ∈ T then X α * q (ι - α) ^ 2 else 0) :=
    fun α hα => Summable.of_nonneg_of_le (fun _ => ite_zero_nonneg_of_nonneg (mul_nonneg (hX0 α hα) (sq_nonneg _)))
      (fun _ => ite_zero_le_self_of_nonneg (mul_nonneg (hX0 α hα) (sq_nonneg _))) ((hq1 α).mul_left (X α))
  have sg2 : ∀ α ∈ h.harmonics, Summable fun ι =>
      (if ¬ ι ∈ T ∧ -ι ∈ T ∧ ¬ -ι - α ∈ T then X α * q (ι + α) ^ 2 else 0) :=
    fun α hα => Summable.of_nonneg_of_le (fun _ => ite_zero_nonneg_of_nonneg (mul_nonneg (hX0 α hα) (sq_nonneg _)))
      (fun _ => ite_zero_le_self_of_nonneg (mul_nonneg (hX0 α hα) (sq_nonneg _))) ((hq2 α).mul_left (X α))
  have sA : ∀ α ∈ h.harmonics, Summable fun ι => Bc * ((if ι ∈ T ∧ ¬ ι - α ∈ T then X α * q (ι - α) ^ 2 else 0)
      + (if ¬ ι ∈ T ∧ -ι ∈ T ∧ ¬ -ι - α ∈ T then X α * q (ι + α) ^ 2 else 0)) :=
    fun α hα => ((sg1 α hα).add (sg2 α hα)).mul_left Bc
  refine ⟨summable_sum sA, ?_⟩
  have sa1 : ∀ α ∈ h.harmonics, Summable fun κ => (if ¬ κ ∈ T then (if κ + α ∈ T then B α y else 0) else 0)
      * q κ ^ 2 := fun α _ => summable_mul_sq_of_abs_le (K := |B α y|) (fun κ => by split_ifs <;> simp) hq
  have sa2 : ∀ α ∈ h.harmonics, Summable fun κ => (if ¬ -κ ∈ T then (if -κ + α ∈ T then B α y else 0) else 0)
      * q κ ^ 2 := fun α _ => summable_mul_sq_of_abs_le (K := |B α y|) (fun κ => by split_ifs <;> simp) hq
  have r1 : ∀ α ∈ h.harmonics, ∑' ι, (if ι ∈ T ∧ ¬ ι - α ∈ T then X α * q (ι - α) ^ 2 else 0)
      ≤ ∑' κ, (if ¬ κ ∈ T then (if κ + α ∈ T then B α y else 0) else 0) * q κ ^ 2 := by
    intro α hα
    have e := (Equiv.addRight α).tsum_eq (fun ι => if ι ∈ T ∧ ¬ ι - α ∈ T then X α * q (ι - α) ^ 2 else 0)
    simp only [Equiv.coe_addRight, add_sub_cancel_right] at e
    rw [← e]
    refine Summable.tsum_le_tsum (fun κ => ?_) ?_ (sa1 α hα)
    · have hXB' := hXB α hα
      have hq0 := sq_nonneg (q κ)
      by_cases h1 : κ ∈ T <;> by_cases h2 : κ + α ∈ T <;>
        simp only [h1, h2, not_true_eq_false, not_false_eq_true, and_true, and_false,
          ite_true, ite_false, zero_mul, le_refl];
        first | exact mul_le_mul_of_nonneg_right hXB' hq0
    · have := (Equiv.addRight α).summable_iff.2 (sg1 α hα)
      simpa only [Function.comp_def, Equiv.coe_addRight, add_sub_cancel_right] using this
  have r2 : ∀ α ∈ h.harmonics, ∑' ι, (if ¬ ι ∈ T ∧ -ι ∈ T ∧ ¬ -ι - α ∈ T then X α * q (ι + α) ^ 2 else 0)
      ≤ ∑' κ, (if ¬ -κ ∈ T then (if -κ + α ∈ T then B α y else 0) else 0) * q κ ^ 2 := by
    intro α hα
    have e := (Equiv.subRight α).tsum_eq
      (fun ι => if ¬ ι ∈ T ∧ -ι ∈ T ∧ ¬ -ι - α ∈ T then X α * q (ι + α) ^ 2 else 0)
    simp only [Equiv.subRight_apply, sub_add_cancel, neg_sub, sub_sub_cancel_left] at e
    rw [← e]
    refine Summable.tsum_le_tsum (fun κ => ?_) ?_ (sa2 α hα)
    · have hXB' := hXB α hα
      have hq0 := sq_nonneg (q κ)
      have hk : α - κ = -κ + α := by abel
      simp only [hk]
      by_cases h1 : κ - α ∈ T <;> by_cases h2 : -κ + α ∈ T <;> by_cases h3 : -κ ∈ T <;>
        simp only [h1, h2, h3, not_true_eq_false, not_false_eq_true, and_true, and_false,
          ite_true, ite_false, zero_mul, le_refl] <;>
        first | exact mul_le_mul_of_nonneg_right hXB' hq0 | exact mul_nonneg (hB0 α hα) hq0
    · have := (Equiv.subRight α).summable_iff.2 (sg2 α hα)
      simpa only [Function.comp_def, Equiv.subRight_apply, sub_add_cancel, neg_sub, sub_sub_cancel_left] using this
  have hout : ∀ κ, Bc * PieceWeights.outward h T B κ y * q κ ^ 2 = ∑ α ∈ h.harmonics, Bc *
      ((if ¬ κ ∈ T then (if κ + α ∈ T then B α y else 0) else 0) * q κ ^ 2
        + (if ¬ -κ ∈ T then (if -κ + α ∈ T then B α y else 0) else 0) * q κ ^ 2) := by
    intro κ
    unfold PieceWeights.outward PieceWeights.fwdSum
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    by_cases h1 : κ ∈ T <;> by_cases h2 : -κ ∈ T <;> simp [h1, h2] <;> ring
  rw [Summable.tsum_finsetSum sA]
  simp_rw [hout]
  rw [Summable.tsum_finsetSum fun α hα => ((sa1 α hα).add (sa2 α hα)).mul_left Bc]
  refine Finset.sum_le_sum fun α hα => ?_
  rw [(sg1 α hα).add (sg2 α hα) |>.tsum_mul_left, ((sa1 α hα).add (sa2 α hα)).tsum_mul_left,
    (sg1 α hα).tsum_add (sg2 α hα), (sa1 α hα).tsum_add (sa2 α hα)]
  exact mul_le_mul_of_nonneg_left (add_le_add (r1 α hα) (r2 α hα)) hB

open Classical in
/-- The edge sums of a piece `T` are absorbed by weighted sums of squares. For `0 ≤ X α ≤ B α y` on
the harmonics, square summable `p` and `q`, and `A, Bc ≥ 0` with `c² ≤ 4 A Bc`, the terms
`c p(ι) edgeSum(ι)` are summable and `Σ_ι c p(ι) edgeSum(ι) ≤ Σ_ι [ι in the piece] A inward(ι) p(ι)²
+ Σ_ι Bc outward(ι) q(ι)²`. The proof bounds each term by `edge_term_le`, which is the Young
inequality `absorb_le` for one harmonic, and then shifts the index in the sum of the `q` parts by
`reindex_le`. -/
theorem edge_le (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (X : ℤ × ℤ → ℝ) (B : ℤ × ℤ → Space → ℝ) (y : Space)
    (hX0 : ∀ α ∈ h.harmonics, 0 ≤ X α) (hXB : ∀ α ∈ h.harmonics, X α ≤ B α y)
    (p q : ℤ × ℤ → ℝ) (hp : Summable fun ι => p ι ^ 2) (hq : Summable fun ι => q ι ^ 2)
    {c A Bc : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ Bc) (hc : c ^ 2 ≤ 4 * A * Bc) :
    Summable (fun ι => c * p ι * edgeSum h T X q ι) ∧
      ∑' ι, c * p ι * edgeSum h T X q ι ≤
        ∑' ι, ModeWeights.ind (PieceWeights.inPiece T ι) * A * PieceWeights.inward h T B ι y * p ι ^ 2
          + ∑' ι, Bc * PieceWeights.outward h T B ι y * q ι ^ 2 := by
  have hq1 : ∀ α : ℤ × ℤ, Summable fun ι => q (ι - α) ^ 2 := fun α =>
    summable_sq_comp_sub_right hq α
  have hq2 : ∀ α : ℤ × ℤ, Summable fun ι => q (ι + α) ^ 2 := fun α =>
    summable_sq_comp_add_right hq α
  have sL : Summable fun ι => c * p ι * edgeSum h T X q ι := by
    refine Summable.of_norm_bounded
      (g := fun ι => ∑ α ∈ h.harmonics, |c| * X α * (p ι ^ 2 + q (ι - α) ^ 2 + q (ι + α) ^ 2))
      (summable_sum fun α _ => (((hp.add (hq1 α)).add (hq2 α)).mul_left (|c| * X α))) fun ι => ?_
    rw [Real.norm_eq_abs, edgeSum_eq, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα => abs_mul_ite_le_mul_add_sq (hX0 α hα))
  have sR1 : Summable fun ι => ModeWeights.ind (PieceWeights.inPiece T ι) * A * PieceWeights.inward h T B ι y
      * p ι ^ 2 := by
    refine summable_mul_sq_of_abs_le (K := A * ∑ α ∈ h.harmonics, |B α y|) (fun ι => ?_) hp
    rw [abs_mul, abs_mul, abs_of_nonneg (ind_nonneg _), abs_of_nonneg hA]
    have k1 := mul_le_mul_of_nonneg_left (abs_inward_le h T B ι y) hA
    have k2 := ModeWeights.ind_le_one (PieceWeights.inPiece T ι)
    have k3 := ind_nonneg (PieceWeights.inPiece T ι)
    have k4 : 0 ≤ A * |PieceWeights.inward h T B ι y| := mul_nonneg hA (abs_nonneg _)
    nlinarith
  obtain ⟨sG, hG⟩ := reindex_le h T X B y hX0 hXB q hq hB
  have hpt : ∀ ι, c * p ι * edgeSum h T X q ι ≤
      ModeWeights.ind (PieceWeights.inPiece T ι) * A * PieceWeights.inward h T B ι y * p ι ^ 2
        + ∑ α ∈ h.harmonics, Bc * ((if ι ∈ T ∧ ¬ ι - α ∈ T then X α * q (ι - α) ^ 2 else 0)
          + (if ¬ ι ∈ T ∧ -ι ∈ T ∧ ¬ -ι - α ∈ T then X α * q (ι + α) ^ 2 else 0)) := by
    intro ι
    rw [edgeSum_eq, inward_eq, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun α hα => edge_term_le (hX0 α hα) (hXB α hα) hA hB hc
  refine ⟨sL, ?_⟩
  calc ∑' ι, c * p ι * edgeSum h T X q ι
      ≤ ∑' ι, (ModeWeights.ind (PieceWeights.inPiece T ι) * A * PieceWeights.inward h T B ι y * p ι ^ 2
        + ∑ α ∈ h.harmonics, Bc * ((if ι ∈ T ∧ ¬ ι - α ∈ T then X α * q (ι - α) ^ 2 else 0)
          + (if ¬ ι ∈ T ∧ -ι ∈ T ∧ ¬ -ι - α ∈ T then X α * q (ι + α) ^ 2 else 0))) :=
        Summable.tsum_le_tsum hpt sL (sR1.add sG)
    _ ≤ _ := by
        rw [sR1.tsum_add sG]
        linarith

theorem summable_inward_term (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (B : ℤ × ℤ → Space → ℝ) (y : Space)
    (A : ℝ) (p : ℤ × ℤ → ℝ) (hp : Summable fun ι => p ι ^ 2) :
    Summable fun ι => ModeWeights.ind (PieceWeights.inPiece T ι) * A * PieceWeights.inward h T B ι y * p ι ^ 2 := by
  refine summable_mul_sq_of_abs_le (K := |A| * ∑ α ∈ h.harmonics, |B α y|) (fun ι => ?_) hp
  rw [abs_mul, abs_mul, abs_of_nonneg (ind_nonneg _)]
  have k1 := mul_le_mul_of_nonneg_left (abs_inward_le h T B ι y) (abs_nonneg A)
  have k2 := ModeWeights.ind_le_one (PieceWeights.inPiece T ι)
  have k3 := ind_nonneg (PieceWeights.inPiece T ι)
  have k4 : 0 ≤ |A| * |PieceWeights.inward h T B ι y| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith

theorem summable_outward_term (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (B : ℤ × ℤ → Space → ℝ) (y : Space)
    (Bc : ℝ) (q : ℤ × ℤ → ℝ) (hq : Summable fun ι => q ι ^ 2) :
    Summable fun ι => Bc * PieceWeights.outward h T B ι y * q ι ^ 2 := by
  refine summable_mul_sq_of_abs_le (K := |Bc| * (2 * ∑ α ∈ h.harmonics, |B α y|)) (fun ι => ?_) hq
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_outward_le h T B ι y) (abs_nonneg _)

theorem summable_ind_term (T : Set (ℤ × ℤ)) (p : ℤ × ℤ → ℝ) (hp : Summable fun ι => p ι ^ 2) :
    Summable fun ι => ModeWeights.ind (PieceWeights.inPiece T ι) * p ι ^ 2 :=
  summable_mul_sq_of_abs_le (K := 1) (fun ι => by rw [abs_of_nonneg (ind_nonneg _)]; exact ModeWeights.ind_le_one _) hp

theorem pieceNorm_sq (T : Set (ℤ × ℤ)) (g : ℤ × ℤ → ℝ) (_hg : Summable fun κ => g κ ^ 2) :
    pieceNorm T g ^ 2 = ∑' κ, ModeWeights.ind (PieceWeights.inPiece T κ) * g κ ^ 2 := by
  unfold pieceNorm
  exact Real.sq_sqrt (tsum_nonneg fun κ => mul_nonneg (ind_nonneg _) (sq_nonneg _))

theorem block_le (T : Set (ℤ × ℤ)) (p q : ℤ × ℤ → ℝ) (hp : Summable fun κ => p κ ^ 2)
    (hq : Summable fun κ => q κ ^ 2) {c A Bc : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ Bc) (hc : c ^ 2 ≤ 4 * A * Bc) :
    c * pieceNorm T p * pieceNorm T q ≤
      A * ∑' κ, ModeWeights.ind (PieceWeights.inPiece T κ) * p κ ^ 2
        + Bc * ∑' κ, ModeWeights.ind (PieceWeights.inPiece T κ) * q κ ^ 2 := by
  rw [← pieceNorm_sq T p hp, ← pieceNorm_sq T q hq]
  exact absorb_le hA hB hc

end Internal.PieceAbsorb

end Coercive

end Breakdown
