/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionSymbolDefs
import PDE.Analysis.Complex.Exponential
import PDE.Analysis.Scalar.Discrete

/-!
# A finite pairing with a trigonometric symbol is bounded by the supremum of the symbol

A matrix-valued trigonometric polynomial acts on finite sets of modes with norm at most its
supremum, which we prove by evaluation on a grid. The main result is
`Breakdown.Coercive.Internal.SmoothPieceEpsCompression.finite_symbol_pairing_bound`: if
`|M(τ, φ) u| ≤ S |u|` for all `τ`, `φ`, `u`, then `|Σ_{ι = β + κ} ⟨x_ι, A_β g_κ⟩| ≤ S √(Σ_F |x_ι|²)
√(Σ_K |g_κ|²)`. `NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionSymbol` uses it to pass
from finite sets of modes to series.

## Motivation

The compression bounds rest on one fact of harmonic analysis: multiplication by a
matrix-valued trigonometric polynomial is bounded on square summable sequences of modes by
the supremum of the polynomial. This module proves the fact for finite sets of modes, by
evaluation on a grid. It serves the coercive theorems (chains coercive and cell;
question `unforced`).

## The idea

Let `H` be a finite set of harmonics with matrices `A_β`, and let the symbol
`M(τ, φ) = Σ_{β ∈ H} e^{i(2π β₁ τ + β₂ φ)} A_β` satisfy `|M(τ, φ) u| ≤ S |u|` for all `τ`, `φ`,
`u`. For finite sets `F`, `K` of modes and vectors `x_ι`, `g_κ`, form the trigonometric
polynomials `X = Σ_{ι ∈ F} e_ι x_ι` and `G = Σ_{κ ∈ K} e_κ g_κ` and evaluate them at the
points `(a/N, 2π b/N)` of a grid, `0 ≤ a, b < N`. If `N` is larger than all differences of
the indices that occur, the sums of the phases over the grid vanish unless the index is zero
(a finite geometric sum). So the grid sum of `⟨X, M G⟩` is `N²` times the sum of
`⟨x_ι, A_β g_κ⟩` over `ι = β + κ`, and the grid sums of `|X|²` and `|G|²` are `N²` times
`Σ |x_ι|²` and `Σ |g_κ|²`. The inequality of Cauchy and Schwarz on the grid and the bound of
the symbol at each grid point give
`|Σ_{ι = β + κ} ⟨x_ι, A_β g_κ⟩| ≤ S √(Σ_F |x_ι|²) √(Σ_K |g_κ|²)`.

## Main results

No declaration is listed by name. The module is one argument in steps: the geometric sum of
the phases, the phases of the grid and their orthogonality, the pairing of two combinations
of phases on the grid, the action of the symbol on a combination, the choice of `N`, and at
the end the inequality displayed above for all finite `F`, `K`, `H` and every symbol bounded
by `S ≥ 0`. All of them are lemmas of algebra and analysis that do not mention the equations.

## Relations

The module imports the definitions of the symbol from
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionSymbolDefs`.
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionSymbol` cites the final
inequality to pass from finite sets of modes to series.

## What stays open

Nothing: the inequality is proved for all finite sets of modes and all symbols with the
stated bound.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothPieceEpsCompression

open Internal.SmoothPieceEpsCore

def gridPhase (N : ℕ) (k : ℤ × ℤ) (ab : ℕ × ℕ) : ℂ :=
  torusPhase k ((ab.1 : ℝ) / N) (2 * Real.pi * (ab.2 : ℝ) / N)

theorem gridPhase_eq (N : ℕ) (k : ℤ × ℤ) (ab : ℕ × ℕ) :
    gridPhase N k ab = Complex.exp (2 * Real.pi * Complex.I * k.1 * ab.1 / N)
      * Complex.exp (2 * Real.pi * Complex.I * k.2 * ab.2 / N) := by
  unfold gridPhase torusPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem gridPhase_add (N : ℕ) (k k' : ℤ × ℤ) (ab : ℕ × ℕ) :
    gridPhase N (k + k') ab = gridPhase N k ab * gridPhase N k' ab := by
  unfold gridPhase torusPhase
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  push_cast
  ring

theorem gridPhase_conj (N : ℕ) (k : ℤ × ℤ) (ab : ℕ × ℕ) :
    (starRingEnd ℂ) (gridPhase N k ab) = gridPhase N (-k) ab := by
  unfold gridPhase torusPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  push_cast
  ring

theorem gridPhase_sum (N : ℕ) (hN : 0 < N) (k : ℤ × ℤ) (h1 : |k.1| < N) (h2 : |k.2| < N) :
    ∑ ab ∈ Finset.range N ×ˢ Finset.range N, gridPhase N k ab = if k = 0 then ((N : ℂ) * N) else 0 := by
  rw [Finset.sum_product]
  simp only [gridPhase_eq, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_range_exp_two_pi_eq_ite k.2 N hN h2]
  simp only [Finset.sum_mul]
  rw [← Finset.sum_mul, sum_range_exp_two_pi_eq_ite k.1 N hN h1]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk]
    by_cases hk1 : k.1 = 0
    · have hk2 : k.2 ≠ 0 := fun h => hk (Prod.ext hk1 h)
      simp [hk1, hk2]
    · simp [hk1]

def dotq {q : Type} [Fintype q] (x z : q → ℂ) : ℂ := ∑ j, x j * (starRingEnd ℂ) (z j)

theorem dotq_self {q : Type} [Fintype q] (x : q → ℂ) : dotq x x = ((cnormSq x : ℝ) : ℂ) := by
  unfold dotq cnormSq
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem norm_dotq_le {q : Type} [Fintype q] (x z : q → ℂ) :
    ‖dotq x z‖ ≤ Real.sqrt (cnormSq x) * Real.sqrt (cnormSq z) := by
  unfold dotq cnormSq
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ j ∈ (Finset.univ : Finset q), ‖x j * (starRingEnd ℂ) (z j)‖ = ‖x j‖ * ‖z j‖ :=
    fun j _ => by rw [norm_mul, Complex.norm_conj]
  rw [Finset.sum_congr rfl h]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

def combG {σ q : Type} [Fintype q] (N : ℕ) (s : Finset σ) (p : σ → ℤ × ℤ) (v : σ → q → ℂ) (ab : ℕ × ℕ) :
    q → ℂ :=
  fun j => ∑ t ∈ s, gridPhase N (p t) ab * v t j

theorem dot_combG {σ σ' q : Type} [Fintype q] (N : ℕ) (s : Finset σ) (s' : Finset σ') (p : σ → ℤ × ℤ)
    (p' : σ' → ℤ × ℤ) (v : σ → q → ℂ) (v' : σ' → q → ℂ) (ab : ℕ × ℕ) :
    dotq (combG N s p v ab) (combG N s' p' v' ab)
      = ∑ t ∈ s, ∑ t' ∈ s', gridPhase N (p t - p' t') ab * dotq (v t) (v' t') := by
  unfold dotq combG
  simp only [map_sum, map_mul, gridPhase_conj, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg, gridPhase_add]
  ring

theorem grid_dot {σ σ' q : Type} [Fintype q] [DecidableEq (ℤ × ℤ)] (N : ℕ) (hN : 0 < N) (s : Finset σ)
    (s' : Finset σ') (p : σ → ℤ × ℤ) (p' : σ' → ℤ × ℤ) (v : σ → q → ℂ) (v' : σ' → q → ℂ)
    (hsmall : ∀ t ∈ s, ∀ t' ∈ s', |(p t - p' t').1| < N ∧ |(p t - p' t').2| < N) :
    ∑ ab ∈ Finset.range N ×ˢ Finset.range N, dotq (combG N s p v ab) (combG N s' p' v' ab)
      = (N : ℂ) * N * ∑ t ∈ s, ∑ t' ∈ s', if p t = p' t' then dotq (v t) (v' t') else 0 := by
  simp only [dot_combG]
  conv_lhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  conv_lhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' ht' => ?_
  rw [← Finset.sum_mul, gridPhase_sum N hN _ (hsmall t ht t' ht').1 (hsmall t ht t' ht').2]
  by_cases he : p t = p' t'
  · rw [ite_eq_left (sub_eq_zero.mpr he), ite_eq_left he]
  · rw [ite_eq_right (fun h => he (sub_eq_zero.mp h)), ite_eq_right he]
    ring

theorem symbol_apply_comb {q : Type} [Fintype q] (N : ℕ) (H : Finset (ℤ × ℤ)) (A : ℤ × ℤ → Fin 3 → q → ℂ)
    (K : Finset (ℤ × ℤ)) (g : ℤ × ℤ → q → ℂ) (ab : ℕ × ℕ) :
    applyMat (symbolMat H A ((ab.1 : ℝ) / N) (2 * Real.pi * (ab.2 : ℝ) / N)) (combG N K id g ab)
      = combG N (H ×ˢ K) (fun t => t.1 + t.2) (fun t => applyMat (A t.1) (g t.2)) ab := by
  funext i
  unfold applyMat symbolMat combG
  rw [Finset.sum_product]
  simp only [gridPhase_add, Finset.mul_sum, Finset.sum_mul, id]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold gridPhase
  ring

theorem grid_norm {p : Type} [Fintype p] (N : ℕ) (hN : 0 < N) (F : Finset (ℤ × ℤ)) (x : ℤ × ℤ → p → ℂ)
    (hsmall : ∀ ι ∈ F, ∀ ι' ∈ F, |(ι - ι').1| < N ∧ |(ι - ι').2| < N) :
    ∑ ab ∈ Finset.range N ×ˢ Finset.range N, cnormSq (combG N F id x ab)
      = (N : ℝ) * N * ∑ ι ∈ F, cnormSq (x ι) := by
  classical
  have h := grid_dot N hN F F id id x x hsmall
  simp only [id, Finset.sum_ite_eq, dotq_self] at h
  have h2 : ((∑ ab ∈ Finset.range N ×ˢ Finset.range N, cnormSq (combG N F id x ab) : ℝ) : ℂ)
      = (((N : ℝ) * N * ∑ ι ∈ F, cnormSq (x ι) : ℝ) : ℂ) := by
    have h' : (∑ i ∈ F, if i ∈ F then ((cnormSq (x i) : ℝ) : ℂ) else 0) = ∑ i ∈ F, ((cnormSq (x i) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i hi => ite_eq_left hi
    push_cast
    rw [h, h']
  exact_mod_cast h2

/-- A finite pairing with a trigonometric symbol is bounded by the supremum of the symbol. If
`M(τ, φ) = Σ_{β ∈ H} e^{i(2π β₁ τ + β₂ φ)} A_β` satisfies `|M(τ, φ) u| ≤ S |u|` for all arguments,
then `|Σ_{ι = β + κ} ⟨x_ι, A_β g_κ⟩| ≤ S √(Σ_F |x_ι|²) √(Σ_K |g_κ|²)` for finite sets `F`, `K` of
modes. The proof evaluates `X = Σ e_ι x_ι` and `G = Σ e_κ g_κ` on an `N × N` grid with `N` large: by
`grid_dot` and `grid_norm` its sums are `N²` times the sums over the modes, and the inequality of
Cauchy and Schwarz on the grid concludes. -/
theorem finite_symbol_pairing_bound {q : Type} [Fintype q] (H : Finset (ℤ × ℤ)) (A : ℤ × ℤ → Fin 3 → q → ℂ) (S : ℝ)
    (hS0 : 0 ≤ S) (hsym : ∀ τ φ u, cnormSq (applyMat (symbolMat H A τ φ) u) ≤ S ^ 2 * cnormSq u)
    (F K : Finset (ℤ × ℤ)) (x : ℤ × ℤ → Fin 3 → ℂ) (g : ℤ × ℤ → q → ℂ) :
    ‖∑ ι ∈ F, ∑ t ∈ H ×ˢ K, if ι = t.1 + t.2 then dotq (x ι) (applyMat (A t.1) (g t.2)) else 0‖
      ≤ S * Real.sqrt (∑ ι ∈ F, cnormSq (x ι)) * Real.sqrt (∑ κ ∈ K, cnormSq (g κ)) := by
  classical
  obtain ⟨N, hN, sm1, smF, smK⟩ := exists_pos_nat_forall_abs_sub_lt F H K
  set R := Finset.range N ×ˢ Finset.range N
  set X : ℕ × ℕ → Fin 3 → ℂ := fun ab => combG N F id x ab
  set G : ℕ × ℕ → q → ℂ := fun ab => combG N K id g ab
  set M : ℕ × ℕ → Fin 3 → q → ℂ := fun ab => symbolMat H A ((ab.1 : ℝ) / N) (2 * Real.pi * (ab.2 : ℝ) / N)
  have I1 : ∑ ab ∈ R, dotq (X ab) (applyMat (M ab) (G ab))
      = (N : ℂ) * N * ∑ ι ∈ F, ∑ t ∈ H ×ˢ K,
          if ι = t.1 + t.2 then dotq (x ι) (applyMat (A t.1) (g t.2)) else 0 := by
    simp only [X, G, M, symbol_apply_comb]
    exact grid_dot N hN F (H ×ˢ K) id (fun t => t.1 + t.2) x (fun t => applyMat (A t.1) (g t.2)) sm1
  have Ix := grid_norm N hN F x smF
  have Ig := grid_norm N hN K g smK
  have I2 : ‖∑ ab ∈ R, dotq (X ab) (applyMat (M ab) (G ab))‖
      ≤ S * (Real.sqrt (∑ ab ∈ R, cnormSq (X ab)) * Real.sqrt (∑ ab ∈ R, cnormSq (G ab))) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ ab ∈ R, ‖dotq (X ab) (applyMat (M ab) (G ab))‖
        ≤ S * (Real.sqrt (cnormSq (X ab)) * Real.sqrt (cnormSq (G ab))) := by
      intro ab _
      refine (norm_dotq_le _ _).trans ?_
      have hm : Real.sqrt (cnormSq (applyMat (M ab) (G ab))) ≤ S * Real.sqrt (cnormSq (G ab)) := by
        rw [← Real.sqrt_sq hS0, ← Real.sqrt_mul (sq_nonneg S)]
        exact Real.sqrt_le_sqrt (hsym _ _ _)
      nlinarith [Real.sqrt_nonneg (cnormSq (X ab)), Real.sqrt_nonneg (cnormSq (G ab)),
        mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg (cnormSq (X ab)))]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hS0
    have cs := Real.sum_mul_le_sqrt_mul_sqrt R (fun ab => Real.sqrt (cnormSq (X ab)))
      (fun ab => Real.sqrt (cnormSq (G ab)))
    simp only [Real.sq_sqrt (cnorm_nonneg _)] at cs
    exact cs
  rw [I1, Ix, Ig, norm_mul] at I2
  have hNN : (0 : ℝ) < N * N := by positivity
  have hnorm : ‖(N : ℂ) * N‖ = (N : ℝ) * N := by
    rw [norm_mul, Complex.norm_natCast]
  rw [hnorm, Real.sqrt_mul hNN.le, Real.sqrt_mul hNN.le] at I2
  have hs : Real.sqrt ((N : ℝ) * N) = N := Real.sqrt_mul_self (Nat.cast_nonneg N)
  rw [hs] at I2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have key : (N : ℝ) * N * ‖∑ ι ∈ F, ∑ t ∈ H ×ˢ K,
      if ι = t.1 + t.2 then dotq (x ι) (applyMat (A t.1) (g t.2)) else 0‖
      ≤ (N : ℝ) * N * (S * Real.sqrt (∑ ι ∈ F, cnormSq (x ι)) * Real.sqrt (∑ κ ∈ K, cnormSq (g κ))) := by
    calc _ ≤ S * (N * Real.sqrt (∑ ι ∈ F, cnormSq (x ι)) * (N * Real.sqrt (∑ κ ∈ K, cnormSq (g κ)))) := I2
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hNN

end Internal.SmoothPieceEpsCompression

end Coercive

end Breakdown
