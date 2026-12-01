/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionProduct
public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsPointwiseProduct

/-!
# Compression bounds for a vector symbol and for a matrix symbol

The products of the curl estimate have two shapes: a field of matrices applied to a profile vector,
and a profile matrix applied to a field of vectors, such as `(∇W) ω`.
`Breakdown.Coercive.Internal.SmoothPieceEpsCompression.compression_vec` is the compression of a
product for the first shape, when the vector symbol `U` satisfies `|U(τ, φ)|² ≤ S²`.
`Breakdown.Coercive.Internal.SmoothPieceEpsCompression.compression_mat` is the same for the second
shape, and `NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionParts` applies both to the
products of the curl estimate.

## Motivation

The four products of the curl estimate have two shapes: a field of matrices applied to a
profile vector, such as `(∇ω) u_a`, and a profile matrix applied to a field of vectors, such
as `(∇W) ω`. This module specializes the abstract compression of a product to these two
shapes. It serves the coercive theorems (chains coercive and cell; question `unforced`).

## The idea

In the first shape the modes of the product are
`f_ι(i) = Σⱼ (g_ι(i, j) dⱼ + Σ_{α ≠ 0} g_{ι-α}(i, j) c_α(j))`, with the mean `d` and the
harmonics `c_α` of the profile vector. This is a product in mode space with the matrices
`vecMat`, whose symbol applied to `u` is `Σ_l U_l(τ, φ) u(i, l)` with
`U = d + Σ_{α ≠ 0} e^{i(2π α₁ τ + α₂ φ)} c_α`. So `|U(τ, φ)| ≤ S` bounds the symbol by `S`, and
`|c_α|` bounds the matrix of the harmonic `α`. In the second shape
`f_ι(i) = Σⱼ (D(i, j) g_ι(j) + Σ_{α ≠ 0} C_α(i, j) g_{ι-α}(j))`, the matrices are `matMat`, and
the symbol is the matrix `D + Σ_{α ≠ 0} e^{i(…)} C_α`. In both cases the abstract lemma gives
the compression with the edge sum of the amplitudes of the harmonics.

## Main results

* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.compression_vec`: for a
  symmetric set of harmonics that contains `0`, `T ∩ (-T) = ∅`, `|U(τ, φ)|² ≤ S²` for all
  `τ`, `φ`, `|c_{-β}| = |c_β|`, `f` of the first shape and `x`, `g` square summable over `±T`:
  for every `e ≥ 0` there are modes `c'_ι` with `|f_ι - c'_ι| ≤ edgeSum h T |c| |g| ι` on `±T`
  and `|Σ_ι Re(i sgn_T(ι) e x_ι · conj c'_ι)| ≤ e S ‖g‖_T ‖x‖_T`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.compression_mat`: the
  same for the second shape, when the matrix symbol satisfies `|M(τ, φ) u|² ≤ S² |u|²` and
  `|C_{-β}| = |C_β|`; the edge sum is that of `|C|` and `|g|`.
* **definition** `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.vecMat`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.matMat`: the matrices of the two
  shapes, with the mean at the harmonic `0`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.applyMat_vecMat`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.symbolMat_vecMat`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.vec_product_sum`: the action of
  `vecMat`, its symbol, and the first shape as a product in mode space.
* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.rows_bound`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.cnormSq_rows_le`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.norm_sum_mul_le`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.mat_bound`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.matSqMat_eq`: bounds of a matrix
  applied to a vector by the product of the two amplitudes.

The module has no further public declarations.

## Relations

The module uses `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.compression_of_product`.
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionParts`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsTransport`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsStretch` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps` apply the two lemmas to the products of
the curl estimate.

## What stays open

Nothing: the lemmas are proved as stated. The bound `S` of the symbol is a hypothesis.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothPieceEpsCompression

open Internal.SmoothPieceEpsCore

def vecMat (d : Fin 3 → ℂ) (c : ℤ × ℤ → Fin 3 → ℂ) (β : ℤ × ℤ) : Fin 3 → Fin 3 × Fin 3 → ℂ :=
  fun i kl => if i = kl.1 then (if β = 0 then d kl.2 else c β kl.2) else 0

theorem applyMat_vecMat (d : Fin 3 → ℂ) (c : ℤ × ℤ → Fin 3 → ℂ) (β : ℤ × ℤ) (u : Fin 3 × Fin 3 → ℂ)
    (i : Fin 3) :
    applyMat (vecMat d c β) u i = ∑ l : Fin 3, (if β = 0 then d l else c β l) * u (i, l) := by
  unfold applyMat vecMat
  rw [Fintype.sum_prod_type]
  simp

theorem norm_sum_mul_le (a b : Fin 3 → ℂ) :
    ‖∑ l, a l * b l‖ ≤ Real.sqrt (cnormSq a) * Real.sqrt (cnormSq b) := by
  unfold cnormSq
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem cnormSq_rows_le (a : Fin 3 → ℂ) (u : Fin 3 × Fin 3 → ℂ) :
    cnormSq (fun i : Fin 3 => ∑ l, a l * u (i, l)) ≤ cnormSq a * cnormSq u := by
  have hrow : ∀ i : Fin 3, ‖∑ l, a l * u (i, l)‖ ^ 2 ≤ cnormSq a * cnormSq (fun l => u (i, l)) := by
    intro i
    have h := norm_sum_mul_le a (fun l => u (i, l))
    have h0 : 0 ≤ ‖∑ l, a l * u (i, l)‖ := norm_nonneg _
    calc ‖∑ l, a l * u (i, l)‖ ^ 2 ≤ (Real.sqrt (cnormSq a) * Real.sqrt (cnormSq (fun l => u (i, l)))) ^ 2 :=
          pow_le_pow_left₀ h0 h 2
      _ = cnormSq a * cnormSq (fun l => u (i, l)) := by
          rw [mul_pow, Real.sq_sqrt (cnorm_nonneg _),
            Real.sq_sqrt (cnorm_nonneg _)]
  have hu : cnormSq u = ∑ i : Fin 3, cnormSq (fun l => u (i, l)) := by
    unfold cnormSq
    rw [Fintype.sum_prod_type]
  rw [hu, Finset.mul_sum]
  unfold cnormSq at hrow ⊢
  exact Finset.sum_le_sum fun i _ => hrow i

theorem symbolMat_vecMat (H : Finset (ℤ × ℤ)) (h0 : (0 : ℤ × ℤ) ∈ H) (d : Fin 3 → ℂ)
    (c : ℤ × ℤ → Fin 3 → ℂ) (τ φ : ℝ) (u : Fin 3 × Fin 3 → ℂ) :
    applyMat (symbolMat H (vecMat d c) τ φ) u
      = fun i => ∑ l : Fin 3, (d l + ∑ α ∈ H.erase 0, torusPhase α τ φ * c α l) * u (i, l) := by
  funext i
  unfold applyMat symbolMat vecMat
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ hk => ?_) |>.trans ?_
  · refine Finset.sum_eq_zero fun l _ => ?_
    simp [Ne.symm hk]
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp only [ite_true]
    congr 1
    rw [← Finset.add_sum_erase H _ h0]
    have hp : torusPhase 0 τ φ = 1 := by simp [torusPhase]
    rw [ite_eq_left rfl, hp, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hα)]

theorem vec_product_sum (H : Finset (ℤ × ℤ)) (h0 : (0 : ℤ × ℤ) ∈ H) (d : Fin 3 → ℂ)
    (c : ℤ × ℤ → Fin 3 → ℂ) (g : ℤ × ℤ → Fin 3 × Fin 3 → ℂ) (ι : ℤ × ℤ) :
    (fun i => ∑ j : Fin 3, (g ι (i, j) * d j + ∑ α ∈ H.erase 0, g (ι - α) (i, j) * c α j))
      = ∑ β ∈ H, applyMat (vecMat d c β) (g (ι - β)) := by
  funext i
  rw [Finset.sum_apply]
  simp only [applyMat_vecMat]
  rw [← Finset.add_sum_erase H _ h0]
  simp only [↓reduceIte, sub_zero, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α hα => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hα), mul_comm]

theorem rows_bound (a : Fin 3 → ℂ) (u : Fin 3 × Fin 3 → ℂ) :
    Real.sqrt (cnormSq (fun i : Fin 3 => ∑ l, a l * u (i, l))) ≤ Real.sqrt (cnormSq a) * Real.sqrt (cnormSq u) := by
  rw [← Real.sqrt_mul (cnorm_nonneg a)]
  exact Real.sqrt_le_sqrt (cnormSq_rows_le a u)

/-- A compression bound for a matrix field `g` applied to a profile vector with mean `d` and
harmonics `c_α`. Let `f_ι(i) = Σⱼ (g_ι(i, j) dⱼ + Σ_{α≠0} g_{ι-α}(i, j) c_α(j))` be the modes of the
product, with symmetric harmonics containing `0`, `T ∩ (-T) = ∅`,
`|d + Σ_{α≠0} torusPhase α τ φ c_α|² ≤ S²` for all `τ`, `φ`, `|c_{-β}| = |c_β|`, and `x`, `g` square
summable over `±T`. Then for every `e ≥ 0` there are `c'_ι` with
`|f_ι - c'_ι| ≤ edgeSum h T |c| |g| ι` on `±T` and
`|Σ_ι Re(i sgn_T(ι) e x_ι · conj c'_ι)| ≤ e S ‖g‖_T ‖x‖_T`. -/
theorem compression_vec (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (hT : ∀ ι ∈ T, -ι ∉ T)
    (hHneg : ∀ β ∈ h.harmonics, -β ∈ h.harmonics) (h0 : (0 : ℤ × ℤ) ∈ h.harmonics)
    (d : Fin 3 → ℂ) (c : ℤ × ℤ → Fin 3 → ℂ) (S : ℝ) (hS0 : 0 ≤ S)
    (hU : ∀ τ φ, cnormSq (fun l => d l + ∑ α ∈ h.harmonics.erase 0, torusPhase α τ φ * c α l) ≤ S ^ 2)
    (hcneg : ∀ β, cnormSq (c (-β)) = cnormSq (c β))
    (x f : ℤ × ℤ → Fin 3 → ℂ) (g : ℤ × ℤ → Fin 3 × Fin 3 → ℂ)
    (hf : ∀ ι, f ι = fun i => ∑ j : Fin 3,
      (g ι (i, j) * d j + ∑ α ∈ h.harmonics.erase 0, g (ι - α) (i, j) * c α j))
    (hx : Summable (fun ι => ModeWeights.ind (PieceWeights.inPiece T ι) * cnormSq (x ι)))
    (hg : Summable (fun ι => ModeWeights.ind (PieceWeights.inPiece T ι) * cnormSq (g ι)))
    (e : ℝ) (he : 0 ≤ e) :
    ∃ c' : ℤ × ℤ → Fin 3 → ℂ,
      (∀ ι, PieceWeights.inPiece T ι →
        Real.sqrt (cnormSq (f ι - c' ι))
          ≤ edgeSum h T (fun β => Real.sqrt (cnormSq (c β))) (fun κ => Real.sqrt (cnormSq (g κ))) ι) ∧
      Summable (fun ι => (Complex.I * ((PieceWeights.sgn T ι * e : ℝ) : ℂ) * cdot (x ι) (c' ι)).re) ∧
      |∑' ι, (Complex.I * ((PieceWeights.sgn T ι * e : ℝ) : ℂ) * cdot (x ι) (c' ι)).re|
        ≤ e * S * pieceNorm T (fun κ => Real.sqrt (cnormSq (g κ)))
          * pieceNorm T (fun κ => Real.sqrt (cnormSq (x κ))) := by
  have hrow : ∀ β, β ≠ 0 → ∀ u, applyMat (vecMat d c β) u = fun i => ∑ l, c β l * u (i, l) := by
    intro β hβ u
    funext i
    rw [applyMat_vecMat]
    simp only [ite_eq_right hβ]
  refine compression_of_product h T hT hHneg (vecMat d c) S hS0 ?_ x f g ?_ _ ?_ ?_ hx hg e he
  · intro τ φ u
    rw [symbolMat_vecMat _ h0]
    exact (cnormSq_rows_le _ u).trans
      (mul_le_mul_of_nonneg_right (hU τ φ) (cnorm_nonneg u))
  · intro ι
    rw [hf ι, vec_product_sum _ h0]
  · intro β _ hβ u
    rw [hrow β hβ u]
    exact rows_bound _ _
  · intro β _ hβ u
    have hβ' : -β ≠ 0 := neg_ne_zero.mpr hβ
    rw [hrow (-β) hβ' u, ← hcneg β]
    exact rows_bound _ _

def matMat (D : Fin 3 → Fin 3 → ℂ) (C : ℤ × ℤ → Fin 3 × Fin 3 → ℂ) (β : ℤ × ℤ) : Fin 3 → Fin 3 → ℂ :=
  fun i j => if β = 0 then D i j else C β (i, j)

theorem matSqMat_eq (C : Fin 3 × Fin 3 → ℂ) : matSqMat (fun i j => C (i, j)) = cnormSq C := by
  unfold matSqMat cnormSq
  rw [Fintype.sum_prod_type]

theorem mat_bound (C : Fin 3 × Fin 3 → ℂ) (u : Fin 3 → ℂ) :
    Real.sqrt (cnormSq (applyMat (fun i j => C (i, j)) u)) ≤ Real.sqrt (cnormSq C) * Real.sqrt (cnormSq u) := by
  rw [← Real.sqrt_mul (cnorm_nonneg C), ← matSqMat_eq]
  exact Real.sqrt_le_sqrt (cnormSq_applyMat_le _ _)

/-- A compression bound for a profile matrix with mean `D` and harmonics `C_α` applied to a vector
field `g`. Let `f_ι(i) = Σⱼ (D(i, j) g_ι(j) + Σ_{α≠0} C_α(i, j) g_{ι-α}(j))` be the modes of the
product, with symmetric harmonics containing `0`, `T ∩ (-T) = ∅`,
`|(D + Σ_{α≠0} torusPhase α τ φ C_α) u|² ≤ S² |u|²` for all `τ`, `φ`, `u`, `|C_{-β}| = |C_β|`, and
`x`, `g` square summable over `±T`. Then for every `e ≥ 0` there are `c'_ι` with
`|f_ι - c'_ι| ≤ edgeSum h T |C| |g| ι` on `±T` and
`|Σ_ι Re(i sgn_T(ι) e x_ι · conj c'_ι)| ≤ e S ‖g‖_T ‖x‖_T`. -/
theorem compression_mat (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (hT : ∀ ι ∈ T, -ι ∉ T)
    (hHneg : ∀ β ∈ h.harmonics, -β ∈ h.harmonics) (h0 : (0 : ℤ × ℤ) ∈ h.harmonics)
    (D : Fin 3 → Fin 3 → ℂ) (C : ℤ × ℤ → Fin 3 × Fin 3 → ℂ) (S : ℝ) (hS0 : 0 ≤ S)
    (hU : ∀ τ φ (u : Fin 3 → ℂ), cnormSq (fun i => ∑ j, (D i j + ∑ α ∈ h.harmonics.erase 0,
      torusPhase α τ φ * C α (i, j)) * u j) ≤ S ^ 2 * cnormSq u)
    (hcneg : ∀ β, cnormSq (C (-β)) = cnormSq (C β))
    (x f g : ℤ × ℤ → Fin 3 → ℂ)
    (hf : ∀ ι, f ι = fun i => ∑ j : Fin 3,
      (D i j * g ι j + ∑ α ∈ h.harmonics.erase 0, C α (i, j) * g (ι - α) j))
    (hx : Summable (fun ι => ModeWeights.ind (PieceWeights.inPiece T ι) * cnormSq (x ι)))
    (hg : Summable (fun ι => ModeWeights.ind (PieceWeights.inPiece T ι) * cnormSq (g ι)))
    (e : ℝ) (he : 0 ≤ e) :
    ∃ c' : ℤ × ℤ → Fin 3 → ℂ,
      (∀ ι, PieceWeights.inPiece T ι →
        Real.sqrt (cnormSq (f ι - c' ι))
          ≤ edgeSum h T (fun β => Real.sqrt (cnormSq (C β))) (fun κ => Real.sqrt (cnormSq (g κ))) ι) ∧
      Summable (fun ι => (Complex.I * ((PieceWeights.sgn T ι * e : ℝ) : ℂ) * cdot (x ι) (c' ι)).re) ∧
      |∑' ι, (Complex.I * ((PieceWeights.sgn T ι * e : ℝ) : ℂ) * cdot (x ι) (c' ι)).re|
        ≤ e * S * pieceNorm T (fun κ => Real.sqrt (cnormSq (g κ)))
          * pieceNorm T (fun κ => Real.sqrt (cnormSq (x κ))) := by
  have hp0 : ∀ τ φ, torusPhase 0 τ φ = 1 := fun τ φ => by simp [torusPhase]
  have hne : ∀ β, β ≠ 0 → matMat D C β = fun i j => C β (i, j) := by
    intro β hβ
    funext i j
    simp only [matMat, ite_eq_right hβ]
  refine compression_of_product h T hT hHneg (matMat D C) S hS0 ?_ x f g ?_ _ ?_ ?_ hx hg e he
  · intro τ φ u
    have e1 : applyMat (symbolMat h.harmonics (matMat D C) τ φ) u
        = fun i => ∑ j, (D i j + ∑ α ∈ h.harmonics.erase 0, torusPhase α τ φ * C α (i, j)) * u j := by
      funext i
      unfold applyMat symbolMat
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [← Finset.add_sum_erase h.harmonics _ h0]
      simp only [matMat, ↓reduceIte, hp0, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hα)]
    rw [e1]
    exact hU τ φ u
  · intro ι
    rw [hf ι]
    funext i
    rw [Finset.sum_apply, ← Finset.add_sum_erase h.harmonics _ h0]
    unfold applyMat
    simp only [matMat, ↓reduceIte, sub_zero, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α hα => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hα)]
  · intro β _ hβ u
    rw [hne β hβ]
    exact mat_bound _ _
  · intro β _ hβ u
    rw [hne (-β) (neg_ne_zero.mpr hβ), ← hcneg β]
    exact mat_bound _ _

end Internal.SmoothPieceEpsCompression

end Coercive

end Breakdown
