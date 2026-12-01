/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionVector
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsRestDefs
public import NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsTransport
import PDE.Analysis.Scalar.Sums

/-!
# The stretching term of the vorticity estimate: compression to a set of modes

The stretching term `(ω·∇)W` of the vorticity estimate is a convolution of the vorticity modes with
the harmonics of `∇W`. The main result is
`Breakdown.CoerciveWeak.Internal.PieceEpsStretch.stretch_compression_of`: up to edge sums, its
pairing with the vorticity modes of a piece is at most `wt(y)/2` times the supremum of the vorticity
of the model times their squared norm. It holds for a smooth perturbation at almost every `(σ, y)`
and assumes `ModeSquareSumHolds` and `SmoothPerturbationIsPerturbationHolds`.
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps` uses it.

## Motivation

One rest term of the vorticity estimate is the stretching term `(ω·∇)W`. Mode by mode it is
a convolution of the vorticity modes with the harmonics of the gradient of the model. This
module bounds its pairing with the vorticity modes of a piece by half the supremum of the
vorticity of the model, up to edge sums. It serves the vorticity estimate in the coercive
estimate of an extended certificate (question `unforced`), and the version for a model with
two derivatives uses it too.

## The idea

Let `x_ι` be vectors indexed by the modes and `f_ι = Σ_β A_β x_{ι-β}` a convolution with
finitely many matrices that come from a real field, `A_{-β} = conj A_β`. Let `T` be a set of
modes with `T ∩ (-T) = ∅`. The part `c_ι` of `f_ι` that uses only modes in the piece is the
compression to the piece of the multiplication by the symbol `Σ_β e^{i β·θ} A_β`. The part
that crosses the border of the piece is bounded by an edge sum. The quantity to bound is the
real part of `i` times the sum of the signed products `⟨x_ι, c_ι⟩`. The symmetric part of
the matrices gives a real quadratic form and contributes nothing. So only the antisymmetric
part of the symbol counts, and its norm bounds the sum. For the gradient of the model the
antisymmetric part is half the vorticity, whence the factor `1/2` and the supremum of
`|curl W|` over times and rotations.

## Main results

* **general lemma** `Breakdown.CoerciveWeak.Internal.PieceEpsStretch.compression_self_split`: in the
  setting above, if the antisymmetric part of the symbol has norm at most `S` for all angles
  and each `A_β` with `β ≠ 0` is bounded by `X β`, then there are vectors `c_ι` with
  `|f_ι - c_ι|` at most the edge sum of `X` and `|x|` on the piece, and
  `|Σ_ι Re(i sgn(ι) e ⟨x_ι, c_ι⟩)| ≤ e S` times the squared norm of `x` on the piece, for
  every `e ≥ 0`.
* **all** `Breakdown.CoerciveWeak.Internal.PieceEpsStretch.stretch_compression_of`: for
  admissible piece weights, a model with weak second derivative, a smooth perturbation and a
  vorticity piece with weight `wt`, for almost every `(σ, y)` there are `c_ι` such that the
  modes of `(ω·∇)W` differ from `c_ι` by at most the edge sum of the gradient amplitudes of
  the model and the vorticity amplitudes, and the signed sum of the pairings with `c_ι` is at
  most `wt(y)` times half the supremum of the vorticity times the squared norm of the
  vorticity modes of the piece.
* **definition** `Breakdown.CoerciveWeak.Internal.PieceEpsStretch.antiPart`: the
  antisymmetric part `(A_β - A_βᵀ)/2` of a family of matrices;
  `Breakdown.CoerciveWeak.Internal.PieceEpsStretch.symbolMat_anti` says that its symbol is
  the antisymmetric part of the symbol.
* **general lemma** `Breakdown.CoerciveWeak.Internal.PieceEpsStretch.anti_rows_bound`: the
  antisymmetric part of a real `3 × 3` matrix `r` maps `u` to a vector of squared norm at
  most a quarter of the squared norm of the axial vector of `r`, times `|u|²`.
* **general lemma** `Breakdown.CoerciveWeak.Internal.PieceEpsStretch.curl_components`: the squared
  norm of `curlVec L` written with the entries of `L` in a rotated basis.
* **definition** `Breakdown.CoerciveWeak.Internal.PieceEpsStretch.stretchCoeff`: the
  matrices of the convolution for the gradient of the model: the gradient of the mean field
  and the modes of the gradient.

## Relations

The module uses the compression of a symbol in
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionVector`, the rest fields of
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsRestDefs` and the expansions and
summability lemmas of `NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsTransport`. Its
results are used by `NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps` and by
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionParts`.

## What stays open

Nothing beyond the hypotheses. The first lemma is algebra and summation; the second is for
given admissible weights and a given model.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

/- `-T` for a set of modes: `Set.involutiveNeg` was a global instance of Mathlib and is scoped to `Pointwise` now. -/
attribute [local instance] Set.involutiveNeg

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace Internal.PieceEpsStretch

open Coercive Coercive.Internal.SmoothPieceEpsCore Coercive.Internal.SmoothPieceEpsCompression
  Coercive.Internal.PieceAbsorb Internal.ExtendedPieceEpsTransport

def symPart (A : ℤ × ℤ → Fin 3 → Fin 3 → ℂ) : ℤ × ℤ → Fin 3 → Fin 3 → ℂ :=
  fun β i j => (A β i j + A β j i) / 2

/-- The antisymmetric part `(A_β - A_βᵀ)/2` of a family `A` of matrices.
`Breakdown.CoerciveWeak.Internal.PieceEpsStretch.symbolMat_anti` says that its symbol is the
antisymmetric part of the symbol of `A`. -/
def antiPart (A : ℤ × ℤ → Fin 3 → Fin 3 → ℂ) : ℤ × ℤ → Fin 3 → Fin 3 → ℂ :=
  fun β i j => (A β i j - A β j i) / 2

theorem sym_add_anti (A : ℤ × ℤ → Fin 3 → Fin 3 → ℂ) (β : ℤ × ℤ) (i j : Fin 3) :
    A β i j = symPart A β i j + antiPart A β i j := by
  unfold symPart antiPart
  ring

theorem symPart_conj (A : ℤ × ℤ → Fin 3 → Fin 3 → ℂ) (hA : ∀ β i j, A (-β) i j = starRingEnd ℂ (A β i j))
    (β : ℤ × ℤ) (i j : Fin 3) : symPart A (-β) i j = starRingEnd ℂ (symPart A β j i) := by
  unfold symPart
  rw [hA, hA]
  simp only [map_div₀, map_add, map_ofNat]
  ring

theorem symbolMat_anti (H : Finset (ℤ × ℤ)) (A : ℤ × ℤ → Fin 3 → Fin 3 → ℂ) (τ φ : ℝ) (i j : Fin 3) :
    symbolMat H (antiPart A) τ φ i j = (symbolMat H A τ φ i j - symbolMat H A τ φ j i) / 2 := by
  unfold symbolMat antiPart
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun β _ => ?_
  ring

theorem pairPiece_split (T : Set (ℤ × ℤ)) (A B K : ℤ × ℤ → Fin 3 → Fin 3 → ℂ)
    (hABK : ∀ β i j, A β i j = B β i j + K β i j) (x g : ℤ × ℤ → Fin 3 → ℂ) (β ι : ℤ × ℤ) :
    pairPiece T A x g β ι = pairPiece T B x g β ι + pairPiece T K x g β ι := by
  classical
  unfold pairPiece
  split_ifs
  · have e : applyMat (A β) (g (ι - β)) = applyMat (B β) (g (ι - β)) + applyMat (K β) (g (ι - β)) := by
      funext i
      simp only [applyMat, Pi.add_apply, hABK, add_mul, Finset.sum_add_distrib]
    rw [e, cdot_add_right]
  · rw [add_zero]

theorem pairPiece_conj (T : Set (ℤ × ℤ)) (B : ℤ × ℤ → Fin 3 → Fin 3 → ℂ)
    (hB : ∀ β i j, B (-β) i j = starRingEnd ℂ (B β j i)) (x : ℤ × ℤ → Fin 3 → ℂ) (β ι : ℤ × ℤ) :
    starRingEnd ℂ (pairPiece T B x x β ι) = pairPiece T B x x (-β) (ι - β) := by
  classical
  have e : ι - β - -β = ι := by abel
  unfold pairPiece
  rw [e]
  by_cases h : ι ∈ T ∧ ι - β ∈ T
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
    simp only [cdot, applyMat, hB, map_sum, map_mul, Complex.conj_conj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩), map_zero]

theorem tsum_pair_im (H : Finset (ℤ × ℤ)) (hH : ∀ β ∈ H, -β ∈ H) (T : Set (ℤ × ℤ))
    (B : ℤ × ℤ → Fin 3 → Fin 3 → ℂ) (hB : ∀ β i j, B (-β) i j = starRingEnd ℂ (B β j i))
    (x : ℤ × ℤ → Fin 3 → ℂ) (hx : Summable (halfSq T x)) :
    (∑' ι, halfPairing H T B x x ι).im = 0 := by
  have hs : ∀ β, Summable (pairPiece T B x x β) := pairPiece_summable T B x x hx hx
  have e : ∑' ι, halfPairing H T B x x ι = ∑ β ∈ H, ∑' ι, pairPiece T B x x β ι := by
    simp_rw [halfPairing_eq]
    exact Summable.tsum_finsetSum fun β _ => hs β
  rw [← Complex.conj_eq_iff_im, e, map_sum]
  calc ∑ β ∈ H, starRingEnd ℂ (∑' ι, pairPiece T B x x β ι)
      = ∑ β ∈ H, ∑' ι, pairPiece T B x x (-β) ι := by
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Complex.conj_tsum]
        simp_rw [pairPiece_conj T B hB x β]
        exact (Equiv.subRight β).tsum_eq (pairPiece T B x x (-β))
    _ = ∑ β ∈ H, ∑' ι, pairPiece T B x x β ι :=
        (sum_eq_sum_neg_of_neg_mem H hH (fun β => ∑' ι, pairPiece T B x x β ι)).symm

/-- For a real `3 × 3` matrix `r` and a complex vector `u`, `|((r - rᵀ)/2) u|² ≤ (|a|²/4) |u|²`,
where `a` is the axial vector of `r`. Its components are `r 2 1 - r 1 2`, `r 0 2 - r 2 0` and
`r 1 0 - r 0 1`. -/
theorem anti_rows_bound (r : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℂ) :
    cnormSq (fun i => ∑ j, (((r i j - r j i) / 2 : ℝ) : ℂ) * u j)
      ≤ ((r 2 1 - r 1 2) ^ 2 + (r 0 2 - r 2 0) ^ 2 + (r 1 0 - r 0 1) ^ 2) / 4 * cnormSq u := by
  unfold cnormSq
  simp only [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, sub_self, zero_div, zero_mul,
    sub_zero, add_zero, zero_add]
  nlinarith [sq_nonneg ((r 2 1 - r 1 2) * (u 0).re + (r 0 2 - r 2 0) * (u 1).re + (r 1 0 - r 0 1) * (u 2).re),
    sq_nonneg ((r 2 1 - r 1 2) * (u 0).im + (r 0 2 - r 2 0) * (u 1).im + (r 1 0 - r 0 1) * (u 2).im)]

/-- For every angle `φ`, `‖curlVec L‖²` is the sum of the squares of `M 2 1 - M 1 2`,
`M 0 2 - M 2 0` and `M 1 0 - M 0 1`. Here `M i j = axialRot (-φ) (L (axialRot φ (unitVector j))) i`
are the entries of `L` in the basis rotated by `φ` about the axis. -/
theorem curl_components (φ : ℝ) (L : Space →L[ℝ] Space) :
    ‖curlVec L‖ ^ 2 = (axialRot (-φ) (L (axialRot φ (unitVector 1))) 2 - axialRot (-φ) (L (axialRot φ (unitVector 2))) 1) ^ 2
      + (axialRot (-φ) (L (axialRot φ (unitVector 2))) 0 - axialRot (-φ) (L (axialRot φ (unitVector 0))) 2) ^ 2
      + (axialRot (-φ) (L (axialRot φ (unitVector 0))) 1 - axialRot (-φ) (L (axialRot φ (unitVector 1))) 0) ^ 2 := by
  rw [← rot_norm (-φ) (curlVec L), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [← curlVec_conj φ L]
  simp [Fin.sum_univ_three, alternatingSymbol]
  ring

/-- A convolution `f ι = ∑ β, A β (x (ι - β))` over the harmonics splits on a set `T` of modes into
a compressed part `c ι` and a part bounded by an edge sum. If the symbol of `antiPart A` has norm at
most `S` at all angles and each `A β` and `A (-β)` with `β ≠ 0` is bounded by `X β`, there is `c`
with `|f ι - c ι| ≤ edgeSum h T X |x| ι` on the piece and
`|∑' ι, Re(i sgn(ι) e ⟨x ι, c ι⟩)| ≤ e S (pieceNorm T |x|)²` for every `e ≥ 0`. It assumes
`T ∩ (-T) = ∅`, harmonics closed under negation, `A (-β) = conj (A β)`, and that `|x|²` is summable
on the piece. -/
theorem compression_self_split (h : HarmonicBounds) (T : Set (ℤ × ℤ))
    (hT : ∀ ι ∈ T, -ι ∉ T) (hHneg : ∀ β ∈ h.harmonics, -β ∈ h.harmonics)
    (A : ℤ × ℤ → Fin 3 → Fin 3 → ℂ) (hA : ∀ β i j, A (-β) i j = starRingEnd ℂ (A β i j))
    (S : ℝ) (hS0 : 0 ≤ S)
    (hsym : ∀ τ φ u, cnormSq (applyMat (symbolMat h.harmonics (antiPart A) τ φ) u) ≤ S ^ 2 * cnormSq u)
    (x f : ℤ × ℤ → Fin 3 → ℂ)
    (hf : ∀ ι, f ι = ∑ β ∈ h.harmonics, applyMat (A β) (x (ι - β)))
    (X : ℤ × ℤ → ℝ)
    (hX : ∀ β ∈ h.harmonics, β ≠ 0 → ∀ u, Real.sqrt (cnormSq (applyMat (A β) u)) ≤ X β * Real.sqrt (cnormSq u))
    (hXneg : ∀ β ∈ h.harmonics, β ≠ 0 → ∀ u,
      Real.sqrt (cnormSq (applyMat (A (-β)) u)) ≤ X β * Real.sqrt (cnormSq u))
    (hx : Summable (fun ι => ModeWeights.ind (PieceWeights.inPiece T ι) * cnormSq (x ι)))
    (e : ℝ) (he : 0 ≤ e) :
    ∃ c : ℤ × ℤ → Fin 3 → ℂ,
      (∀ ι, PieceWeights.inPiece T ι →
        Real.sqrt (cnormSq (f ι - c ι)) ≤ edgeSum h T X (fun κ => Real.sqrt (cnormSq (x κ))) ι) ∧
      Summable (fun ι => (Complex.I * ((PieceWeights.sgn T ι * e : ℝ) : ℂ) * cdot (x ι) (c ι)).re) ∧
      |∑' ι, (Complex.I * ((PieceWeights.sgn T ι * e : ℝ) : ℂ) * cdot (x ι) (c ι)).re|
        ≤ e * S * pieceNorm T (fun κ => Real.sqrt (cnormSq (x κ))) ^ 2 := by
  classical
  have hnegT : ∀ ι, ι ∈ -T ↔ -ι ∈ T := fun ι => Set.mem_neg
  set H := h.harmonics
  let c : ℤ × ℤ → Fin 3 → ℂ := fun ι =>
    if ι ∈ T then halfPart H T A x ι else if -ι ∈ T then halfPart H (-T) A x ι else 0
  refine ⟨c, ?_, ?_⟩
  · intro ι hι
    by_cases h1 : ι ∈ T
    · have ec : f ι - c ι = ∑ β ∈ H, if ι - β ∈ T then 0 else applyMat (A β) (x (ι - β)) := by
        simp only [c, ite_eq_left h1, hf ι, halfPart, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        split_ifs <;> simp
      rw [ec]
      refine (sqrt_cnormSq_sum_le _ _).trans ?_
      unfold edgeSum
      rw [ite_eq_left h1]
      refine Finset.sum_le_sum fun β hβ => ?_
      split_ifs with h2
      · have : cnormSq (0 : Fin 3 → ℂ) = 0 := by simp [cnormSq]
        rw [this, Real.sqrt_zero]
      · have hb : β ≠ 0 := by
          rintro rfl
          exact h2 (by simpa using h1)
        exact hX β hβ hb _
    · have h2 : -ι ∈ T := hι.resolve_left h1
      have ec : f ι - c ι = ∑ β ∈ H, if ι - β ∈ -T then 0 else applyMat (A β) (x (ι - β)) := by
        simp only [c, ite_eq_right h1, ite_eq_left h2, hf ι, halfPart, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        split_ifs <;> simp
      rw [ec, sum_eq_sum_neg_of_neg_mem H hHneg]
      refine (sqrt_cnormSq_sum_le _ _).trans ?_
      unfold edgeSum
      rw [ite_eq_right h1, ite_eq_left h2]
      refine Finset.sum_le_sum fun β hβ => ?_
      have hm : ι - -β ∈ -T ↔ -ι - β ∈ T := by
        rw [hnegT]
        constructor <;> intro hh <;> convert hh using 1 <;> abel
      have hs : ι - -β = ι + β := by abel
      by_cases h3 : -ι - β ∈ T
      · rw [ite_eq_left (hm.2 h3), ite_eq_left h3]
        have : cnormSq (0 : Fin 3 → ℂ) = 0 := by simp [cnormSq]
        rw [this, Real.sqrt_zero]
      · rw [ite_eq_right (fun hh => h3 (hm.1 hh)), ite_eq_right h3, hs]
        have hb : β ≠ 0 := by
          rintro rfl
          exact h3 (by simpa using h2)
        exact hXneg β hβ hb _
  · have hxT : Summable (halfSq T x) := hx.of_nonneg_of_le (halfSq_nonneg T x)
      (halfSq_le T T (fun ι h => Or.inl h) x)
    have hxN : Summable (halfSq (-T) x) := hx.of_nonneg_of_le (halfSq_nonneg (-T) x)
      (halfSq_le T (-T) (fun ι h => Or.inr ((hnegT ι).1 h)) x)
    have hB := symPart_conj A hA
    have hsplit : ∀ (T' : Set (ℤ × ℤ)) ι, halfPairing H T' A x x ι
        = halfPairing H T' (symPart A) x x ι + halfPairing H T' (antiPart A) x x ι := by
      intro T' ι
      rw [halfPairing_eq, halfPairing_eq, halfPairing_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ => pairPiece_split T' A (symPart A) (antiPart A) (sym_add_anti A) x x β ι
    have symSum : ∀ T' : Set (ℤ × ℤ), Summable (halfSq T' x) → Summable (halfPairing H T' (symPart A) x x) := by
      intro T' hT'
      have ee : halfPairing H T' (symPart A) x x = fun ι => ∑ β ∈ H, pairPiece T' (symPart A) x x β ι :=
        funext (halfPairing_eq H T' (symPart A) x x)
      rw [ee]
      exact summable_sum fun β _ => pairPiece_summable T' (symPart A) x x hT' hT' β
    obtain ⟨sT, bT⟩ := symbol_pairing_bound H T (antiPart A) S hS0 hsym x x hxT hxT
    obtain ⟨sN, bN⟩ := symbol_pairing_bound H (-T) (antiPart A) S hS0 hsym x x hxN hxN
    have rT := tsum_pair_im H hHneg T (symPart A) hB x hxT
    have rN := tsum_pair_im H hHneg (-T) (symPart A) hB x hxN
    have aT : HasSum (halfPairing H T A x x)
        (∑' ι, halfPairing H T (symPart A) x x ι + ∑' ι, halfPairing H T (antiPart A) x x ι) := by
      have hh := ((symSum T hxT).hasSum).add sT.hasSum
      convert hh using 1
      funext ι
      exact hsplit T ι
    have aN : HasSum (halfPairing H (-T) A x x)
        (∑' ι, halfPairing H (-T) (symPart A) x x ι + ∑' ι, halfPairing H (-T) (antiPart A) x x ι) := by
      have hh := ((symSum (-T) hxN).hasSum).add sN.hasSum
      convert hh using 1
      funext ι
      exact hsplit (-T) ι
    have hterm : ∀ ι, (Complex.I * ((PieceWeights.sgn T ι * e : ℝ) : ℂ) * cdot (x ι) (c ι)).re
        = (Complex.I * (e : ℂ) * halfPairing H T A x x ι).re
          - (Complex.I * (e : ℂ) * halfPairing H (-T) A x x ι).re := by
      intro ι
      unfold halfPairing PieceWeights.sgn
      by_cases h1 : ι ∈ T
      · have h2 : ι ∉ -T := by rw [hnegT]; exact hT ι h1
        simp [c, h1, h2]
      · by_cases h2 : -ι ∈ T
        · have h3 : ι ∈ -T := by rw [hnegT]; exact h2
          simp [c, h1, h2, h3]
        · have h3 : ι ∉ -T := by rw [hnegT]; exact h2
          simp [c, h1, h2, h3]
    have HT := Complex.hasSum_re (aT.mul_left (Complex.I * (e : ℂ)))
    have HN := Complex.hasSum_re (aN.mul_left (Complex.I * (e : ℂ)))
    have Hall := HT.sub HN
    have e1 : (fun ι => (Complex.I * ((PieceWeights.sgn T ι * e : ℝ) : ℂ) * cdot (x ι) (c ι)).re)
        = fun ι => (Complex.I * (e : ℂ) * halfPairing H T A x x ι).re
          - (Complex.I * (e : ℂ) * halfPairing H (-T) A x x ι).re := funext hterm
    rw [e1]
    refine ⟨Hall.summable, ?_⟩
    rw [Hall.tsum_eq]
    have key : ∀ z : ℂ, (Complex.I * (e : ℂ) * z).re = -(e * z.im) := by
      intro z
      simp [Complex.mul_re, Complex.mul_im]
    rw [key, key, Complex.add_im, Complex.add_im, rT, rN, zero_add, zero_add]
    have pT : Real.sqrt (∑' ι, halfSq T x ι) * Real.sqrt (∑' ι, halfSq T x ι) = ∑' ι, halfSq T x ι :=
      Real.mul_self_sqrt (tsum_nonneg (halfSq_nonneg T x))
    have pN : Real.sqrt (∑' ι, halfSq (-T) x ι) * Real.sqrt (∑' ι, halfSq (-T) x ι) = ∑' ι, halfSq (-T) x ι :=
      Real.mul_self_sqrt (tsum_nonneg (halfSq_nonneg (-T) x))
    have px : pieceNorm T (fun κ => Real.sqrt (cnormSq (x κ))) ^ 2
        = ∑' ι, halfSq T x ι + ∑' ι, halfSq (-T) x ι := by
      unfold pieceNorm
      rw [Real.sq_sqrt (tsum_nonneg fun ι => mul_nonneg (ind_nonneg T ι) (sq_nonneg _)),
        ← hxT.tsum_add hxN]
      refine tsum_congr fun ι => ?_
      rw [Real.sq_sqrt (cnorm_nonneg _), ind_split T hT x ι]
    have iT := (Complex.abs_im_le_norm (∑' ι, halfPairing H T (antiPart A) x x ι)).trans bT
    have iN := (Complex.abs_im_le_norm (∑' ι, halfPairing H (-T) (antiPart A) x x ι)).trans bN
    rw [mul_assoc S, pT] at iT
    rw [mul_assoc S, pN] at iN
    rw [px]
    calc |-(e * (∑' ι, halfPairing H T (antiPart A) x x ι).im)
          - -(e * (∑' ι, halfPairing H (-T) (antiPart A) x x ι).im)|
        = e * |(∑' ι, halfPairing H (-T) (antiPart A) x x ι).im
            - (∑' ι, halfPairing H T (antiPart A) x x ι).im| := by
          rw [show ∀ a b : ℝ, -(e * a) - -(e * b) = e * (b - a) from fun a b => by ring, abs_mul,
            abs_of_nonneg he]
      _ ≤ e * (|(∑' ι, halfPairing H (-T) (antiPart A) x x ι).im|
            + |(∑' ι, halfPairing H T (antiPart A) x x ι).im|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) he
      _ ≤ e * (S * ∑' ι, halfSq (-T) x ι + S * ∑' ι, halfSq T x ι) :=
          mul_le_mul_of_nonneg_left (add_le_add iN iT) he
      _ = e * S * (∑' ι, halfSq T x ι + ∑' ι, halfSq (-T) x ι) := by ring

/-- The matrices of the convolution for the gradient of the model `W`. At the mode `0` it is the
gradient of the mean field `meanField W` at `y`, and at a mode `β ≠ 0` the mode
`modeGrad β (gradField W) σ y` of the gradient. -/
def stretchCoeff (W : ℝ → Space → Space) (σ : ℝ) (y : Space) : ℤ × ℤ → Fin 3 → Fin 3 → ℂ :=
  matMat (fun i j => ((fderiv ℝ (meanField W) y (unitVector j) i : ℝ) : ℂ)) (fun α => modeGrad α (gradField W) σ y)

section Bound

variable {C : Type} {nE nM : ℕ} {m : PieceWeights C nE nM} {P : ℝ} {h : HarmonicBounds} {w : Space → ℝ}
  {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {D : ℝ}
  {w₀ epsSup epsGradSup ratio : ℝ} {v : ℝ → Space → Space}

/-- The stretching term `(ω·∇)W`, paired with the vorticity modes of a piece, is bounded by half the
supremum of the vorticity. If `ModeSquareSumHolds` and `SmoothPerturbationIsPerturbationHolds` hold,
then for admissible piece weights, a model with weak second derivative and a smooth perturbation, at
almost every `(σ, y)` there are `c_ι` within the edge sum of the modes of `(ω·∇)W` whose signed
pairing with the vorticity modes of the piece is at most `(1/2) wt(y) vortSup W y` times their
squared norm. The proof writes the modes of `(ω·∇)W` as a convolution with the matrices
`stretchCoeff`, bounds the antisymmetric part of their symbol by half the vorticity, and applies
`compression_self_split`. -/
theorem stretch_compression_of (hPars : ModeSquareSumHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio) (hW : IsWeakSecondDerivState W HW D)
    (hv : IsSmoothPerturbation P v) (β : Fin nE) :
    ∀ᵐ z ∂slabMeasure,
      ∃ c : ℤ × ℤ → Fin 3 → ℂ,
        (∀ ι, PieceWeights.inPiece (m.epsP β).modes ι →
          Real.sqrt (cnormSq (modeVel ι (stretchRest W v) z.1 z.2 - c ι))
            ≤ edgeSum h (m.epsP β).modes (fun α => gradAmp (gradField W) α z.1 z.2)
              (fun κ => vortAmp (gradField v) κ z.1 z.2) ι) ∧
        Summable (fun ι => (Complex.I * ((PieceWeights.sgn (m.epsP β).modes ι * (m.epsP β).wt z.2 : ℝ) : ℂ)
          * cdot (vortMode v ι z.1 z.2) (c ι)).re) ∧
        |∑' ι, (Complex.I * ((PieceWeights.sgn (m.epsP β).modes ι * (m.epsP β).wt z.2 : ℝ) : ℂ)
          * cdot (vortMode v ι z.1 z.2) (c ι)).re| ≤ (m.epsP β).wt z.2 * ((1 / 2) * vortSup W z.2)
            * pieceNorm (m.epsP β).modes (fun κ => vortAmp (gradField v) κ z.1 z.2) ^ 2 := by
  -- Setup: `‖fderiv ℝ (W s) x‖ ≤ D`, `h.harmonics` contains `0` and is closed under negation, and
  -- `W` is the sum of the real parts of its modes there.
  have hv1 : ContDiff ℝ 1 (fun z : ℝ × Space => v z.1 z.2) := contDiff_infty.mp hv.smooth 1
  have hv2 : ContDiff ℝ 2 (fun z : ℝ × Space => v z.1 z.2) := contDiff_infty.mp hv.smooth 2
  have hWs := hW.smooth
  have hWp := hW.periodic
  have hD0 : 0 ≤ D := by
    have h0 := (hW.decay 0 0).1
    rw [norm_zero, add_zero, div_one] at h0
    exact le_trans (norm_nonneg _) h0
  have hB : ∀ s x, ‖fderiv ℝ (W s) x‖ ≤ D := fun s x =>
    (hW.decay s x).2.1.trans (div_le_self hD0 (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))))
  have h0 : (0 : ℤ × ℤ) ∈ h.harmonics := hm.harmonics_zero
  have hs : ∀ α ∈ h.harmonics.erase 0, -α ∈ h.harmonics.erase 0 := fun α hα =>
    Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.ne_of_mem_erase hα),
      hm.harmonics_neg α (Finset.mem_of_mem_erase hα)⟩
  have hh : ∀ σ y i, W σ y i = (modeVel (0, 0) W σ y i).re + ∑ α ∈ h.harmonics.erase 0, (modeVel α W σ y i).re := by
    intro σ y i
    rw [hm.harmonics_span σ y i]
    exact (Finset.add_sum_erase h.harmonics (fun α => (modeVel α W σ y i).re) h0).symm
  have hp0 : ∀ τ φ, torusPhase 0 τ φ = 1 := fun τ φ => by simp [torusPhase]
  -- Fix a point `z` of the slab where the squares of the vorticity amplitudes of `v` are summable
  -- (`summable_ae_weak`).
  filter_upwards [summable_ae_weak hPars hSP hm hv] with z hsum
  obtain ⟨s1, _, _⟩ := hsum
  have hE := fun τ φ i j => Internal.OnceExpansion.gradW_expansion_once hWs hB hWp (h.harmonics.erase 0) hs hh
    z.1 τ φ z.2 i j
  have hvc : Continuous (fun z : ℝ × Space => vortField v z.1 z.2) := vortField_continuous hv2
  -- Mode `ι` of `stretchRest W v` is the sum over `b ∈ h.harmonics` of `stretchCoeff W z.1 z.2 b`
  -- applied to `vortMode v (ι - b) z.1 z.2` (`hf`).
  have hf0 : ∀ ι, modeVel ι (stretchRest W v) z.1 z.2 = fun i => ∑ j : Fin 3,
      ((((fderiv ℝ (meanField W) z.2 (unitVector j) i : ℝ)) : ℂ) * vortMode v ι z.1 z.2 j
        + ∑ α ∈ h.harmonics.erase 0, modeGrad α (gradField W) z.1 z.2 (i, j) * vortMode v (ι - α) z.1 z.2 j) := by
    intro ι
    funext i
    simp only [vortMode_eq_modeVel hv1]
    exact Coercive.Internal.MuSmooth.mode_product (h.harmonics.erase 0) W (vortField v) hvc z.1 z.2
      (fun i j => fderiv ℝ (meanField W) z.2 (unitVector j) i)
      (fun α => modeGrad α (gradField W) z.1 z.2) hE ι i
  have hf : ∀ ι, modeVel ι (stretchRest W v) z.1 z.2
      = ∑ b ∈ h.harmonics, applyMat (stretchCoeff W z.1 z.2 b) (vortMode v (ι - b) z.1 z.2) := by
    intro ι
    rw [hf0 ι]
    funext i
    rw [Finset.sum_apply, ← Finset.add_sum_erase h.harmonics _ h0]
    unfold applyMat stretchCoeff
    simp only [matMat, ↓reduceIte, sub_zero, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α hα => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hα)]
  -- The matrix `stretchCoeff W z.1 z.2 (-b)` is the entrywise complex conjugate of
  -- `stretchCoeff W z.1 z.2 b`.
  have hselfAdj : ∀ b i j, stretchCoeff W z.1 z.2 (-b) i j = starRingEnd ℂ (stretchCoeff W z.1 z.2 b i j) := by
    intro b i j
    unfold stretchCoeff matMat
    by_cases hb : b = 0
    · subst hb
      simp [Complex.conj_ofReal]
    · rw [ite_eq_right (neg_ne_zero.mpr hb), ite_eq_right hb]
      exact Coercive.Internal.MuSmooth.modeGrad_neg b (gradField W) z.1 z.2 (i, j)
  -- Here `vortSup W z.2` bounds the curl of `W` at all times and angles, so half of it bounds the
  -- antisymmetric part of the symbol (`hsym`).
  have hbdd : BddAbove (Set.range fun p : ℝ × ℝ => ‖curlVec (fderiv ℝ (W p.1) (axialRot p.2 z.2))‖) :=
    ⟨h.supVort z.2, by rintro _ ⟨p, rfl⟩; exact hm.supVort_ge p.1 p.2 z.2⟩
  have hle : ∀ τ φ : ℝ, ‖curlVec (fderiv ℝ (W (z.1 + τ)) (axialRot φ z.2))‖ ≤ vortSup W z.2 :=
    fun τ φ => le_ciSup hbdd (z.1 + τ, φ)
  have hS0 : 0 ≤ vortSup W z.2 := (norm_nonneg _).trans (hle 0 0)
  have hsym : ∀ τ φ (u : Fin 3 → ℂ), cnormSq (applyMat (symbolMat h.harmonics (antiPart (stretchCoeff W z.1 z.2)) τ φ) u)
      ≤ ((1 / 2) * vortSup W z.2) ^ 2 * cnormSq u := by
    intro τ φ u
    -- The symbol of `stretchCoeff` at `τ`, `φ` is the gradient of `W (z.1 + τ)` at
    -- `axialRot φ z.2`, written in the rotated frame (`hM`, from `hE`).
    have hM : ∀ i j, symbolMat h.harmonics (stretchCoeff W z.1 z.2) τ φ i j
        = ((axialRot (-φ) (fderiv ℝ (W (z.1 + τ)) (axialRot φ z.2) (axialRot φ (unitVector j))) i : ℝ) : ℂ) := by
      intro i j
      rw [hE τ φ i j]
      unfold symbolMat stretchCoeff
      rw [← Finset.add_sum_erase h.harmonics _ h0]
      simp only [matMat, ↓reduceIte, hp0, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hα)]
      rfl
    have happ : applyMat (symbolMat h.harmonics (antiPart (stretchCoeff W z.1 z.2)) τ φ) u
        = fun i => ∑ j, ((((axialRot (-φ) (fderiv ℝ (W (z.1 + τ)) (axialRot φ z.2) (axialRot φ (unitVector j))) i
          - axialRot (-φ) (fderiv ℝ (W (z.1 + τ)) (axialRot φ z.2) (axialRot φ (unitVector i))) j) / 2 : ℝ)) : ℂ)
            * u j := by
      funext i
      unfold applyMat
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [symbolMat_anti, hM, hM]
      push_cast
      ring
    rw [happ]
    refine (anti_rows_bound (fun i j => axialRot (-φ) (fderiv ℝ (W (z.1 + τ)) (axialRot φ z.2)
      (axialRot φ (unitVector j))) i) u).trans ?_
    have hc := curl_components φ (fderiv ℝ (W (z.1 + τ)) (axialRot φ z.2))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hle τ φ) 2
    rw [hc] at hsq
    have hu := cnorm_nonneg u
    calc _ ≤ vortSup W z.2 ^ 2 / 4 * cnormSq u := mul_le_mul_of_nonneg_right (by linarith) hu
      _ = ((1 / 2) * vortSup W z.2) ^ 2 * cnormSq u := by ring
  have hcneg : ∀ b, cnormSq (modeGrad (-b) (gradField W) z.1 z.2) = cnormSq (modeGrad b (gradField W) z.1 z.2) := by
    intro b
    unfold cnormSq
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [Coercive.Internal.MuSmooth.modeGrad_neg, Complex.norm_conj]
  -- For `b ≠ 0`, `stretchCoeff W z.1 z.2 b` and `stretchCoeff W z.1 z.2 (-b)` have norm at most
  -- `gradAmp (gradField W) b z.1 z.2` (`hX`, `hXneg`).
  have hX : ∀ b ∈ h.harmonics, b ≠ 0 → ∀ u, Real.sqrt (cnormSq (applyMat (stretchCoeff W z.1 z.2 b) u))
      ≤ gradAmp (gradField W) b z.1 z.2 * Real.sqrt (cnormSq u) := by
    intro b _ hb u
    have e : stretchCoeff W z.1 z.2 b = fun i j => modeGrad b (gradField W) z.1 z.2 (i, j) := by
      funext i j
      simp only [stretchCoeff, matMat, ite_eq_right hb]
    rw [e]
    exact mat_bound _ _
  have hXneg : ∀ b ∈ h.harmonics, b ≠ 0 → ∀ u, Real.sqrt (cnormSq (applyMat (stretchCoeff W z.1 z.2 (-b)) u))
      ≤ gradAmp (gradField W) b z.1 z.2 * Real.sqrt (cnormSq u) := by
    intro b _ hb u
    have e : stretchCoeff W z.1 z.2 (-b) = fun i j => modeGrad (-b) (gradField W) z.1 z.2 (i, j) := by
      funext i j
      simp only [stretchCoeff, matMat, ite_eq_right (neg_ne_zero.mpr hb)]
    rw [e]
    refine (mat_bound _ _).trans_eq ?_
    unfold gradAmp
    rw [hcneg]
  -- Then `compression_self_split`, with `(1 / 2) * vortSup W z.2` as bound and `(m.epsP β).wt z.2`
  -- as weight, gives `c'` and the three claims.
  obtain ⟨c', h1, h2, h3⟩ := compression_self_split h (m.epsP β).modes (piece_disjoint_weak hm hv β)
    hm.harmonics_neg (stretchCoeff W z.1 z.2) hselfAdj ((1 / 2) * vortSup W z.2) (by positivity) hsym
    (fun ι => vortMode v ι z.1 z.2) (fun ι => modeVel ι (stretchRest W v) z.1 z.2) hf
    (fun α => gradAmp (gradField W) α z.1 z.2) hX hXneg (ind_summable_weak _ _ s1) ((m.epsP β).wt z.2)
    (hm.eps_wt_nonneg β z.2)
  exact ⟨c', h1, h2, h3⟩

end Bound

end Internal.PieceEpsStretch

end CoerciveWeak

end Breakdown
