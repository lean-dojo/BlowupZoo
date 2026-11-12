/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Core.Calculus.IteratedDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounds for Fréchet jets

`FiniteJetBound m f s C` says that the derivatives of orders `0, ..., m` of `f` are bounded by `C`
on `s`, stated with the ambient `iteratedFDeriv`; the closure theorems take `s` open. Compact sets
carry finite jet bounds for `C^m` functions. The bounds are closed under derivatives, sums and
bounded bilinear maps. The bilinear bound is the pointwise Leibniz bound
`ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_bounds`, with constant `‖B‖ 2ᵐ A C`.
These are the jet algebra estimates of Section 6.4 and the derivative bounds of Section 9.4.

## Main definitions

* `FiniteJetBound`: a bound on all derivatives up to order `m`.

## Main results

* `exists_finiteJetBound`, `compact_jet_bound`: finite jet bounds on compact sets.
* `FiniteJetBound.fderiv`, `FiniteJetBound.add`: closure under derivatives and sums.
* `norm_jet_comp_linear`: the jet of `f ∘ L` for a bounded linear map `L`.
* `norm_iteratedFDeriv_mul_le_on`, `norm_iteratedFDeriv_smul_le_on`: the Leibniz inequalities on
  an open set.
* `FiniteJetBound.bilinear`: the finite-order bound for bounded bilinear maps.
-/

public section

namespace NavierStokes.JetBounds

noncomputable section

open scoped BigOperators ContDiff

variable {D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A common bound for the derivatives of orders `0, ..., m` on `s`.
Smoothness is a separate hypothesis of the closure theorems. -/
@[expose] def FiniteJetBound (m : ℕ) (f : D → E) (s : Set D) (C : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ m → ∀ x ∈ s, ‖iteratedFDeriv ℝ n f x‖ ≤ C

/-- Ambient `C^m` regularity near a compact set bounds all derivatives through order `m`
by one positive constant. Neither a scalar parameter nor a proper ambient space is needed. -/
theorem exists_finiteJetBound {m : ℕ} {f : D → E} {K : Set D}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ m f x) :
    ∃ C > 0, FiniteJetBound m f K C := by
  have hb (j : Fin (m + 1)) : ∃ C : ℝ,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ j.val f x‖ ≤ C :=
    hK.exists_bound_of_continuousOn (fun x hx ↦
      ((hf x hx).continuousAt_iteratedFDeriv
        (by exact_mod_cast Nat.le_of_lt_succ j.isLt)).continuousWithinAt)
  choose B hB using hb
  refine ⟨1 + ∑ j, max (B j) 0, by positivity, fun j hj x hx ↦ ?_⟩
  let k : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hsum := Finset.single_le_sum (fun t _ ↦ le_max_right (B t) 0)
    (Finset.mem_univ k)
  exact (hB k x hx).trans ((le_max_left _ _).trans
    (hsum.trans (le_add_of_nonneg_left zero_le_one)))

/-- A finite jet bound can be enlarged. -/
theorem FiniteJetBound.mono {m : ℕ} {f : D → E} {s : Set D} {A B : ℝ}
    (hf : FiniteJetBound m f s A) (hAB : A ≤ B) : FiniteJetBound m f s B :=
  fun n hn x hx ↦ (hf n hn x hx).trans hAB

/-- A function smooth on an open set has its jets through order `m` bounded on a compact subset
by one constant `C ≥ 1`. -/
theorem compact_jet_bound {f : D → E} {U K : Set D}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hK : IsCompact K) (hKU : K ⊆ U)
    (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ FiniteJetBound m f K C := by
  obtain ⟨C, -, hC⟩ := exists_finiteJetBound hK fun y hy ↦
    (hf.contDiffAt (hU.mem_nhds (hKU hy))).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  exact ⟨max 1 C, le_max_left _ _, hC.mono (le_max_right _ _)⟩

/-- A finite jet bound on a nonempty set is nonnegative. -/
theorem FiniteJetBound.nonneg {m : ℕ} {f : D → E} {s : Set D} {C : ℝ}
    (hf : FiniteJetBound m f s C) {x : D} (hx : x ∈ s) : 0 ≤ C :=
  (norm_nonneg _).trans (hf 0 (Nat.zero_le _) x hx)

/-- A finite jet bound bounds the function itself. -/
theorem FiniteJetBound.norm_le {m : ℕ} {f : D → E} {s : Set D} {C : ℝ}
    (hf : FiniteJetBound m f s C) {x : D} (hx : x ∈ s) : ‖f x‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using hf 0 (Nat.zero_le _) x hx

/-- Taking a Fréchet derivative consumes one derivative of the bound. -/
theorem FiniteJetBound.fderiv {m : ℕ} {f : D → E} {s : Set D} {C : ℝ}
    (hf : FiniteJetBound (m + 1) f s C) :
    FiniteJetBound m (fderiv ℝ f) s C := by
  intro n hn x hx
  rw [norm_iteratedFDeriv_fderiv]
  exact hf (n + 1) (Nat.add_le_add_right hn 1) x hx

/-- Addition in a finite `C^m` bound, on an arbitrary open domain. -/
theorem FiniteJetBound.add {m : ℕ} {f g : D → E} {s : Set D} {A B : ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ m f s) (hg : ContDiffOn ℝ m g s)
    (hA : FiniteJetBound m f s A) (hB : FiniteJetBound m g s B) :
    FiniteJetBound m (fun x ↦ f x + g x) s (A + B) := by
  intro n hn x hx
  have hfn : ContDiffAt ℝ n f x :=
    (hf.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast hn)
  have hgn : ContDiffAt ℝ n g x :=
    (hg.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast hn)
  rw [fun_iteratedFDeriv_add_apply hfn hgn]
  exact (norm_add_le _ _).trans (add_le_add (hA n hn x hx) (hB n hn x hx))

/-- Precomposition with a bounded linear map `L` multiplies the norm of the `n`-th derivative by
at most `‖L‖ⁿ` on an open domain. -/
theorem norm_jet_comp_linear {f : F → G} {U : Set F}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (L : E →L[ℝ] F) {x : E} (hx : L x ∈ U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ‖L‖ ^ n := by
  have hp := hU.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hp.uniqueDiffOn hx
    (i := n) (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  rw [iteratedFDerivWithin_of_isOpen n hp hx,
    iteratedFDerivWithin_of_isOpen n hU hx] at he
  rw [he]
  simpa using (iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _ ↦ L)

/-- The scalar Leibniz inequality on an open set, with ambient derivatives. -/
theorem norm_iteratedFDeriv_mul_le_on {f g : D → ℝ} {s : Set D}
    {N : WithTop ℕ∞} (hs : IsOpen s) (hf : ContDiffOn ℝ N f s)
    (hg : ContDiffOn ℝ N g s) {x : D} (hx : x ∈ s) {n : ℕ} (hn : n ≤ N) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hs.uniqueDiffOn hx hn
  simpa only [iteratedFDerivWithin_of_isOpen _ hs hx] using h

/-- The Leibniz inequality for scalar multiplication on an open set, with ambient derivatives. -/
theorem norm_iteratedFDeriv_smul_le_on {f : D → ℝ} {g : D → E} {s : Set D}
    {N : WithTop ℕ∞} (hs : IsOpen s) (hf : ContDiffOn ℝ N f s)
    (hg : ContDiffOn ℝ N g s) {x : D} (hx : x ∈ s) {n : ℕ} (hn : n ≤ N) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y • g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have h := norm_iteratedFDerivWithin_smul_le hf hg hs.uniqueDiffOn hx hn
  simpa only [iteratedFDerivWithin_of_isOpen _ hs hx] using h

/-- A bounded bilinear map obeys the explicit finite-order Leibniz bound. -/
theorem FiniteJetBound.bilinear {m : ℕ} (B : E →L[ℝ] F →L[ℝ] G)
    {f : D → E} {g : D → F} {s : Set D} {A C : ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ m f s) (hg : ContDiffOn ℝ m g s)
    (hA : FiniteJetBound m f s A) (hC : FiniteJetBound m g s C) :
    FiniteJetBound m (fun x ↦ B (f x) (g x)) s (‖B‖ * (2 : ℝ) ^ m * A * C) := by
  intro n hn x hx
  exact B.norm_iteratedFDeriv_le_of_bilinear_of_bounds (hf.contDiffAt (hs.mem_nhds hx))
    (hg.contDiffAt (hs.mem_nhds hx)) (by exact_mod_cast hn) hn (fun k hk ↦ hA k hk x hx)
    (fun k hk ↦ hC k hk x hx)

end

end NavierStokes.JetBounds
