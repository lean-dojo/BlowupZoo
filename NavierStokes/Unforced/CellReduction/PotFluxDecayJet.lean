/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.PotentialShape
public import NavierStokes.Unforced.FracCell.GivenAuxDualParts
public import NavierStokes.Unforced.FracCell.GivenAuxAtomAxis
public import NavierStokes.Unforced.FracCell.GivenProfilePowerFieldJumpsPieces
public import NavierStokes.Unforced.CertCell.ShapeSplineDeriv
public import PDE.Analysis.Calculus.Deriv
public import PDE.Analysis.Complex.Numbers
public import PDE.Analysis.Scalar.Discrete
public import PDE.Analysis.Scalar.Powers
public import PDE.Analysis.Scalar.Sums
public import PDE.Analysis.Topology.Continuity

/-!
# A jet spline that vanishes to order `z` at `t = 1` is bounded by `(1 - t)^z`

In the chart coordinate `t = |y|/(|y| + L)`, decay at infinity is vanishing at `t = 1`, a condition
on the coefficients of a jet spline. The main result is
`Breakdown.PotentialShape.FluxDecay.Internal.jetEnd_bound`: a jet spline `H` with breaks in `t` from
`0` to `1` and `EndVanishOrder H z`, `z` at most the depth, has `|H(t, x)| ≤ B (1 - t)^z` for
`0 ≤ t ≤ 1`, `|x| ≤ 1`. The same bound holds for `(1 - t) |∂ₜH|` and `|∂ₓH|` away from the interior
breaks, and `Breakdown.PotentialShape.FluxDecay.Internal.scalarAmp_bound` uses it.

## Motivation

Decay at infinity of a field given in the chart coordinate `t = |y|/(|y| + L)` means
vanishing at `t = 1`. The shape data state this vanishing as a condition on coefficients. Does
it give a bound of the spline and of its derivatives by powers of `1 - t`? This module proves
it. It serves the potentials of the adjoint defect in the cell layer, for the clause
`adjoint_defect` of the extended certificate (question `unforced`).

## The idea

A jet spline is a combination of products of basis polynomials in `t` and in `x`. On the last
cell in `t`, every basis polynomial other than the node functions of order below `z` at
`t = 1` is divisible by `(t - 1)^z`. If the coefficients of those node functions vanish
(`EndVanishOrder`), the last piece is `(t - 1)^z` times a polynomial. On the other cells
`1 - t` is bounded below, so the bound holds there with a larger constant. A derivative in
`t` loses one power, which the factor `1 - t` in the statement restores; a derivative in `x`
loses none.

## Main results

* **all** `Breakdown.PotentialShape.FluxDecay.Internal.jetEnd_bound`: for a jet spline `H`
  with increasing breaks in `t` from `0` to `1` and `EndVanishOrder H z`, `z` at most the
  depth, there is `B` such that for `0 ≤ t ≤ 1` and `|x| ≤ 1`: `|H(t, x)| ≤ B (1 - t)^z`;
  `(1 - t) |∂ₜH| ≤ B (1 - t)^z` if `t` is not an interior break; `|∂ₓH| ≤ B (1 - t)^z` if `x`
  is not an interior break.
* **all** `Breakdown.PotentialShape.FluxDecay.Internal.lastPiece_dvd`: under the same
  hypotheses every piece of the last cell in `t` is divisible by `(X₀ - 1)^z`.
* **general lemma** `Breakdown.PotentialShape.FluxDecay.Internal.one_sub_pow_dvd_jetUnit`,
  `Breakdown.PotentialShape.FluxDecay.Internal.X_pow_dvd_jetUnit`: `(1 - X)^n` and `X^p` divide
  the polynomial `jetUnit n p`.
* **general lemma** `Breakdown.PotentialShape.FluxDecay.Internal.nodalLeft_dvd`,
  `Breakdown.PotentialShape.FluxDecay.Internal.nodalRight_dvd`,
  `Breakdown.PotentialShape.FluxDecay.Internal.bubblePoly_dvd`: on a cell that ends at `1`,
  the left node functions and the bubbles are divisible by `(X - 1)^n`, and the right node
  function of order `p` by `(X - 1)^p`.

There are 8 further lemmas on lists of breaks and on sums.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.PotentialShape`,
`NavierStokes.Unforced.CertCell.ShapeSplineDeriv` and three modules of the folder `FracCell`.
`Breakdown.PotentialShape.FluxDecay.Internal.scalarAmp_bound` of
`NavierStokes.Unforced.CellReduction.PotFluxDecayAmp` uses the bound.

## What stays open

Nothing: the lemma is proved for all jet splines with the stated vanishing.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace PotentialShape

open CertCell CertCell.GivenShape
open CellCert.GivenFields (Spline cellCount cellIndex)

namespace FluxDecay.Internal

theorem one_sub_pow_dvd_jetUnit (n p : ℕ) : (1 - Polynomial.X : Polynomial ℂ) ^ n ∣ jetUnit n p := by
  unfold jetUnit
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem X_pow_dvd_jetUnit (n p : ℕ) : (Polynomial.X : Polynomial ℂ) ^ p ∣ jetUnit n p := by
  unfold jetUnit
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

theorem nodalLeft_dvd (n p : ℕ) {a : ℝ} (ha : a ≠ 1) :
    (Polynomial.X - 1 : Polynomial ℂ) ^ n ∣ nodalLeft n p a 1 := by
  unfold nodalLeft
  refine dvd_mul_of_dvd_right ?_ _
  set c : ℂ := (((1 - a)⁻¹ : ℝ) : ℂ) with hcdef
  have hc : c * (1 - (a : ℂ)) = 1 := by
    rw [hcdef, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm ha))]
  refine dvd_trans ?_ (comp_dvd_comp (one_sub_pow_dvd_jetUnit n p) _)
  have e : (1 - Polynomial.X : Polynomial ℂ).comp (Polynomial.C c * (Polynomial.X - Polynomial.C (a : ℂ))) =
      Polynomial.C (-c) * (Polynomial.X - 1) := by
    simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
    calc (1 : Polynomial ℂ) - Polynomial.C c * (Polynomial.X - Polynomial.C (a : ℂ)) =
        Polynomial.C (c * (1 - (a : ℂ))) - Polynomial.C c * (Polynomial.X - Polynomial.C (a : ℂ)) := by
          rw [hc, map_one]
      _ = Polynomial.C (-c) * (Polynomial.X - 1) := by
          simp only [map_mul, map_sub, map_one, map_neg]
          ring
  rw [Polynomial.pow_comp, e, mul_pow]
  exact dvd_mul_left _ _

theorem nodalRight_dvd (n p : ℕ) (a : ℝ) :
    (Polynomial.X - 1 : Polynomial ℂ) ^ p ∣ nodalRight n p a 1 := by
  unfold nodalRight
  refine dvd_mul_of_dvd_right ?_ _
  refine dvd_trans ?_ (comp_dvd_comp (X_pow_dvd_jetUnit n p) _)
  rw [Polynomial.pow_comp, Polynomial.X_comp]
  have e : Polynomial.C ((((1 : ℝ) - a)⁻¹ : ℝ) : ℂ) * (Polynomial.C (((1 : ℝ) : ℝ) : ℂ) - Polynomial.X) =
      Polynomial.C (-((((1 : ℝ) - a)⁻¹ : ℝ) : ℂ)) * (Polynomial.X - 1) := by
    simp only [Complex.ofReal_one, map_one, map_neg]
    ring
  rw [e, mul_pow]
  exact dvd_mul_left _ _

theorem bubblePoly_dvd (n s : ℕ) (a : ℝ) :
    (Polynomial.X - 1 : Polynomial ℂ) ^ n ∣ bubblePoly n s a 1 := by
  unfold bubblePoly
  refine dvd_mul_of_dvd_left ?_ _
  have e : ((Polynomial.X - Polynomial.C (a : ℂ)) * (Polynomial.C (((1 : ℝ) : ℝ) : ℂ) - Polynomial.X)) ^ n =
      (-(Polynomial.X - Polynomial.C (a : ℂ))) ^ n * (Polynomial.X - 1 : Polynomial ℂ) ^ n := by
    simp only [Complex.ofReal_one, map_one]
    rw [← mul_pow]
    congr 1
    ring
  rw [e]
  exact dvd_mul_left _ _

/-- For a jet spline `H` with `EndVanishOrder H z`, every piece of the last cell in `t` is divisible
by `(X₀ - 1)^z`. It assumes strictly increasing breaks in `t` from `0` to `1` and `z` at most the
depth of the `t` axis. `EndVanishOrder H z` says that the coefficients of the node functions of
order below `z` at the last break vanish. -/
theorem lastPiece_dvd (H : JetSpline) (z : ℕ) (hz : z ≤ H.tAxis.depth)
    (hs : H.tAxis.breaks.Pairwise (· < ·)) (h0 : H.tAxis.breaks.head? = some 0)
    (h1 : H.tAxis.breaks.getLast? = some 1) (hv : EndVanishOrder H z) (j : ℕ) :
    (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℂ) ^ z ∣ H.toSpline.piece (cellCount H.tAxis.breaks - 1) j := by
  have h2 := two_le_length_of_head_eq_zero_of_getLast_eq_one _ h0 h1
  have hb : H.tAxis.breaks.getD (cellCount H.tAxis.breaks - 1 + 1) 0 = 1 := by
    rw [show cellCount H.tAxis.breaks - 1 + 1 = H.tAxis.breaks.length - 1 by unfold cellCount; omega]
    exact getD_length_sub_one_of_getLast h1
  have ha : H.tAxis.breaks.getD (cellCount H.tAxis.breaks - 1) 0 ≠ 1 := by
    rw [show cellCount H.tAxis.breaks - 1 = H.tAxis.breaks.length - 2 by unfold cellCount; omega]
    exact (getD_length_sub_two_lt_one hs h1 h2).ne
  have hterm : ∀ d, (∀ p, d = JetDof.node (cellCount H.tAxis.breaks) p → z ≤ p) →
      (Polynomial.X - 1 : Polynomial ℂ) ^ z ∣ H.tAxis.dofPoly (cellCount H.tAxis.breaks - 1) d := by
    intro d hd
    cases d with
    | node k p =>
      simp only [JetAxis.dofPoly]
      split_ifs with hp hk hk'
      · rw [hb]
        exact (pow_dvd_pow _ hz).trans (nodalLeft_dvd _ _ ha)
      · rw [hb]
        have hzp : z ≤ p := hd p (by
          rw [hk', show cellCount H.tAxis.breaks - 1 + 1 = cellCount H.tAxis.breaks by unfold cellCount; omega])
        exact (pow_dvd_pow _ hzp).trans (nodalRight_dvd _ _ _)
      · exact dvd_zero _
      · exact dvd_zero _
    | bubble i s =>
      simp only [JetAxis.dofPoly]
      split_ifs with hi
      · rw [hb]
        exact (pow_dvd_pow _ hz).trans (bubblePoly_dvd _ _ _)
      · exact dvd_zero _
  show _ ∣ ∑ d ∈ H.tAxis.dofs, ∑ e ∈ H.xAxis.dofs, MvPolynomial.C (H.coef d e) *
    embedFirst (H.tAxis.dofPoly (cellCount H.tAxis.breaks - 1) d) *
      embedSecond (H.xAxis.dofPoly j e)
  refine Finset.dvd_sum fun d _ => Finset.dvd_sum fun e _ => ?_
  by_cases hc : H.coef d e = 0
  · simp [hc]
  · have hd : ∀ p, d = JetDof.node (cellCount H.tAxis.breaks) p → z ≤ p := by
      intro p hp
      by_contra hlt
      exact hc (by rw [hp]; exact hv p (by omega) e)
    have h := map_dvd (Polynomial.aeval (R := ℂ) (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)) (hterm d hd)
    simp only [map_pow, map_sub, Polynomial.aeval_X, map_one] at h
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _


/-- A jet spline with `EndVanishOrder H z` satisfies `|H(t, x)| ≤ B (1 - t)^z` for `0 ≤ t ≤ 1` and
`|x| ≤ 1`. The same `B` gives `(1 - t) |∂ₜH| ≤ B (1 - t)^z` and `|∂ₓH| ≤ B (1 - t)^z` away from the
interior breaks, where the breaks in `t` increase from `0` to `1` and `z` is at most the depth. The
proof takes `T < 1` above the interior breaks in `t`: for `t ≥ T` each piece is `(t - 1)^z` times a
polynomial by `lastPiece_dvd`, and for `t < T` a bound for the pieces is divided by `(1 - T)^z`. -/
theorem jetEnd_bound (H : JetSpline) (z : ℕ) (hz : z ≤ H.tAxis.depth)
    (hs : H.tAxis.breaks.Pairwise (· < ·)) (h0 : H.tAxis.breaks.head? = some 0)
    (h1 : H.tAxis.breaks.getLast? = some 1) (hv : EndVanishOrder H z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t x : ℝ, 0 ≤ t → t ≤ 1 → |x| ≤ 1 →
      ‖H.toSpline.evalHalf t x‖ ≤ B * (1 - t) ^ z ∧
      (t ∉ (H.tAxis.breaks.drop 1).dropLast → ∃ g : ℂ,
        HasDerivAt (fun s => H.toSpline.evalHalf s x) g t ∧ (1 - t) * ‖g‖ ≤ B * (1 - t) ^ z) ∧
      (x ∉ (H.xAxis.breaks.drop 1).dropLast → ∃ g : ℂ,
        HasDerivAt (fun s => H.toSpline.evalHalf t s) g x ∧ ‖g‖ ≤ B * (1 - t) ^ z) := by
  -- Choose `T` below `1` and above the interior breaks in `t`, bounds `Bf` of polynomials on the
  -- square, and the cofactors `R j` of the last pieces.
  obtain ⟨T, hT0, hT1, hT⟩ :=
    exists_nonneg_lt_one_forall_mem_le _ (lt_getLast_of_mem_dropLast_drop hs h1)
  choose Bf hBf0 hBf using exists_norm_mvPolynomial_eval_le
  choose R hR using fun j => lastPiece_dvd H z hz hs h0 h1 hv j
  -- Here `K i j` and `KL j` add the bounds of a piece `Q i j`, or of `R j`, and of its two partial
  -- derivatives, and `SK`, `SL` sum them over the cells.
  set Q := H.toSpline.piece with hQ
  set K : ℕ → ℕ → ℝ := fun i j => Bf (Q i j) + Bf (MvPolynomial.pderiv 0 (Q i j)) +
    Bf (MvPolynomial.pderiv 1 (Q i j)) with hKdef
  set KL : ℕ → ℝ := fun j => Bf (R j) + Bf (MvPolynomial.pderiv 0 (R j)) +
    Bf (MvPolynomial.pderiv 1 (R j)) with hKLdef
  have hK0 : ∀ i j, 0 ≤ K i j := fun i j => add_nonneg (add_nonneg (hBf0 _) (hBf0 _)) (hBf0 _)
  have hKL0 : ∀ j, 0 ≤ KL j := fun j => add_nonneg (add_nonneg (hBf0 _) (hBf0 _)) (hBf0 _)
  have hTp : 0 < (1 - T) ^ z := pow_pos (by linarith) z
  set SK := ∑ i ∈ Finset.range (H.tAxis.breaks.length + 1), ∑ j ∈ Finset.range (H.xAxis.breaks.length + 1), K i j with hSKdef
  set SL := ∑ j ∈ Finset.range (H.xAxis.breaks.length + 1), KL j with hSLdef
  have hSK : 0 ≤ SK := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hK0 i j
  have hSL : 0 ≤ SL := Finset.sum_nonneg fun j _ => hKL0 j
  have hev : ∀ s u : ℝ, H.toSpline.evalHalf s u =
      MvPolynomial.eval ![(s : ℂ), (u : ℂ)] (Q (cellIndex H.tAxis.breaks s) (cellIndex H.xAxis.breaks u)) :=
    fun s u => rfl
  clear_value SK SL KL K Q
  -- The constant is `SK / (1 - T) ^ z + (z + 1) * SL`. Fix `t` and `x` and split at `T`.
  refine ⟨SK / (1 - T) ^ z + (z + 1) * SL, by positivity, fun t x ht0 ht1 hx => ?_⟩
  have htabs : |t| ≤ 1 := abs_le.2 ⟨by linarith, ht1⟩
  have hu : 0 ≤ 1 - t := by linarith
  have hupow : 0 ≤ (1 - t) ^ z := pow_nonneg hu z
  have hj : cellIndex H.xAxis.breaks x < H.xAxis.breaks.length + 1 :=
    Nat.lt_succ_of_le (CellCert.GivenFields.cellIndex_le_length _ _)
  have hi : cellIndex H.tAxis.breaks t < H.tAxis.breaks.length + 1 :=
    Nat.lt_succ_of_le (CellCert.GivenFields.cellIndex_le_length _ _)
  by_cases htT : T ≤ t
  -- Case `T ≤ t`: `t` is in the last cell, where the spline is `((s : ℂ) - 1) ^ z` times the
  -- polynomial `R j` (`hQR`).
  · have hi' : cellIndex H.tAxis.breaks t = cellCount H.tAxis.breaks - 1 :=
      CellCert.GivenFields.cellIndex_top _ t (fun b hb => (hT b hb).trans htT)
    have hQR : ∀ (j : ℕ) (s u : ℝ), MvPolynomial.eval ![(s : ℂ), (u : ℂ)] (Q (cellCount H.tAxis.breaks - 1) j) =
        ((s : ℂ) - 1) ^ z * MvPolynomial.eval ![(s : ℂ), (u : ℂ)] (R j) := by
      intro j s u
      rw [hR j]
      simp [map_mul, map_pow, map_sub, MvPolynomial.eval_X]
    set j := cellIndex H.xAxis.breaks x
    have hKLB : KL j ≤ SL := by
      rw [hSLdef]
      exact Finset.single_le_sum (fun k _ => hKL0 k) (Finset.mem_range.2 hj)
    have hfin : ∀ c : ℝ, 0 ≤ c → c ≤ KL j → c * (1 - t) ^ z ≤ (SK / (1 - T) ^ z + (z + 1) * SL) * (1 - t) ^ z := by
      intro c hc0 hc
      gcongr
      have : (0 : ℝ) ≤ SK / (1 - T) ^ z := by positivity
      have : (0 : ℝ) ≤ (z + 1) * (SL - KL j) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    -- The three bounds. The value has norm `(1 - t) ^ z` times that of `R j`.
    refine ⟨?_, ?_, ?_⟩
    · rw [hev, hi', hQR, norm_mul, norm_ofReal_sub_one_pow t ht1, mul_comm]
      exact hfin _ (norm_nonneg _) ((hBf (R j) t x htabs hx).trans (by rw [hKLdef]; linarith [hBf0 (MvPolynomial.pderiv 0 (R j)), hBf0 (MvPolynomial.pderiv 1 (R j))]))
    -- The derivative in `t`, by the product rule: the factor `1 - t` of the statement makes up for
    -- the power lost in `((t : ℂ) - 1) ^ (z - 1)`.
    · intro htn
      have hloc : (fun s => H.toSpline.evalHalf s x) =ᶠ[nhds t]
          fun s => ((s : ℂ) - 1) ^ z * MvPolynomial.eval ![(s : ℂ), (x : ℂ)] (R j) := by
        filter_upwards [CellCert.GivenFields.cellIndex_off _ htn] with s hs'
        rw [hev, hs', hi', hQR]
      have hd1 : HasDerivAt (fun s : ℝ => ((s : ℂ) - 1) ^ z) ((z : ℂ) * ((t : ℂ) - 1) ^ (z - 1) * ((1 : ℝ) : ℂ)) t :=
        ((hasDerivAt_id' t).ofReal_comp.sub_const 1).pow z
      have hd2 := hasDerivAt_eval_pderiv_zero (R j) (x : ℂ) t
      refine ⟨_, (hd1.mul hd2).congr_of_eventuallyEq hloc, ?_⟩
      have hn1 : ‖((t : ℂ) - 1) ^ (z - 1)‖ = (1 - t) ^ (z - 1) := norm_ofReal_sub_one_pow t ht1 _
      have hn2 : ‖((t : ℂ) - 1) ^ z‖ = (1 - t) ^ z := norm_ofReal_sub_one_pow t ht1 _
      have hb1 := hBf (R j) t x htabs hx
      have hb2 := hBf (MvPolynomial.pderiv 0 (R j)) t x htabs hx
      have hpow1 : 0 ≤ (1 - t) ^ (z - 1) := pow_nonneg hu _
      have hle : (1 - t) * (1 - t) ^ z ≤ (1 - t) ^ z := by
        nlinarith
      calc (1 - t) * ‖(z : ℂ) * ((t : ℂ) - 1) ^ (z - 1) * ((1 : ℝ) : ℂ) *
            MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (R j) +
            ((t : ℂ) - 1) ^ z * MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (MvPolynomial.pderiv 0 (R j))‖
          ≤ (1 - t) * ((z * (1 - t) ^ (z - 1)) * Bf (R j) + (1 - t) ^ z * Bf (MvPolynomial.pderiv 0 (R j))) := by
            gcongr
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_mul, norm_mul, hn1, hn2, Complex.norm_natCast, Complex.ofReal_one, norm_one,
              mul_one]
            gcongr
        _ = ((1 - t) * (z * (1 - t) ^ (z - 1))) * Bf (R j) +
            ((1 - t) * (1 - t) ^ z) * Bf (MvPolynomial.pderiv 0 (R j)) := by ring
        _ ≤ (z * (1 - t) ^ z) * Bf (R j) + (1 - t) ^ z * Bf (MvPolynomial.pderiv 0 (R j)) := by
            rw [mul_natCast_mul_pow_pred]
            gcongr
            exact hBf0 _
        _ = ((z : ℝ) * Bf (R j) + Bf (MvPolynomial.pderiv 0 (R j))) * (1 - t) ^ z := by ring
        _ ≤ _ := by
            have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
            have hc : (z : ℝ) * Bf (R j) + Bf (MvPolynomial.pderiv 0 (R j)) ≤ (z + 1) * KL j := by
              rw [hKLdef]
              have := mul_nonneg hz0 (hBf0 (MvPolynomial.pderiv 0 (R j)))
              have := mul_nonneg hz0 (hBf0 (MvPolynomial.pderiv 1 (R j)))
              have := hBf0 (R j)
              have := hBf0 (MvPolynomial.pderiv 1 (R j))
              nlinarith
            have hc' : (z + 1) * KL j ≤ SK / (1 - T) ^ z + (z + 1) * SL := by
              have : (0 : ℝ) ≤ SK / (1 - T) ^ z := by positivity
              have : (0 : ℝ) ≤ (z + 1) * (SL - KL j) := mul_nonneg (by positivity) (by linarith)
              nlinarith
            exact mul_le_mul_of_nonneg_right (hc.trans hc') hupow
    -- The derivative in `x` keeps the factor `((t : ℂ) - 1) ^ z`.
    · intro hxn
      have hloc : (fun s => H.toSpline.evalHalf t s) =ᶠ[nhds x]
          fun s => ((t : ℂ) - 1) ^ z * MvPolynomial.eval ![(t : ℂ), (s : ℂ)] (R j) := by
        filter_upwards [CellCert.GivenFields.cellIndex_off _ hxn] with s hs'
        rw [hev, hs', hi', hQR]
      have hd2 := (hasDerivAt_eval_pderiv_one (R j) (t : ℂ) x).const_mul (((t : ℂ) - 1) ^ z)
      refine ⟨_, hd2.congr_of_eventuallyEq hloc, ?_⟩
      rw [norm_mul, norm_ofReal_sub_one_pow t ht1, mul_comm]
      exact hfin _ (norm_nonneg _) ((hBf _ t x htabs hx).trans (by rw [hKLdef]; linarith [hBf0 (R j), hBf0 (MvPolynomial.pderiv 0 (R j))]))
  -- Case `t < T`: here `(1 - T) ^ z ≤ (1 - t) ^ z`, so the bounds `K i j ≤ SK` of the piece `Q i j`
  -- and of its derivatives are enough for all three.
  · replace htT : t < T := not_le.1 htT
    set i := cellIndex H.tAxis.breaks t
    set j := cellIndex H.xAxis.breaks x
    have hsmall : (1 - T) ^ z ≤ (1 - t) ^ z := pow_le_pow_left₀ (by linarith) (by linarith) z
    have hKB : K i j ≤ SK := by
      rw [hSKdef]
      exact le_sum_range_sum_range_of_nonneg K hK0 hi hj
    have hfin : ∀ c : ℝ, c ≤ K i j → c ≤ (SK / (1 - T) ^ z + (z + 1) * SL) * (1 - t) ^ z := by
      intro c hc
      have h1' : SK / (1 - T) ^ z * (1 - T) ^ z = SK := div_mul_cancel₀ _ hTp.ne'
      have h2' : SK / (1 - T) ^ z * (1 - T) ^ z ≤ SK / (1 - T) ^ z * (1 - t) ^ z := by gcongr
      have h3' : 0 ≤ (z + 1) * SL * (1 - t) ^ z := by positivity
      nlinarith
    have hKi : ∀ c : ℝ, c ≤ Bf (Q i j) ∨ c ≤ Bf (MvPolynomial.pderiv 0 (Q i j)) ∨ c ≤ Bf (MvPolynomial.pderiv 1 (Q i j)) →
        c ≤ K i j := by
      intro c hc
      have := hBf0 (Q i j)
      have := hBf0 (MvPolynomial.pderiv 0 (Q i j))
      have := hBf0 (MvPolynomial.pderiv 1 (Q i j))
      rw [hKdef]
      rcases hc with hc | hc | hc <;> linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hev]
      exact hfin _ (hKi _ (Or.inl (hBf _ t x htabs hx)))
    · intro htn
      have hloc : (fun s => H.toSpline.evalHalf s x) =ᶠ[nhds t]
          fun s => MvPolynomial.eval ![(s : ℂ), (x : ℂ)] (Q i j) := by
        filter_upwards [CellCert.GivenFields.cellIndex_off _ htn] with s hs'
        rw [hev, hs']
      refine ⟨_, (hasDerivAt_eval_pderiv_zero (Q i j) (x : ℂ) t).congr_of_eventuallyEq hloc, ?_⟩
      have hb := hBf (MvPolynomial.pderiv 0 (Q i j)) t x htabs hx
      have hn := norm_nonneg (MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (MvPolynomial.pderiv 0 (Q i j)))
      refine hfin _ (hKi _ (Or.inr (Or.inl ?_)))
      nlinarith
    · intro hxn
      have hloc : (fun s => H.toSpline.evalHalf t s) =ᶠ[nhds x]
          fun s => MvPolynomial.eval ![(t : ℂ), (s : ℂ)] (Q i j) := by
        filter_upwards [CellCert.GivenFields.cellIndex_off _ hxn] with s hs'
        rw [hev, hs']
      refine ⟨_, (hasDerivAt_eval_pderiv_one (Q i j) (t : ℂ) x).congr_of_eventuallyEq hloc, ?_⟩
      exact hfin _ (hKi _ (Or.inr (Or.inr (hBf _ t x htabs hx))))

end FluxDecay.Internal

end PotentialShape

end Breakdown
