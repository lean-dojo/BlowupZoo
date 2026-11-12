/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Layer.Stage.Causal
public import BoussinesqBlowup.Layer.TimeRates.T3.PhaseRows
import CAS.CEGA
import BoussinesqBlowup.Layer.TimeRates.NodesB.PieceRows.DuhamelRows
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Time rows of the inverse radius

`timeRows_radInv_ring` gives a jointly smooth stand-in `qr` for `1 / r` on the core disc with time
rows of every order, from the time rows of the node radius `r(xc(s) + x)`
(`timeRows_radInv_ring_aux_radrows`). Each amplitude term `aRing` of the packet velocity of Lemma
4.2 at a moving node is jointly smooth and supported in the support of the envelope
(`timeRows_aRing_smooth_ring`). In the ring phase regime the phase is smooth with bounded
derivatives and `|∇X|² ≥ 1/9` on the ball of radius `2 ℓ'`, which gives the planar phase rows
`Layer.PhaseRows0` (`phaseRows0_of_phaseRegimeRing`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- Time rows of the node radius `r(xc(s) + x)`: it is jointly smooth, its first spatial derivatives
are at most 1 and its higher spatial derivatives vanish, with time derivatives given by those of the
node path. -/
theorem timeRows_radInv_ring_aux_radrows {a b : ℝ} (hab : a < b)
    (rg : RingGeom) (xc : ℝ → R2)
    (hxc : ∀ t ∈ Icc a b, rg.NodeOK (xc t)) (hxcs : ContDiffOn ℝ ∞ xc (Icc a b))
    (Ξc Θ : ℝ) (jm : ℕ)
    (hrate : ∀ n, 1 ≤ n → n ≤ jm →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) :
    Layer.EnvSmooth (Icc a b) (fun t x ↦ rg.radN (xc t) x) ∧
    (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) rg.R₀, rg.r₀ / 2 ≤ rg.radN (xc t) y ∧
      rg.radN (xc t) y ≤ 2 * rg.r₀) ∧
    (∀ t ∈ Icc a b, ∀ (w : List (Fin 2)), ∀ y ∈ Metric.ball (0 : R2) rg.R₀,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin 0 (fun s ↦ rg.radN (xc s) x) (Icc a b) t)
          y| ≤ 2 * rg.r₀ + 1) ∧
    (∀ n, 1 ≤ n → n ≤ jm → ∀ t ∈ Icc a b, ∀ (w : List (Fin 2)), ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ rg.radN (xc s) x) (Icc a b) t)
          y| ≤ Ξc * Θ ^ n) ∧
    (∀ t ∈ Icc a b, ∀ (j : Fin 2) (y : R2),
      |iteratedPartialDeriv [j] (fun x ↦
          iteratedDerivWithin 0 (fun s ↦ rg.radN (xc s) x) (Icc a b) t) y| ≤ 1) ∧
    (∀ t ∈ Icc a b, ∀ (w : List (Fin 2)), 2 ≤ w.length → ∀ y : R2,
      iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin 0 (fun s ↦ rg.radN (xc s) x) (Icc a b) t) y = 0) := by
  have hrad : ∀ (u : R2) (x : R2), rg.radN u x = rg.r₀ + u 1 + x 1 := by
    intro u x
    simp [RingGeom.radN, RingGeom.rad, Ring3D.rr]
    ring
  have hR0 := rg.R₀_pos
  have hRle := rg.R₀_le
  have hband : ∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) rg.R₀,
      rg.r₀ / 2 ≤ rg.r₀ + (xc t) 1 + y 1 ∧ rg.r₀ + (xc t) 1 + y 1 ≤ 2 * rg.r₀ := by
    intro t ht y hy
    have h1 : |(xc t) 1| ≤ rg.R₀ / 2 := by
      have := PiLp.norm_apply_le (xc t) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (hxc t ht)
    have h2 : |y 1| ≤ rg.R₀ := by
      have := PiLp.norm_apply_le y 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_of_lt (mem_ball_zero_iff.1 hy))
    constructor <;> nlinarith [abs_le.1 h1, abs_le.1 h2]
  have e0 : ∀ t, (fun x ↦ iteratedDerivWithin 0 (fun s ↦ rg.radN (xc s) x) (Icc a b) t) =
      fun x ↦ rg.r₀ + (xc t) 1 + x 1 := fun t ↦ funext fun x ↦ by
        rw [iteratedDerivWithin_zero]; exact hrad _ _
  have hpd : ∀ t, ∀ j : Fin 2, iteratedPartialDeriv [j] (fun x : R2 ↦ rg.r₀ + (xc t) 1 + x 1) =
      fun _ ↦ (EuclideanSpace.single j (1 : ℝ)) 1 := by
    intro t j
    funext x
    change fderiv ℝ (fun x : R2 ↦ rg.r₀ + (xc t) 1 + x 1) x (EuclideanSpace.single j (1 : ℝ)) =
        (EuclideanSpace.single j (1 : ℝ)) 1
    have hd : HasFDerivAt (fun x : R2 ↦ rg.r₀ + (xc t) 1 + x 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).const_add (rg.r₀ + (xc t) 1)
    rw [hd.fderiv]
    rfl
  have he1 : ∀ j : Fin 2, |(EuclideanSpace.single j (1 : ℝ)) 1| ≤ 1 := by norm_num
  refine ⟨?_, fun t ht y hy ↦ by rw [hrad]; exact hband t ht y hy, ?_, ?_, ?_, ?_⟩
  · have e : (fun z : ℝ × R2 ↦ rg.radN (xc z.1) z.2) = fun z ↦
        rg.r₀ + (xc z.1) 1 + z.2 1 := funext fun z ↦ hrad _ _
    unfold Layer.EnvSmooth
    rw [e]
    refine (contDiffOn_const.add ?_).add ?_
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn
        (hxcs.comp contDiffOn_fst fun z hz ↦ hz.1)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).contDiffOn
  · intro t ht w y hy
    rw [e0 t]
    rcases List.eq_nil_or_concat w with hw0 | ⟨u, kk, hwu⟩
    · subst hw0
      change |rg.r₀ + (xc t) 1 + y 1| ≤ _
      obtain ⟨hlo, hhi⟩ := hband t ht y hy
      rw [abs_of_pos (by linarith)]
      linarith
    · subst hwu
      rw [List.concat_eq_append, Analysis.iterPartial_append, hpd t kk]
      rcases List.eq_nil_or_concat u with hu0 | ⟨u', k', huu⟩
      · subst hu0
        calc |iteratedPartialDeriv [] (fun _ : R2 ↦ (EuclideanSpace.single kk (1 : ℝ)) 1) y| =
              |(EuclideanSpace.single kk (1 : ℝ)) 1| := rfl
          _ ≤ 1 := he1 kk
          _ ≤ 2 * rg.r₀ + 1 := by linarith
      · rw [Analysis.iterPartial_const _ u (by rw [huu, List.concat_eq_append]; simp)]
        simp only [abs_zero]
        linarith
  · intro n hn1 hn t ht w y
    have hpos : 0 ≤ Ξc * Θ ^ n := le_trans (norm_nonneg _) (hrate n hn1 hn t ht)
    have e1 : (fun x ↦ iteratedDerivWithin n (fun s ↦ rg.radN (xc s) x) (Icc a b) t) =
        fun _ ↦ (iteratedDerivWithin n xc (Icc a b) t) 1 := by
      funext x
      have e2 : (fun s ↦ rg.radN (xc s) x) = fun s ↦ (rg.r₀ + x 1) + (xc s) 1 := funext fun s ↦ by
        rw [hrad]; ring
      rw [e2, iteratedDerivWithin_const_add hn1,
          BoussinesqBlowup.Layer.duhamelNodeVec_rows_aux_coord hab xc hxcs 1 n ht]
    rw [e1]
    by_cases hw0 : w = []
    · subst hw0
      change |(iteratedDerivWithin n xc (Icc a b) t) 1| ≤ _
      have := PiLp.norm_apply_le (iteratedDerivWithin n xc (Icc a b) t) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (hrate n hn1 hn t ht)
    · rw [Analysis.iterPartial_const _ w hw0]
      simp only [abs_zero]
      exact hpos
  · intro t _ j y
    rw [e0 t, hpd t j]
    exact he1 j
  · intro t _ w hw y
    rw [e0 t]
    rcases List.eq_nil_or_concat w with hw0 | ⟨u, kk, hwu⟩
    · subst hw0; simp at hw
    · subst hwu
      rw [List.concat_eq_append, Analysis.iterPartial_append, hpd t kk,
        Analysis.iterPartial_const _ u (by intro hu; subst hu; simp at hw)]

/-- A field jointly smooth on `[a, b] × B(0, ρ₂)` that vanishes for `|x| ≥ ρ₁ < ρ₂` is jointly
smooth on `[a, b] × R2`. -/
private theorem timeRows_radInv_ring_aux_glueR {a b ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (F : ℝ × R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ Metric.ball (0 : R2) ρ₂))
    (hz : ∀ s ∈ Icc a b, ∀ x : R2, ρ₁ ≤ ‖x‖ → F (s, x) = 0) :
    ContDiffOn ℝ ∞ F (Icc a b ×ˢ univ) := by
  rintro ⟨s, x⟩ ⟨hs, -⟩
  by_cases hin : x ∈ Metric.ball (0 : R2) ρ₂
  · have hnhds : Icc a b ×ˢ Metric.ball (0 : R2) ρ₂ ∈ 𝓝[Icc a b ×ˢ univ] ((s, x) : ℝ × R2) := by
      have h1 : (univ : Set ℝ) ×ˢ Metric.ball (0 : R2) ρ₂ ∈ 𝓝 ((s, x) : ℝ × R2) :=
        (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨mem_univ _, hin⟩
      have h2 : Icc a b ×ˢ (univ : Set R2) ∈ 𝓝[Icc a b ×ˢ univ] ((s, x) : ℝ × R2) :=
        self_mem_nhdsWithin
      filter_upwards [nhdsWithin_le_nhds h1, h2] with w hw1 hw2
      exact ⟨hw2.1, hw1.2⟩
    exact (hF (s, x) ⟨hs, hin⟩).mono_of_mem_nhdsWithin hnhds
  · have hfar : ρ₁ < ‖x‖ := by
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hin; linarith
    have hopen : IsOpen {p : ℝ × R2 | ρ₁ < ‖p.2‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
    have hev : F =ᶠ[𝓝[Icc a b ×ˢ univ] ((s, x) : ℝ × R2)] fun _ ↦ 0 := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hfar), self_mem_nhdsWithin] with p hp hpS
      exact hz p.1 hpS.1 p.2 (le_of_lt hp)
    have h0 : F (s, x) = 0 := hz s hs x hfar.le
    exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev h0

/-- Time rows of the inverse radius: a jointly smooth stand-in `qr` for `1 / r` on the core disc
whose `n`-th time derivative has spatial derivatives of order `|w|` at most
`Cr Ξc ^ n Θ ^ n λ ^ |w|`, from bounds on the node path. -/
theorem timeRows_radInv_ring (rg : RingGeom) (jm m : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (Ξc Θ lam : ℝ), 1 ≤ Ξc → 1 ≤ Θ → rg.r₀⁻¹ ≤ lam →
    (∀ n, 1 ≤ n → n ≤ jm → ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∃ qr : ℝ → R2 → ℝ, Layer.EnvSmooth (Icc a b) qr ∧
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) rg.R₀, qr t y = (rg.radN (xc t) y)⁻¹) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) rg.R₀,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ qr s x) (Icc a b) t) y| ≤
          Cr * Ξc ^ n * Θ ^ n * lam ^ w.length := by
  obtain ⟨Q, hQ0, e, hQ⟩ := Layer.timeRows_recip jm m
  have hr0 := rg.r₀_pos
  have hR0 := rg.R₀_pos
  have hRle := rg.R₀_le
  set Bc : ℝ := 2 * rg.r₀ + 1 + 2 / rg.r₀ with hBc
  have hBc1 : 1 ≤ Bc := by
    have : 0 ≤ 2 / rg.r₀ := by positivity
    linarith [hBc]
  refine ⟨Q * Bc ^ e * max 1 rg.r₀ ^ m, by positivity, ?_⟩
  intro a b hab xc hxc hxcs Ξc Θ lam hΞc hΘ hlam hrate
  obtain ⟨hsm, hband, h0, h1, -, -⟩ :=
    timeRows_radInv_ring_aux_radrows hab rg xc hxc hxcs Ξc Θ jm hrate
  have hrad : ∀ (u : R2) (x : R2), rg.radN u x = rg.r₀ + u 1 + x 1 := by
    intro u x
    simp [RingGeom.radN, RingGeom.rad, Ring3D.rr]
    ring
  have hposR : ∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (2 * rg.R₀), 0 < rg.radN (xc t) y := by
    intro t ht y hy
    have h1' : |(xc t) 1| ≤ rg.R₀ / 2 := by
      have := PiLp.norm_apply_le (xc t) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (hxc t ht)
    have h2' : |y 1| ≤ 2 * rg.R₀ := by
      have := PiLp.norm_apply_le y 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_of_lt (mem_ball_zero_iff.1 hy))
    rw [hrad]
    nlinarith [abs_le.1 h1', abs_le.1 h2']
  let χ : ContDiffBump (0 : R2) := ⟨rg.R₀, 3 / 2 * rg.R₀, hR0, by linarith⟩
  let qr : ℝ → R2 → ℝ := fun t y ↦ χ y * (rg.radN (xc t) y)⁻¹
  have hq_eq : ∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) rg.R₀, qr t y = (rg.radN (xc t) y)⁻¹ := by
    intro t _ y hy
    change χ y * (rg.radN (xc t) y)⁻¹ = _
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  have hq_sm : Layer.EnvSmooth (Icc a b) qr := by
    unfold Layer.EnvSmooth
    refine timeRows_radInv_ring_aux_glueR (ρ₁ := 3 / 2 * rg.R₀) (ρ₂ := 2 * rg.R₀) (by linarith)
      (fun z : ℝ × R2 ↦ qr z.1 z.2) ?_ ?_
    · have hχ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ z.2)
          (Icc a b ×ˢ Metric.ball (0 : R2) (2 * rg.R₀)) :=
        (χ.contDiff.comp contDiff_snd).contDiffOn
      have hr : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ rg.radN (xc z.1) z.2)
          (Icc a b ×ˢ Metric.ball (0 : R2) (2 * rg.R₀)) :=
        hsm.mono (Set.prod_mono le_rfl (subset_univ _))
      exact hχ.mul (hr.inv fun z hz ↦ (hposR z.1 hz.1 z.2 hz.2).ne')
    · intro s _ x hx
      change χ x * (rg.radN (xc s) x)⁻¹ = 0
      rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx), zero_mul]
  refine ⟨qr, hq_sm, hq_eq, ?_⟩
  have hΘ' : 1 ≤ Ξc * Θ := one_le_mul_of_one_le_of_one_le hΞc hΘ
  have hprod : ∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) rg.R₀, qr t y * rg.radN (xc t) y = 1 := by
    grind
  have hqB : ∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) rg.R₀, |qr t y| ≤ Bc := by
    intro t ht y hy
    obtain ⟨hlo, -⟩ := hband t ht y hy
    rw [hq_eq t ht y hy, abs_of_pos (inv_pos.2 (by linarith)), hBc]
    have : (rg.radN (xc t) y)⁻¹ ≤ 2 / rg.r₀ := by
      rw [inv_le_comm₀ (by linarith) (by positivity)]
      have : (2 / rg.r₀)⁻¹ = rg.r₀ / 2 := by rw [inv_div]
      linarith
    linarith
  have hfB : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m →
      ∀ y ∈ Metric.ball (0 : R2) rg.R₀,
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ rg.radN (xc s) x) (Icc a b) t) y| ≤
        Bc * (1 : ℝ) ^ w.length * (Ξc * Θ) ^ n := by
    intro n hn t ht w _ y hy
    rw [one_pow, mul_one]
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      refine (h0 t ht w y hy).trans ?_
      rw [pow_zero, mul_one, hBc]
      have : 0 ≤ 2 / rg.r₀ := by positivity
      linarith
    · refine (h1 n hnpos hn t ht w y).trans ?_
      rw [mul_pow]
      have hΞn : Ξc ≤ Ξc ^ n := le_self_pow₀ hΞc (by omega)
      have hΘn : 0 ≤ Θ ^ n := by positivity
      have : Ξc * Θ ^ n ≤ Ξc ^ n * Θ ^ n := mul_le_mul_of_nonneg_right hΞn hΘn
      have h2 : Ξc ^ n * Θ ^ n ≤ Bc * (Ξc ^ n * Θ ^ n) := le_mul_of_one_le_left (by positivity) hBc1
      linarith
  intro n hn t ht w hw y hy
  have hrec := hQ hab qr (fun t x ↦ rg.radN (xc t) x) (Metric.ball (0 : R2) rg.R₀) Bc 1 (Ξc * Θ)
      Metric.isOpen_ball
    hq_sm hsm hBc1 le_rfl hΘ' hprod hqB hfB n hn t ht w hw y hy
  refine hrec.trans ?_
  rw [one_pow, mul_one, mul_pow]
  have hrl : 1 ≤ rg.r₀ * lam := by
    have := mul_le_mul_of_nonneg_left hlam hr0.le
    rwa [mul_inv_cancel₀ hr0.ne'] at this
  have hlam0 : 0 ≤ lam := le_trans (by positivity) hlam
  have hpw : 1 ≤ (max 1 rg.r₀) ^ m * lam ^ w.length := by
    have h1 : 1 ≤ (rg.r₀ * lam) ^ w.length := one_le_pow₀ hrl
    have h2 : (rg.r₀ * lam) ^ w.length = rg.r₀ ^ w.length * lam ^ w.length := mul_pow _ _ _
    have h3 : rg.r₀ ^ w.length ≤ (max 1 rg.r₀) ^ w.length :=
      pow_le_pow_left₀ hr0.le (le_max_right _ _) _
    have h4 : (max 1 rg.r₀) ^ w.length ≤ (max 1 rg.r₀) ^ m := pow_le_pow_right₀ (le_max_left _ _) hw
    have h5 : 0 ≤ lam ^ w.length := pow_nonneg hlam0 _
    nlinarith
  have hX : 0 ≤ Q * Bc ^ e * (Ξc ^ n * Θ ^ n) := by positivity
  calc Q * Bc ^ e * (Ξc ^ n * Θ ^ n) = Q * Bc ^ e * (Ξc ^ n * Θ ^ n) * 1 := by ring
    _ ≤ Q * Bc ^ e * (Ξc ^ n * Θ ^ n) * ((max 1 rg.r₀) ^ m * lam ^ w.length) :=
      mul_le_mul_of_nonneg_left hpw hX
    _ = Q * Bc ^ e * (max 1 rg.r₀) ^ m * Ξc ^ n * Θ ^ n * lam ^ w.length := by ring

/-- Each amplitude term `a_k` of a jointly smooth envelope at a moving node is jointly smooth in
time and space. -/
private theorem timeRows_aRing_smooth_ring_aux_aind {a b : ℝ} (hab : a < b)
    (rg : RingGeom) (xc : ℝ → R2)
    (hxc : ∀ t ∈ Icc a b, rg.NodeOK (xc t)) (hxcs : ContDiffOn ℝ ∞ xc (Icc a b))
    (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (hX : ∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ')
    (hXs : Layer.EnvSmooth (Icc a b) X) (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l)
    (g : ℝ → R2 → ℝ) (hg : Layer.EnvSmooth (Icc a b) g)
    (hsupp : ∀ t ∈ Icc a b, tsupport (g t) ⊆ Metric.ball (0 : R2) ℓ') :
    ∀ k : ℕ, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      aRing rg (xc z.1) N (Layer.phiL l (X z.1)) (g z.1) k z.2)
      (Icc a b ×ˢ univ) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hℓ : 0 < ℓ' := (hX a ha).ℓ'_pos
  have hℓR : 2 * ℓ' ≤ rg.R₀ := by
    have h1 := (hX a ha).ℓ'_le
    have h2 : ell0Ring rg γ CX ≤ rg.R₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hgsl : ∀ s ∈ Icc a b, ContDiff ℝ ∞ (g s) :=
    fun s hs ↦ Layer.timeRows_recip_aux_slice hab g hg s hs
  have hsub : Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ') ⊆ Icc a b ×ˢ (univ : Set R2) :=
    Set.prod_mono le_rfl (subset_univ _)
  obtain ⟨hrsm, hband, -, -, -, -⟩ :=
    timeRows_radInv_ring_aux_radrows hab rg xc hxc hxcs 0 0 0 (fun n h1 h2 ↦ by omega)
  have hDne : ∀ z ∈ Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ'),
      (((N ^ 2 * Layer.gradSq (Layer.phiL l (X z.1)) z.2 : ℝ)) : ℂ) ≠ 0 := by
    intro z hz
    have hXd : DifferentiableAt ℝ (X z.1) z.2 :=
      ((abs_iteratedPartialDeriv_phase_le_ring rg (X z.1) M γ CX ℓ' (hX z.1 hz.1)).1.differentiable
        (by simp)).differentiableAt
    have hgs : Layer.gradSq (Layer.phiL l (X z.1)) z.2 =
        (l : ℝ) ^ 2 * Layer.gradSq (X z.1) z.2 := by
      unfold Layer.gradSq pd Layer.phiL
      rw [fderiv_const_mul hXd (l : ℝ)]
      simp only [smul_apply, smul_eq_mul]; ring
    have h9 := one_ninth_le_gradSq_ring rg (X z.1) M γ CX ℓ' (hX z.1 hz.1) z.2 hz.2
    have hpos : 0 < N ^ 2 * Layer.gradSq (Layer.phiL l (X z.1)) z.2 := by cas
    exact_mod_cast hpos.ne'
  have hrne : ∀ z ∈ Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ'), rg.radN (xc z.1) z.2 ≠ 0 := by
    intro z hz
    have := (hband z.1 hz.1 z.2 (Metric.ball_subset_ball hℓR hz.2)).1
    have hr0 := rg.r₀_pos
    linarith
  have hzero : ∀ (k : ℕ), ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
      aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x = 0 := by
    intro k s hs x hx
    obtain ⟨-, -, hre, him⟩ :=
      contDiff_aRing_re_im rg (xc s) (hxc s hs) (X s) M γ CX ℓ' (hX s hs) N hN l hl
      (g s) (hgsl s hs) (hsupp s hs) k
    have hx' : x ∉ tsupport (g s) := fun h ↦ hx (hsupp s hs h)
    apply Complex.ext
    · exact image_eq_zero_of_notMem_tsupport (f := fun x ↦
          (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re)
        fun h ↦ hx' (hre h)
    · exact image_eq_zero_of_notMem_tsupport (f := fun x ↦
          (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im)
        fun h ↦ hx' (him h)
  have hofR : ∀ {H : ℝ → R2 → ℝ}, Layer.EnvSmooth (Icc a b) H →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((H z.1 z.2 : ℝ) : ℂ)) (Icc a b ×ˢ univ) := fun hH ↦
    Complex.ofRealCLM.contDiff.comp_contDiffOn hH
  have hφ : Layer.EnvSmooth (Icc a b) (fun s y ↦ Layer.phiL l (X s) y) := by
    unfold Layer.EnvSmooth Layer.phiL; exact contDiffOn_const.mul hXs
  have hpφ : Layer.EnvSmooth (Icc a b) (fun s y ↦ pd 1 (Layer.phiL l (X s)) y) :=
    Layer.timeRows_recip_aux_pd (fun s y ↦ Layer.phiL l (X s) y) hφ 1
  have hrinv : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((((rg.radN (xc z.1) z.2)⁻¹ : ℝ)) : ℂ))
      (Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ')) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn ((hrsm.mono hsub).inv hrne)
  intro k
  induction k with
  | zero =>
    have hrg : Layer.EnvSmooth (Icc a b) (fun s x ↦ rg.radN (xc s) x * g s x) := by
      unfold Layer.EnvSmooth; exact hrsm.mul hg
    have hgc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (((rg.radN (xc z.1) z.2 * g z.1 z.2 : ℝ)) : ℂ))
        (Icc a b ×ˢ univ) :=
      hofR hrg
    have hD :=
      (Layer.timeRows_parA_smooth_aux_ops X hXs N l (fun s x ↦ ((g s x : ℝ) : ℂ)) (hofR hg)).2
    have hsm := (hgc.mono hsub).mul ((hD.mono hsub).inv hDne)
    have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        aRing rg (xc z.1) N (Layer.phiL l (X z.1)) (g z.1) 0 z.2)
        (Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ')) := by
      refine hsm.congr fun z _ ↦ ?_
      change (((rg.radN (xc z.1) z.2 * g z.1 z.2 : ℝ)) : ℂ) /
          ((N ^ 2 * Layer.gradSq (Layer.phiL l (X z.1)) z.2 : ℝ) : ℂ) = _
      rw [div_eq_mul_inv]
      rfl
    exact Layer.timeRows_parA_smooth_aux_glue hℓ (fun z : ℝ × R2 ↦
        aRing rg (xc z.1) N (Layer.phiL l (X z.1)) (g z.1) 0 z.2) hF
      (fun s hs x hx ↦ hzero 0 s hs x hx)
  | succ k ih =>
    have hops := Layer.timeRows_parA_smooth_aux_ops X hXs N l (fun s ↦
        aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k) ih
    have hT := hops.1
    have hD := hops.2
    have hpdC := Layer.timeRows_parA_smooth_aux_pdC (fun s ↦
        aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k) ih 1
    have hcorr : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        ((((rg.radN (xc z.1) z.2)⁻¹ : ℝ)) : ℂ) *
          (Layer.pdC 1 (aRing rg (xc z.1) N (Layer.phiL l (X z.1)) (g z.1) k) z.2 +
            Complex.I * N * ((pd 1 (Layer.phiL l (X z.1)) z.2 : ℝ) : ℂ) * aRing rg (xc z.1) N
              (Layer.phiL l (X z.1)) (g z.1) k z.2))
        (Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ')) :=
      hrinv.mul ((hpdC.mono hsub).add
        (((contDiffOn_const.mul ((hofR hpφ).mono hsub)).mul (ih.mono hsub))))
    have hsm := ((hT.mono hsub).sub hcorr).mul ((hD.mono hsub).inv hDne)
    have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        aRing rg (xc z.1) N (Layer.phiL l (X z.1)) (g z.1) (k + 1) z.2)
        (Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ')) := by
      refine hsm.congr fun z _ ↦ ?_
      change TLop rg (xc z.1) N (Layer.phiL l (X z.1))
          (aRing rg (xc z.1) N (Layer.phiL l (X z.1)) (g z.1) k) z.2 /
          ((N ^ 2 * Layer.gradSq (Layer.phiL l (X z.1)) z.2 : ℝ) : ℂ) = _
      rw [div_eq_mul_inv]
      rfl
    exact Layer.timeRows_parA_smooth_aux_glue hℓ
      (fun z : ℝ × R2 ↦ aRing rg (xc z.1) N (Layer.phiL l (X z.1)) (g z.1) (k + 1) z.2) hF
      (fun s hs x hx ↦ hzero (k + 1) s hs x hx)

/-- The real and imaginary parts of each amplitude term are jointly smooth and supported in the
support of the envelope. -/
theorem timeRows_aRing_smooth_ring {a b : ℝ} (hab : a < b) (rg : RingGeom) (xc : ℝ → R2)
    (hxc : ∀ t ∈ Icc a b, rg.NodeOK (xc t)) (hxcs : ContDiffOn ℝ ∞ xc (Icc a b))
    (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (hX : ∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ')
    (hXs : Layer.EnvSmooth (Icc a b) X) (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l)
    (g : ℝ → R2 → ℝ) (hg : Layer.EnvSmooth (Icc a b) g)
    (hsupp : ∀ t ∈ Icc a b, tsupport (g t) ⊆ Metric.ball (0 : R2) ℓ')
    (k : ℕ) :
    Layer.EnvSmooth (Icc a b) (fun t x ↦ (aRing rg (xc t) N (Layer.phiL l (X t)) (g t) k x).re) ∧
    Layer.EnvSmooth (Icc a b) (fun t x ↦ (aRing rg (xc t) N (Layer.phiL l (X t)) (g t) k x).im) ∧
    ∀ t ∈ Icc a b,
      tsupport (fun x ↦ (aRing rg (xc t) N (Layer.phiL l (X t)) (g t) k x).re) ⊆ tsupport (g t) ∧
      tsupport (fun x ↦ (aRing rg (xc t) N (Layer.phiL l (X t)) (g t) k x).im) ⊆
        tsupport (g t) := by
  have hA := timeRows_aRing_smooth_ring_aux_aind hab rg xc hxc hxcs X M γ CX ℓ' hX hXs N hN l
      hl g hg hsupp k
  have hgsl : ∀ s ∈ Icc a b, ContDiff ℝ ∞ (g s) :=
    fun s hs ↦ Layer.timeRows_recip_aux_slice hab g hg s hs
  refine ⟨Complex.reCLM.contDiff.comp_contDiffOn hA,
      Complex.imCLM.contDiff.comp_contDiffOn hA, fun t ht ↦ ?_⟩
  obtain ⟨-, -, h3, h4⟩ := contDiff_aRing_re_im rg (xc t) (hxc t ht) (X t) M γ CX ℓ'
      (hX t ht) N hN l hl
    (g t) (hgsl t ht) (hsupp t ht) k
  exact ⟨h3, h4⟩

/-- At each time of a phase in the ring regime: smooth, derivatives of positive order at most
`2 γ + CX`, and `|∇X|² ≥ 1/9` on the ball of radius `2 ℓ'`. -/
theorem timeRows_aRing_ring_aux_phase0 (rg : RingGeom) {a b : ℝ} (X : ℝ → R2 → ℝ)
    (M : ℕ) (γ CX ℓ' : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') (t : ℝ) (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (X t) ∧
    (∀ v : List (Fin 2), 1 ≤ v.length → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (X t) y| ≤ 2 * γ + CX) ∧
    (∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 9 ≤ Layer.gradSq (X t) y) := by
  obtain ⟨h1, h2⟩ := abs_iteratedPartialDeriv_phase_le_ring rg (X t) M γ CX ℓ' (hX t ht)
  exact ⟨h1, h2, one_ninth_le_gradSq_ring rg (X t) M γ CX ℓ' (hX t ht)⟩

/-- The ring phase regime gives the planar phase rows `Layer.PhaseRows0`. -/
theorem phaseRows0_of_phaseRegimeRing (rg : RingGeom) {a b : ℝ} (hab : a ≤ b)
    {X : ℝ → R2 → ℝ} {M : ℕ}
    {γ CX ℓ' : ℝ} (hX : ∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') :
      Layer.PhaseRows0 X a b γ CX ℓ' :=
  ⟨(hX a ⟨le_rfl, hab⟩).one_le_γ, (hX a ⟨le_rfl, hab⟩).CX_pos, (hX a ⟨le_rfl, hab⟩).ℓ'_pos,
    timeRows_aRing_ring_aux_phase0 rg X M γ CX ℓ' hX⟩

end Layer
end Ring
end EulerBlowup
