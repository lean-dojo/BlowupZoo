/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Levels
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Init

/-!
# Single facts of the level setting

`LevelSetting` (in `AffineCore/Cascade/Statement/Levels.lean`) is the hypothesis of Lemma 5.5: the
data of one layer satisfy `LevelDataOK` (nonzero `N` and `σ`, smooth coefficients, the coefficients
given on the window by the flow map, the covector and the gradient below, the amplitude equations
`Θ' = ah Ωh`, `Ωh' = bh Θ`, and the shape of `F` and `f`), and the level family satisfies
`LevelFamilyOK` (the level equations `LevelEqs` and smoothness). Each lemma here projects one fact
out of these conjunctions.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Cascade

open BoussinesqBlowup AffineCore.CascadeClasses

/-- The frequency of the layer is nonzero. -/
theorem LevelDataOK.N_ne {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2} {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    L.N ≠ 0 :=
  h.1

/-- The scale `σ` of the layer is nonzero. -/
theorem LevelDataOK.sigma_ne {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    L.sigma ≠ 0 :=
  h.2.1

/-- The inverse flow map is smooth on the time domain. -/
theorem LevelDataOK.Minv_smooth {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ContDiffOn ℝ ∞ Minv D.cdom :=
  h.2.2.2.1

/-- The coefficient `kap` is smooth on the time domain. -/
theorem LevelDataOK.kap_smooth {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ContDiffOn ℝ ∞ L.kap D.cdom :=
  h.2.2.2.2.1

/-- The coefficient `kinv` is smooth on the time domain. -/
theorem LevelDataOK.kinv_smooth {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ContDiffOn ℝ ∞ L.kinv D.cdom :=
  h.2.2.2.2.2.1

/-- The coefficients `cp`, `Gt`, `e1t` and `Cm` are smooth on the time domain. -/
theorem LevelDataOK.coeffs_smooth {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom ∧ ContDiffOn ℝ ∞ (L.Gt k) D.cdom ∧
      ContDiffOn ℝ ∞ (L.e1t k) D.cdom ∧ ∀ l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom :=
  h.2.2.2.2.2.2.1

/-- The coefficient `c1` is smooth on the time domain. -/
theorem LevelDataOK.c1_smooth {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ContDiffOn ℝ ∞ L.c1 D.cdom :=
  h.2.2.2.2.2.2.2.1

/-- The coefficient `c2` is smooth on the time domain. -/
theorem LevelDataOK.c2_smooth {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ContDiffOn ℝ ∞ L.c2 D.cdom :=
  h.2.2.2.2.2.2.2.2.1

/-- The amplitude coefficient `ah` is smooth on the time domain. -/
theorem LevelDataOK.ah_smooth {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ContDiffOn ℝ ∞ ah D.cdom :=
  h.2.2.2.2.2.2.2.2.2.1

/-- The amplitude coefficient `bh` is smooth on the time domain. -/
theorem LevelDataOK.bh_smooth {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ContDiffOn ℝ ∞ bh D.cdom :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- The ramped amplitudes `PΘ` and `PΩ` vanish up to the planting time. -/
theorem LevelDataOK.products_zero {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ∀ t : ℝ, t ≤ D.tin → PΘ t = 0 ∧ PΩ t = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- All the identities that hold on the stage window: the covector, `kap = |ζ|²`, the coefficients
read off the flow map and the gradient below, `c1`, `c2`, `ah`, `bh`, the ramped amplitudes and the
two amplitude equations. -/
theorem LevelDataOK.onI {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2} {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ∀ t ∈ D.I,
      ζ t = TwoScale.covec (Minv t) L.p ∧ L.kap t = ‖ζ t‖ ^ 2 ∧
      (∀ k, L.cp k t = (TwoScale.metricC (Minv t) L.p) k ∧
        L.Gt k t = (TwoScale.gTilde (M t) (G t)) k ∧ L.e1t k t = (TwoScale.eTilde (Minv t) 0) k ∧
        ∀ l, L.Cm k l t = (TwoScale.metricC (Minv t) (e l)) k) ∧
      L.c1 t = inner ℝ (Jrot (ζ t)) (G t) ∧ L.c2 t = (ζ t) 0 ∧
      ah t * (L.kap t * L.sigma) = -L.c1 t ∧ bh t = L.sigma * L.c2 t ∧
      PΘ t = w t * Θ t ∧ PΩ t = w t * Ωh t ∧
      HasDerivWithinAt Θ (ah t * Ωh t) D.I t ∧ HasDerivWithinAt Ωh (bh t * Θ t) D.I t :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The bump `f` vanishes outside the unit ball. -/
theorem LevelDataOK.f_zero {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ∀ a : R2, 1 < ‖a‖ → f a = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- On the window the covector is `ζ = Minvᵀ p`. -/
theorem LevelDataOK.zeta_eq {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) {t : ℝ} (ht : t ∈ D.I) :
    ζ t = TwoScale.covec (Minv t) L.p :=
  (h.onI t ht).1

/-- On the window `kap = |ζ|²`. -/
theorem LevelDataOK.kap_eq {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) {t : ℝ} (ht : t ∈ D.I) :
    L.kap t = ‖ζ t‖ ^ 2 :=
  (h.onI t ht).2.1

/-- On the window the coefficients are read off the flow map: `cp` is the metric applied to `p`,
`Gt` the transported gradient below, `e1t` the transported unit vector and `Cm` the metric. -/
theorem LevelDataOK.coeffs_eq {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) {t : ℝ} (ht : t ∈ D.I) :
    ∀ k, L.cp k t = (TwoScale.metricC (Minv t) L.p) k ∧
      L.Gt k t = (TwoScale.gTilde (M t) (G t)) k ∧ L.e1t k t = (TwoScale.eTilde (Minv t) 0) k ∧
      ∀ l, L.Cm k l t = (TwoScale.metricC (Minv t) (e l)) k :=
  (h.onI t ht).2.2.1

/-- On the window `c1 = ⟨J ζ, G⟩`, the rotated covector against the gradient below. -/
theorem LevelDataOK.c1_eq {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) {t : ℝ} (ht : t ∈ D.I) :
    L.c1 t = inner ℝ (Jrot (ζ t)) (G t) :=
  (h.onI t ht).2.2.2.1

/-- On the window `c2 = ζ_0`. -/
theorem LevelDataOK.c2_eq {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) {t : ℝ} (ht : t ∈ D.I) :
    L.c2 t = (ζ t) 0 :=
  (h.onI t ht).2.2.2.2.1

/-- On the window `Θ' = ah Ωh`. -/
theorem LevelDataOK.theta_deriv {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) {t : ℝ} (ht : t ∈ D.I) :
    HasDerivWithinAt Θ (ah t * Ωh t) D.I t :=
  (h.onI t ht).2.2.2.2.2.2.2.2.2.1

/-- On the window `Ωh' = bh Θ`. -/
theorem LevelDataOK.omega_deriv {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) {t : ℝ} (ht : t ∈ D.I) :
    HasDerivWithinAt Ωh (bh t * Θ t) D.I t :=
  (h.onI t ht).2.2.2.2.2.2.2.2.2.2

/-- The temperature of level 0 is `PΘ(t) F(s) f(a / ℓ)`. -/
theorem LevelEqs.level0V {D : Frame} {L : LayerCoeffs} {PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair}
    (h : LevelEqs D L PΘ PΩ F f ah bh J Y) :
    lvV Y 0 = fun z ↦ PΘ z.1 * F z.2.1 * gLift D.ell f z :=
  h.1

/-- The vorticity of level 0 is `PΩ(t) F(s) f(a / ℓ)`. -/
theorem LevelEqs.level0W {D : Frame} {L : LayerCoeffs} {PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair}
    (h : LevelEqs D L PΘ PΩ F f ah bh J Y) :
    lvW Y 0 = fun z ↦ PΩ z.1 * F z.2.1 * gLift D.ell f z :=
  h.2.1

/-- Each level `1 ≤ n ≤ J` solves the forced amplitude system with the forcing `fPair L Y n` built
from the earlier levels. -/
theorem LevelEqs.solves {D : Frame} {L : LayerCoeffs} {PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair}
    (h : LevelEqs D L PΘ PΩ F f ah bh J Y) :
    ∀ n : ℕ, 1 ≤ n → n ≤ J → SolvesForced D ah bh (fPair L Y n) (yPair Y n) :=
  h.2.2

/-- A level family in order satisfies the level equations. -/
theorem LevelFamilyOK.eqs {D : Frame} {L : LayerCoeffs} {PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair}
    (h : LevelFamilyOK D L PΘ PΩ F f ah bh J Y) :
    LevelEqs D L PΘ PΩ F f ah bh J Y :=
  h.1

/-- Each level `n ≤ J` of a family in order is smooth on the slab and `s` periodic. -/
private theorem LevelFamilyOK.regular {D : Frame} {L : LayerCoeffs} {PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ}
    {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair}
    (h : LevelFamilyOK D L PΘ PΩ F f ah bh J Y) :
    ∀ n : ℕ, n ≤ J → ContDiffOn ℝ ∞ (lvV Y n) D.slab ∧ ContDiffOn ℝ ∞ (lvW Y n) D.slab ∧
      SPeriodic (lvV Y n) ∧ SPeriodic (lvW Y n) :=
  h.2

/-- The temperature of each level `n ≤ J` is smooth on the slab. -/
theorem LevelFamilyOK.smoothV {D : Frame} {L : LayerCoeffs} {PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair}
    (h : LevelFamilyOK D L PΘ PΩ F f ah bh J Y) {n : ℕ} (hn : n ≤ J) :
    ContDiffOn ℝ ∞ (lvV Y n) D.slab :=
  (h.regular n hn).1

/-- The vorticity of each level `n ≤ J` is smooth on the slab. -/
theorem LevelFamilyOK.smoothW {D : Frame} {L : LayerCoeffs} {PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair}
    (h : LevelFamilyOK D L PΘ PΩ F f ah bh J Y) {n : ℕ} (hn : n ≤ J) :
    ContDiffOn ℝ ∞ (lvW Y n) D.slab :=
  (h.regular n hn).2.1

/-- The level setting contains the layer data facts `LevelDataOK`. -/
theorem LevelSetting.data {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {J : ℕ} {Y : ℕ → LevelPair}
    (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh :=
  h.1

/-- The level setting contains the level family facts `LevelFamilyOK`. -/
theorem LevelSetting.family {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {J : ℕ} {Y : ℕ → LevelPair}
    (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    LevelFamilyOK D L PΘ PΩ F f ah bh J Y :=
  h.2

end AffineCore.Cascade
