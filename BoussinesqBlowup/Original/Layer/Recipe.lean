/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.Analysis.Calculus.PowerBounds

public import BoussinesqBlowup.Original.Layer.Objects
public import BoussinesqBlowup.Original.Hypotheses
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
import Mathlib.RingTheory.PiTensorProduct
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
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The recipe of a layer

The pieces of one layer and the error terms of Definition 4.6 of the paper. The seed `seedMode` is
ramped in and evolved into the main piece `mainPiece`, with the insertion force `insertionForce`
from the ramp's derivative. Each later piece is `Def46.nextPiece`, the Duhamel integral of minus the
error `Def46.Ft` that the pieces so far pass on, and `pieceFam` and `piece` build the family. The
error of a piece splits into the terms passed on (`Def46.FtTh`, `Def46.FtOmTrig`: the oscillating
quadratic interaction, the Taylor remainders of the background, the frozen velocity defect, envelope
transport and torques) and the good terms kept as force (`Def46.FgTh`, `Def46.FgOm`, `FgoodTh`,
`FgoodOm`).

The second half proves the algebra of realized presentations. `realTrig` realizes a presentation
written with sines, and the lemmas show that realization is linear (`realTrig_linear`,
`realPres2_linear`), turns products into products (`realTrig_mul`), commutes with derivatives
(`realTrig_presGrad`), and matches the approximate and frozen velocities with their presentations
(`uMpres_real`, `uFrPres_real`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Layer

namespace Pres2

/-- The sum `P 0 + ... + P (n - 1)` of a sequence of presentations. -/
@[expose] def sum (P : ℕ → Pres2) : ℕ → Pres2
  | 0 => zero
  | n + 1 => add (sum P n) (P n)

end Pres2

/-- Rewrites a vorticity presentation, realized with cosines, as one realized with sines
(`realTrig`), using `cos θ = sin(θ + π/2)` and `-sin θ = cos(θ + π/2)` slot by slot. -/
@[expose] def omToTrig (P : Analysis.Pres) : Analysis.Pres :=
  ⟨P.L, fun l s t x ↦ if s = 0 then -P.g l 1 t x else P.g l 0 t x⟩

/-- The inverse of `omToTrig`: rewrites a presentation realized with sines as a vorticity
presentation realized with cosines. -/
@[expose] def trigToOm (Q : Analysis.Pres) : Analysis.Pres :=
  ⟨Q.L, fun l q t x ↦ if q = 0 then Q.g l 1 t x else -Q.g l 0 t x⟩

/-- The slot `s` coefficient, in the sine form, of `a sin(θ + qπ/2) + b cos(θ + qπ/2)`. -/
@[expose] def requad (q : Fin 2) (a b : ℝ) (s : Fin 2) : ℝ :=
  if q = 0 then (if s = 0 then a else b) else (if s = 0 then -b else a)

/-- Differentiates every coefficient of a presentation in the direction `i`, leaving the phase
alone. -/
@[expose] def presGradCoeff (i : Fin 2) (P : Analysis.Pres) : Analysis.Pres :=
  ⟨P.L, fun l s t x ↦ pd i (P.g l s t) x⟩

/-- The presentation, in the sine form, of the derivative `∂ᵢ` of a realized presentation: the
coefficient derivatives plus the phase derivative `N l ∂ᵢX` moved between the two slots. -/
@[expose] def presGrad (X : ℝ → R2 → ℝ) (N : ℝ) (i : Fin 2) (P : Analysis.Pres) : Analysis.Pres :=
  ⟨P.L, fun l s t x ↦
    if s = 0 then pd i (P.g l 0 t) x - P.g l 1 t x * (N * l * pd i (X t) x)
    else pd i (P.g l 1 t) x + P.g l 0 t x * (N * l * pd i (X t) x)⟩

/-- The complex envelope of `∂ᵢ psiK`, namely `∂ᵢA + iN ∂ᵢφ A` with `A` the partial sum `parAK` of
`M + 1` terms. -/
@[expose] def uMenvC (M : ℕ) (N : ℝ) (φl : R2 → ℝ) (g : R2 → ℝ) (i : Fin 2) (x : R2) : ℂ :=
  pdC i (parAK N φl g M) x + Complex.I * N * (pd i φl x : ℂ) * parAK N φl g M x

/-- The sine and cosine coefficients of component `m` of the approximate velocity `uK` of one
packet, read off from `uMenvC`. -/
@[expose] def uMpacket (M : ℕ) (N : ℝ) (φl : R2 → ℝ) (g : R2 → ℝ) (m : Fin 2) (x : R2) : ℝ × ℝ :=
  if m = 0 then ((uMenvC M N φl g 1 x).im, -(uMenvC M N φl g 1 x).re)
  else (-(uMenvC M N φl g 0 x).im, (uMenvC M N φl g 0 x).re)

/-- The presentation, in the sine form, of component `m` of the approximate velocity `uMfun` of a
vorticity presentation. -/
@[expose]
def uMpres (M : ℕ) (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres) (m : Fin 2) : Analysis.Pres :=
  ⟨P.L, fun l s t x ↦ ∑ q : Fin 2,
    requad q (uMpacket M N (fun y ↦ l * X t y) (P.g l q t) m x).1
      (uMpacket M N (fun y ↦ l * X t y) (P.g l q t) m x).2 s⟩

/-- The presentation, in the sine form, of component `m` of the frozen plane-wave velocity `uFrFun`
of a vorticity presentation. -/
@[expose] def uFrPres (ξ : ℝ → R2) (P : Analysis.Pres) (m : Fin 2) : Analysis.Pres :=
  ⟨P.L, fun l s t x ↦ ∑ q : Fin 2,
    requad q (P.g l q t x * perp ((l : ℝ) • ξ t) m / ‖(l : ℝ) • ξ t‖ ^ 2) 0 s⟩

/-- The frozen plane-wave velocity of a vorticity presentation: the sum of `uFr` over harmonics and
slots, with the wave vector `ξ(t)` frozen at the origin. -/
@[expose]
def uFrFun (X : ℝ → R2 → ℝ) (N : ℝ) (ξ : ℝ → R2) (P : Analysis.Pres) (t : ℝ) (x : R2) : R2 :=
  ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
    uFr (ξ t) l (Pres2.phase X N l q t) (P.g l q t) x

namespace Def46

variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The partial sum `Z 1 + ... + Z n` of the first `n` pieces. -/
@[expose] def sumTo (Z : ℕ → Pres2) (n : ℕ) : Pres2 := Pres2.sum (fun i ↦ Z (i + 1)) n

/-- The quadratic interaction that piece `j` adds to the temperature equation,
`u_M(Z j) · ∇θ(Z 1 + ... + Z j) + u_M(Z 1 + ... + Z (j - 1)) · ∇θ(Z j)`, as a presentation with the
approximate velocity `u_M`. -/
@[expose] def quadTh (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.dot (fun m ↦ uMpres M R.X N (Z j).om m) (fun m ↦
      presGrad R.X N m (sumTo Z j).th))
    (Analysis.Pres.dot (fun m ↦ uMpres M R.X N (sumTo Z (j - 1)).om m) (fun m ↦
      presGrad R.X N m (Z j).th))

/-- The quadratic interaction that piece `j` adds to the vorticity equation, built as `quadTh` with
the vorticity in place of the temperature. -/
@[expose] def quadOm (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.dot (fun m ↦ uMpres M R.X N (Z j).om m)
      (fun m ↦ presGrad R.X N m (omToTrig (sumTo Z j).om)))
    (Analysis.Pres.dot (fun m ↦ uMpres M R.X N (sumTo Z (j - 1)).om m)
      (fun m ↦ presGrad R.X N m (omToTrig (Z j).om)))

/-- The oscillating harmonics of the quadratic interaction `quadTh`, passed on to the next piece. -/
@[expose] def FtTh_quad (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.Ppos (quadTh R N Z j)

/-- The background temperature gradient beyond its linear part, `∇(PMTh M - PMTh 1)`, against the
approximate velocity of piece `j`. -/
@[expose] def FtTh_taylor (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ pd 0 (B.PMTh M t) x - pd 0 (B.PMTh 1 t) x)
      (uMpres M R.X N (Z j).om 0))
    (Analysis.Pres.smulFun (fun t x ↦ pd 1 (B.PMTh M t) x - pd 1 (B.PMTh 1 t) x)
      (uMpres M R.X N (Z j).om 1))

/-- The background gradient at the origin `G` against the difference between the approximate
velocity of piece `j` and its frozen plane-wave velocity. -/
@[expose] def FtTh_frozen (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t _ ↦ B.G t 0)
      (Analysis.Pres.add (uMpres M R.X N (Z j).om 0)
        (Analysis.Pres.neg (uFrPres (R.xi N) (Z j).om 0))))
    (Analysis.Pres.smulFun (fun t _ ↦ B.G t 1)
      (Analysis.Pres.add (uMpres M R.X N (Z j).om 1)
        (Analysis.Pres.neg (uFrPres (R.xi N) (Z j).om 1))))

/-- The transport of the temperature envelopes of piece `j` by the background velocity beyond its
linear part, `PMU M - PMU 1`. -/
@[expose]
def FtTh_transport (_R : RecipeKin κ M B) (_N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0) (presGradCoeff 0 (Z j).th))
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1) (presGradCoeff 1 (Z j).th))

/-- The temperature error of piece `j` that is passed on to the next piece: quadratic, Taylor,
frozen and transport terms. -/
@[expose] def FtTh (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add (FtTh_quad R N Z j) (FtTh_taylor R N Z j))
    (FtTh_frozen R N Z j)) (FtTh_transport R N Z j)

/-- The oscillating harmonics of the vorticity quadratic interaction `quadOm`. -/
@[expose] def FtOm_quad (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.Ppos (quadOm R N Z j)

/-- The gradient of the degree `M` Taylor polynomial of the background vorticity against the
approximate velocity of piece `j`. -/
@[expose] def FtOm_taylor (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ pd 0 (B.PMOm M t) x) (uMpres M R.X N (Z j).om 0))
    (Analysis.Pres.smulFun (fun t x ↦ pd 1 (B.PMOm M t) x) (uMpres M R.X N (Z j).om 1))

/-- The transport of the vorticity envelopes of piece `j` by the background velocity beyond its
linear part. -/
@[expose]
def FtOm_transport (_R : RecipeKin κ M B) (_N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0)
      (presGradCoeff 0 (omToTrig (Z j).om)))
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1)
      (presGradCoeff 1 (omToTrig (Z j).om)))

/-- The torque from the curvature of the phase: `-κ` times the temperature coefficients times
`N l (∂₀X(x) - ∂₀X(0))`, in the cosine slot. -/
@[expose]
def FtOm_torqueCurv (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  ⟨(Z j).th.L, fun l s t x ↦ ∑ q : Fin 2,
    requad q 0 (-(κ * ((Z j).th.g l q t x * (N * l * (pd 0 (R.X t) x - pd 0 (R.X t) 0))))) s⟩

/-- The torque from the derivative of the envelope: `-κ ∂₀` of the temperature coefficients, in the
sine slot. -/
@[expose]
def FtOm_torqueEnv (_R : RecipeKin κ M B) (_N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  ⟨(Z j).th.L, fun l s t x ↦ ∑ q : Fin 2, requad q (-(κ * pd 0 ((Z j).th.g l q t) x)) 0 s⟩

/-- The vorticity error of piece `j` that is passed on, in the sine form: quadratic, Taylor,
transport and the two torque terms. -/
@[expose] def FtOmTrig (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add (Analysis.Pres.add
    (Analysis.Pres.add (Analysis.Pres.add (FtOm_quad R N Z j) (FtOm_taylor R N Z j))
    (FtOm_transport R N Z j)) (FtOm_torqueCurv R N Z j)) (FtOm_torqueEnv R N Z j)

/-- The error of piece `j` passed on to the next piece, temperature and vorticity parts as one
presentation. -/
@[expose] def Ft (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Pres2 :=
  ⟨FtTh R N Z j, trigToOm (FtOmTrig R N Z j)⟩

/-- The exact Biot-Savart velocity of the realized vorticity of a presentation at time `t`. -/
@[expose] def uEx (R : RecipeKin κ M B) (N : ℝ) (P : Pres2) (t : ℝ) : R2 → R2 :=
  biotSavart (Pres2.realOm R.X N P t)

/-- The approximate velocity `uMfun` of the vorticity of a presentation at time `t`. -/
@[expose] def uMf (R : RecipeKin κ M B) (N : ℝ) (P : Pres2) (t : ℝ) : R2 → R2 :=
  uMfun M R.X N P.om t

/-- The mean, the harmonic `0` part, of the temperature quadratic interaction, kept as force. -/
@[expose]
def FgTh_quad (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  Analysis.Pres.P0 (quadTh R N Z j) t x

/-- The velocity leak of piece `j`: the exact minus the approximate velocity of `Z j`, advecting the
temperature of the first `j` pieces. -/
@[expose]
def FgTh_leakSelf (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (fun y ↦ uEx R N (Z j) t y - uMf R N (Z j) t y) (Pres2.realTh R.X N (sumTo Z j) t) x

/-- The velocity leak of the older pieces: the exact minus the approximate velocity of the first
`j - 1` pieces, advecting the temperature of `Z j`. -/
@[expose]
def FgTh_leakOlder (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (fun y ↦ uEx R N (sumTo Z (j - 1)) t y - uMf R N (sumTo Z (j - 1)) t y)
    (Pres2.realTh R.X N (Z j) t) x

/-- The exact velocity of piece `j` advecting the background temperature, minus the approximate
velocity advecting its degree `M` Taylor polynomial. -/
@[expose]
def FgTh_brace (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (uEx R N (Z j) t) (B.Th t) x - advect (uMf R N (Z j) t) (B.PMTh M t) x

/-- The transport of the temperature of piece `j` by the Taylor remainder `U - PMU M` of the
background velocity. -/
@[expose]
def FgTh_transport (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (fun y ↦ B.U t y - B.PMU M t y) (Pres2.realTh R.X N (Z j) t) x

/-- The error from the truncated phase equation in the temperature of piece `j`: each coefficient
times `N l RX` against the cosine of its phase. -/
@[expose] def FgTh_RX (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  ∑ l ∈ Finset.range ((Z j).th.L + 1), ∑ q : Fin 2,
    (Z j).th.g l q t x * (N * l * R.RX t x) * Real.cos (Pres2.phase R.X N l q t x)

/-- The good temperature error of piece `j`, kept as force: mean quadratic term, the two velocity
leaks, the brace term, transport and the phase truncation term. -/
@[expose] def FgTh (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  FgTh_quad R N Z j t x + FgTh_leakSelf R N Z j t x + FgTh_leakOlder R N Z j t x +
    FgTh_brace R N Z j t x + FgTh_transport R N Z j t x + FgTh_RX R N Z j t x

/-- The mean, the harmonic `0` part, of the vorticity quadratic interaction. -/
@[expose]
def FgOm_quad (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  Analysis.Pres.P0 (quadOm R N Z j) t x

/-- The velocity leak of piece `j` advecting the vorticity of the first `j` pieces. -/
@[expose]
def FgOm_leakSelf (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (fun y ↦ uEx R N (Z j) t y - uMf R N (Z j) t y) (Pres2.realOm R.X N (sumTo Z j) t) x

/-- The velocity leak of the first `j - 1` pieces advecting the vorticity of `Z j`. -/
@[expose]
def FgOm_leakOlder (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (fun y ↦ uEx R N (sumTo Z (j - 1)) t y - uMf R N (sumTo Z (j - 1)) t y)
    (Pres2.realOm R.X N (Z j) t) x

/-- The exact velocity of piece `j` advecting the background vorticity, minus the approximate
velocity advecting its degree `M` Taylor polynomial. -/
@[expose]
def FgOm_brace (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (uEx R N (Z j) t) (B.Om t) x - advect (uMf R N (Z j) t) (B.PMOm M t) x

/-- The transport of the vorticity of piece `j` by the Taylor remainder `U - PMU M` of the
background velocity. -/
@[expose]
def FgOm_transport (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (fun y ↦ B.U t y - B.PMU M t y) (Pres2.realOm R.X N (Z j) t) x

/-- The error from the truncated phase equation in the vorticity of piece `j`. -/
@[expose] def FgOm_RX (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  -∑ l ∈ Finset.range ((Z j).om.L + 1), ∑ q : Fin 2,
    (Z j).om.g l q t x * (N * l * R.RX t x) * Real.sin (Pres2.phase R.X N l q t x)

/-- The good vorticity error of piece `j`, kept as force, the sum of the six terms as in `FgTh`. -/
@[expose] def FgOm (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  FgOm_quad R N Z j t x + FgOm_leakSelf R N Z j t x + FgOm_leakOlder R N Z j t x +
    FgOm_brace R N Z j t x + FgOm_transport R N Z j t x + FgOm_RX R N Z j t x

/-- The next Duhamel piece, the Duhamel integral of minus the error `Ft` passed on by piece `j`. -/
@[expose] def nextPiece (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Pres2 :=
  duhamel R N (Pres2.neg (Ft R N Z j))

end Def46

variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The seed of a layer: one temperature harmonic, `l = 1` in slot `0`, with coefficient
`-θ_seed f(x/ℓ)`, and no vorticity. -/
@[expose] def seedMode (Pr : Profiles) (p : LayerParams) : Pres2 :=
  ⟨⟨1, fun l q _ x ↦ if l = 1 ∧ q = 0 then -(p.thetaSeed * Pr.f (p.ell⁻¹ • x)) else 0⟩,
    Analysis.Pres.zero⟩

/-- The ramp `w(t) = w_b(Nprev (t - tIn))` that switches the layer on over the time `1/Nprev`. -/
@[expose]
def ramp (Pr : Profiles) (B : Background) (Nprev : ℝ) (t : ℝ) : ℝ := Pr.wb (Nprev * (t - B.tIn))

/-- The derivative `Nprev w_b'(Nprev (t - tIn))` of the ramp. -/
@[expose] def rampDeriv (Pr : Profiles) (B : Background) (Nprev : ℝ) (t : ℝ) : ℝ :=
  Nprev * deriv Pr.wb (Nprev * (t - B.tIn))

/-- The main piece: the seed evolved from `tIn` by `solOp`, multiplied by the ramp. -/
@[expose]
def mainPiece (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) : Pres2 :=
  Pres2.smulTime (ramp Pr B Nprev) (solOp R p.N B.tIn (seedMode Pr p))

/-- The insertion force: the evolved seed multiplied by the derivative of the ramp, the first force
of the layer. -/
@[expose]
def insertionForce (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) : Pres2 :=
  Pres2.smulTime (rampDeriv Pr B Nprev) (solOp R p.N B.tIn (seedMode Pr p))

/-- The family of the first `j` pieces: piece `0` is zero, piece `1` the main piece, piece `i + 1`
for `i ≥ 1` the Duhamel piece `nextPiece` of the family before it, and zero beyond `j`. -/
@[expose]
def pieceFam (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) : ℕ → (ℕ → Pres2)
  | 0 => fun _ ↦ Pres2.zero
  | j + 1 => fun i ↦
      if i ≤ j then pieceFam Pr p R Nprev j i
      else if i = j + 1 then
        (if j =
            0 then mainPiece Pr p R Nprev else Def46.nextPiece R p.N (pieceFam Pr p R Nprev j) j)
      else Pres2.zero

/-- The `j`-th piece of the layer. -/
@[expose]
def piece (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (j : ℕ) : Pres2 :=
  pieceFam Pr p R Nprev j j

/-- The error passed on by piece `j` of the layer. -/
@[expose]
def Ftilde (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (j : ℕ) : Pres2 :=
  Def46.Ft R p.N (pieceFam Pr p R Nprev j) j

/-- The good temperature force of piece `j`: the realized insertion force for `j = 0` and `FgTh`
otherwise. -/
@[expose] def FgoodTh (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (j : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  if j = 0 then Pres2.realTh R.X p.N (insertionForce Pr p R Nprev) t x
  else Def46.FgTh R p.N (pieceFam Pr p R Nprev j) j t x

/-- The good vorticity force of piece `j`: the realized insertion force for `j = 0` and `FgOm`
otherwise. -/
@[expose] def FgoodOm (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (j : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  if j = 0 then Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
  else Def46.FgOm R p.N (pieceFam Pr p R Nprev j) j t x

/-- Λ is read off at the landing time `T`: `e^Λ = growth(T)`. -/
@[expose] def ReadsOffLambda (p : LayerParams) (R : RecipeKin κ M B) (T : ℝ) : Prop :=
  Real.exp p.Λ = R.growth T

/-- The seed amplitude is the parked amplitude times `N^(-(m₀ + β))`. -/
theorem thetaSeed_eq (p : LayerParams) :
    p.thetaSeed = p.thetaPark * p.N ^ (-((p.m0 : ℝ) + p.β)) := by
  have hN : 0 < p.N := Real.exp_pos _
  unfold LayerParams.thetaSeed LayerParams.thetaPark
  rw [← Real.rpow_add hN]
  congr 1
  ring

/-- The seed amplitude is the parked amplitude times `e^(-Λ)`, and the parked amplitude is
nonnegative. -/
theorem thetaSeed_eq_exp (p : LayerParams) :
    p.thetaSeed = p.thetaPark * Real.exp (-p.Λ) ∧ 0 ≤ p.thetaPark := by
  have hN : p.N = Real.exp (p.Λ / (p.m0 + p.β)) := rfl
  have hmb : ((p.m0 : ℝ) + p.β) ≠ 0 := by have := p.β_pos; positivity
  have hpow : p.N ^ (-(((p.m0 : ℝ)) + p.β)) = Real.exp (-p.Λ) := by
    rw [hN, ← Real.exp_mul, show p.Λ / (((p.m0 : ℝ)) + p.β) *
        -(((p.m0 : ℝ)) + p.β) = -p.Λ by field_simp]
  refine ⟨by rw [thetaSeed_eq p, hpow], ?_⟩
  unfold LayerParams.thetaPark
  exact Real.rpow_nonneg (Real.exp_pos _).le _

/-- The ramp vanishes up to `tIn` and equals one from `tIn + 1/Nprev` on. -/
theorem ramp_flat (Pr : Profiles) (B : Background) (Nprev : ℝ) (hN : 0 < Nprev) (t : ℝ) :
    (t ≤ B.tIn → ramp Pr B Nprev t = 0) ∧ (B.tIn + Nprev⁻¹ ≤ t → ramp Pr B Nprev t = 1) := by
  unfold ramp
  constructor
  · intro h
    apply Pr.hw.zero
    nlinarith
  · intro h
    apply Pr.hw.one
    have h1 : Nprev⁻¹ ≤ t - B.tIn := by linarith
    calc (1 : ℝ) = Nprev * Nprev⁻¹ := (mul_inv_cancel₀ hN.ne').symm
      _ ≤ Nprev * (t - B.tIn) := by gcongr

/-- The ramp is smooth with derivative `rampDeriv`. -/
theorem ramp_hasDerivAt (Pr : Profiles) (B : Background) (Nprev : ℝ) (t : ℝ) :
    ContDiff ℝ ∞ (ramp Pr B Nprev) ∧ HasDerivAt (ramp Pr B Nprev) (rampDeriv Pr B Nprev t) t := by
  have hg : HasDerivAt (fun t ↦ Nprev * (t - B.tIn)) Nprev t := by cas
  constructor
  · exact Pr.hw.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  · have hd : HasDerivAt Pr.wb (deriv Pr.wb (Nprev * (t - B.tIn))) (Nprev * (t - B.tIn)) :=
      ((Pr.hw.smooth.differentiable (by simp)).differentiableAt).hasDerivAt
    unfold ramp rampDeriv
    rw [mul_comm]
    exact hd.comp t hg

/-- The derivative of the ramp lies in `[0, 2 Nprev]` and vanishes outside
`[tIn, tIn + 1/Nprev]`. -/
theorem rampDeriv_bound (Pr : Profiles) (B : Background) (Nprev : ℝ) (hN : 0 < Nprev) (t : ℝ) :
    0 ≤ rampDeriv Pr B Nprev t ∧ rampDeriv Pr B Nprev t ≤ 2 * Nprev ∧
      ((t < B.tIn ∨ B.tIn + Nprev⁻¹ < t) → rampDeriv Pr B Nprev t = 0) := by
  unfold rampDeriv
  obtain ⟨h0, h2⟩ := Pr.hw.deriv_range (Nprev * (t - B.tIn))
  refine ⟨mul_nonneg hN.le h0, by nlinarith, ?_⟩
  intro ht
  rcases ht with ht | ht
  · have hs : Nprev * (t - B.tIn) < 0 := by nlinarith
    have hev : Pr.wb =ᶠ[nhds (Nprev * (t - B.tIn))] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hs) fun y hy ↦ Pr.hw.zero y (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const, mul_zero]
  · have hs : 1 < Nprev * (t - B.tIn) := by
      have h1 : Nprev⁻¹ < t - B.tIn := by linarith
      calc (1 : ℝ) = Nprev * Nprev⁻¹ := (mul_inv_cancel₀ hN.ne').symm
        _ < Nprev * (t - B.tIn) := by gcongr
    have hev : Pr.wb =ᶠ[nhds (Nprev * (t - B.tIn))] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun y hy ↦ Pr.hw.one y (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const, mul_zero]

/-- The family of the first `j` pieces agrees with `piece i` for `i ≤ j` and is zero for `i > j`. -/
theorem pieceFam_stable (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) :
    ∀ j i : ℕ, (i ≤ j → pieceFam Pr p R Nprev j i = piece Pr p R Nprev i) ∧
      (j < i → pieceFam Pr p R Nprev j i = Pres2.zero) := by
  intro j
  induction j with
  | zero =>
      intro i
      refine ⟨fun hi ↦ ?_, fun _ ↦ rfl⟩
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rfl
  | succ j ih =>
      intro i
      refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le hi with h | h
        · have h' : i ≤ j := Nat.lt_succ_iff.mp h
          have hs : pieceFam Pr p R Nprev (j + 1) i = pieceFam Pr p R Nprev j i := by
            simp only [pieceFam, ite_eq_left h']
          rw [hs]
          exact (ih i).1 h'
        · subst h
          rfl
      · have h1 : ¬ i ≤ j := by omega
        have h2 : i ≠ j + 1 := by omega
        simp only [pieceFam, ite_eq_right h1, ite_eq_right h2]

/-- Piece `0` is zero, piece `1` is the main piece, and for `j ≥ 1` piece `j + 1` is the Duhamel
integral of `-Ftilde j`. -/
theorem piece_succ (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) :
    piece Pr p R Nprev 0 = Pres2.zero ∧ piece Pr p R Nprev 1 = mainPiece Pr p R Nprev ∧
      ∀ j, 1 ≤ j → piece Pr p R Nprev (j + 1) =
        duhamel R p.N (Pres2.neg (Ftilde Pr p R Nprev j)) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [piece, pieceFam]
  · intro j hj
    have hj0 : j ≠ 0 := by omega
    simp [piece, pieceFam, Ftilde, Def46.nextPiece, hj0]

/-- The function realized by a presentation in the sine form, `∑ g_{l,s} sin(N l X + s π/2)`. -/
@[expose] def realTrig (X : ℝ → R2 → ℝ) (N : ℝ) (Q : Analysis.Pres) (t : ℝ) (x : R2) : ℝ :=
  ∑ l ∈ Finset.range (Q.L + 1), ∑ s : Fin 2, Q.g l s t x * Real.sin (Pres2.phase X N l s t x)

/-- Realizing a vorticity presentation equals realizing its sine form `omToTrig`, and `trigToOm`
goes back. -/
theorem realTrig_omToTrig (X : ℝ → R2 → ℝ) (N : ℝ) (P : Pres2) (Q : Analysis.Pres)
    (t : ℝ) (x : R2) :
    Pres2.realOm X N P t x = realTrig X N (omToTrig P.om) t x ∧
      Pres2.realOm X N ⟨P.th, trigToOm Q⟩ t x = realTrig X N Q t x := by
  constructor
  · unfold Pres2.realOm realTrig omToTrig
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Fin.sum_univ_two, Pres2.phase, Analysis.slotPhase, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two]
    ring
  · unfold Pres2.realOm realTrig trigToOm
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Fin.sum_univ_two, Pres2.phase, Analysis.slotPhase, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two]
    ring

/-- Summing the padded coefficients `coef` up to any `L' ≥ L` gives the same as summing the
coefficients up to `L`. Used for the additivity of `realTrig`. -/
private theorem realTrig_linear_aux1 (P : Analysis.Pres) (L' : ℕ) (hL : P.L ≤ L') (t : ℝ) (x : R2)
    (F : ℕ → Fin 2 → ℝ) :
    ∑ l ∈ Finset.range (L' + 1), ∑ s : Fin 2, P.coef l s t x * F l s =
      ∑ l ∈ Finset.range (P.L + 1), ∑ s : Fin 2, P.g l s t x * F l s := by
  symm
  refine Finset.sum_subset_zero_on_sdiff
      (Finset.range_subset_range.2 (by omega : P.L + 1 ≤ L' + 1)) ?_ ?_
  · intro l hl
    simp only [Finset.mem_sdiff, Finset.mem_range] at hl
    simp [Analysis.Pres.coef, show ¬ l ≤ P.L by omega]
  · intro l hl
    simp only [Finset.mem_range] at hl
    simp [Analysis.Pres.coef, show l ≤ P.L by omega]

/-- `realTrig` turns the sum of presentations into the sum of functions. -/
private theorem realTrig_linear_aux_add (X : ℝ → R2 → ℝ) (N : ℝ) (P Q : Analysis.Pres)
    (t : ℝ) (x : R2) :
    realTrig X N (Analysis.Pres.add P Q) t x = realTrig X N P t x + realTrig X N Q t x := by
  simp only [realTrig, Analysis.Pres.add, add_mul, Finset.sum_add_distrib]
  rw [realTrig_linear_aux1 P (max P.L Q.L) (le_max_left _ _) t x,
    realTrig_linear_aux1 Q (max P.L Q.L) (le_max_right _ _) t x]

/-- `realTrig` turns negation into negation. -/
private theorem realTrig_linear_aux_neg (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres)
    (t : ℝ) (x : R2) :
    realTrig X N (Analysis.Pres.neg P) t x = -realTrig X N P t x := by
  simp only [realTrig, Analysis.Pres.neg, neg_mul, Finset.sum_neg_distrib]

/-- `realTrig` commutes with multiplication of the coefficients by a function `a(t, x)`. -/
private theorem realTrig_linear_aux_smul (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres)
    (a : ℝ → R2 → ℝ) (t : ℝ)
    (x : R2) : realTrig X N (Analysis.Pres.smulFun a P) t x = a t x * realTrig X N P t x := by
  simp only [realTrig, Analysis.Pres.smulFun, mul_assoc, ← Finset.mul_sum]

/-- `realTrig` is linear in the presentation, and it splits into the realization of the oscillating
harmonics `Ppos` plus the mean `P0`. -/
theorem realTrig_linear (X : ℝ → R2 → ℝ) (N : ℝ) (P Q : Analysis.Pres) (a : ℝ → R2 → ℝ)
    (t : ℝ) (x : R2) :
    realTrig X N (Analysis.Pres.add P Q) t x = realTrig X N P t x + realTrig X N Q t x ∧
    realTrig X N (Analysis.Pres.neg P) t x = -realTrig X N P t x ∧
    realTrig X N (Analysis.Pres.smulFun a P) t x = a t x * realTrig X N P t x ∧
    realTrig X N P t x = realTrig X N (Analysis.Pres.Ppos P) t x + Analysis.Pres.P0 P t x := by
  refine ⟨realTrig_linear_aux_add X N P Q t x, realTrig_linear_aux_neg X N P t x,
    realTrig_linear_aux_smul X N P a t x, ?_⟩
  simp only [realTrig, Analysis.Pres.Ppos, Analysis.Pres.P0]
  rw [Finset.sum_range_succ' _ P.L, Finset.sum_range_succ' _ P.L]
  simp [Analysis.slotPhase, Fin.sum_univ_two, Pres2.phase]

/-- The realized vorticity of a sum of presentations is the sum. -/
private theorem realPres2_linear_aux_omadd (X : ℝ → R2 → ℝ) (N : ℝ) (P Q : Pres2) (t : ℝ) (x : R2) :
    Pres2.realOm X N (Pres2.add P Q) t x = Pres2.realOm X N P t x + Pres2.realOm X N Q t x := by
  have h1 := realTrig_linear_aux1 P.om (max P.om.L Q.om.L) (le_max_left _ _) t x
    (fun l q ↦ Real.cos (Pres2.phase X N l q t x))
  have h2 := realTrig_linear_aux1 Q.om (max P.om.L Q.om.L) (le_max_right _ _) t x
    (fun l q ↦ Real.cos (Pres2.phase X N l q t x))
  beta_reduce at h1 h2
  simp only [Pres2.realOm, Pres2.add, Analysis.Pres.add, add_mul, Finset.sum_add_distrib]
  rw [h1, h2]

/-- The realized temperature of `Pres2.sum F n` is the sum of the realized temperatures. -/
theorem realPres2_linear_aux_thsum (X : ℝ → R2 → ℝ) (N : ℝ) (F : ℕ → Pres2) (t : ℝ) (x : R2) :
    ∀ n : ℕ, Pres2.realTh X N (Pres2.sum F n) t x = ∑ i ∈ Finset.range n, Pres2.realTh X N (F i) t x
  | 0 => by simp [Pres2.sum, Pres2.zero, Pres2.realTh, Analysis.Pres.zero]
  | n + 1 => by
      rw [Pres2.sum, Finset.sum_range_succ, ← realPres2_linear_aux_thsum X N F t x n]
      exact realTrig_linear_aux_add X N _ _ t x

/-- The realized vorticity of `Pres2.sum F n` is the sum of the realized vorticities. -/
theorem realPres2_linear_aux_omsum (X : ℝ → R2 → ℝ) (N : ℝ) (F : ℕ → Pres2) (t : ℝ) (x : R2) :
    ∀ n : ℕ, Pres2.realOm X N (Pres2.sum F n) t x = ∑ i ∈ Finset.range n, Pres2.realOm X N (F i) t x
  | 0 => by simp [Pres2.sum, Pres2.zero, Pres2.realOm, Analysis.Pres.zero]
  | n + 1 => by
      rw [Pres2.sum, Finset.sum_range_succ, ← realPres2_linear_aux_omsum X N F t x n]
      exact realPres2_linear_aux_omadd X N _ _ t x

/-- Realization of temperature and vorticity is linear: it respects sums, negation, finite sums and
multiplication by a function of time. -/
theorem realPres2_linear (X : ℝ → R2 → ℝ) (N : ℝ) (P Q : Pres2) (F : ℕ → Pres2) (n : ℕ) (w : ℝ → ℝ)
    (t : ℝ) (x : R2) :
    Pres2.realTh X N (Pres2.add P Q) t x = Pres2.realTh X N P t x + Pres2.realTh X N Q t x ∧
    Pres2.realOm X N (Pres2.add P Q) t x = Pres2.realOm X N P t x + Pres2.realOm X N Q t x ∧
    Pres2.realTh X N (Pres2.neg P) t x = -Pres2.realTh X N P t x ∧
    Pres2.realOm X N (Pres2.neg P) t x = -Pres2.realOm X N P t x ∧
    Pres2.realTh X N (Pres2.sum F n) t x = ∑ i ∈ Finset.range n, Pres2.realTh X N (F i) t x ∧
    Pres2.realOm X N (Pres2.sum F n) t x = ∑ i ∈ Finset.range n, Pres2.realOm X N (F i) t x ∧
    Pres2.realTh X N (Pres2.smulTime w P) t x = w t * Pres2.realTh X N P t x ∧
    Pres2.realOm X N (Pres2.smulTime w P) t x = w t * Pres2.realOm X N P t x := by
  refine ⟨realTrig_linear_aux_add X N P.th Q.th t x, realPres2_linear_aux_omadd X N P Q t x,
    realTrig_linear_aux_neg X N P.th t x, ?_, realPres2_linear_aux_thsum X N F t x n,
    realPres2_linear_aux_omsum X N F t x n,
      realTrig_linear_aux_smul X N P.th (fun t _ ↦ w t) t x, ?_⟩
  · simp only [Pres2.realOm, Pres2.neg, Analysis.Pres.neg, neg_mul, Finset.sum_neg_distrib]
  · simp only [Pres2.realOm, Pres2.smulTime, Analysis.Pres.smulFun, mul_assoc, ← Finset.mul_sum]

/-- Moves the two inner sums of a fourfold finite sum to the outside. Used in
`realTrig_mul_aux_mul`. -/
private theorem realTrig_mul_aux_comm {A C E : Finset ℕ} (F : ℕ → Fin 2 → ℕ → ℕ → ℝ) :
    ∑ l ∈ A, ∑ s : Fin 2, ∑ l₁ ∈ C, ∑ l₂ ∈ E, F l s l₁ l₂ =
      ∑ l₁ ∈ C, ∑ l₂ ∈ E, ∑ l ∈ A, ∑ s : Fin 2, F l s l₁ l₂ := by
  calc ∑ l ∈ A, ∑ s : Fin 2, ∑ l₁ ∈ C, ∑ l₂ ∈ E, F l s l₁ l₂
      = ∑ l ∈ A, ∑ l₁ ∈ C, ∑ s : Fin 2, ∑ l₂ ∈ E, F l s l₁ l₂ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ l₁ ∈ C, ∑ l ∈ A, ∑ s : Fin 2, ∑ l₂ ∈ E, F l s l₁ l₂ := Finset.sum_comm
    _ = ∑ l₁ ∈ C, ∑ l ∈ A, ∑ l₂ ∈ E, ∑ s : Fin 2, F l s l₁ l₂ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ l₁ ∈ C, ∑ l₂ ∈ E, ∑ l ∈ A, ∑ s : Fin 2, F l s l₁ l₂ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Rewrites the sine and cosine of the difference harmonic `|l₁ - l₂|` as the sine and cosine of
`N l₁ X - N l₂ X`, with the sign of `l₁ - l₂` on the sine. -/
private theorem realTrig_mul_aux_abs (N X : ℝ) (l₁ l₂ : ℕ) :
    (∀ m : ℝ, (((l₁ : ℤ) - l₂).sign : ℝ) * m / 2 * Real.sin (N * (((l₁ : ℤ) - l₂).natAbs : ℕ) * X) =
        m / 2 * Real.sin (N * l₁ * X - N * l₂ * X)) ∧
      Real.cos (N * (((l₁ : ℤ) - l₂).natAbs : ℕ) * X) = Real.cos (N * l₁ * X - N * l₂ * X) := by
  rcases Nat.lt_trichotomy l₁ l₂ with h | h | h
  · have h1 : ((l₁ : ℤ) - l₂).natAbs = l₂ - l₁ := by omega
    have h2 : ((l₁ : ℤ) - l₂).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
    have h3 : N * l₁ * X - N * l₂ * X = -(N * ((l₂ : ℝ) - l₁) * X) := by ring
    rw [h1, h2, Nat.cast_sub h.le, h3, Real.sin_neg, Real.cos_neg]
    push_cast
    exact ⟨fun m ↦ by ring, rfl⟩
  · subst h
    simp
  · have h1 : ((l₁ : ℤ) - l₂).natAbs = l₁ - l₂ := by omega
    have h2 : ((l₁ : ℤ) - l₂).sign = 1 := Int.sign_eq_one_of_pos (by omega)
    have h3 : N * l₁ * X - N * l₂ * X = N * ((l₁ : ℝ) - l₂) * X := by ring
    rw [h1, h2, Nat.cast_sub h.le, h3]
    push_cast
    exact ⟨fun m ↦ by ring, rfl⟩

/-- The realized product presentation `Pres.mul P Q` is the product of the realizations, by the
product to sum formulas. -/
private theorem realTrig_mul_aux_mul (X : ℝ → R2 → ℝ) (N : ℝ) (P Q : Analysis.Pres)
    (t : ℝ) (x : R2) :
    realTrig X N (Analysis.Pres.mul P Q) t x = realTrig X N P t x * realTrig X N Q t x := by
  unfold realTrig
  rw [Finset.sum_mul_sum]
  conv_lhs => simp only [Analysis.Pres.mul, Finset.sum_mul]
  rw [realTrig_mul_aux_comm]
  refine Finset.sum_congr rfl fun l₁ h₁ ↦ Finset.sum_congr rfl fun l₂ h₂ ↦ ?_
  simp only [Finset.mem_range] at h₁ h₂
  have hA : l₁ + l₂ ∈ Finset.range (P.L + Q.L + 1) := Finset.mem_range.2 (by omega)
  have hB : ((l₁ : ℤ) - l₂).natAbs ∈ Finset.range (P.L + Q.L + 1) := Finset.mem_range.2 (by omega)
  simp only [Fin.sum_univ_two, Fin.isValue, ite_true, show ((1 : Fin 2) = 0) =
      False by decide, ite_false,
    add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hA,
      ite_eq_left hB]
  obtain ⟨hs, hc⟩ := realTrig_mul_aux_abs N (X t x) l₁ l₂
  simp only [Pres2.phase, Analysis.slotPhase, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, zero_mul, one_mul, add_zero, Real.sin_add_pi_div_two, hs, hc]
  push_cast
  rw [show N * ((l₁ : ℝ) + l₂) * X t x = N * l₁ * X t x + N * l₂ * X t x by ring]
  simp only [Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]
  ring

/-- Realization turns products of presentations into products and the dot product `Pres.dot` into
the dot product of the realized vectors. -/
theorem realTrig_mul (X : ℝ → R2 → ℝ) (N : ℝ) (P Q : Analysis.Pres) (U V : Fin 2 → Analysis.Pres)
    (t : ℝ) (x : R2) :
    realTrig X N (Analysis.Pres.mul P Q) t x = realTrig X N P t x * realTrig X N Q t x ∧
    realTrig X N (Analysis.Pres.dot U V) t x = ∑ m : Fin 2,
      realTrig X N (U m) t x * realTrig X N (V m) t x := by
  refine ⟨realTrig_mul_aux_mul X N P Q t x, ?_⟩
  simp [Analysis.Pres.dot, realTrig_linear_aux_add, realTrig_mul_aux_mul, Fin.sum_univ_two]

/-- The derivative `∂ᵢ sin(a g + b) = cos(a g + b) a ∂ᵢg`. -/
private theorem realTrig_presGrad_aux_sin (g : R2 → ℝ) (hg : Differentiable ℝ g)
    (a b : ℝ) (i : Fin 2)
    (x : R2) : ∂[i] (fun y ↦ Real.sin (a * g y + b)) x =
      Real.cos (a * g x + b) * (a * ∂[i] g x) := by
  have h := (((hg x).hasFDerivAt.const_mul a).add_const b).sin
  simp only [PDE.partialDeriv, h.fderiv]
  simp [smul_eq_mul]

/-- The derivative `∂ᵢ` of a realized presentation is the realization of `presGrad`, for a
differentiable phase and coefficients. -/
private theorem realTrig_presGrad_aux1 (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres)
    (t : ℝ) (i : Fin 2)
    (hX : Differentiable ℝ (X t)) (hP : ∀ l (s : Fin 2), Differentiable ℝ (P.g l s t)) (x : R2) :
    pd i (realTrig X N P t) x = realTrig X N (presGrad X N i P) t x := by
  have hsin : ∀ (l : ℕ) (s : Fin 2),
      Differentiable ℝ (fun y ↦ Real.sin (N * l * X t y + Analysis.slotPhase s)) :=
    fun l s ↦ ((hX.const_mul (N * l)).add_const (Analysis.slotPhase s)).sin
  have hterm : ∀ (l : ℕ) (s : Fin 2),
      Differentiable ℝ (fun y ↦ P.g l s t y * Real.sin (N * l * X t y + Analysis.slotPhase s)) :=
    fun l s ↦ (hP l s).mul (hsin l s)
  have hreal : realTrig X N P t = fun y ↦ ∑ l ∈ Finset.range (P.L + 1), ∑ s : Fin 2,
      P.g l s t y * Real.sin (N * l * X t y + Analysis.slotPhase s) := rfl
  change ∂[i] (realTrig X N P t) x = _
  rw [hreal, Analysis.partialDeriv_finset_sum _ _ (fun l _ ↦ by fun_prop)]
  simp only [realTrig]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Analysis.partialDeriv_finset_sum _ _ (fun s _ ↦ hterm l s)]
  simp only [Fin.sum_univ_two]
  rw [PDE.Analysis.partialDeriv_mul_eq (hP l 0) (hsin l 0),
    PDE.Analysis.partialDeriv_mul_eq (hP l 1) (hsin l 1)]
  beta_reduce
  rw [realTrig_presGrad_aux_sin _ hX, realTrig_presGrad_aux_sin _ hX]
  simp only [Fin.isValue, presGrad, pd_eq_partialDeriv, Pres2.phase, ite_true,
    show ((1 : Fin 2) = 0) = False by decide, ite_false, Analysis.slotPhase,
      Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero, Real.sin_add_pi_div_two,
    Real.cos_add_pi_div_two]
  ring

/-- The derivative of a realized presentation is the realization of `presGrad`, which in turn is the
realized coefficient derivatives plus the terms carrying the phase derivative `N l ∂ᵢX`. -/
theorem realTrig_presGrad (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres) (t : ℝ) (i : Fin 2)
    (hX : Differentiable ℝ (X t)) (hP : ∀ l (s : Fin 2), Differentiable ℝ (P.g l s t)) (x : R2) :
    pd i (realTrig X N P t) x = realTrig X N (presGrad X N i P) t x ∧
    realTrig X N (presGrad X N i P) t x = realTrig X N (presGradCoeff i P) t x +
      ∑ l ∈ Finset.range (P.L + 1),
        (P.g l 0 t x * (N * l * pd i (X t) x) * Real.cos (Pres2.phase X N l 0 t x)
          - P.g l 1 t x * (N * l * pd i (X t) x) * Real.sin (Pres2.phase X N l 0 t x)) := by
  refine ⟨realTrig_presGrad_aux1 X N P t i hX hP x, ?_⟩
  simp only [realTrig, presGrad, presGradCoeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Fin.sum_univ_two, Fin.isValue, ite_true, show ((1 : Fin 2) = 0) =
      False by decide, ite_false,
    Pres2.phase, Analysis.slotPhase, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, zero_mul,
    one_mul, add_zero, Real.sin_add_pi_div_two]
  ring

/-- The derivative of `Re(A e^(i(Nφ + ϑ)))` in the direction `eᵢ` is
`Re(e^(i(Nφ + ϑ)) (∂ᵢA + iN ∂ᵢφ A))`. -/
private theorem uMpres_real_aux1 (N ϑ : ℝ) (φl : R2 → ℝ) (A : R2 → ℂ) (x : R2) (i : Fin 2)
    (hφ : DifferentiableAt ℝ φl x) (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ (fun y ↦ (A y * Complex.exp (Complex.I * ((N * φl y + ϑ : ℝ) : ℂ))).re) x (e i) =
      (Complex.exp (Complex.I * ((N * φl x + ϑ : ℝ) : ℂ)) *
        (fderiv ℝ A x (e i) + Complex.I * N * (fderiv ℝ φl x (e i) : ℂ) * A x)).re := by
  have h1 : HasFDerivAt (fun y ↦ N * φl y + ϑ) (N • fderiv ℝ φl x) x :=
    (hφ.hasFDerivAt.const_mul N).add_const ϑ
  have h2 : HasFDerivAt (fun y ↦ ((N * φl y + ϑ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (N • fderiv ℝ φl x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h1
  have h3 : HasFDerivAt (fun y ↦ Complex.I * ((N * φl y + ϑ : ℝ) : ℂ))
      (Complex.I • Complex.ofRealCLM.comp (N • fderiv ℝ φl x)) x := h2.const_mul Complex.I
  have h4 := h3.cexp
  have h5 : HasFDerivAt (fun y ↦ A y * Complex.exp (Complex.I * ((N * φl y + ϑ : ℝ) : ℂ))) _ x :=
    hA.hasFDerivAt.mul h4
  have h6 : HasFDerivAt (fun y ↦
      (A y * Complex.exp (Complex.I * ((N * φl y + ϑ : ℝ) : ℂ))).re) _ x :=
    Complex.reCLM.hasFDerivAt.comp x h5
  rw [h6.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, add_apply,
    smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  congr 1
  push_cast
  ring

/-- `∂ᵢ psiK` in terms of the complex envelope `uMenvC`: its real part against the cosine of the
phase minus its imaginary part against the sine. -/
private theorem uMpres_real_aux2 (N ϑ : ℝ) (φl g : R2 → ℝ) (M : ℕ) (x : R2) (i : Fin 2)
    (hφ : Differentiable ℝ φl) (hA : Differentiable ℝ (parAK N φl g M)) :
    pd i (psiK N φl ϑ g M) x =
      (uMenvC M N φl g i x).re * Real.cos (N * φl x + ϑ) -
        (uMenvC M N φl g i x).im * Real.sin (N * φl x + ϑ) := by
  unfold pd psiK
  rw [uMpres_real_aux1 N ϑ φl _ x i (hφ x) (hA x)]
  have hexp : Complex.exp (Complex.I * ((N * φl x + ϑ : ℝ) : ℂ)) =
      (Real.cos (N * φl x + ϑ) : ℂ) + (Real.sin (N * φl x + ϑ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp]
  unfold uMenvC pdC pd
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- The two components of the approximate velocity `uK` of a packet, written with the sine and
cosine of its phase. -/
private theorem uMpres_real_aux3 (N ϑ : ℝ) (φl g : R2 → ℝ) (M : ℕ) (x : R2)
    (hφ : Differentiable ℝ φl) (hA : Differentiable ℝ (parAK N φl g M)) :
    uK N φl ϑ g M x 0 = (uMenvC M N φl g 1 x).im * Real.sin (N * φl x + ϑ) +
        (-(uMenvC M N φl g 1 x).re) * Real.cos (N * φl x + ϑ) ∧
      uK N φl ϑ g M x 1 = (-(uMenvC M N φl g 0 x).im) * Real.sin (N * φl x + ϑ) +
        (uMenvC M N φl g 0 x).re * Real.cos (N * φl x + ϑ) := by
  unfold uK perpGrad
  constructor
  · simp [e, uMpres_real_aux2 N ϑ φl g M x 1 hφ hA]
    ring
  · simp [e, uMpres_real_aux2 N ϑ φl g M x 0 hφ hA]
    ring

/-- Component `m` of the approximate velocity `uMfun` of a vorticity presentation is the realization
of `uMpres`. -/
theorem uMpres_real (M : ℕ) (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres) (t : ℝ)
    (hX : Differentiable ℝ (X t))
    (hA : ∀ (l : ℕ) (q : Fin 2), Differentiable ℝ (parAK N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) M))
    (m : Fin 2) (x : R2) :
    uMfun M X N P t x m = realTrig X N (uMpres M X N P m) t x := by
  unfold uMfun realTrig uMpres
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hφ : Differentiable ℝ (fun y ↦ (l : ℝ) * X t y) := hX.const_mul _
  have hph : ∀ q : Fin 2, N * ((l : ℝ) * X t x) + Analysis.slotPhase q =
      Pres2.phase X N l q t x := by
    intro q; simp only [Pres2.phase]; ring
  have hm : m = 0 ∨ m = 1 := by fin_cases m <;> simp
  rcases hm with rfl | rfl
  · simp only [Fin.sum_univ_two, Fin.isValue, (uMpres_real_aux3 N _ _ _ M x hφ (hA l 0)).1,
      (uMpres_real_aux3 N _ _ _ M x hφ (hA l 1)).1, hph, uMpacket, requad, ite_true,
      show ((1 : Fin 2) = 0) = False by decide, ite_false]
    simp only [Pres2.phase, Analysis.slotPhase, Fin.val_zero, Fin.val_one,
        Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul, add_zero, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    ring
  · simp only [Fin.sum_univ_two, Fin.isValue, (uMpres_real_aux3 N _ _ _ M x hφ (hA l 0)).2,
      (uMpres_real_aux3 N _ _ _ M x hφ (hA l 1)).2, hph, uMpacket, requad, ite_true,
      show ((1 : Fin 2) = 0) = False by decide, ite_false]
    simp only [Pres2.phase, Analysis.slotPhase, Fin.val_zero, Fin.val_one,
        Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul, add_zero, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    ring

/-- Component `m` of the frozen velocity `uFrFun` of a vorticity presentation is the realization of
`uFrPres`. -/
theorem uFrPres_real (X : ℝ → R2 → ℝ) (N : ℝ) (ξ : ℝ → R2) (P : Analysis.Pres) (t : ℝ) (m : Fin 2)
    (x : R2) :
    uFrFun X N ξ P t x m = realTrig X N (uFrPres ξ P m) t x := by
  unfold uFrFun realTrig uFrPres
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [Fin.sum_univ_two, requad, uFr, Fin.isValue, ite_true, show ((1 : Fin 2) = 0) =
      False by decide,
    ite_false, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, neg_zero, add_zero, zero_add]
  ring

end Layer
end BoussinesqBlowup
