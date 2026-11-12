/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Layer.Stage.LayerSizes
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Tactic.Echelon.Zsqrtd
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
# Raw layer recipes from bare kinematic data

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `KinData`: The kinematic data of a layer without any equations: a polynomial phase path and two
  propagator families, the linear flow `Phi` and the amplitude propagator `Rhat`.
* `X`: The phase of the layer, the polynomial `D.Xt t` evaluated at `x`.
* `xiN`: The unit-frequency wave vector of the phase, its linear part.
* `backLabel`: The point at time `s` that the linear flow carries to `x` at time `t`, that is
  `Φ(s, t) x`.
* `xi`: The wave vector `ξ = N ξ_N` at frequency `N`.
* `solOpPair`: Evolves one pair of coefficients from time `s` to time `t`.
* `solOp`: The solution operator: evolves every harmonic of a presentation, taken at time `s`, to
  every time `t` by `solOpPair` with vorticity scale `ν l` for harmonic `l`.
* `duhamel`: The Duhamel integral of a source presentation `H`, whose coefficients at time `t` are
  `∫_{tIn}^t solOp(s)(H(s))(t) ds`.
* `FtTh_transport`: The transport of the temperature envelopes of piece `j` by the background
  velocity beyond its linear part, `PMU M - PMU 1`.
* `FtOm_transport`: The transport of the vorticity envelopes of piece `j` by the background velocity
  beyond its linear part.
* `mainPiece`: The main piece: the seed evolved from `tIn` by `solOp`, multiplied by the ramp.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology

namespace BoussinesqBlowup
namespace Evolution

open Layer

/-- The kinematic data of a layer without any equations: a polynomial phase path and two propagator
families, the linear flow `Phi` and the amplitude propagator `Rhat`. -/
structure KinData (M : ℕ) where
  /-- The polynomial phase at each time. -/
  Xt : ℝ → Analysis.Poly M
  /-- The linear flow `Φ(s, t)` of the background. -/
  Phi : ℝ → ℝ → (R2 →L[ℝ] R2)
  /-- The amplitude propagator `R̂(t, s)`. -/
  Rhat : ℝ → ℝ → (R2 →L[ℝ] R2)

namespace KinData

variable {M : ℕ} (D : KinData M)

/-- The phase of the layer, the polynomial `D.Xt t` evaluated at `x`. -/
@[expose] def X (t : ℝ) (x : R2) : ℝ := Analysis.Poly.eval (D.Xt t) x
/-- The unit-frequency wave vector of the phase, its linear part. -/
@[expose] def xiN (t : ℝ) : R2 := Layer.xiN D.Xt t
/-- The point at time `s` that the linear flow carries to `x` at time `t`, that is `Φ(s, t) x`. -/
@[expose] def backLabel (t s : ℝ) (x : R2) : R2 := D.Phi s t x
/-- The wave vector `ξ = N ξ_N` at frequency `N`. -/
@[expose] def xi (N : ℝ) (t : ℝ) : R2 := N • D.xiN t

end KinData

namespace Raw

variable {M : ℕ}

/-- Evolves one pair of coefficients from time `s` to time `t`. The envelopes are read at the back
label `Φ(s, t) x`, the vorticity is divided by `νl`, the pair is mixed by `R̂(t, s)`, and the
vorticity is scaled back by `νl`. -/
@[expose] def solOpPair (D : KinData M) (νl : ℝ) (gθ gω : R2 → ℝ) (s t : ℝ) : (R2 → ℝ) × (R2 → ℝ) :=
  (fun x ↦ D.Rhat t s ((gθ (D.backLabel t s x)) • e 0 + (gω (D.backLabel t s x) / νl) • e 1) 0,
   fun x ↦ νl * D.Rhat t s ((gθ (D.backLabel t s x)) • e 0 + (gω (D.backLabel t s x) / νl) • e 1) 1)

/-- The solution operator: evolves every harmonic of a presentation, taken at time `s`, to every
time `t` by `solOpPair` with vorticity scale `ν l` for harmonic `l`. -/
@[expose] def solOp (B : Background) (κ : ℝ) (D : KinData M) (N : ℝ) (s : ℝ) (P : Pres2) : Pres2 :=
  ⟨⟨max P.th.L P.om.L, fun l q t x ↦
      (solOpPair D (B.nu κ N * l) (P.th.coef l q s) (P.om.coef l q s) s t).1 x⟩,
   ⟨max P.th.L P.om.L, fun l q t x ↦
      (solOpPair D (B.nu κ N * l) (P.th.coef l q s) (P.om.coef l q s) s t).2 x⟩⟩

/-- The Duhamel integral of a source presentation `H`, whose coefficients at time `t` are
`∫_{tIn}^t solOp(s)(H(s))(t) ds`. -/
@[expose] def duhamel (B : Background) (κ : ℝ) (D : KinData M) (N : ℝ) (H : Pres2) : Pres2 :=
  ⟨⟨max H.th.L H.om.L, fun l q t x ↦ ∫ s in B.tIn..t, (solOp B κ D N s H).th.g l q t x⟩,
   ⟨max H.th.L H.om.L, fun l q t x ↦ ∫ s in B.tIn..t, (solOp B κ D N s H).om.g l q t x⟩⟩

namespace Def46

open Layer.Def46

/-- The transport of the temperature envelopes of piece `j` by the background velocity beyond its
linear part, `PMU M - PMU 1`. -/
@[expose] def FtTh_transport (B : Background) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0) (presGradCoeff 0 (Z j).th))
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1) (presGradCoeff 1 (Z j).th))

/-- The transport of the vorticity envelopes of piece `j` by the background velocity beyond its
linear part. -/
@[expose] def FtOm_transport (B : Background) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0)
      (presGradCoeff 0 (omToTrig (Z j).om)))
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1)
      (presGradCoeff 1 (omToTrig (Z j).om)))

end Def46

/-- The main piece: the seed evolved from `tIn` by `solOp`, multiplied by the ramp. -/
@[expose] def mainPiece (Pr : Profiles) (p : LayerParams) (B : Background) (κ : ℝ) (D : KinData M)
    (Nprev : ℝ) : Pres2 :=
  Pres2.smulTime (ramp Pr B Nprev) (solOp B κ D p.N B.tIn (seedMode Pr p))

end Raw

namespace Def46

end Def46

end Evolution
end BoussinesqBlowup
