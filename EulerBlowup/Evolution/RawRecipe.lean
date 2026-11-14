/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Evolution.Tower.Frame
public import EulerBlowup.Layer.Recipe.GamUpTo
import EulerBlowup.Layer.Stage.Causal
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
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The ring layer recipe on raw kinematic data

The ring version of the layer recipe, computed from bare kinematic data `Evolution.KinData` on a
ring background `BgR` (a planar background with a moving node `xc` and its velocity `xcdot`) instead
of a recipe with its proofs. The namespace `Raw.Def46r` repeats the planar error terms of a layer
piece with the ring additions: the stretching terms with `1 / r`, the torque of the effective
buoyancy `κ_eff = 2Γ / r³` (`kappaEffN`, its Taylor polynomial `PMkappa`, its value `kappaC` at the
node), the vertical gradient term `gz` and the node velocity line `H`. `Ft` is the error passed on
to the next Duhamel piece and `FgG`, `FgO` the parts kept as force.

`raw_causal` shows that the layer swirl, vorticity and dressing coefficients at time `t` only depend
on the data up to `t`, and `piece_Ftilde_kd` that on data coming from a node recipe the raw pieces
are the pieces `Layer.piece` of the ring layer recipe.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer BoussinesqBlowup.Evolution

namespace BgR

variable {g : RingGeom} (B : BgR g)

/-- The background swirl at the node, `Γ_c(t)`. -/
@[expose] def GamC (t : ℝ) : ℝ := B.Th t 0
/-- The background vorticity at the node. -/
@[expose] def OmC (t : ℝ) : ℝ := B.Om t 0
/-- The effective buoyancy at the node, `κ_C = 2 Γ_c / r_c³`. -/
@[expose] def kappaC (t : ℝ) : ℝ := 2 * B.GamC t / B.rc t ^ 3
/-- The gradient of the background vorticity at the node. -/
@[expose] def H (t : ℝ) : R2 := (pd 0 (B.Om t) 0) • e 0 + (pd 1 (B.Om t) 0) • e 1
/-- The vertical gradient coefficient `2 G_0 / r_c³` at the node, with `G` the swirl gradient. -/
@[expose] def gz (t : ℝ) : ℝ := 2 * (B.G t 0) / B.rc t ^ 3

/-- The distance to the axis of the point at offset `x` from the node. -/
@[expose] def rad (t : ℝ) (x : R2) : ℝ := g.radN (B.xc t) x
/-- The effective buoyancy field `2 Γ / r³` at offset `x` from the node. -/
@[expose] def kappaEffN (t : ℝ) (x : R2) : ℝ := 2 * B.Th t x / B.rad t x ^ 3
/-- The field `2 ∂_z Γ / r³` at offset `x` from the node. -/
@[expose] def gzField (t : ℝ) (x : R2) : ℝ := 2 * pd 0 (B.Th t) x / B.rad t x ^ 3
/-- The degree `M` Taylor polynomial at the node of the effective buoyancy field. -/
@[expose] def PMkappa (M : ℕ) (t : ℝ) : R2 → ℝ := Analysis.taylorTrunc M (B.kappaEffN t)
/-- The degree `M` Taylor polynomial at the node of `gzField`. -/
@[expose] def PMgz (M : ℕ) (t : ℝ) : R2 → ℝ := Analysis.taylorTrunc M (B.gzField t)
/-- The degree `M` Taylor polynomial at the node of `ω / r`. -/
@[expose]
def PMOmOverR (M : ℕ) (t : ℝ) : R2 → ℝ := Analysis.taylorTrunc M (fun x ↦ B.Om t x / B.rad t x)
/-- The degree `M` Taylor polynomial at the node of `1 / r`. -/
@[expose] def PMinvR (M : ℕ) (t : ℝ) : R2 → ℝ := Analysis.taylorTrunc M (fun x ↦ (B.rad t x)⁻¹)
/-- The degree `M` Taylor polynomial at the node of `r_c / r`. -/
@[expose]
def PMrcOverR (M : ℕ) (t : ℝ) : R2 → ℝ := Analysis.taylorTrunc M (fun x ↦ B.rc t / B.rad t x)
/-- The degree `M` Taylor polynomial at the node of `1 / r³`. -/
@[expose] def PMinvR3 (M : ℕ) (t : ℝ) : R2 → ℝ := Analysis.taylorTrunc M (fun x ↦ (B.rad t x ^ 3)⁻¹)

/-- The ring background of a node background, with the node velocity `nodeVel` as `xcdot`. -/
@[expose] def ofNode (B : Layer.NodeBackground g) : BgR g := ⟨B.toBackground, B.xc, nodeVel B.xc⟩

end BgR

namespace Raw

variable {M : ℕ} {g : RingGeom}

/-- The error of the truncated phase equation: the transport of the phase by the Taylor polynomial
of the background velocity, minus its own Taylor truncation. -/
def RX (B : BgR g) (D : Evolution.KinData M) (t : ℝ) (x : R2) : ℝ :=
  advect (B.PMU M t) (D.X t) x - Analysis.taylorTrunc M (advect (B.PMU M t) (D.X t)) x

namespace Def46r

variable (B : BgR g)

/-- The quadratic interaction that piece `j` adds to the swirl equation, with the ring approximate
velocity `vMpres`. -/
@[expose] def quadG (_κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.dot (fun m ↦ Layer.vMpres g B.xc M D.X N (Z j).om m) (fun m ↦
      Layer.presGrad D.X N m (sumTo Z j).th))
    (Analysis.Pres.dot (fun m ↦ Layer.vMpres g B.xc M D.X N (sumTo Z (j - 1)).om m)
      (fun m ↦ Layer.presGrad D.X N m (Z j).th))

/-- The quadratic interaction that piece `j` adds to the vorticity equation, in the sine form. -/
@[expose] def quadO (_κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.dot (fun m ↦ Layer.vMpres g B.xc M D.X N (Z j).om m)
      (fun m ↦ Layer.presGrad D.X N m (Layer.omToTrig (sumTo Z j).om)))
    (Analysis.Pres.dot (fun m ↦ Layer.vMpres g B.xc M D.X N (sumTo Z (j - 1)).om m)
      (fun m ↦ Layer.presGrad D.X N m (Layer.omToTrig (Z j).om)))

/-- The quadratic stretching interaction `-(1/r) (v_r ω)` between piece `j` and the earlier pieces,
with `1 / r` replaced by its Taylor polynomial. -/
@[expose]
def stretchQuadO (_κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR M t x)
    (Analysis.Pres.add
      (Analysis.Pres.mul (Layer.vMpres g B.xc M D.X N (Z j).om 1) (Layer.omToTrig (sumTo Z j).om))
      (Analysis.Pres.mul (Layer.vMpres g B.xc M D.X N (sumTo Z (j - 1)).om 1)
        (Layer.omToTrig (Z j).om)))

/-- The oscillating harmonics of the swirl quadratic interaction, passed on to the next piece. -/
@[expose] def FtG_quad (κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.Ppos (quadG B κc D N Z j)

/-- The background swirl gradient beyond its linear part against the approximate velocity of piece
`j`. -/
@[expose] def FtG_taylor (_κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ pd 0 (B.PMTh M t) x - pd 0 (B.PMTh 1 t) x)
      (Layer.vMpres g B.xc M D.X N (Z j).om 0))
    (Analysis.Pres.smulFun (fun t x ↦ pd 1 (B.PMTh M t) x - pd 1 (B.PMTh 1 t) x)
      (Layer.vMpres g B.xc M D.X N (Z j).om 1))

/-- The background gradient at the node against the difference between the approximate velocity of
piece `j` and its frozen plane-wave velocity. -/
@[expose] def FtG_frozen (_κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t _ ↦ B.G t 0) (Layer.wMpres g B.xc M D.X N (D.xi N) (Z j).om 0))
    (Analysis.Pres.smulFun (fun t _ ↦ B.G t 1) (Layer.wMpres g B.xc M D.X N (D.xi N) (Z j).om 1))

/-- The transport of the swirl envelopes of piece `j` by the background velocity beyond its linear
part. -/
@[expose]
def FtG_transport (_κc : ℝ) (_D : Evolution.KinData M) (_N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0)
      (Layer.presGradCoeff 0 (Z j).th))
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1)
      (Layer.presGradCoeff 1 (Z j).th))

/-- The swirl error of piece `j` passed on to the next piece: quadratic, Taylor, frozen and
transport terms. -/
@[expose]
def FtG (κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add (Analysis.Pres.add
    (Analysis.Pres.add (FtG_quad B κc D N Z j) (FtG_taylor B κc D N Z j))
    (FtG_frozen B κc D N Z j)) (FtG_transport B κc D N Z j)

/-- The oscillating harmonics of the vorticity quadratic interaction. -/
@[expose] def FtO_quad (κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.Ppos (quadO B κc D N Z j)

/-- The oscillating harmonics of the quadratic stretching interaction. -/
@[expose]
def FtO_stretchQuad (κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.Ppos (stretchQuadO B κc D N Z j)

/-- The frozen velocity of piece `j` against the vorticity gradient `H` at the node and the
stretching coefficient `-ω_c / r_c`. -/
@[expose] def FtO_Hline (_κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.add
      (Analysis.Pres.smulFun (fun t _ ↦ B.H t 0) (Layer.uFrPres (D.xi N) (Z j).om 0))
      (Analysis.Pres.smulFun (fun t _ ↦ B.H t 1) (Layer.uFrPres (D.xi N) (Z j).om 1)))
    (Analysis.Pres.smulFun (fun t _ ↦ -(B.OmC t / B.rc t)) (Layer.uFrPres (D.xi N) (Z j).om 1))

/-- The approximate velocity of piece `j` against the gradient of the Taylor polynomial of the
background vorticity and the stretching term `-ω / r`. -/
@[expose]
def FtO_advectBg (_κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.add
      (Analysis.Pres.smulFun (fun t x ↦ pd 0 (B.PMOm M t) x)
        (Layer.vMpres g B.xc M D.X N (Z j).om 0))
      (Analysis.Pres.smulFun (fun t x ↦ pd 1 (B.PMOm M t) x)
        (Layer.vMpres g B.xc M D.X N (Z j).om 1)))
    (Analysis.Pres.smulFun (fun t x ↦ -B.PMOmOverR M t x) (Layer.vMpres g B.xc M D.X N (Z j).om 1))

/-- `FtO_advectBg` minus its frozen part `FtO_Hline`. -/
@[expose]
def FtO_advTaylor (κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.add (FtO_advectBg B κc D N Z j) (Analysis.Pres.neg (FtO_Hline B κc D N Z j))

/-- The transport of the vorticity envelopes of piece `j` by the background velocity beyond its
linear part. -/
@[expose]
def FtO_transport (_κc : ℝ) (_D : Evolution.KinData M) (_N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0)
      (Layer.presGradCoeff 0 (Layer.omToTrig (Z j).om)))
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1)
      (Layer.presGradCoeff 1 (Layer.omToTrig (Z j).om)))

/-- The stretching of the vorticity of piece `j` by the background radial velocity over `r` and by
the node drift `μ (r_c / r - 1)`. -/
@[expose]
def FtO_stretchV (_κc : ℝ) (_D : Evolution.KinData M) (_N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.smulFun
    (fun t x ↦ -(B.PMU M t x 1 * B.PMinvR M t x) - B.mu t * (B.PMrcOverR M t x - 1))
    (Layer.omToTrig (Z j).om)

/-- The torque from the variation of the effective buoyancy: `-(PMkappa - κ_C)` times the swirl
coefficients times `N l ∂₀X`. -/
@[expose]
def FtO_torqueJet (_κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  ⟨(Z j).th.L, fun l s t x ↦ ∑ q : Fin 2,
    Layer.requad q 0
      (-((B.PMkappa M t x - B.kappaC t) * ((Z j).th.g l q t x * (N * l * pd 0 (D.X t) x)))) s⟩

/-- The torque from the curvature of the phase: `-κ_C` times the swirl coefficients times
`N l (∂₀X(x) - ∂₀X(0))`. -/
@[expose]
def FtO_torqueCurv (_κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  ⟨(Z j).th.L, fun l s t x ↦ ∑ q : Fin 2,
    Layer.requad q 0
      (-(B.kappaC t * ((Z j).th.g l q t x * (N * l * (pd 0 (D.X t) x - pd 0 (D.X t) 0))))) s⟩

/-- The torque from the derivative of the envelope: `-PMkappa ∂₀` of the swirl coefficients. -/
@[expose]
def FtO_torqueEnv (_κc : ℝ) (_D : Evolution.KinData M) (_N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  ⟨(Z j).th.L, fun l s t x ↦ ∑ q : Fin 2,
    Layer.requad q (-(B.PMkappa M t x * pd 0 ((Z j).th.g l q t) x)) 0 s⟩

/-- The vertical gradient term at the node, `-gz` times the swirl of piece `j`. -/
@[expose]
def FtO_gzNodal (_κc : ℝ) (_D : Evolution.KinData M) (_N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.smulFun (fun t _ ↦ -B.gz t) (Z j).th

/-- The vertical gradient term beyond its nodal value, `-(PMgz - gz)` times the swirl of piece
`j`. -/
@[expose]
def FtO_gzTaylor (_κc : ℝ) (_D : Evolution.KinData M) (_N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.smulFun (fun t x ↦ -(B.PMgz M t x - B.gz t)) (Z j).th

/-- The oscillating harmonics of the bilinear torque `-r⁻³ ∂_z (Γ_j (Γ_{<j} + Γ_{≤j}))` between
piece `j` and the earlier pieces. -/
@[expose]
def FtO_bilinear (_κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.Ppos
    (Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 M t x)
      (Layer.presGrad D.X N 0
        (Analysis.Pres.mul (Z j).th (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th))))

/-- The vorticity error of piece `j` passed on, in the sine form: the sum of the twelve ring
terms. -/
@[expose] def FtOTrig (κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.add (Analysis.Pres.add
    (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add
    (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add
      (FtO_quad B κc D N Z j) (FtO_stretchQuad B κc D N Z j)) (FtO_Hline B κc D N Z j))
        (FtO_advTaylor B κc D N Z j))
      (FtO_transport B κc D N Z j)) (FtO_stretchV B κc D N Z j)) (FtO_torqueJet B κc D N Z j))
        (FtO_torqueCurv B κc D N Z j))
      (FtO_torqueEnv B κc D N Z j)) (FtO_gzNodal B κc D N Z j)) (FtO_gzTaylor B κc D N Z j))
        (FtO_bilinear B κc D N Z j)

/-- The error of piece `j` passed on to the next piece, swirl and vorticity parts as one
presentation. -/
@[expose]
def Ft (κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Layer.Pres2 :=
  ⟨FtG B κc D N Z j, Layer.trigToOm (FtOTrig B κc D N Z j)⟩

/-- The next Duhamel piece, the Duhamel integral of minus the error `Ft` passed on by piece `j`. -/
@[expose] def nextPiece (κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2)
    (j : ℕ) : Layer.Pres2 :=
  Evolution.Raw.duhamel B.toBackground κc D N (Layer.Pres2.neg (Ft B κc D N Z j))

/-- The ring approximate velocity of a vorticity presentation, summed over harmonics and slots. -/
def vMfun (_κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (P : Analysis.Pres) (t : ℝ) (x : R2) : R2 :=
  ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
    Layer.vKRing g (B.xc t) N (fun y ↦ l * D.X t y) (Analysis.slotPhase q) (P.g l q t) M x

/-- The exact velocity `KN Kop` of the realized vorticity of a presentation, for the velocity law
`Kop` at the node. -/
def vEx (Kop : (R2 → ℝ) → R2 → R2) (D : Evolution.KinData M) (N : ℝ) (P : Layer.Pres2)
    (t : ℝ) : R2 → R2 :=
  KN Kop (B.xc t) (Layer.Pres2.realOm D.X N P t)

/-- The approximate velocity `vMfun` of the vorticity of a presentation. -/
def vMf (κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (P : Layer.Pres2) (t : ℝ) : R2 → R2 :=
  vMfun B κc D N P.om t

/-- The mean, the harmonic `0` part, of the swirl quadratic interaction, kept as force. -/
def FgG_quad (κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  Analysis.Pres.P0 (quadG B κc D N Z j) t x

/-- The velocity leak of piece `j`: the exact minus the approximate velocity of `Z j`, advecting the
swirl of the first `j` pieces. -/
def FgG_leakSelf (Kop : (R2 → ℝ) → R2 → R2) (κc : ℝ) (D : Evolution.KinData M) (N : ℝ)
    (Z : ℕ → Layer.Pres2)
    (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (fun y ↦ vEx B Kop D N (Z j) t y - vMf B κc D N (Z j) t y)
    (Layer.Pres2.realTh D.X N (sumTo Z j) t) x

/-- The velocity leak of the older pieces advecting the swirl of `Z j`. -/
def FgG_leakOlder (Kop : (R2 → ℝ) → R2 → R2) (κc : ℝ) (D : Evolution.KinData M) (N : ℝ)
    (Z : ℕ → Layer.Pres2)
    (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (fun y ↦ vEx B Kop D N (sumTo Z (j - 1)) t y - vMf B κc D N (sumTo Z (j - 1)) t y)
    (Layer.Pres2.realTh D.X N (Z j) t) x

/-- The exact velocity of piece `j` advecting the background swirl, minus the approximate velocity
advecting its Taylor polynomial. -/
def FgG_brace (Kop : (R2 → ℝ) → R2 → R2) (κc : ℝ) (D : Evolution.KinData M) (N : ℝ)
    (Z : ℕ → Layer.Pres2)
    (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (vEx B Kop D N (Z j) t) (B.Th t) x - advect (vMf B κc D N (Z j) t) (B.PMTh M t) x

/-- The transport of the swirl of piece `j` by the Taylor remainder `U - PMU M` of the background
velocity. -/
def FgG_transport (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  advect (fun y ↦ B.U t y - B.PMU M t y) (Layer.Pres2.realTh D.X N (Z j) t) x

/-- The error from the truncated phase equation in the swirl of piece `j`. -/
def FgG_RX (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  ∑ l ∈ Finset.range ((Z j).th.L + 1), ∑ q : Fin 2,
    (Z j).th.g l q t x * (N * l * RX B D t x) * Real.cos (Layer.Pres2.phase D.X N l q t x)

/-- The good swirl error of piece `j`, kept as force: mean quadratic term, the two velocity leaks,
the brace term, transport and the phase truncation term. -/
def FgG (Kop : (R2 → ℝ) → R2 → R2) (κc : ℝ) (D : Evolution.KinData M) (N : ℝ)
    (Z : ℕ → Layer.Pres2) (j : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  FgG_quad B κc D N Z j t x + FgG_leakSelf B Kop κc D N Z j t x +
    FgG_leakOlder B Kop κc D N Z j t x +
    FgG_brace B Kop κc D N Z j t x + FgG_transport B D N Z j t x + FgG_RX B D N Z j t x

/-- The mean parts of the vorticity quadratic and quadratic stretching interactions. -/
def FgO_quad (κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  Analysis.Pres.P0 (quadO B κc D N Z j) t x + Analysis.Pres.P0 (stretchQuadO B κc D N Z j) t x

/-- The mean part of the bilinear torque. -/
def FgO_bilinearZero (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  Analysis.Pres.P0
    (Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 M t x)
      (Layer.presGrad D.X N 0 (Analysis.Pres.mul (Z j).th
        (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th)))) t x

/-- The velocity leak of piece `j` advecting and stretching the vorticity of the first `j`
pieces. -/
def FgO_leakSelf (Kop : (R2 → ℝ) → R2 → R2) (κc : ℝ) (D : Evolution.KinData M) (N : ℝ)
    (Z : ℕ → Layer.Pres2)
    (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (fun y ↦ vEx B Kop D N (Z j) t y - vMf B κc D N (Z j) t y)
    (Layer.Pres2.realOm D.X N (sumTo Z j) t) x -
    ((vEx B Kop D N (Z j) t x - vMf B κc D N (Z j) t x) 1 / B.rad t x) * Layer.Pres2.realOm D.X N
      (sumTo Z j) t x

/-- The velocity leak of the older pieces advecting and stretching the vorticity of `Z j`. -/
def FgO_leakOlder (Kop : (R2 → ℝ) → R2 → R2) (κc : ℝ) (D : Evolution.KinData M) (N : ℝ)
    (Z : ℕ → Layer.Pres2)
    (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (fun y ↦ vEx B Kop D N (sumTo Z (j - 1)) t y - vMf B κc D N (sumTo Z (j - 1)) t y)
      (Layer.Pres2.realOm D.X N (Z j) t) x -
    ((vEx B Kop D N (sumTo Z (j - 1)) t x - vMf B κc D N (sumTo Z (j - 1)) t x) 1 / B.rad t x) *
      Layer.Pres2.realOm D.X N (Z j) t x

/-- The exact velocity of piece `j` advecting and stretching the background vorticity, minus the
approximate velocity against the Taylor polynomials. -/
def FgO_brace (Kop : (R2 → ℝ) → R2 → R2) (κc : ℝ) (D : Evolution.KinData M) (N : ℝ)
    (Z : ℕ → Layer.Pres2)
    (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  (advect (vEx B Kop D N (Z j) t) (B.Om t) x - (vEx B Kop D N (Z j) t x) 1 / B.rad t x * B.Om t x) -
    (advect (vMf B κc D N (Z j) t) (B.PMOm M t) x - (vMf B κc D N (Z j) t x) 1 * B.PMOmOverR M t x)

/-- The transport and stretching of the vorticity of piece `j` by the Taylor remainders of the
background velocity, `1 / r` and `r_c / r`. -/
def FgO_transport (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  advect (fun y ↦ B.U t y - B.PMU M t y) (Layer.Pres2.realOm D.X N (Z j) t) x -
    ((B.U t x 1 / B.rad t x - B.PMU M t x 1 * B.PMinvR M t x) +
      B.mu t * (B.rc t / B.rad t x - B.PMrcOverR M t x)) * Layer.Pres2.realOm D.X N (Z j) t x

/-- The torque remainders: the effective buoyancy, the `gz` field and `r⁻³` minus their Taylor
polynomials, against the swirl of piece `j`. -/
def FgO_torqueRem (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  -((B.kappaEffN t x - B.PMkappa M t x) * pd 0 (Layer.Pres2.realTh D.X N (Z j) t) x) -
    (B.gzField t x - B.PMgz M t x) * Layer.Pres2.realTh D.X N (Z j) t x -
    ((B.rad t x ^ 3)⁻¹ - B.PMinvR3 M t x) *
      pd 0 (fun y ↦ Layer.Pres2.realTh D.X N (Z j) t y *
        (Layer.Pres2.realTh D.X N (sumTo Z (j - 1)) t y +
          Layer.Pres2.realTh D.X N (sumTo Z j) t y)) x

/-- The stretching remainder from `1 / r` minus its Taylor polynomial in the quadratic stretching
terms. -/
def FgO_stretchRem (κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  -(((B.rad t x)⁻¹ - B.PMinvR M t x) *
    ((vMf B κc D N (Z j) t x) 1 * Layer.Pres2.realOm D.X N (sumTo Z j) t x +
      (vMf B κc D N (sumTo Z (j - 1)) t x) 1 * Layer.Pres2.realOm D.X N (Z j) t x))

/-- The error from the truncated phase equation in the vorticity of piece `j`. -/
def FgO_RX (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  -∑ l ∈ Finset.range ((Z j).om.L + 1), ∑ q : Fin 2,
    (Z j).om.g l q t x * (N * l * RX B D t x) * Real.sin (Layer.Pres2.phase D.X N l q t x)

/-- The good vorticity error of piece `j`, kept as force: the sum of the nine ring terms. -/
def FgO (Kop : (R2 → ℝ) → R2 → R2) (κc : ℝ) (D : Evolution.KinData M) (N : ℝ)
    (Z : ℕ → Layer.Pres2) (j : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  FgO_quad B κc D N Z j t x + FgO_bilinearZero B D N Z j t x + FgO_leakSelf B Kop κc D N Z j t x +
    FgO_leakOlder B Kop κc D N Z j t x + FgO_brace B Kop κc D N Z j t x +
      FgO_transport B D N Z j t x +
    FgO_torqueRem B D N Z j t x + FgO_stretchRem B κc D N Z j t x + FgO_RX B D N Z j t x

/-- If at time `t` all pieces vanish outside a closed set `K`, so does the passed-on error `Ft`. -/
private theorem Ft_vanish_at_s_pot_7_aux_supp {g : RingGeom} {M : ℕ} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData M)
    (N : ℝ) {t : ℝ}
    {K : Set R2} (hK : IsClosed K) {Z : ℕ → Layer.Pres2}
    (hZ : ∀ i, ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z i).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z i).om).g l sl t x = 0))) (j : ℕ) :
    ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Raw.Def46r.Ft B κc D N Z j).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Raw.Def46r.Ft B κc D N Z j).om).g l sl t x = 0)) := by
  have hS : ∀ n, ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((sumTo Z n).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((sumTo Z n).om).g l sl t x = 0)) :=
    fun n ↦ Layer.pres2_sum_eq_zero_off (F := fun i ↦ Z (i + 1)) (fun i ↦ hZ (i + 1)) n
  have hUMj : ∀ m, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Layer.vMpres g B.xc M D.X N (Z j).om m).g l sl t x = 0) :=
    fun m ↦ Layer.vMpres_eq_zero_off g B.xc hK M (hZ j).2 m
  have hUMs : ∀ m, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Layer.vMpres g B.xc M D.X N (sumTo Z (j - 1)).om m).g l sl t x = 0) :=
    fun m ↦ Layer.vMpres_eq_zero_off g B.xc hK M (hS (j - 1)).2 m
  have hW : ∀ m, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Layer.wMpres g B.xc M D.X N (D.xi N) (Z j).om m).g l sl t x = 0) :=
    fun m ↦ Layer.pres_add_eq_zero_off (hUMj m)
      (Layer.pres_neg_eq_zero_off (Layer.uFrPres_eq_zero_off (hZ j).2 m))
  have hG1 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Raw.Def46r.FtG_quad B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_Ppos_eq_zero_off (Layer.pres_add_eq_zero_off (Layer.pres_dot_eq_zero_off hUMj)
      (Layer.pres_dot_eq_zero_off hUMs))
  have hG2 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtG_taylor B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off (Layer.pres_smulFun_eq_zero_off _ (hUMj 0))
      (Layer.pres_smulFun_eq_zero_off _ (hUMj 1))
  have hG3 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtG_frozen B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off (Layer.pres_smulFun_eq_zero_off _ (hW 0))
      (Layer.pres_smulFun_eq_zero_off _ (hW 1))
  have hG4 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtG_transport B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off
      (Layer.pres_smulFun_eq_zero_off _ (Layer.presGradCoeff_eq_zero_off hK (hZ j).1 0))
      (Layer.pres_smulFun_eq_zero_off _ (Layer.presGradCoeff_eq_zero_off hK (hZ j).1 1))
  have hG : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Raw.Def46r.FtG B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off
      (Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off hG1 hG2) hG3) hG4
  have hOT : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Layer.omToTrig (Z j).om).g l sl t x = 0) :=
    Layer.omToTrig_eq_zero_off (hZ j).2
  have hO1 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Raw.Def46r.FtO_quad B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_Ppos_eq_zero_off (Layer.pres_add_eq_zero_off (Layer.pres_dot_eq_zero_off hUMj)
      (Layer.pres_dot_eq_zero_off hUMs))
  have hO2 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtO_stretchQuad B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_Ppos_eq_zero_off (Layer.pres_smulFun_eq_zero_off _
      (Layer.pres_add_eq_zero_off (Layer.pres_mul_eq_zero_off (hUMj 1))
        (Layer.pres_mul_eq_zero_off (hUMs 1))))
  have hO3 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtO_Hline B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off
      (Layer.pres_add_eq_zero_off
        (Layer.pres_smulFun_eq_zero_off _ (Layer.uFrPres_eq_zero_off (hZ j).2 0))
        (Layer.pres_smulFun_eq_zero_off _ (Layer.uFrPres_eq_zero_off (hZ j).2 1)))
      (Layer.pres_smulFun_eq_zero_off _ (Layer.uFrPres_eq_zero_off (hZ j).2 1))
  have hOA : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtO_advectBg B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off
      (Layer.pres_add_eq_zero_off (Layer.pres_smulFun_eq_zero_off _ (hUMj 0))
        (Layer.pres_smulFun_eq_zero_off _ (hUMj 1)))
      (Layer.pres_smulFun_eq_zero_off _ (hUMj 1))
  have hO4 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtO_advTaylor B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off hOA (Layer.pres_neg_eq_zero_off hO3)
  have hO5 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtO_transport B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off
      (Layer.pres_smulFun_eq_zero_off _ (Layer.presGradCoeff_eq_zero_off hK hOT 0))
      (Layer.pres_smulFun_eq_zero_off _ (Layer.presGradCoeff_eq_zero_off hK hOT 1))
  have hO6 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtO_stretchV B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_smulFun_eq_zero_off _ hOT
  have hO7 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtO_torqueJet B κc D N Z j).g l sl t x = 0) := by
    intro l sl x hx
    change (∑ q : Fin 2, Layer.requad q 0
        (-((B.PMkappa M t x - B.kappaC t) *
          ((Z j).th.g l q t x * (N * l * pd 0 (D.X t) x)))) sl) = 0
    rw [Fin.sum_univ_two, (hZ j).1 l 0 x hx, (hZ j).1 l 1 x hx]
    fin_cases sl <;> simp [Layer.requad]
  have hO8 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtO_torqueCurv B κc D N Z j).g l sl t x = 0) := by
    intro l sl x hx
    change (∑ q : Fin 2, Layer.requad q 0
        (-(B.kappaC t * ((Z j).th.g l q t x * (N * l * (pd 0 (D.X t) x - pd 0 (D.X t) 0))))) sl) = 0
    rw [Fin.sum_univ_two, (hZ j).1 l 0 x hx, (hZ j).1 l 1 x hx]
    fin_cases sl <;> simp [Layer.requad]
  have hO9 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtO_torqueEnv B κc D N Z j).g l sl t x = 0) := by
    intro l sl x hx
    have hd : ∀ q : Fin 2, pd 0 ((Z j).th.g l q t) x = 0 := fun q ↦ by
      unfold pd; rw [Layer.fderiv_eq_zero_of_eq_zero_off hK ((hZ j).1 l q) x hx]; simp
    change (∑ q : Fin 2, Layer.requad q (-(B.PMkappa M t x * pd 0 ((Z j).th.g l q t) x)) 0 sl) = 0
    rw [Fin.sum_univ_two, hd 0, hd 1]
    fin_cases sl <;> simp [Layer.requad]
  have hO10 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtO_gzNodal B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_smulFun_eq_zero_off _ (hZ j).1
  have hO11 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtO_gzTaylor B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_smulFun_eq_zero_off _ (hZ j).1
  have hO12 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (Raw.Def46r.FtO_bilinear B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_Ppos_eq_zero_off (Layer.pres_smulFun_eq_zero_off _
      (Layer.presGrad_eq_zero_off hK (Layer.pres_mul_eq_zero_off (hZ j).1) 0))
  have hO : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Raw.Def46r.FtOTrig B κc D N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off
      (Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off
      (Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off
      (Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off hO1 hO2) hO3) hO4) hO5)
        hO6) hO7) hO8) hO9)
      hO10) hO11) hO12
  exact ⟨hG, Layer.trigToOm_eq_zero_off hO⟩

/-- If all pieces vanish at time `t`, so does the passed-on error `Ft`. -/
theorem Ft_vanish_at (κc : ℝ) (D : Evolution.KinData M) (N : ℝ) (Z : ℕ → Layer.Pres2)
    (j : ℕ) (t : ℝ)
    (hZ : ∀ (i l : ℕ) (q : Fin 2) (x : R2), (Z i).th.g l q t x = 0 ∧ (Z i).om.g l q t x = 0) :
    ∀ (l : ℕ) (q : Fin 2) (x : R2),
      (Ft B κc D N Z j).th.g l q t x = 0 ∧ (Ft B κc D N Z j).om.g l q t x = 0 := by
  have h := Ft_vanish_at_s_pot_7_aux_supp B κc D N (K := (∅ : Set R2)) isClosed_empty (Z := Z)
    (fun i ↦ ⟨fun l sl x _ ↦ (hZ i l sl x).1, fun l sl x _ ↦ (hZ i l sl x).2⟩) j
  exact fun l q x ↦ ⟨h.1 l q x (Set.notMem_empty x), h.2 l q x (Set.notMem_empty x)⟩

end Def46r

/-- The planar ramp that switches the layer on, on the ring background. -/
@[expose] def ramp (Pr : Layer.Profiles) (B : BgR g) (Nprev : ℝ) (t : ℝ) : ℝ :=
  BoussinesqBlowup.Layer.ramp Pr B.toBackground Nprev t

/-- The time derivative of the ramp. -/
def rampDeriv (Pr : Layer.Profiles) (B : BgR g) (Nprev : ℝ) (t : ℝ) : ℝ :=
  BoussinesqBlowup.Layer.rampDeriv Pr B.toBackground Nprev t

/-- The first piece: the ramp times the solution operator applied to the seed. -/
@[expose] def mainPiece (Pr : Layer.Profiles) (p : Layer.LayerParams) (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData M)
    (Nprev : ℝ) : Layer.Pres2 :=
  Layer.Pres2.smulTime (ramp Pr B Nprev)
    (Evolution.Raw.solOp B.toBackground κc D p.N B.tIn (seedMode Pr p))

/-- The insertion force, the ramp derivative times the solution operator applied to the seed. -/
def insertionForce (Pr : Layer.Profiles) (p : Layer.LayerParams) (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData M)
    (Nprev : ℝ) : Layer.Pres2 :=
  Layer.Pres2.smulTime (rampDeriv Pr B Nprev)
    (Evolution.Raw.solOp B.toBackground κc D p.N B.tIn (seedMode Pr p))

/-- The pieces of the layer up to stage `j`: the main piece, then the next Duhamel pieces. -/
@[expose] def pieceFam (Pr : Layer.Profiles) (p : Layer.LayerParams) (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData M) (Nprev : ℝ) :
    ℕ → (ℕ → Layer.Pres2)
  | 0 => fun _ ↦ Layer.Pres2.zero
  | j + 1 => fun i ↦
      if i ≤ j then pieceFam Pr p B κc D Nprev j i
      else if i = j + 1 then
        (if j =
            0 then
            mainPiece Pr p B κc D Nprev else
             Def46r.nextPiece B κc D p.N (pieceFam Pr p B κc D Nprev j) j)
      else Layer.Pres2.zero

/-- The `j`-th piece of the layer. -/
@[expose] def piece (Pr : Layer.Profiles) (p : Layer.LayerParams) (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData M) (Nprev : ℝ)
    (j : ℕ) : Layer.Pres2 :=
  pieceFam Pr p B κc D Nprev j j

/-- The error passed on by the `j`-th piece. -/
def Ftilde (Pr : Layer.Profiles) (p : Layer.LayerParams) (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData M)
    (Nprev : ℝ) (j : ℕ) : Layer.Pres2 :=
  Def46r.Ft B κc D p.N (pieceFam Pr p B κc D Nprev j) j

/-- The swirl force of the `j`-th piece: the insertion force for `j = 0`, the good error after. -/
def FgoodG (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData M) (Nprev : ℝ) (j : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  if j = 0 then Layer.Pres2.realTh D.X p.N (insertionForce Pr p B κc D Nprev) t x
  else Def46r.FgG B Kop κc D p.N (pieceFam Pr p B κc D Nprev j) j t x

/-- The vorticity force of the `j`-th piece: the insertion force for `j = 0`, the good error
after. -/
def FgoodO (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData M) (Nprev : ℝ) (j : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  if j = 0 then Layer.Pres2.realOm D.X p.N (insertionForce Pr p B κc D Nprev) t x
  else Def46r.FgO B Kop κc D p.N (pieceFam Pr p B κc D Nprev j) j t x

/-- The layer swirl, the sum of the realized swirls of its `M + 1` pieces. -/
@[expose] def GamLayer (Pr : Layer.Profiles) (p : Layer.LayerParams) (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M)
    (Nprev : ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  ∑ j ∈ Finset.range (p.M + 1), Layer.Pres2.realTh D.X p.N (piece Pr p B κc D Nprev j) t x

/-- The sum of the realized vorticities of the pieces. -/
@[expose] def omPieces (Pr : Layer.Profiles) (p : Layer.LayerParams) (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M)
    (Nprev : ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  ∑ j ∈ Finset.range (p.M + 1), Layer.Pres2.realOm D.X p.N (piece Pr p B κc D Nprev j) t x

/-- The mean correction coefficient, minus the integral of the vorticity of the pieces. -/
@[expose] def corrCoeff (Pr : Layer.Profiles) (p : Layer.LayerParams) (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M)
    (Nprev : ℝ) (t : ℝ) : ℝ :=
  -(∫ x, omPieces Pr p B κc D Nprev t x)

/-- The layer vorticity with its mean corrected by the bump `χ₀`, so that it has integral zero. -/
@[expose]
def omLayer (Pr : Layer.Profiles) (p : Layer.LayerParams) (χ₀ : R2 → ℝ) (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (Nprev : ℝ)
    (t : ℝ) (x : R2) : ℝ :=
  omPieces Pr p B κc D Nprev t x + corrCoeff Pr p B κc D Nprev t * χ₀ x

/-- The dressing coefficient `a` of the layer from the background and the phase data. -/
@[expose]
def adOf (B : BgR g) (D : Evolution.KinData M) (t : ℝ) : ℝ := Layer.aCoef B.toBackground D.Xt t

/-- The dressing coefficient `b`, scaled by the relative buoyancy `κ_C / κc`. -/
@[expose] def bdOf (B : BgR g) (κc : ℝ) (D : Evolution.KinData M) (t : ℝ) : ℝ :=
  Layer.bCoef D.Xt t * (B.kappaC t / κc)

end Raw

/-- Causality step of `raw_causal`: backgrounds that agree at time `t` have the same derived
coefficients and Taylor polynomials at `t`. -/
private theorem raw_causal_aux_bg {g : RingGeom} {B B' : BgR g} {t : ℝ} (hTh : B.Th t = B'.Th t)
    (hU : B.U t = B'.U t)
    (hOm : B.Om t = B'.Om t) (hxc : B.xc t = B'.xc t) (hxcdot : B.xcdot t = B'.xcdot t) (M : ℕ) :
    B.G t = B'.G t ∧ (∀ k : ℕ, B.PMTh k t = B'.PMTh k t) ∧ (∀ k : ℕ, B.PMU k t = B'.PMU k t) ∧
      (∀ k : ℕ, B.PMOm k t = B'.PMOm k t) ∧ B.rad t = B'.rad t ∧ B.rc t = B'.rc t ∧
      B.mu t = B'.mu t ∧
      B.H t = B'.H t ∧ B.OmC t = B'.OmC t ∧ B.kappaC t = B'.kappaC t ∧ B.gz t = B'.gz t ∧
      B.PMkappa M t = B'.PMkappa M t ∧ B.PMgz M t = B'.PMgz M t ∧
      B.PMOmOverR M t = B'.PMOmOverR M t ∧
      B.PMinvR M t = B'.PMinvR M t ∧ B.PMrcOverR M t = B'.PMrcOverR M t ∧
      B.PMinvR3 M t = B'.PMinvR3 M t := by
  have hG : B.G t = B'.G t := by simp only [Layer.Background.G, hTh]
  have hrad : B.rad t = B'.rad t := by funext x; simp only [BgR.rad, hxc]
  have hrc : B.rc t = B'.rc t := by simp only [BgR.rc, hxc]
  have hkE : B.kappaEffN t = B'.kappaEffN t := by funext x; simp only [BgR.kappaEffN, hTh, hrad]
  have hgzF : B.gzField t = B'.gzField t := by funext x; simp only [BgR.gzField, hTh, hrad]
  refine ⟨hG, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, hrad, hrc, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Layer.Background.PMTh, hTh]
  · simp only [Layer.Background.PMU, hU]
  · simp only [Layer.Background.PMOm, hOm]
  · simp only [BgR.mu, hxcdot, hrc]
  · simp only [BgR.H, hOm]
  · simp only [BgR.OmC, hOm]
  · simp only [BgR.kappaC, BgR.GamC, hTh, hrc]
  · simp only [BgR.gz, hG, hrc]
  · simp only [BgR.PMkappa, hkE]
  · simp only [BgR.PMgz, hgzF]
  · simp only [BgR.PMOmOverR, hOm, hrad]
  · simp only [BgR.PMinvR, hrad]
  · simp only [BgR.PMrcOverR, hrc, hrad]
  · simp only [BgR.PMinvR3, hrad]

/-- Causality step of `raw_causal`: with pieces, data and backgrounds agreeing at time `t`, the
passed on errors agree at `t`. -/
theorem raw_causal_aux_Ft {M : ℕ} {g : RingGeom} {B B' : BgR g} (κc : ℝ)
    {D D' : Evolution.KinData M} (N : ℝ)
    {Z Z' : ℕ → Layer.Pres2} (j : ℕ) {t : ℝ}
    (hZ : ∀ i, i ≤ j →
      ((Z i).th.L = (Z' i).th.L ∧ ∀ (l : ℕ) (s : Fin 2), (Z i).th.g l s t = (Z' i).th.g l s t) ∧
      ((Z i).om.L = (Z' i).om.L ∧ ∀ (l : ℕ) (s : Fin 2), (Z i).om.g l s t = (Z' i).om.g l s t))
    (hX : D.X t = D'.X t) (hxi : D.xi N t = D'.xi N t) (hTh : B.Th t = B'.Th t)
    (hU : B.U t = B'.U t)
    (hOm : B.Om t = B'.Om t) (hxc : B.xc t = B'.xc t) (hxcdot : B.xcdot t = B'.xcdot t) :
    ((Raw.Def46r.Ft B κc D N Z j).th.L = (Raw.Def46r.Ft B' κc D' N Z' j).th.L ∧
        ∀ (l : ℕ) (s : Fin 2), (Raw.Def46r.Ft B κc D N Z j).th.g l s t =
          (Raw.Def46r.Ft B' κc D' N Z' j).th.g l s t) ∧
      ((Raw.Def46r.Ft B κc D N Z j).om.L = (Raw.Def46r.Ft B' κc D' N Z' j).om.L ∧
        ∀ (l : ℕ) (s : Fin 2), (Raw.Def46r.Ft B κc D N Z j).om.g l s t =
          (Raw.Def46r.Ft B' κc D' N Z' j).om.g l s t) := by
  obtain ⟨hG, hPMTh, hPMU, hPMOm, hrad, hrc, hmu, hH, hOmC, hkC, hgz, hPMk, hPMgz, hPMOoR,
      hPMiR, hPMrcR, hPMiR3⟩ :=
    raw_causal_aux_bg hTh hU hOm hxc hxcdot M
  have hj := hZ j le_rfl
  have hsj := Evolution.raw_piece_congr_aux_sumTo (Z := Z) (Z' := Z')
      (t := t) j (fun i _ h2 ↦ hZ i h2)
  have hsj1 := Evolution.raw_piece_congr_aux_sumTo (Z := Z) (Z' := Z') (t := t) (j - 1)
    (fun i _ h2 ↦ hZ i (h2.trans (Nat.sub_le j 1)))
  have hvM : ∀ {P P' : Analysis.Pres},
      (P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) →
      ∀ m : Fin 2, (Layer.vMpres g B.xc M D.X N P m).L = (Layer.vMpres g B'.xc M D'.X N P' m).L ∧
        ∀ (l : ℕ) (s : Fin 2), (Layer.vMpres g B.xc M D.X N P m).g l s t =
          (Layer.vMpres g B'.xc M D'.X N P' m).g l s t :=
    fun hP m ↦ Layer.layer_causal_congr_aux_vMpres g hxc M hX N m hP
  have hquad := Evolution.raw_piece_congr_aux_Ppos (Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_dot (fun m ↦ hvM hj.2 m) (fun m ↦
      Evolution.raw_piece_congr_aux_presGrad hX N m hsj.1))
    (Evolution.raw_piece_congr_aux_dot (fun m ↦ hvM hsj1.2 m) (fun m ↦
      Evolution.raw_piece_congr_aux_presGrad hX N m hj.1)))
  have htay := Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦
      pd 0 (B.PMTh M t) x - pd 0 (B.PMTh 1 t) x)
      (a' := fun t x ↦ pd 0 (B'.PMTh M t) x - pd 0 (B'.PMTh 1 t) x)
        (by funext x; simp only [hPMTh]) (hvM hj.2 0))
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦
      pd 1 (B.PMTh M t) x - pd 1 (B.PMTh 1 t) x)
      (a' := fun t x ↦ pd 1 (B'.PMTh M t) x - pd 1 (B'.PMTh 1 t) x)
        (by funext x; simp only [hPMTh]) (hvM hj.2 1))
  have hfro := Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t _ ↦ B.G t 0)
      (a' := fun t _ ↦ B'.G t 0) (by funext x; simp only [hG])
      (Layer.layer_causal_congr_aux_wMpres g hxc M hX N hxi 0 hj.2))
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t _ ↦ B.G t 1)
      (a' := fun t _ ↦ B'.G t 1) (by funext x; simp only [hG])
      (Layer.layer_causal_congr_aux_wMpres g hxc M hX N hxi 1 hj.2))
  have htra := Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0)
      (a' := fun t x ↦ B'.PMU M t x 0 - B'.PMU 1 t x 0) (by funext x; simp only [hPMU])
      (Evolution.raw_piece_congr_aux_presGradCoeff 0 hj.1))
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1)
      (a' := fun t x ↦ B'.PMU M t x 1 - B'.PMU 1 t x 1) (by funext x; simp only [hPMU])
      (Evolution.raw_piece_congr_aux_presGradCoeff 1 hj.1))
  have hth : (Raw.Def46r.FtG B κc D N Z j).L = (Raw.Def46r.FtG B' κc D' N Z' j).L ∧
      ∀ (l : ℕ) (s : Fin 2), (Raw.Def46r.FtG B κc D N Z j).g l s t =
        (Raw.Def46r.FtG B' κc D' N Z' j).g l s t :=
    Evolution.raw_piece_congr_aux_add
      (Evolution.raw_piece_congr_aux_add (Evolution.raw_piece_congr_aux_add hquad htay) hfro) htra
  have hoquad := Evolution.raw_piece_congr_aux_Ppos (Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_dot (fun m ↦ hvM hj.2 m)
      (fun m ↦ Evolution.raw_piece_congr_aux_presGrad hX N m
        (Evolution.raw_piece_congr_aux_omToTrig hsj.2)))
    (Evolution.raw_piece_congr_aux_dot (fun m ↦ hvM hsj1.2 m)
      (fun m ↦ Evolution.raw_piece_congr_aux_presGrad hX N m
        (Evolution.raw_piece_congr_aux_omToTrig hj.2))))
  have hosq := Evolution.raw_piece_congr_aux_Ppos
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ -B.PMinvR M t x)
      (a' := fun t x ↦ -B'.PMinvR M t x)
      (by funext x; simp only [hPMiR])
      (Evolution.raw_piece_congr_aux_add
        (Evolution.raw_piece_congr_aux_mul (hvM hj.2 1)
          (Evolution.raw_piece_congr_aux_omToTrig hsj.2))
        (Evolution.raw_piece_congr_aux_mul (hvM hsj1.2 1)
          (Evolution.raw_piece_congr_aux_omToTrig hj.2))))
  have hoH : (Raw.Def46r.FtO_Hline B κc D N Z j).L = (Raw.Def46r.FtO_Hline B' κc D' N Z' j).L ∧
      ∀ (l : ℕ) (s : Fin 2), (Raw.Def46r.FtO_Hline B κc D N Z j).g l s t =
        (Raw.Def46r.FtO_Hline B' κc D' N Z' j).g l s t :=
    Evolution.raw_piece_congr_aux_add
      (Evolution.raw_piece_congr_aux_add
        (Evolution.raw_piece_congr_aux_smulFun (a := fun t _ ↦ B.H t 0) (a' := fun t _ ↦ B'.H t 0)
          (by funext x; simp only [hH]) (Evolution.raw_piece_congr_aux_uFrPres hxi 0 hj.2))
        (Evolution.raw_piece_congr_aux_smulFun (a := fun t _ ↦ B.H t 1) (a' := fun t _ ↦ B'.H t 1)
          (by funext x; simp only [hH]) (Evolution.raw_piece_congr_aux_uFrPres hxi 1 hj.2)))
      (Evolution.raw_piece_congr_aux_smulFun (a := fun t _ ↦ -(B.OmC t / B.rc t))
        (a' := fun t _ ↦ -(B'.OmC t / B'.rc t))
        (by funext x; simp only [hOmC, hrc]) (Evolution.raw_piece_congr_aux_uFrPres hxi 1 hj.2))
  have hoadv : (Raw.Def46r.FtO_advectBg B κc D N Z j).L =
      (Raw.Def46r.FtO_advectBg B' κc D' N Z' j).L ∧
      ∀ (l : ℕ) (s : Fin 2), (Raw.Def46r.FtO_advectBg B κc D N Z j).g l s t =
        (Raw.Def46r.FtO_advectBg B' κc D' N Z' j).g l s t :=
    Evolution.raw_piece_congr_aux_add
      (Evolution.raw_piece_congr_aux_add
        (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ pd 0 (B.PMOm M t) x)
          (a' := fun t x ↦ pd 0 (B'.PMOm M t) x)
          (by funext x; simp only [hPMOm]) (hvM hj.2 0))
        (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ pd 1 (B.PMOm M t) x)
          (a' := fun t x ↦ pd 1 (B'.PMOm M t) x)
          (by funext x; simp only [hPMOm]) (hvM hj.2 1)))
      (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ -B.PMOmOverR M t x)
        (a' := fun t x ↦ -B'.PMOmOverR M t x)
        (by funext x; simp only [hPMOoR]) (hvM hj.2 1))
  have hoadT : (Raw.Def46r.FtO_advTaylor B κc D N Z j).L =
      (Raw.Def46r.FtO_advTaylor B' κc D' N Z' j).L ∧
      ∀ (l : ℕ) (s : Fin 2), (Raw.Def46r.FtO_advTaylor B κc D N Z j).g l s t =
        (Raw.Def46r.FtO_advTaylor B' κc D' N Z' j).g l s t :=
    Evolution.raw_piece_congr_aux_add hoadv (Evolution.raw_piece_congr_aux_neg hoH)
  have hotra := Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0)
      (a' := fun t x ↦ B'.PMU M t x 0 - B'.PMU 1 t x 0) (by funext x; simp only [hPMU])
      (Evolution.raw_piece_congr_aux_presGradCoeff 0 (Evolution.raw_piece_congr_aux_omToTrig hj.2)))
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1)
      (a' := fun t x ↦ B'.PMU M t x 1 - B'.PMU 1 t x 1) (by funext x; simp only [hPMU])
      (Evolution.raw_piece_congr_aux_presGradCoeff 1 (Evolution.raw_piece_congr_aux_omToTrig hj.2)))
  have hostV := Evolution.raw_piece_congr_aux_smulFun
    (a := fun t x ↦ -(B.PMU M t x 1 * B.PMinvR M t x) - B.mu t * (B.PMrcOverR M t x - 1))
    (a' := fun t x ↦ -(B'.PMU M t x 1 * B'.PMinvR M t x) - B'.mu t * (B'.PMrcOverR M t x - 1))
    (by funext x; simp only [hPMU, hPMiR, hmu, hPMrcR])
      (Evolution.raw_piece_congr_aux_omToTrig hj.2)
  have hotJ : (Raw.Def46r.FtO_torqueJet B κc D N Z j).L =
      (Raw.Def46r.FtO_torqueJet B' κc D' N Z' j).L ∧
      ∀ (l : ℕ) (s : Fin 2), (Raw.Def46r.FtO_torqueJet B κc D N Z j).g l s t =
        (Raw.Def46r.FtO_torqueJet B' κc D' N Z' j).g l s t := by
    refine ⟨by simp only [Raw.Def46r.FtO_torqueJet, hj.1.1], fun l s ↦ ?_⟩
    funext x; simp only [Raw.Def46r.FtO_torqueJet, hj.1.2, hX, hPMk, hkC]
  have hotC : (Raw.Def46r.FtO_torqueCurv B κc D N Z j).L =
      (Raw.Def46r.FtO_torqueCurv B' κc D' N Z' j).L ∧
      ∀ (l : ℕ) (s : Fin 2), (Raw.Def46r.FtO_torqueCurv B κc D N Z j).g l s t =
        (Raw.Def46r.FtO_torqueCurv B' κc D' N Z' j).g l s t := by
    refine ⟨by simp only [Raw.Def46r.FtO_torqueCurv, hj.1.1], fun l s ↦ ?_⟩
    funext x; simp only [Raw.Def46r.FtO_torqueCurv, hj.1.2, hX, hkC]
  have hotE : (Raw.Def46r.FtO_torqueEnv B κc D N Z j).L =
      (Raw.Def46r.FtO_torqueEnv B' κc D' N Z' j).L ∧
      ∀ (l : ℕ) (s : Fin 2), (Raw.Def46r.FtO_torqueEnv B κc D N Z j).g l s t =
        (Raw.Def46r.FtO_torqueEnv B' κc D' N Z' j).g l s t := by
    refine ⟨by simp only [Raw.Def46r.FtO_torqueEnv, hj.1.1], fun l s ↦ ?_⟩
    funext x; simp only [Raw.Def46r.FtO_torqueEnv, hj.1.2, hPMk]
  have hogN := Evolution.raw_piece_congr_aux_smulFun (a := fun t _ ↦ -B.gz t)
      (a' := fun t _ ↦ -B'.gz t)
    (by funext x; simp only [hgz]) hj.1
  have hogT := Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ -(B.PMgz M t x - B.gz t))
    (a' := fun t x ↦ -(B'.PMgz M t x - B'.gz t)) (by funext x; simp only [hPMgz, hgz]) hj.1
  have hobil := Evolution.raw_piece_congr_aux_Ppos
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ -B.PMinvR3 M t x)
      (a' := fun t x ↦ -B'.PMinvR3 M t x)
      (by funext x; simp only [hPMiR3])
      (Evolution.raw_piece_congr_aux_presGrad hX N 0
        (Evolution.raw_piece_congr_aux_mul hj.1 (Evolution.raw_piece_congr_aux_add hsj1.1 hsj.1))))
  have hom : (Raw.Def46r.FtOTrig B κc D N Z j).L = (Raw.Def46r.FtOTrig B' κc D' N Z' j).L ∧
      ∀ (l : ℕ) (s : Fin 2), (Raw.Def46r.FtOTrig B κc D N Z j).g l s t =
        (Raw.Def46r.FtOTrig B' κc D' N Z' j).g l s t :=
    Evolution.raw_piece_congr_aux_add
      (Evolution.raw_piece_congr_aux_add
        (Evolution.raw_piece_congr_aux_add (Evolution.raw_piece_congr_aux_add
      (Evolution.raw_piece_congr_aux_add
        (Evolution.raw_piece_congr_aux_add
          (Evolution.raw_piece_congr_aux_add (Evolution.raw_piece_congr_aux_add
      (Evolution.raw_piece_congr_aux_add
        (Evolution.raw_piece_congr_aux_add (Evolution.raw_piece_congr_aux_add
        hoquad hosq) hoH) hoadT) hotra) hostV) hotJ) hotC) hotE) hogN) hogT) hobil
  exact ⟨hth, Evolution.raw_piece_congr_aux_trigToOm hom⟩

/-- Unpacks `DataAgreeR` into agreement of the scales and of the data at every time of
`[tIn, t]`. -/
theorem raw_causal_aux_data {M : ℕ} {g : RingGeom} {B B' : BgR g}
    {D D' : Evolution.KinData M} {t : ℝ}
    (hA : DataAgreeR B B' D D' t) (ht : B.tIn ≤ t) (κ N : ℝ) :
    B.toBackground.nu κ N = B'.toBackground.nu κ N ∧ B.Aflat = B'.Aflat ∧ ∀ s ∈ Icc B.tIn t,
      D.X s = D'.X s ∧ D.xi N s = D'.xi N s ∧ B.Th s = B'.Th s ∧ B.U s = B'.U s ∧ B.Om s = B'.Om s ∧
        B.xc s = B'.xc s ∧ B.xcdot s = B'.xcdot s := by
  obtain ⟨hB, hD, hN⟩ := hA
  obtain ⟨hν, hdat⟩ := Evolution.raw_piece_congr_aux_data hB hD ht κ N
  obtain ⟨htIn, -, -, hf⟩ := hB
  have hG : B.G B.tIn = B'.G B.tIn := (hdat B.tIn ⟨le_rfl, ht⟩).2.2.1
  refine ⟨hν, ?_, fun s hs ↦
      ⟨(hdat s hs).1, (hdat s hs).2.1, (hf s hs).1, (hf s hs).2.1, (hf s hs).2.2,
    (hN s hs).1, (hN s hs).2⟩⟩
  simp only [Layer.Background.Aflat, ← htIn, hG]

/-- Causality step of `raw_causal`: the piece families agree at every time of `[tIn, t]`. -/
theorem raw_causal_aux_fam (Pr : Layer.Profiles) (p : Layer.LayerParams) (κc Nprev : ℝ)
    {M : ℕ} {g : RingGeom}
    (B B' : BgR g) (D D' : Evolution.KinData M) (t : ℝ) (hA : DataAgreeR B B' D D' t)
    (ht : B.tIn ≤ t) :
    ∀ (j i : ℕ), ∀ t' ∈ Icc B.tIn t,
      ((Raw.pieceFam Pr p B κc D Nprev j i).th.L = (Raw.pieceFam Pr p B' κc D' Nprev j i).th.L ∧
          ∀ (l : ℕ) (q : Fin 2), (Raw.pieceFam Pr p B κc D Nprev j i).th.g l q t' =
            (Raw.pieceFam Pr p B' κc D' Nprev j i).th.g l q t') ∧
        ((Raw.pieceFam Pr p B κc D Nprev j i).om.L = (Raw.pieceFam Pr p B' κc D' Nprev j i).om.L ∧
          ∀ (l : ℕ) (q : Fin 2), (Raw.pieceFam Pr p B κc D Nprev j i).om.g l q t' =
            (Raw.pieceFam Pr p B' κc D' Nprev j i).om.g l q t') := by
  obtain ⟨hν, -, hdat⟩ := raw_causal_aux_data hA ht κc p.N
  have hD := hA.2.1
  have htIn : B.tIn = B'.tIn := hA.1.1
  intro j
  induction j with
  | zero =>
    intro i t' ht'
    exact ⟨⟨rfl, fun _ _ ↦ rfl⟩, ⟨rfl, fun _ _ ↦ rfl⟩⟩
  | succ j ih =>
    intro i t' ht'
    by_cases hi : i ≤ j
    · have e : Raw.pieceFam Pr p B κc D Nprev (j + 1) i = Raw.pieceFam Pr p B κc D Nprev j i := by
        simp only [Raw.pieceFam, hi, ite_true]
      have e' : Raw.pieceFam Pr p B' κc D' Nprev (j + 1) i =
          Raw.pieceFam Pr p B' κc D' Nprev j i := by
        simp only [Raw.pieceFam, hi, ite_true]
      rw [e, e']
      exact ih i t' ht'
    by_cases hi2 : i = j + 1
    · by_cases hj0 : j = 0
      · have e : Raw.pieceFam Pr p B κc D Nprev (j + 1) i =
            BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B.toBackground κc D Nprev := by
          simp only [Raw.pieceFam, hi2, hj0, ite_true]; simp; rfl
        have e' : Raw.pieceFam Pr p B' κc D' Nprev (j + 1) i =
            BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B'.toBackground κc D' Nprev := by
          simp only [Raw.pieceFam, hi2, hj0, ite_true]; simp; rfl
        rw [e, e']
        have htin : B.tIn ∈ Icc B.tIn t := ⟨le_rfl, ht⟩
        exact Evolution.raw_piece_congr_aux_mainPiece Pr p κc Nprev htIn (hD.2 t' ht' B.tIn htin).2
          (hD.2 B.tIn htin t' ht').1 hν
      · have e : Raw.pieceFam Pr p B κc D Nprev (j + 1) i =
            Raw.Def46r.nextPiece B κc D p.N (Raw.pieceFam Pr p B κc D Nprev j) j := by
          simp only [Raw.pieceFam, hi2, hj0, ite_true, ite_false]; simp
        have e' : Raw.pieceFam Pr p B' κc D' Nprev (j + 1) i =
            Raw.Def46r.nextPiece B' κc D' p.N (Raw.pieceFam Pr p B' κc D' Nprev j) j := by
          simp only [Raw.pieceFam, hi2, hj0, ite_true, ite_false]; simp
        rw [e, e']
        unfold Raw.Def46r.nextPiece
        refine Evolution.raw_piece_congr_aux_duhamel κc p.N htIn ht'.1 (fun s hs ↦ ?_)
          (fun s hs ↦ (hD.2 t' ht' s ⟨hs.1, hs.2.trans ht'.2⟩).2)
          (fun s hs ↦ (hD.2 s ⟨hs.1, hs.2.trans ht'.2⟩ t' ht').1) hν
        have hs' : s ∈ Icc B.tIn t := ⟨hs.1, hs.2.trans ht'.2⟩
        obtain ⟨hX, hxi, hTh, hU, hOm, hxc, hxcdot⟩ := hdat s hs'
        have hF := raw_causal_aux_Ft κc p.N j (fun i' hi' ↦ ih i' s hs') hX hxi hTh
            hU hOm hxc hxcdot
        exact ⟨Evolution.raw_piece_congr_aux_neg hF.1, Evolution.raw_piece_congr_aux_neg hF.2⟩
    · have e : Raw.pieceFam Pr p B κc D Nprev (j + 1) i = Layer.Pres2.zero := by
        simp only [Raw.pieceFam, hi, hi2, ite_false]
      have e' : Raw.pieceFam Pr p B' κc D' Nprev (j + 1) i = Layer.Pres2.zero := by
        simp only [Raw.pieceFam, hi, hi2, ite_false]
      rw [e, e']
      exact ⟨⟨rfl, fun _ _ ↦ rfl⟩, ⟨rfl, fun _ _ ↦ rfl⟩⟩

/-- Causality of the raw ring recipe: if two backgrounds and data agree up to time `t`, the layer
swirl, vorticity and dressing coefficients agree at `t`. -/
theorem raw_causal (g : RingGeom) (Pr : Layer.Profiles) (κc : ℝ) (χ₀ : R2 → ℝ) :
    ∀ (p : LayerParams) (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (Nprev t : ℝ), B₁.tIn =
      B₂.tIn → B₁.tIn ≤ t →
      DataAgreeR B₁ B₂ D₁ D₂ t →
        Raw.GamLayer Pr p B₁ κc D₁ Nprev t = Raw.GamLayer Pr p B₂ κc D₂ Nprev t ∧
          Raw.omLayer Pr p χ₀ B₁ κc D₁ Nprev t = Raw.omLayer Pr p χ₀ B₂ κc D₂ Nprev t ∧
          Raw.adOf B₁ D₁ t = Raw.adOf B₂ D₂ t ∧ Raw.bdOf B₁ κc D₁ t = Raw.bdOf B₂ κc D₂ t := by
  intro p B₁ B₂ D₁ D₂ Nprev t htIn ht hA
  have htt : t ∈ Icc B₁.tIn t := ⟨ht, le_rfl⟩
  obtain ⟨-, hAf, hdat⟩ := raw_causal_aux_data hA ht κc p.N
  obtain ⟨hX, -, hTh, hU, hOm, hxc, hxcdot⟩ := hdat t htt
  obtain ⟨hG, -, -, -, -, -, -, -, -, hkC, -⟩ := raw_causal_aux_bg hTh hU hOm hxc hxcdot p.M
  have hXt : D₁.Xt t = D₂.Xt t := hA.2.1.1 t htt
  have hfam := fun j ↦ raw_causal_aux_fam Pr p κc Nprev B₁ B₂ D₁ D₂ t hA ht j j t htt
  have hΓ : Raw.GamLayer Pr p B₁ κc D₁ Nprev t = Raw.GamLayer Pr p B₂ κc D₂ Nprev t := by
    funext x
    unfold Raw.GamLayer
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨⟨hL, hg⟩, -⟩ := hfam j
    simp only [Raw.piece, Layer.Pres2.realTh, Layer.Pres2.phase, hL, hg, hX]
  have hω : Raw.omPieces Pr p B₁ κc D₁ Nprev t = Raw.omPieces Pr p B₂ κc D₂ Nprev t := by
    funext x
    unfold Raw.omPieces
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨-, ⟨hL, hg⟩⟩ := hfam j
    simp only [Raw.piece, Layer.Pres2.realOm, Layer.Pres2.phase, hL, hg, hX]
  have hc : Raw.corrCoeff Pr p B₁ κc D₁ Nprev t = Raw.corrCoeff Pr p B₂ κc D₂ Nprev t := by
    unfold Raw.corrCoeff; rw [hω]
  have hΩ : Raw.omLayer Pr p χ₀ B₁ κc D₁ Nprev t = Raw.omLayer Pr p χ₀ B₂ κc D₂ Nprev t := by
    funext x
    unfold Raw.omLayer
    rw [hω, hc]
  have ha : Raw.adOf B₁ D₁ t = Raw.adOf B₂ D₂ t := by
    simp only [Raw.adOf, Layer.aCoef, Layer.xiN, hXt, hG, hAf]
  have hb : Raw.bdOf B₁ κc D₁ t = Raw.bdOf B₂ κc D₂ t := by
    simp only [Raw.bdOf, Layer.bCoef, Layer.xiN, hXt, hkC]
  exact ⟨hΓ, hΩ, ha, hb⟩

/-- The raw kinematic data of a node recipe. -/
@[expose] def _root_.EulerBlowup.Ring.Layer.NodeRecipeKin.kd {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) : Evolution.KinData M := ⟨R.Xt, R.Phi, R.Rhat⟩

/-- The main piece of a node recipe is the raw main piece of its data. -/
private theorem pieceFam_kd_aux_main (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ M B) (Nprev : ℝ) :
    Layer.mainPiece Pr p R Nprev = Raw.mainPiece Pr p (BgR.ofNode B) κ R.kd Nprev := by rfl

/-- The next Duhamel piece of a node recipe is the raw one. -/
private theorem pieceFam_kd_aux_next {κ : ℝ} {M : ℕ} {g : RingGeom} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Layer.Def46r.nextPiece B R N Z j = Raw.Def46r.nextPiece (BgR.ofNode B) κ R.kd N Z j := by rfl

/-- The piece family of a node recipe is the raw piece family of its data. -/
private theorem pieceFam_kd_aux_fam (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B) (Nprev : ℝ) (j : ℕ) :
    Layer.pieceFam Pr p R Nprev j = Raw.pieceFam Pr p (BgR.ofNode B) κ R.kd Nprev j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    simp only [Layer.pieceFam, Raw.pieceFam, ih, pieceFam_kd_aux_main, pieceFam_kd_aux_next]

/-- On data coming from a node recipe, the raw pieces, passed-on errors and forces are those of the
ring layer recipe: `Layer.piece`, `Layer.Ftilde`, `Layer.FgoodG` and `Layer.FgoodO`. -/
theorem piece_Ftilde_kd (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B) (Nprev : ℝ) (j : ℕ) :
    Layer.piece Pr p R Nprev j = Raw.piece Pr p (BgR.ofNode B) κ R.kd Nprev j ∧
      Layer.Ftilde Pr p R Nprev j = Raw.Ftilde Pr p (BgR.ofNode B) κ R.kd Nprev j ∧
      Layer.FgoodG Kop Pr p R Nprev j = Raw.FgoodG Kop Pr p (BgR.ofNode B) κ R.kd Nprev j ∧
      Layer.FgoodO Kop Pr p R Nprev j = Raw.FgoodO Kop Pr p (BgR.ofNode B) κ R.kd Nprev j := by
  have hf := pieceFam_kd_aux_fam Pr p R Nprev j
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Layer.piece Raw.piece; rw [hf]
  · unfold Layer.Ftilde Raw.Ftilde; rw [hf]; rfl
  · funext t x; unfold Layer.FgoodG Raw.FgoodG; rw [hf]; rfl
  · funext t x; unfold Layer.FgoodO Raw.FgoodO; rw [hf]; rfl

end Evolution
end Ring
end EulerBlowup
