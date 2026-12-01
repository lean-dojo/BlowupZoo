/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit

import EulerBlowup.Geometry.Objects
import EulerBlowup.Geometry.Merid
import EulerBlowup.Layer.Phase
import EulerBlowup.Layer.Amplitude
public import EulerBlowup.Layer.IterationLemma
import BoussinesqBlowup.Layer.Objects
import BoussinesqBlowup.Layer.Recipe
import PDE.FDeriv.PartialDeriv
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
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
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The ring recipe and its forces

The definitions of the ring recipe: the model velocities `vMpres` and `wMpres`, the Taylor
polynomials at the node of the background coefficients (`PMkappa`, `PMgz`, `PMinvR`), the rows of
the forces `FtG` and `FtOTrig` of a piece, the next piece `nextPiece`, the sources `srcGamma` and
`srcOmega`, the piece family `pieceFam` and the recipe `recipeH`. Then the bands of the pieces
(`piece_bands_ring`, `piece_bands_clean_ring`), a uniform bound on the inverse powers of the radius
near the node (`rad_pow_inv_contDiffOn_and_cnormOn_le`), and the rows G1, G3, O1, O5, O7, O8 and
O11 that vanish at the node.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
open BoussinesqBlowup.Layer (seedMode)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The model velocity of a presentation: component `m` of the `sin` and `cos` packet velocity
coefficients `vSRing`, `vCRing` of each mode, recombined into the presentation's quadrature slots.
-/
@[expose] def vMpres (g : RingGeom) (xc : ℝ → R2) (M : ℕ) (X : ℝ → R2 → ℝ) (N : ℝ)
    (P : Analysis.Pres) (m : Fin 2) :
    Analysis.Pres :=
  ⟨P.L, fun l s t x ↦ ∑ q : Fin 2,
    Layer.requad q ((vSRing g (xc t) N l (X t) (P.g l q t) M x) m)
      ((vCRing g (xc t) N l (X t) (P.g l q t) M x) m) s⟩

/-- The model velocity minus the frozen packet velocity `Layer.uFrPres ξ`, the part of the model
velocity beyond its frozen value. -/
@[expose] def wMpres (g : RingGeom) (xc : ℝ → R2) (M : ℕ) (X : ℝ → R2 → ℝ) (N : ℝ) (ξ : ℝ → R2)
    (P : Analysis.Pres)
    (m : Fin 2) : Analysis.Pres :=
  Analysis.Pres.add (vMpres g xc M X N P m) (Analysis.Pres.neg (Layer.uFrPres ξ P m))

namespace NodeBackground

variable (B : NodeBackground g)

/-- Distance to the axis of the point at offset `x` from the node at time `t`. -/
@[expose] def rad (t : ℝ) (x : R2) : ℝ := g.radN (B.xc t) x

/-- Effective buoyancy `2 Γ / r³` of the background swirl at offset `x` from the node. -/
@[expose] def kappaEffN (t : ℝ) (x : R2) : ℝ := 2 * B.Th t x / B.rad t x ^ 3

/-- Pumping field `2 ∂_z Γ / r³` of the background swirl at offset `x` from the node. -/
@[expose] def gzField (t : ℝ) (x : R2) : ℝ := 2 * pd 0 (B.Th t) x / B.rad t x ^ 3

/-- Taylor polynomial of degree `M` at the node of the effective buoyancy field. -/
@[expose] def PMkappa (M : ℕ) (t : ℝ) : R2 → ℝ := Analysis.taylorTrunc M (B.kappaEffN t)

/-- Taylor polynomial of degree `M` at the node of the pumping field. -/
@[expose] def PMgz (M : ℕ) (t : ℝ) : R2 → ℝ := Analysis.taylorTrunc M (B.gzField t)

/-- Taylor polynomial of degree `M` at the node of `Ω / r`. -/
@[expose]
def PMOmOverR (M : ℕ) (t : ℝ) : R2 → ℝ := Analysis.taylorTrunc M (fun x ↦ B.Om t x / B.rad t x)

/-- Taylor polynomial of degree `M` at the node of `1 / r`. -/
@[expose] def PMinvR (M : ℕ) (t : ℝ) : R2 → ℝ := Analysis.taylorTrunc M (fun x ↦ (B.rad t x)⁻¹)

/-- Taylor polynomial of degree `M` at the node of `r_c / r`. -/
@[expose]
def PMrcOverR (M : ℕ) (t : ℝ) : R2 → ℝ := Analysis.taylorTrunc M (fun x ↦ B.rc t / B.rad t x)

/-- Taylor polynomial of degree `M` at the node of `1 / r³`. -/
@[expose] def PMinvR3 (M : ℕ) (t : ℝ) : R2 → ℝ := Analysis.taylorTrunc M (fun x ↦ (B.rad t x ^ 3)⁻¹)

end NodeBackground

namespace Def46r

variable (B)

/-- The quadratic swirl term of piece `j`: the model velocity of piece `j` dotted with the gradient
of the swirl of the pieces up to `j`, plus the model velocity of the pieces before `j` dotted with
the gradient of the swirl of piece `j`. -/
@[expose]
def quadG (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.dot (fun m ↦ vMpres g B.xc M R.X N (Z j).om m) (fun m ↦
      Layer.presGrad R.X N m (sumTo Z j).th))
    (Analysis.Pres.dot (fun m ↦ vMpres g B.xc M R.X N (sumTo Z (j - 1)).om m)
      (fun m ↦ Layer.presGrad R.X N m (Z j).th))

/-- The quadratic vorticity term of piece `j`, the same pairing with the vorticity in trigonometric
form. -/
@[expose]
def quadO (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.dot (fun m ↦ vMpres g B.xc M R.X N (Z j).om m)
      (fun m ↦ Layer.presGrad R.X N m (Layer.omToTrig (sumTo Z j).om)))
    (Analysis.Pres.dot (fun m ↦ vMpres g B.xc M R.X N (sumTo Z (j - 1)).om m)
      (fun m ↦ Layer.presGrad R.X N m (Layer.omToTrig (Z j).om)))

/-- The quadratic stretching term of piece `j`: radial model velocity times vorticity, piece `j`
against the pieces up to `j` and the earlier pieces against piece `j`. -/
@[expose]
def stretchQuadO (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR M t x)
    (Analysis.Pres.add
      (Analysis.Pres.mul (vMpres g B.xc M R.X N (Z j).om 1) (Layer.omToTrig (sumTo Z j).om))
      (Analysis.Pres.mul (vMpres g B.xc M R.X N (sumTo Z (j - 1)).om 1) (Layer.omToTrig (Z j).om)))

/-- Row G5 of the swirl force: the oscillating part of the quadratic swirl term. -/
@[expose]
def FtG_quad (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.Ppos (quadG B R N Z j)

/-- Row G3 of the swirl force: the model velocity of piece `j` against the gradient of the Taylor
polynomial of the background swirl beyond degree 1. -/
@[expose]
def FtG_taylor (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ pd 0 (B.PMTh M t) x - pd 0 (B.PMTh 1 t) x)
      (vMpres g B.xc M R.X N (Z j).om 0))
    (Analysis.Pres.smulFun (fun t x ↦ pd 1 (B.PMTh M t) x - pd 1 (B.PMTh 1 t) x)
      (vMpres g B.xc M R.X N (Z j).om 1))

/-- Row G4 of the swirl force: the background swirl gradient at the node against the model velocity
minus its frozen part. -/
@[expose]
def FtG_frozen (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t _ ↦ B.G t 0) (wMpres g B.xc M R.X N (R.xi N) (Z j).om 0))
    (Analysis.Pres.smulFun (fun t _ ↦ B.G t 1) (wMpres g B.xc M R.X N (R.xi N) (Z j).om 1))

/-- Row G1 of the swirl force: transport of piece `j` by the background velocity Taylor polynomial
beyond degree 1. -/
@[expose] def FtG_transport (_R : NodeRecipeKin κ M B) (_N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0)
      (Layer.presGradCoeff 0 (Z j).th))
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1)
      (Layer.presGradCoeff 1 (Z j).th))

/-- The swirl force of piece `j`, the sum of rows G5, G3, G4 and G1. -/
@[expose] def FtG (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add (Analysis.Pres.add
    (Analysis.Pres.add (FtG_quad B R N Z j) (FtG_taylor B R N Z j))
    (FtG_frozen B R N Z j)) (FtG_transport B R N Z j)

/-- Row O12 of the vorticity force: the oscillating part of the quadratic vorticity term. -/
@[expose]
def FtO_quad (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.Ppos (quadO B R N Z j)

/-- Row O13 of the vorticity force: the oscillating part of the quadratic stretching term. -/
@[expose] def FtO_stretchQuad (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.Ppos (stretchQuadO B R N Z j)

/-- Row O3 of the vorticity force: the frozen velocity of piece `j` against the background vorticity
gradient `H` at the node, with the curvature correction `-Ω_c / r_c` on the radial component. -/
@[expose]
def FtO_Hline (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.add
      (Analysis.Pres.smulFun (fun t _ ↦ B.H t 0) (Layer.uFrPres (R.xi N) (Z j).om 0))
      (Analysis.Pres.smulFun (fun t _ ↦ B.H t 1) (Layer.uFrPres (R.xi N) (Z j).om 1)))
    (Analysis.Pres.smulFun (fun t _ ↦ -(B.OmC t / B.rc t)) (Layer.uFrPres (R.xi N) (Z j).om 1))

/-- Advection of the background vorticity Taylor polynomial by the model velocity of piece `j`, with
the stretching correction `-(Ω / r)` on the radial component. -/
@[expose]
def FtO_advectBg (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.add
      (Analysis.Pres.smulFun (fun t x ↦ pd 0 (B.PMOm M t) x) (vMpres g B.xc M R.X N (Z j).om 0))
      (Analysis.Pres.smulFun (fun t x ↦ pd 1 (B.PMOm M t) x) (vMpres g B.xc M R.X N (Z j).om 1)))
    (Analysis.Pres.smulFun (fun t x ↦ -B.PMOmOverR M t x) (vMpres g B.xc M R.X N (Z j).om 1))

/-- Row O4 of the vorticity force: `FtO_advectBg` minus its frozen line part `FtO_Hline`. -/
@[expose]
def FtO_advTaylor (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add (FtO_advectBg B R N Z j) (Analysis.Pres.neg (FtO_Hline B R N Z j))

/-- Row O1 of the vorticity force: transport of the vorticity of piece `j` by the background
velocity Taylor polynomial beyond degree 1. -/
@[expose] def FtO_transport (_R : NodeRecipeKin κ M B) (_N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0)
      (Layer.presGradCoeff 0 (Layer.omToTrig (Z j).om)))
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1)
      (Layer.presGradCoeff 1 (Layer.omToTrig (Z j).om)))

/-- Row O5 of the vorticity force: the stretching coefficient `-(U_r / r) - μ (r_c / r - 1)` in
Taylor form times the vorticity of piece `j`. -/
@[expose] def FtO_stretchV (_R : NodeRecipeKin κ M B) (_N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.smulFun
    (fun t x ↦ -(B.PMU M t x 1 * B.PMinvR M t x) - B.mu t * (B.PMrcOverR M t x - 1))
    (Layer.omToTrig (Z j).om)

/-- Row O7 of the vorticity force: the deviation of the effective buoyancy Taylor polynomial from
its node value `κ_C`, against the swirl of piece `j` times `N l ∂_z X`. -/
@[expose]
def FtO_torqueJet (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  ⟨(Z j).th.L, fun l s t x ↦ ∑ q : Fin 2,
    Layer.requad q 0
      (-((B.PMkappa M t x - B.kappaC t) * ((Z j).th.g l q t x * (N * l * pd 0 (R.X t) x)))) s⟩

/-- Row O8 of the vorticity force: `κ_C` times the swirl of piece `j` times
`N l (∂_z X - ∂_z X(0))`, the curvature of the phase. -/
@[expose] def FtO_torqueCurv (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  ⟨(Z j).th.L, fun l s t x ↦ ∑ q : Fin 2,
    Layer.requad q 0
      (-(B.kappaC t * ((Z j).th.g l q t x * (N * l * (pd 0 (R.X t) x - pd 0 (R.X t) 0))))) s⟩

/-- Row O9 of the vorticity force: the effective buoyancy against the axial derivative of the swirl
envelope of piece `j`. -/
@[expose] def FtO_torqueEnv (_R : NodeRecipeKin κ M B) (_N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  ⟨(Z j).th.L, fun l s t x ↦ ∑ q : Fin 2,
    Layer.requad q (-(B.PMkappa M t x * pd 0 ((Z j).th.g l q t) x)) 0 s⟩

/-- Row O10 of the vorticity force: the pumping coefficient `-g_z` at the node times the swirl of
piece `j`. -/
@[expose]
def FtO_gzNodal (_R : NodeRecipeKin κ M B) (_N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.smulFun (fun t _ ↦ -B.gz t) (Z j).th

/-- Row O11 of the vorticity force: the deviation of the pumping Taylor polynomial from its node
value times the swirl of piece `j`. -/
@[expose] def FtO_gzTaylor (_R : NodeRecipeKin κ M B) (_N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.smulFun (fun t x ↦ -(B.PMgz M t x - B.gz t)) (Z j).th

/-- Row O14 of the vorticity force: the oscillating part of `-r⁻³ ∂_z` of the swirl of piece `j`
times the swirl of the pieces before and up to `j`, the quadratic torque. -/
@[expose]
def FtO_bilinear (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.Ppos
    (Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 M t x)
      (Layer.presGrad R.X N 0
        (Analysis.Pres.mul (Z j).th (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th))))

/-- The vorticity force of piece `j` in trigonometric form, the sum of rows O12, O13, O3, O4, O1,
O5, O7, O8, O9, O10, O11 and O14. -/
@[expose]
def FtOTrig (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add (Analysis.Pres.add
    (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add
    (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add
      (FtO_quad B R N Z j) (FtO_stretchQuad B R N Z j)) (FtO_Hline B R N Z j))
        (FtO_advTaylor B R N Z j))
      (FtO_transport B R N Z j)) (FtO_stretchV B R N Z j)) (FtO_torqueJet B R N Z j))
        (FtO_torqueCurv B R N Z j))
      (FtO_torqueEnv B R N Z j)) (FtO_gzNodal B R N Z j)) (FtO_gzTaylor B R N Z j))
        (FtO_bilinear B R N Z j)

/-- The force of piece `j`: the swirl force `FtG` and the vorticity force `FtOTrig` converted back
to the vorticity presentation. -/
@[expose] def Ft (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Layer.Pres2 :=
  ⟨FtG B R N Z j, Layer.trigToOm (FtOTrig B R N Z j)⟩

/-- The next piece: the Duhamel integral of minus the force of piece `j`. -/
@[expose]
def nextPiece (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Layer.Pres2 :=
  Layer.duhamel R N (Layer.Pres2.neg (Ft B R N Z j))

/-- The swirl source table of piece `j`, row by row: G1 transport, G3 Taylor, G4 frozen, G5
quadratic, and zero in rows G2, G6, G7. -/
@[expose] def srcGamma (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    RowGamma → Analysis.Pres
  | .G1 => FtG_transport B R N Z j
  | .G2 => Analysis.Pres.zero
  | .G3 => FtG_taylor B R N Z j
  | .G4 => FtG_frozen B R N Z j
  | .G5 => FtG_quad B R N Z j
  | .G6 => Analysis.Pres.zero
  | .G7 => Analysis.Pres.zero

/-- The vorticity source table of piece `j`, row by row from O1 to O14, with rows O2, O6, O15, O16
zero on the ring. -/
@[expose] def srcOmega (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) :
    RowOmega → Analysis.Pres
  | .O1 => FtO_transport B R N Z j
  | .O2 => Analysis.Pres.zero
  | .O3 => FtO_Hline B R N Z j
  | .O4 => FtO_advTaylor B R N Z j
  | .O5 => FtO_stretchV B R N Z j
  | .O6 => Analysis.Pres.zero
  | .O7 => FtO_torqueJet B R N Z j
  | .O8 => FtO_torqueCurv B R N Z j
  | .O9 => FtO_torqueEnv B R N Z j
  | .O10 => FtO_gzNodal B R N Z j
  | .O11 => FtO_gzTaylor B R N Z j
  | .O12 => FtO_quad B R N Z j
  | .O13 => FtO_stretchQuad B R N Z j
  | .O14 => FtO_bilinear B R N Z j
  | .O15 => Analysis.Pres.zero
  | .O16 => Analysis.Pres.zero

end Def46r

/-- The insertion ramp of the layer, the planar `BoussinesqBlowup.Layer.ramp` for the background. -/
@[expose] def ramp (Pr : Layer.Profiles) (B : NodeBackground g) (Nprev : ℝ) (t : ℝ) : ℝ :=
  BoussinesqBlowup.Layer.ramp Pr B.toBackground Nprev t

/-- The main piece: the seed mode evolved from the start of the stage by the ring solution operator
and switched on by the ramp. -/
@[expose] def mainPiece (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B)
    (Nprev : ℝ) : Layer.Pres2 :=
  Layer.Pres2.smulTime (ramp Pr B Nprev) (Layer.solOp R p.N B.tIn (seedMode Pr p))

/-- The family of pieces after `j` steps: the main piece first, then each next piece the Duhamel
integral of minus the force of the previous ones, and zero beyond. -/
@[expose]
def pieceFam (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B) (Nprev : ℝ) :
    ℕ → (ℕ → Layer.Pres2)
  | 0 => fun _ ↦ Layer.Pres2.zero
  | j + 1 => fun i ↦
      if i ≤ j then pieceFam Pr p R Nprev j i
      else if i = j + 1 then
        (if j =
            0 then mainPiece Pr p R Nprev else Def46r.nextPiece B R p.N (pieceFam Pr p R Nprev j) j)
      else Layer.Pres2.zero

/-- The `j`-th piece of the layer. -/
@[expose]
def piece (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B) (Nprev : ℝ)
    (j : ℕ) : Layer.Pres2 :=
  pieceFam Pr p R Nprev j j

/-- The force left by the pieces up to `j`, the force `Ft` of the family at stage `j`. -/
@[expose]
def Ftilde (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B) (Nprev : ℝ)
    (j : ℕ) : Layer.Pres2 :=
  Def46r.Ft B R p.N (pieceFam Pr p R Nprev j) j

/-- The Duhamel sources of the recipe, minus the forces `Ftilde`. -/
@[expose]
def recipeH (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B) (Nprev : ℝ) :
    ℕ → Layer.Pres2 :=
  fun j ↦ Layer.Pres2.neg (Ftilde Pr p R Nprev j)

/-- The number of modes of a sum of presentations is the larger of the two. -/
private theorem piece_bands_ring_s_unq_2_aux_Ladd (P Q : Analysis.Pres) :
    (Analysis.Pres.add P Q).L =
    max P.L Q.L := rfl

/-- The number of modes of a product of presentations is the sum of the two. -/
private theorem piece_bands_ring_s_unq_2_aux_Lmul (P Q : Analysis.Pres) :
    (Analysis.Pres.mul P Q).L =
    P.L + Q.L := rfl

/-- Negation keeps the number of modes. -/
private theorem piece_bands_ring_s_unq_2_aux_Lneg (P : Analysis.Pres) :
    (Analysis.Pres.neg P).L = P.L := rfl

/-- Multiplication by a function keeps the number of modes. -/
private theorem piece_bands_ring_s_unq_2_aux_Lsmul (a : ℝ → R2 → ℝ) (P : Analysis.Pres) :
    (Analysis.Pres.smulFun a P).L = P.L := rfl

/-- Taking the oscillating part keeps the number of modes. -/
private theorem piece_bands_ring_s_unq_2_aux_LPpos (P : Analysis.Pres) :
    (Analysis.Pres.Ppos P).L = P.L := rfl

/-- The number of modes of a dot product of presentations. -/
private theorem piece_bands_ring_s_unq_2_aux_Ldot (U V : Fin 2 → Analysis.Pres) :
    (Analysis.Pres.dot U V).L = max ((U 0).L + (V 0).L) ((U 1).L + (V 1).L) := rfl

/-- The model velocity has as many modes as its presentation. -/
theorem piece_bands_ring_s_unq_2_aux_LvM (g : RingGeom) (xc : ℝ → R2) (M : ℕ) (X : ℝ → R2 → ℝ)
    (N : ℝ) (P : Analysis.Pres)
    (m : Fin 2) : (vMpres g xc M X N P m).L = P.L := by rfl

/-- The model velocity minus its frozen part has as many modes as its presentation. -/
private theorem piece_bands_ring_s_unq_2_aux_LwM (g : RingGeom) (xc : ℝ → R2) (M : ℕ)
    (X : ℝ → R2 → ℝ) (N : ℝ) (ξ : ℝ → R2)
    (P : Analysis.Pres) (m : Fin 2) : (wMpres g xc M X N ξ P m).L = max P.L P.L := rfl

/-- The frozen packet velocity has as many modes as its presentation. -/
theorem piece_bands_ring_s_unq_2_aux_LuFr (ξ : ℝ → R2) (P : Analysis.Pres) (m : Fin 2) :
    (Layer.uFrPres ξ P m).L = P.L := by rfl

/-- The gradient of a presentation keeps the number of modes. -/
private theorem piece_bands_ring_s_unq_2_aux_Lgrad (X : ℝ → R2 → ℝ) (N : ℝ) (i : Fin 2)
    (P : Analysis.Pres) :
    (Layer.presGrad X N i P).L = P.L := rfl

/-- The coefficient gradient of a presentation keeps the number of modes. -/
private theorem piece_bands_ring_s_unq_2_aux_LgradC (i : Fin 2) (P : Analysis.Pres) :
    (Layer.presGradCoeff i P).L = P.L := rfl

/-- Conversion to trigonometric form keeps the number of modes. -/
private theorem piece_bands_ring_s_unq_2_aux_LoT (P : Analysis.Pres) :
    (Layer.omToTrig P).L = P.L := rfl

/-- Conversion from trigonometric form keeps the number of modes. -/
private theorem piece_bands_ring_s_unq_2_aux_LtO (P : Analysis.Pres) :
    (Layer.trigToOm P).L = P.L := rfl

/-- If every piece `i` has at most `2 ^ i` modes, the force of piece `j` has at most `2 ^ (j + 1)`.
-/
private theorem piece_bands_ring_s_unq_2_aux_Ft {κ : ℝ} {M : ℕ} {g : RingGeom}
    (B : NodeBackground g) (R : NodeRecipeKin κ M B)
    (N : ℝ) {Z : ℕ → Layer.Pres2} (hL : ∀ i, (Z i).th.L ≤ 2 ^ i ∧ (Z i).om.L ≤ 2 ^ i) (j : ℕ) :
    (Def46r.Ft B R N Z j).th.L ≤ 2 ^ (j + 1) ∧ (Def46r.Ft B R N Z j).om.L ≤ 2 ^ (j + 1) := by
  have hS : ∀ n, (sumTo Z n).th.L ≤ 2 ^ n ∧ (sumTo Z n).om.L ≤ 2 ^ n :=
    fun n ↦ Layer.piece_bands_auxLsum (F := fun i ↦ Z (i + 1)) (fun i ↦ hL (i + 1)) n
  have hjm : 2 ^ (j - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)
  have h1 := (hL j).1; have h2 := (hL j).2; have h3 := (hS j).1; have h4 := (hS j).2
  have h5 := (hS (j - 1)).1; have h6 := (hS (j - 1)).2
  constructor
  · simp only [Def46r.Ft, Def46r.FtG, Def46r.FtG_quad, Def46r.FtG_taylor, Def46r.FtG_frozen,
      Def46r.FtG_transport, Def46r.quadG, piece_bands_ring_s_unq_2_aux_Ladd,
        piece_bands_ring_s_unq_2_aux_Lsmul,
      piece_bands_ring_s_unq_2_aux_LPpos, piece_bands_ring_s_unq_2_aux_Ldot,
        piece_bands_ring_s_unq_2_aux_LvM,
      piece_bands_ring_s_unq_2_aux_LwM, piece_bands_ring_s_unq_2_aux_Lgrad,
        piece_bands_ring_s_unq_2_aux_LgradC]
    omega
  · simp only [Def46r.Ft, Def46r.FtOTrig, Def46r.FtO_quad, Def46r.FtO_stretchQuad, Def46r.FtO_Hline,
      Def46r.FtO_advTaylor, Def46r.FtO_advectBg, Def46r.FtO_transport, Def46r.FtO_stretchV,
      Def46r.FtO_torqueJet, Def46r.FtO_torqueCurv, Def46r.FtO_torqueEnv, Def46r.FtO_gzNodal,
      Def46r.FtO_gzTaylor, Def46r.FtO_bilinear, Def46r.quadO, Def46r.stretchQuadO,
      piece_bands_ring_s_unq_2_aux_Ladd, piece_bands_ring_s_unq_2_aux_Lmul,
        piece_bands_ring_s_unq_2_aux_Lneg,
      piece_bands_ring_s_unq_2_aux_Lsmul, piece_bands_ring_s_unq_2_aux_LPpos,
        piece_bands_ring_s_unq_2_aux_Ldot,
      piece_bands_ring_s_unq_2_aux_LvM, piece_bands_ring_s_unq_2_aux_LuFr,
        piece_bands_ring_s_unq_2_aux_Lgrad,
      piece_bands_ring_s_unq_2_aux_LgradC, piece_bands_ring_s_unq_2_aux_LoT,
        piece_bands_ring_s_unq_2_aux_LtO]
    omega

/-- The Duhamel integral of minus a source with at most `2 ^ j` modes has at most `2 ^ j` modes. -/
private theorem piece_bands_ring_s_unq_2_aux_Next {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ M B)
    (N : ℝ) {j : ℕ} {H : Layer.Pres2} (hL : H.th.L ≤ 2 ^ j ∧ H.om.L ≤ 2 ^ j) :
    (Layer.duhamel R N (Layer.Pres2.neg H)).th.L ≤ 2 ^ j ∧
    (Layer.duhamel R N (Layer.Pres2.neg H)).om.L ≤ 2 ^ j :=
  ⟨max_le hL.1 hL.2, max_le hL.1 hL.2⟩

/-- Piece `j ≥ 1` has at most `2 ^ j` modes and its force at most `2 ^ (j + 1)`. -/
theorem piece_bands_ring_s_unq_2_aux_L (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) :
    ∀ j, 1 ≤ j →
      (piece Pr p R Nprev j).th.L ≤ 2 ^ j ∧ (piece Pr p R Nprev j).om.L ≤ 2 ^ j ∧
      (Ftilde Pr p R Nprev j).th.L ≤ 2 ^ (j + 1) ∧ (Ftilde Pr p R Nprev j).om.L ≤ 2 ^ (j + 1) := by
  have hmain : (mainPiece Pr p R Nprev).th.L ≤ 2 ^ 1 ∧ (mainPiece Pr p R Nprev).om.L ≤ 2 ^ 1 := by
    constructor
    · change max 1 0 ≤ 2 ^ 1; norm_num
    · change max 1 0 ≤ 2 ^ 1; norm_num
  have hzero : ∀ i, Layer.Pres2.zero.th.L ≤ 2 ^ i ∧ Layer.Pres2.zero.om.L ≤ 2 ^ i :=
    fun i ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hFam : ∀ j i, (pieceFam Pr p R Nprev j i).th.L ≤ 2 ^ i ∧
      (pieceFam Pr p R Nprev j i).om.L ≤ 2 ^ i := by
    intro j
    induction j with
    | zero => intro i; exact hzero i
    | succ j ih =>
        intro i
        simp only [pieceFam]
        split_ifs with h1 h2 h3
        · exact ih i
        · subst h3; rw [h2]; exact hmain
        · rw [h2]
          exact piece_bands_ring_s_unq_2_aux_Next R p.N
              (piece_bands_ring_s_unq_2_aux_Ft B R p.N ih j)
        · exact hzero i
  intro j _
  obtain ⟨hL1, hL2⟩ := hFam j j
  obtain ⟨hL3, hL4⟩ := piece_bands_ring_s_unq_2_aux_Ft B R p.N (hFam j) j
  exact ⟨hL1, hL2, hL3, hL4⟩

/-- The model velocity has no mode-zero part. -/
theorem piece_bands_ring_s_cyl_8_aux_vM0 (rg : RingGeom) (xc : ℝ → R2) (M : ℕ)
    (X : ℝ → R2 → ℝ) (N : ℝ)
    (P : Analysis.Pres) (m : Fin 2) :
    ∀ (q : Fin 2) (t : ℝ), (vMpres rg xc M X N P m).g 0 q t = fun _ ↦ 0 := by
  intro q t
  funext x
  have hφ : Layer.phiL 0 (X t) = fun _ ↦ (0 : ℝ) := by funext y; simp [Layer.phiL]
  have hgs : ∀ y : R2, Layer.gradSq (fun _ : R2 ↦ (0 : ℝ)) y = 0 := fun y ↦ by
    simp [Layer.gradSq, pd]
  have ha : ∀ (f : R2 → ℝ) (k : ℕ), aRing rg (xc t) N (fun _ : R2 ↦ (0 : ℝ)) f k = fun _ ↦ 0 := by
    intro f k
    induction k with
    | zero => funext y; simp [aRing, hgs y]
    | succ k _ => funext y; simp [aRing, hgs y]
  have hA : ∀ f : R2 → ℝ, ARing rg (xc t) N (fun _ : R2 ↦ (0 : ℝ)) f M = fun _ ↦ 0 := by
    intro f; funext y; unfold ARing; exact Finset.sum_eq_zero fun k _ ↦ by rw [ha f k]
  have hpg : ∀ y : R2, perpGrad (fun _ : R2 ↦ (0 : ℝ)) y = 0 := fun y ↦ by simp [perpGrad, pd]
  have hS : ∀ f : R2 → ℝ, vSRing rg (xc t) N 0 (X t) f M x = 0 := by
    intro f
    simp only [vSRing, vParSRing, vPerpSRing, hφ, hA]
    simp [hpg]
  have hC : ∀ f : R2 → ℝ, vCRing rg (xc t) N 0 (X t) f M x = 0 := by
    intro f
    simp only [vCRing, vParCRing, vPerpCRing, hφ, hA]
    simp [hpg]
  change (∑ q' : Fin 2, Layer.requad q' ((vSRing rg (xc t) N 0 (X t) (P.g 0 q' t) M x) m)
      ((vCRing rg (xc t) N 0 (X t) (P.g 0 q' t) M x) m) q) = 0
  simp only [hS, hC, PiLp.zero_apply]
  rw [Fin.sum_univ_two]
  fin_cases q <;> simp [Layer.requad]

/-- The model velocity minus its frozen part has no mode-zero part. -/
private theorem piece_bands_ring_s_cyl_8_aux_wM0 (rg : RingGeom) (xc : ℝ → R2) (M : ℕ)
    (X : ℝ → R2 → ℝ) (N : ℝ)
    (ξ : ℝ → R2) (P : Analysis.Pres) (m : Fin 2) :
    ∀ (q : Fin 2) (t : ℝ), (wMpres rg xc M X N ξ P m).g 0 q t = fun _ ↦ 0 :=
  Layer.piece_bands_auxAdd0 (piece_bands_ring_s_cyl_8_aux_vM0 rg xc M X N P m)
    (Layer.piece_bands_auxNeg0 (Layer.piece_bands_auxUFr0 ξ P m))

/-- If no piece has a mode-zero part, the force of piece `j` has none. -/
private theorem piece_bands_ring_s_cyl_8_aux_Ft0 {κ : ℝ} {M : ℕ} {rg : RingGeom}
    {B : NodeBackground rg}
    (R : NodeRecipeKin κ M B) (N : ℝ) {Z : ℕ → Layer.Pres2}
    (h0 : ∀ i, (∀ (q : Fin 2) (t : ℝ), (Z i).th.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (Z i).om.g 0 q t = fun _ ↦ 0)) (j : ℕ) :
    (∀ (q : Fin 2) (t : ℝ), (Def46r.Ft B R N Z j).th.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (Def46r.Ft B R N Z j).om.g 0 q t = fun _ ↦ 0) := by
  have hvM := fun (P : Analysis.Pres) (m : Fin 2) ↦
      piece_bands_ring_s_cyl_8_aux_vM0 rg B.xc M R.X N P m
  have hwM := fun (P : Analysis.Pres) (m : Fin 2) ↦
      piece_bands_ring_s_cyl_8_aux_wM0 rg B.xc M R.X N (R.xi N) P m
  constructor
  · have hT1 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtG_quad B R N Z j).g 0 q t = fun _ ↦ 0 :=
      Layer.piece_bands_auxPpos0 _
    have hT2 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtG_taylor B R N Z j).g 0 q t = fun _ ↦ 0 :=
      Layer.piece_bands_auxAdd0 (Layer.piece_bands_auxSmul0 _ (hvM _ 0))
        (Layer.piece_bands_auxSmul0 _ (hvM _ 1))
    have hT3 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtG_frozen B R N Z j).g 0 q t = fun _ ↦ 0 :=
      Layer.piece_bands_auxAdd0 (Layer.piece_bands_auxSmul0 _ (hwM _ 0))
        (Layer.piece_bands_auxSmul0 _ (hwM _ 1))
    have hT4 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtG_transport B R N Z j).g 0 q t = fun _ ↦ 0 :=
      Layer.piece_bands_auxAdd0
        (Layer.piece_bands_auxSmul0 _ (Layer.piece_bands_auxPGC0 0 (h0 j).1))
        (Layer.piece_bands_auxSmul0 _ (Layer.piece_bands_auxPGC0 1 (h0 j).1))
    exact Layer.piece_bands_auxAdd0
        (Layer.piece_bands_auxAdd0 (Layer.piece_bands_auxAdd0 hT1 hT2) hT3) hT4
  · have hO1 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtO_quad B R N Z j).g 0 q t = fun _ ↦ 0 :=
      Layer.piece_bands_auxPpos0 _
    have hO2 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtO_stretchQuad B R N Z j).g 0 q t = fun _ ↦ 0 :=
      Layer.piece_bands_auxPpos0 _
    have hO3 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtO_Hline B R N Z j).g 0 q t = fun _ ↦ 0 :=
      Layer.piece_bands_auxAdd0
        (Layer.piece_bands_auxAdd0 (Layer.piece_bands_auxSmul0 _ (Layer.piece_bands_auxUFr0 _ _ 0))
          (Layer.piece_bands_auxSmul0 _ (Layer.piece_bands_auxUFr0 _ _ 1)))
        (Layer.piece_bands_auxSmul0 _ (Layer.piece_bands_auxUFr0 _ _ 1))
    have hO4a : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtO_advectBg B R N Z j).g 0 q t = fun _ ↦ 0 :=
      Layer.piece_bands_auxAdd0
        (Layer.piece_bands_auxAdd0 (Layer.piece_bands_auxSmul0 _ (hvM _ 0))
          (Layer.piece_bands_auxSmul0 _ (hvM _ 1)))
        (Layer.piece_bands_auxSmul0 _ (hvM _ 1))
    have hO4 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtO_advTaylor B R N Z j).g 0 q t = fun _ ↦ 0 :=
      Layer.piece_bands_auxAdd0 hO4a (Layer.piece_bands_auxNeg0 hO3)
    have hO5 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtO_transport B R N Z j).g 0 q t = fun _ ↦ 0 :=
      Layer.piece_bands_auxAdd0
        (Layer.piece_bands_auxSmul0 _
          (Layer.piece_bands_auxPGC0 0 (Layer.piece_bands_auxOT0 (h0 j).2)))
        (Layer.piece_bands_auxSmul0 _
          (Layer.piece_bands_auxPGC0 1 (Layer.piece_bands_auxOT0 (h0 j).2)))
    have hO6 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtO_stretchV B R N Z j).g 0 q t = fun _ ↦ 0 :=
      Layer.piece_bands_auxSmul0 _ (Layer.piece_bands_auxOT0 (h0 j).2)
    have hO7 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtO_torqueJet B R N Z j).g 0 q t = fun _ ↦ 0 := by
      intro q t
      funext x
      change (∑ s : Fin 2, Layer.requad s 0
        (-((B.PMkappa M t x - B.kappaC t) *
          ((Z j).th.g 0 s t x * (N * ((0 : ℕ) : ℝ) * pd 0 (R.X t) x)))) q) = 0
      rw [Fin.sum_univ_two]
      fin_cases q <;> simp [Layer.requad]
    have hO8 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtO_torqueCurv B R N Z j).g 0 q t = fun _ ↦ 0 := by
      intro q t
      funext x
      change (∑ s : Fin 2, Layer.requad s 0
        (-(B.kappaC t * ((Z j).th.g 0 s t x *
          (N * ((0 : ℕ) : ℝ) * (pd 0 (R.X t) x - pd 0 (R.X t) 0))))) q) = 0
      rw [Fin.sum_univ_two]
      fin_cases q <;> simp [Layer.requad]
    have hO9 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtO_torqueEnv B R N Z j).g 0 q t = fun _ ↦ 0 := by
      intro q t
      funext x
      have hz : ∀ s : Fin 2, pd 0 ((Z j).th.g 0 s t) x = 0 := fun s ↦ by
        rw [(h0 j).1 s t]; simp [pd]
      change (∑ s : Fin 2, Layer.requad s (-(B.PMkappa M t x * pd 0 ((Z j).th.g 0 s t) x)) 0 q) = 0
      rw [Fin.sum_univ_two, hz 0, hz 1]
      fin_cases q <;> simp [Layer.requad]
    have hO10 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtO_gzNodal B R N Z j).g 0 q t = fun _ ↦ 0 :=
      Layer.piece_bands_auxSmul0 _ (h0 j).1
    have hO11 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtO_gzTaylor B R N Z j).g 0 q t = fun _ ↦ 0 :=
      Layer.piece_bands_auxSmul0 _ (h0 j).1
    have hO12 : ∀ (q : Fin 2) (t : ℝ), (Def46r.FtO_bilinear B R N Z j).g 0 q t = fun _ ↦ 0 :=
      Layer.piece_bands_auxPpos0 _
    exact Layer.piece_bands_auxTO0
      (Layer.piece_bands_auxAdd0 (Layer.piece_bands_auxAdd0
        (Layer.piece_bands_auxAdd0 (Layer.piece_bands_auxAdd0
        (Layer.piece_bands_auxAdd0 (Layer.piece_bands_auxAdd0
          (Layer.piece_bands_auxAdd0 (Layer.piece_bands_auxAdd0
        (Layer.piece_bands_auxAdd0
          (Layer.piece_bands_auxAdd0 (Layer.piece_bands_auxAdd0 hO1 hO2) hO3) hO4)
          hO5) hO6)
        hO7) hO8) hO9) hO10) hO11) hO12)

/-- The Duhamel integral of minus a source without mode-zero part has none. -/
private theorem piece_bands_ring_s_cyl_8_aux_next0 {κ : ℝ} {M : ℕ} {rg : RingGeom}
    {B : NodeBackground rg}
    (R : NodeRecipeKin κ M B) (N : ℝ) {H : Layer.Pres2}
    (h0 : (∀ (q : Fin 2) (t : ℝ), H.th.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), H.om.g 0 q t = fun _ ↦ 0)) :
    (∀ (q : Fin 2) (t : ℝ), (Layer.duhamel R N (Layer.Pres2.neg H)).th.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (Layer.duhamel R N (Layer.Pres2.neg H)).om.g 0 q t = fun _ ↦ 0) := by
  have hc : ∀ (q : Fin 2) (s : ℝ) (y : R2),
      (Layer.Pres2.neg H).th.coef 0 q s y = 0 ∧ (Layer.Pres2.neg H).om.coef 0 q s y = 0 := by
    intro q s y
    constructor
    · change (if 0 ≤ H.th.L then -H.th.g 0 q s y else 0) = 0
      rw [h0.1 q s]; simp
    · change (if 0 ≤ H.om.L then -H.om.g 0 q s y else 0) = 0
      rw [h0.2 q s]; simp
  refine ⟨fun q t ↦ ?_, fun q t ↦ ?_⟩
  · funext x
    change (∫ s in B.tIn..t, (Layer.solOp R N s (Layer.Pres2.neg H)).th.g 0 q t x) = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro s _
    simp only [Layer.solOp, Layer.solOpPair]
    rw [(hc q s _).1, (hc q s _).2]
    simp
  · funext x
    change (∫ s in B.tIn..t, (Layer.solOp R N s (Layer.Pres2.neg H)).om.g 0 q t x) = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro s _
    simp only [Layer.solOp, Layer.solOpPair]
    rw [(hc q s _).1, (hc q s _).2]
    simp

/-- No piece and no piece force has a mode-zero part. -/
private theorem piece_bands_ring_s_cyl_8_aux_zero (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {rg : RingGeom}
    {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) :
    ∀ j, 1 ≤ j →
      (∀ (q : Fin 2) (t : ℝ), (piece Pr p R Nprev j).th.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (piece Pr p R Nprev j).om.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (Ftilde Pr p R Nprev j).th.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (Ftilde Pr p R Nprev j).om.g 0 q t = fun _ ↦ 0) := by
  have hmain : (∀ (q : Fin 2) (t : ℝ), (mainPiece Pr p R Nprev).th.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (mainPiece Pr p R Nprev).om.g 0 q t = fun _ ↦ 0) := by
    refine ⟨fun q t ↦ ?_, fun q t ↦ ?_⟩
    · funext x
      simp [mainPiece, Layer.Pres2.smulTime, Analysis.Pres.smulFun, Layer.solOp, Layer.solOpPair,
          BoussinesqBlowup.Layer.seedMode,
        Analysis.Pres.coef, Analysis.Pres.zero]
    · funext x
      simp [mainPiece, Layer.Pres2.smulTime, Analysis.Pres.smulFun, Layer.solOp, Layer.solOpPair,
          BoussinesqBlowup.Layer.seedMode,
        Analysis.Pres.coef, Analysis.Pres.zero]
  have hzero : (∀ (q : Fin 2) (t : ℝ), Layer.Pres2.zero.th.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), Layer.Pres2.zero.om.g 0 q t = fun _ ↦ 0) :=
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hFam : ∀ j i, (∀ (q : Fin 2) (t : ℝ), (pieceFam Pr p R Nprev j i).th.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (pieceFam Pr p R Nprev j i).om.g 0 q t = fun _ ↦ 0) := by
    intro j
    induction j with
    | zero => intro _; exact hzero
    | succ j ih =>
        intro i
        simp only [pieceFam]
        split_ifs with h1 h2 h3
        · exact ih i
        · exact hmain
        · exact piece_bands_ring_s_cyl_8_aux_next0 R p.N
              (piece_bands_ring_s_cyl_8_aux_Ft0 R p.N ih j)
        · exact hzero
  intro j _
  obtain ⟨h01, h02⟩ := hFam j j
  obtain ⟨h03, h04⟩ := piece_bands_ring_s_cyl_8_aux_Ft0 R p.N (hFam j) j
  exact ⟨h01, h02, h03, h04⟩

/-- The bands of the ring pieces: piece `j ≥ 1` has at most `2 ^ j` modes, its force at most
`2 ^ (j + 1)`, and neither has a mode-zero part. -/
theorem piece_bands_ring (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) :
    ∀ j, 1 ≤ j →
      (piece Pr p R Nprev j).th.L ≤ 2 ^ j ∧ (piece Pr p R Nprev j).om.L ≤ 2 ^ j ∧
      (Ftilde Pr p R Nprev j).th.L ≤ 2 ^ (j + 1) ∧ (Ftilde Pr p R Nprev j).om.L ≤ 2 ^ (j + 1) ∧
      (∀ (q : Fin 2) (t : ℝ), (piece Pr p R Nprev j).th.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (piece Pr p R Nprev j).om.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (Ftilde Pr p R Nprev j).th.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (Ftilde Pr p R Nprev j).om.g 0 q t = fun _ ↦ 0) := by
  intro j hj
  obtain ⟨h1, h2, h3, h4⟩ := piece_bands_ring_s_unq_2_aux_L Pr p R Nprev j hj
  obtain ⟨h5, h6, h7, h8⟩ := piece_bands_ring_s_cyl_8_aux_zero Pr p R Nprev j hj
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- A sum of presentations vanishes in the modes beyond its band. -/
private theorem piece_bands_clean_ring_s_unq_2_aux_cleanAdd (P Q : Analysis.Pres) :
    ∀ l, (Analysis.Pres.add P Q).L < l → ∀ (q : Fin 2) (t : ℝ), (Analysis.Pres.add P Q).g l q t =
      fun _ ↦ 0 := by
  intro l hl q t
  funext x
  have hP : ¬ l ≤ P.L := fun h ↦ by
    have := le_max_left P.L Q.L; unfold Analysis.Pres.add at hl; simp at hl; omega
  have hQ : ¬ l ≤ Q.L := fun h ↦ by
    have := le_max_right P.L Q.L; unfold Analysis.Pres.add at hl; simp at hl; omega
  simp [Analysis.Pres.add, Analysis.Pres.coef, hP, hQ]

/-- Conversion from trigonometric form keeps a presentation clean beyond its band. -/
private theorem piece_bands_clean_ring_s_unq_2_aux_cleanTrigToOm (P : Analysis.Pres)
    (hP : ∀ l, P.L < l → ∀ (q : Fin 2) (t : ℝ), P.g l q t = fun _ ↦ 0) :
    ∀ l, (Layer.trigToOm P).L < l → ∀ (q : Fin 2) (t : ℝ), (Layer.trigToOm P).g l q t =
      fun _ ↦ 0 := by
  intro l hl q t
  funext x
  have h0 := congrFun (hP l hl 0 t) x
  have h1 := congrFun (hP l hl 1 t) x
  change (if q = 0 then P.g l 1 t x else -P.g l 0 t x) = 0
  rw [h0, h1]; simp

/-- The solution operator vanishes in the modes beyond the band of its data. -/
private theorem piece_bands_clean_ring_s_unq_2_aux_cleanSolOp {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ M B)
    (N s : ℝ) (P : Layer.Pres2) :
    ∀ l, max P.th.L P.om.L < l → ∀ (q : Fin 2) (t : ℝ),
      ((Layer.solOp R N s P).th.g l q t = fun _ ↦ 0) ∧
      ((Layer.solOp R N s P).om.g l q t = fun _ ↦ 0) := by
  intro l hl q t
  have hc1 : ∀ y, P.th.coef l q s y = 0 := fun y ↦ by
    have : ¬ l ≤ P.th.L := by have := le_max_left P.th.L P.om.L; omega
    simp [Analysis.Pres.coef, this]
  have hc2 : ∀ y, P.om.coef l q s y = 0 := fun y ↦ by
    have : ¬ l ≤ P.om.L := by have := le_max_right P.th.L P.om.L; omega
    simp [Analysis.Pres.coef, this]
  constructor
  · funext x
    simp only [Layer.solOp, Layer.solOpPair]
    rw [hc1, hc2]
    simp
  · funext x
    simp only [Layer.solOp, Layer.solOpPair]
    rw [hc1, hc2]
    simp

/-- The Duhamel integral vanishes in the modes beyond the band of its source. -/
private theorem piece_bands_clean_ring_s_unq_2_aux_cleanDuhamel {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ M B)
    (N : ℝ) (H : Layer.Pres2) :
    ∀ l, max H.th.L H.om.L < l → ∀ (q : Fin 2) (t : ℝ),
      ((Layer.duhamel R N H).th.g l q t = fun _ ↦ 0) ∧
      ((Layer.duhamel R N H).om.g l q t = fun _ ↦ 0) := by
  intro l hl q t
  constructor
  · funext x
    change (∫ s in B.tIn..t, (Layer.solOp R N s H).th.g l q t x) = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro s _
    have := congrFun ((piece_bands_clean_ring_s_unq_2_aux_cleanSolOp R N s H l hl q t).1) x
    simpa using this
  · funext x
    change (∫ s in B.tIn..t, (Layer.solOp R N s H).om.g l q t x) = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro s _
    have := congrFun ((piece_bands_clean_ring_s_unq_2_aux_cleanSolOp R N s H l hl q t).2) x
    simpa using this

/-- The pieces and the piece forces vanish in the modes beyond their bands. -/
theorem piece_bands_clean_ring_s_unq_2_aux_clean (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) :
    ∀ j, 1 ≤ j → ∀ l,
      ((piece Pr p R Nprev j).th.L < l → ∀ (q : Fin 2) (t : ℝ),
        (piece Pr p R Nprev j).th.g l q t = fun _ ↦ 0) ∧
      ((piece Pr p R Nprev j).om.L < l → ∀ (q : Fin 2) (t : ℝ),
        (piece Pr p R Nprev j).om.g l q t = fun _ ↦ 0) ∧
      ((Ftilde Pr p R Nprev j).th.L < l → ∀ (q : Fin 2) (t : ℝ),
        (Ftilde Pr p R Nprev j).th.g l q t = fun _ ↦ 0) ∧
      ((Ftilde Pr p R Nprev j).om.L < l → ∀ (q : Fin 2) (t : ℝ),
        (Ftilde Pr p R Nprev j).om.g l q t = fun _ ↦ 0) := by
  intro j hj l
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have e : piece Pr p R Nprev (k + 1) =
        (if k =
          0 then
          mainPiece Pr p R Nprev else Def46r.nextPiece B R p.N (pieceFam Pr p R Nprev k) k) := by
      simp [piece, pieceFam]
    rw [e]
    split_ifs with hk
    · intro hl q t
      funext x
      change BoussinesqBlowup.Layer.ramp Pr B.toBackground Nprev t *
          (Layer.solOp R p.N B.tIn (seedMode Pr p)).th.g l q t x = 0
      have :=
        congrFun ((piece_bands_clean_ring_s_unq_2_aux_cleanSolOp R p.N B.tIn
            (seedMode Pr p) l hl q t).1) x
      rw [this, mul_zero]
    · intro hl q t
      exact (piece_bands_clean_ring_s_unq_2_aux_cleanDuhamel R p.N _ l hl q t).1
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have e : piece Pr p R Nprev (k + 1) =
        (if k =
          0 then
          mainPiece Pr p R Nprev else Def46r.nextPiece B R p.N (pieceFam Pr p R Nprev k) k) := by
      simp [piece, pieceFam]
    rw [e]
    split_ifs with hk
    · intro hl q t
      funext x
      change BoussinesqBlowup.Layer.ramp Pr B.toBackground Nprev t *
          (Layer.solOp R p.N B.tIn (seedMode Pr p)).om.g l q t x = 0
      have :=
        congrFun ((piece_bands_clean_ring_s_unq_2_aux_cleanSolOp R p.N B.tIn
            (seedMode Pr p) l hl q t).2) x
      rw [this, mul_zero]
    · intro hl q t
      exact (piece_bands_clean_ring_s_unq_2_aux_cleanDuhamel R p.N _ l hl q t).2
  · exact piece_bands_clean_ring_s_unq_2_aux_cleanAdd _ _ l
  · exact piece_bands_clean_ring_s_unq_2_aux_cleanTrigToOm _
        (piece_bands_clean_ring_s_unq_2_aux_cleanAdd _ _) l

/-- The pieces and their forces are clean: every envelope beyond the band of modes is zero. -/
theorem piece_bands_clean_ring (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) :
    ∀ j, 1 ≤ j →
      (∀ (l : ℕ) (q : Fin 2) (t : ℝ), (piece Pr p R Nprev j).th.L < l →
        (piece Pr p R Nprev j).th.g l q t = fun _ ↦ 0) ∧
      (∀ (l : ℕ) (q : Fin 2) (t : ℝ), (piece Pr p R Nprev j).om.L < l →
        (piece Pr p R Nprev j).om.g l q t = fun _ ↦ 0) ∧
      (∀ (l : ℕ) (q : Fin 2) (t : ℝ), (Ftilde Pr p R Nprev j).th.L < l →
          (Ftilde Pr p R Nprev j).th.g l q t = fun _ ↦ 0) ∧
      (∀ (l : ℕ) (q : Fin 2) (t : ℝ), (Ftilde Pr p R Nprev j).om.L < l →
          (Ftilde Pr p R Nprev j).om.g l q t = fun _ ↦ 0) := by
  intro j hj
  have hc := piece_bands_clean_ring_s_unq_2_aux_clean Pr p R Nprev j hj
  exact ⟨fun l q t hl ↦ (hc l).1 hl q t, fun l q t hl ↦ (hc l).2.1 hl q t,
    fun l q t hl ↦ (hc l).2.2.1 hl q t, fun l q t hl ↦ (hc l).2.2.2 hl q t⟩

/-- The radius at an offset is `r_c + x 1`. -/
theorem row_O4_s_asm_4_aux_p6Rad {g : RingGeom} (B : NodeBackground g) (s : ℝ) (x : R2) :
    B.rad s x = B.rc s + x 1 := by
  simp only [NodeBackground.rad, RingGeom.radN, NodeBackground.rc, RingGeom.rc,
      RingGeom.rad, Ring3D.rr,
    PiLp.add_apply]
  ring

/-- An admissible node has `7 r₀ / 8 ≤ r_c ≤ 9 r₀ / 8`. -/
theorem row_O4_s_asm_4_aux_p6Rc {g : RingGeom} (B : NodeBackground g) (s : ℝ)
    (hok : g.NodeOK (B.xc s)) :
    7 * g.r₀ / 8 ≤ B.rc s ∧ B.rc s ≤ 9 * g.r₀ / 8 := by
  have h1 : |B.xc s 1| ≤ ‖B.xc s‖ := by
    have := PiLp.norm_apply_le (B.xc s) 1; rwa [Real.norm_eq_abs] at this
  unfold RingGeom.NodeOK at hok
  have h2 : |B.xc s 1| ≤ g.r₀ / 8 := by linarith [g.R₀_le]
  have e : B.rc s = g.r₀ + B.xc s 1 := rfl
  rw [e]
  constructor <;> linarith [neg_abs_le (B.xc s 1), le_abs_self (B.xc s 1)]

/-- An affine function `c + x 1` bounded by `b ≥ 1` on `S` has `C^n` norm on `S` at most `b`. -/
private theorem row_O4_s_asm_4_aux_p6Affine (c : ℝ) (S : Set R2) (n : ℕ) (b : ℝ) (hb1 : 1 ≤ b)
    (hb : ∀ x ∈ S, |c + x 1| ≤ b) :
    Analysis.cnormOn S n (fun x : R2 ↦ c + x 1) ≤ ENNReal.ofReal b := by
  have hb0 : 0 ≤ b := by linarith
  have hpd : ∀ j : Fin 2, ∂[j] (fun x : R2 ↦ c + x 1) = fun _ ↦ if j = 1 then 1 else 0 := by
    intro j; funext x
    have h : HasFDerivAt (fun x : R2 ↦ c + x 1) (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x :=
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt).const_add c
    rw [PDE.partialDeriv, h.fderiv]
    fin_cases j <;> simp
  cases n with
  | zero => exact (Evolution.cnormOn_zero_le_iff hb0).2 hb
  | succ k =>
      refine Evolution.cnormOn_succ_le hb0 hb fun j ↦ ?_
      rw [hpd j]
      refine (Evolution.cnormOn_const_le S k _).trans (ENNReal.ofReal_le_ofReal ?_)
      split_ifs <;> simp <;> linarith

/-- On a small ball around the node, `x ↦ (B.rad s x ^ k)⁻¹` is smooth with a uniform `C^n` bound.
-/
theorem rad_pow_inv_contDiffOn_and_cnormOn_le (g : RingGeom) (k n : ℕ) :
    ∃ Bq : ℝ, 0 ≤ Bq ∧ ∀ (B : NodeBackground g) (s : ℝ), g.NodeOK (B.xc s) →
      ContDiffOn ℝ ∞ (fun x ↦ (B.rad s x ^ k)⁻¹) (Metric.ball (0 : R2) (min 1 (g.r₀ / 16))) ∧
      (∀ x ∈ Metric.ball (0 : R2) (min 1 (g.r₀ / 16)), g.r₀ / 2 ≤ B.rad s x ∧
        B.rad s x ≤ 2 * g.r₀) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) (min 1 (g.r₀ / 16))) n (fun x ↦ (B.rad s x ^ k)⁻¹) ≤
        ENNReal.ofReal Bq := by
  have hr0 : 0 < g.r₀ := g.r₀_pos
  set F : (Fin 1 → ℝ) → ℝ := fun y ↦ (y 0 ^ k)⁻¹ with hF
  set Ω : Set (Fin 1 → ℝ) := {y | g.r₀ / 4 < y 0}
  set K : Set (Fin 1 → ℝ) := Set.Icc (fun _ ↦ g.r₀ / 2) (fun _ ↦ 2 * g.r₀)
  have hΩo : IsOpen Ω := isOpen_lt continuous_const (continuous_apply 0)
  have hKc : IsCompact K := isCompact_Icc
  have hKv : Convex ℝ K := convex_Icc _ _
  have hKΩ : K ⊆ Ω := fun y hy ↦ by
    have := hy.1 0; simp only at this; change g.r₀ / 4 < y 0; linarith
  have hFs : ContDiffOn ℝ ∞ F Ω := by
    refine (((contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 1)).pow k).contDiffOn).inv fun y hy ↦ ?_
    have : g.r₀ / 4 < y 0 := hy
    exact pow_ne_zero _ (by linarith)
  obtain ⟨Bq, Lq, hBq, -, hloc⟩ := Evolution.localOp_bound F hΩo hKc hKv hKΩ hFs n (2 * g.r₀ + 1)
  refine ⟨Bq, hBq, fun B s hok ↦ ?_⟩
  set S := Metric.ball (0 : R2) (min 1 (g.r₀ / 16)) with hS
  have hSo : IsOpen S := Metric.isOpen_ball
  obtain ⟨hrc1, hrc2⟩ := row_O4_s_asm_4_aux_p6Rc B s hok
  have hx1 : ∀ x ∈ S, |x 1| ≤ g.r₀ / 16 := by
    intro x hx
    rw [hS, Metric.mem_ball, dist_zero_right] at hx
    have := PiLp.norm_apply_le x 1; rw [Real.norm_eq_abs] at this
    linarith [min_le_right (1 : ℝ) (g.r₀ / 16)]
  have hrange : ∀ x ∈ S, g.r₀ / 2 ≤ B.rad s x ∧ B.rad s x ≤ 2 * g.r₀ := by
    intro x hx
    rw [row_O4_s_asm_4_aux_p6Rad]
    have := hx1 x hx
    constructor <;> linarith [neg_abs_le (x 1), le_abs_self (x 1)]
  have hradS : ContDiffOn ℝ ∞ (fun x ↦ B.rad s x) S := by
    have : (fun x ↦ B.rad s x) = fun x : R2 ↦ B.rc s + x 1 := funext (row_O4_s_asm_4_aux_p6Rad B s)
    rw [this]
    exact (contDiff_const.add ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff)).contDiffOn
  have hradB : Analysis.cnormOn S n (fun x ↦ B.rad s x) ≤ ENNReal.ofReal (2 * g.r₀ + 1) := by
    have : (fun x ↦ B.rad s x) = fun x : R2 ↦ B.rc s + x 1 := funext (row_O4_s_asm_4_aux_p6Rad B s)
    rw [this]
    refine row_O4_s_asm_4_aux_p6Affine _ S n _ (by linarith) fun x hx ↦ ?_
    rw [← row_O4_s_asm_4_aux_p6Rad B s x]
    obtain ⟨h1, h2⟩ := hrange x hx
    rw [abs_of_pos (by linarith)]; linarith
  have hK' : ∀ x ∈ S, (fun _ : Fin 1 ↦ B.rad s x) ∈ K := fun x hx ↦
    ⟨fun _ ↦ (hrange x hx).1, fun _ ↦ (hrange x hx).2⟩
  have h := (hloc S hSo (fun _ ↦ fun x ↦ B.rad s x) (fun _ ↦ fun x ↦ B.rad s x)
    (fun _ ↦ hradS) (fun _ ↦ hradS) hK' hK' (fun _ ↦ hradB) (fun _ ↦ hradB)).1
  refine ⟨?_, hrange, ?_⟩
  · exact (hradS.pow k).inv fun x hx ↦ pow_ne_zero _ (by linarith [(hrange x hx).1])
  · simpa [hF] using h

/-- Near an admissible node, on the ball of radius `min 1 (r₀ / 16)`, the inverse radius is smooth,
`r₀ / 2 ≤ r ≤ 2 r₀`, and its `C^n` norm is bounded uniformly over nodes. -/
theorem row_O4_s_pot_1_aux_radInv (g : RingGeom) (n : ℕ) :
    ∃ Bq : ℝ, 0 ≤ Bq ∧ ∀ (B : NodeBackground g) (s : ℝ), g.NodeOK (B.xc s) →
      ContDiffOn ℝ ∞ (fun x ↦ (B.rad s x)⁻¹) (Metric.ball (0 : R2) (min 1 (g.r₀ / 16))) ∧
      (∀ x ∈ Metric.ball (0 : R2) (min 1 (g.r₀ / 16)), g.r₀ / 2 ≤ B.rad s x ∧
        B.rad s x ≤ 2 * g.r₀) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) (min 1 (g.r₀ / 16))) n (fun x ↦ (B.rad s x)⁻¹) ≤
        ENNReal.ofReal Bq := by
  simpa only [pow_one] using rad_pow_inv_contDiffOn_and_cnormOn_le g 1 n

/-- A Taylor polynomial at 0 takes the value of the function at 0. -/
theorem node_column_ring_s_cyl_2_aux_tT0 (k : ℕ) (f : R2 → ℝ) :
    Analysis.taylorTrunc k f 0 = f 0 := by
  have h := Analysis.D3_1_jet k f 0 0
  simpa [Analysis.mixedPartial, iteratedPartialDeriv_word] using h

/-- A Taylor polynomial of degree at least 1 has the first derivatives of the function at 0. -/
private theorem node_column_ring_s_cyl_2_aux_tT1 (k : ℕ) (hk : 1 ≤ k) (f : R2 → ℝ) (i : Fin 2) :
    pd i (Analysis.taylorTrunc k f) 0 = pd i f 0 := by
  fin_cases i
  · have h := Analysis.D3_1_jet k f 1 0
    rw [ite_eq_left (by omega)] at h
    simpa [Analysis.mixedPartial, iteratedPartialDeriv_word, PDE.partialDeriv, pd, e] using h
  · have h := Analysis.D3_1_jet k f 0 1
    rw [ite_eq_left (by omega)] at h
    simpa [Analysis.mixedPartial, iteratedPartialDeriv_word, PDE.partialDeriv, pd, e] using h

/-- A vector Taylor polynomial at 0 takes the value of the field at 0. -/
private theorem node_column_ring_s_cyl_2_aux_tTvec0 (k : ℕ) (u : R2 → R2) (i : Fin 2) :
    Analysis.taylorTruncVec k u 0 i = u 0 i := by
  fin_cases i <;> simp [Analysis.taylorTruncVec, node_column_ring_s_cyl_2_aux_tT0]

/-- Row G1 vanishes at the node. -/
theorem node_column_ring_s_cyl_2_aux_G1 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ)
    (s : Fin 2) (t : ℝ) : (Def46r.FtG_transport B R N Z j).g l s t 0 = 0 := by
  simp [Def46r.FtG_transport, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
      Layer.Background.PMU,
    node_column_ring_s_cyl_2_aux_tTvec0]

/-- Row G3 vanishes at the node. -/
theorem node_column_ring_s_cyl_2_aux_G3 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (hM : 1 ≤ M) (N : ℝ) (Z : ℕ → Layer.Pres2)
    (j l : ℕ) (s : Fin 2) (t : ℝ) : (Def46r.FtG_taylor B R N Z j).g l s t 0 = 0 := by
  simp [Def46r.FtG_taylor, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
      Layer.Background.PMTh,
    node_column_ring_s_cyl_2_aux_tT1 M hM, node_column_ring_s_cyl_2_aux_tT1 1 le_rfl]

/-- Row O1 vanishes at the node. -/
theorem node_column_ring_s_cyl_2_aux_O1 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ)
    (s : Fin 2) (t : ℝ) : (Def46r.FtO_transport B R N Z j).g l s t 0 = 0 := by
  simp [Def46r.FtO_transport, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
      Layer.Background.PMU,
    node_column_ring_s_cyl_2_aux_tTvec0]

/-- The radius at offset 0 is the node radius `r_c`. -/
private theorem node_column_ring_s_cyl_2_aux_rad0 {g : RingGeom} {B : NodeBackground g} (t : ℝ) :
    B.rad t 0 = B.rc t := by
  simp [NodeBackground.rad, NodeBackground.rc, RingGeom.radN, RingGeom.rc]

/-- Row O5 vanishes at the node, because the velocity has trace `-μ` there. -/
theorem node_column_ring_s_cyl_2_aux_O5 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ)
    (s : Fin 2) (t : ℝ) (hW : B.WellFormed) (ht : t ∈ Icc B.tIn B.τ) :
      (Def46r.FtO_stretchV B R N Z j).g l s t 0 = 0 := by
  have hU : B.U t 0 = 0 := hW.restU t ht
  have hrc : B.rc t ≠ 0 := by
    have hn := hW.node_ok t ht
    have h1 : |(B.xc t) 1| ≤ ‖B.xc t‖ := by
      have := PiLp.norm_apply_le (B.xc t) 1; simpa using this
    have h2 : ‖B.xc t‖ ≤ g.R₀ / 2 := hn
    have := g.R₀_le; have := g.r₀_pos; have := (abs_le.mp h1).1
    change g.rc B.xc t ≠ 0
    have hrc' : g.rc B.xc t = g.r₀ + (B.xc t) 1 := rfl
    rw [hrc']
    intro h0; linarith
  have h1 : B.PMrcOverR M t 0 = 1 := by
    unfold NodeBackground.PMrcOverR
    rw [node_column_ring_s_cyl_2_aux_tT0, node_column_ring_s_cyl_2_aux_rad0, div_self hrc]
  have h2 : B.PMU M t 0 1 = 0 := by
    change Analysis.taylorTruncVec M (B.U t) 0 1 = 0
    rw [node_column_ring_s_cyl_2_aux_tTvec0, hU]; rfl
  simp [Def46r.FtO_stretchV, Analysis.Pres.smulFun, h1, h2]

/-- Row O7 vanishes at the node. -/
theorem node_column_ring_s_cyl_2_aux_O7 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ)
    (s : Fin 2) (t : ℝ) : (Def46r.FtO_torqueJet B R N Z j).g l s t 0 = 0 := by
  have h : B.PMkappa M t 0 = B.kappaC t := by
    unfold NodeBackground.PMkappa NodeBackground.kappaEffN NodeBackground.kappaC NodeBackground.GamC
    rw [node_column_ring_s_cyl_2_aux_tT0, node_column_ring_s_cyl_2_aux_rad0]
  simp [Def46r.FtO_torqueJet, h, Layer.requad]

/-- Row O8 vanishes at the node. -/
theorem node_column_ring_s_cyl_2_aux_O8 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ)
    (s : Fin 2) (t : ℝ) : (Def46r.FtO_torqueCurv B R N Z j).g l s t 0 = 0 := by
  simp [Def46r.FtO_torqueCurv, Layer.requad]

/-- Row O11 vanishes at the node. -/
theorem node_column_ring_s_cyl_2_aux_O11 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ)
    (s : Fin 2) (t : ℝ) : (Def46r.FtO_gzTaylor B R N Z j).g l s t 0 = 0 := by
  have h : B.PMgz M t 0 = B.gz t := by
    unfold NodeBackground.PMgz NodeBackground.gzField NodeBackground.gz Layer.Background.G
    rw [node_column_ring_s_cyl_2_aux_tT0, node_column_ring_s_cyl_2_aux_rad0]
    simp [e]
  simp [Def46r.FtO_gzTaylor, Analysis.Pres.smulFun, h]

/-- A presentation coefficient is at most its envelope in absolute value. -/
private theorem node_column_ring_s_cyl_2_aux_coef_abs (P : Analysis.Pres) (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2) :
    |P.coef l s t x| ≤ |P.g l s t x| := by
  unfold Analysis.Pres.coef; split_ifs <;> simp

/-- Triangle inequality for the envelopes of a sum of presentations. -/
theorem node_column_ring_s_cyl_2_aux_add_abs (P Q : Analysis.Pres) (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2) :
    |(Analysis.Pres.add P Q).g l s t x| ≤ |P.g l s t x| + |Q.g l s t x| := by
  change |P.coef l s t x + Q.coef l s t x| ≤ _
  exact (abs_add_le _ _).trans (add_le_add (node_column_ring_s_cyl_2_aux_coef_abs P l s t x)
    (node_column_ring_s_cyl_2_aux_coef_abs Q l s t x))

end Layer
end Ring
end EulerBlowup
