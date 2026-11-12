/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Layer.Stage.LayerSizes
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

The layer recipe of chapter 07 takes a `RecipeKin`, which bundles the phase and propagators with the
proofs that they solve their equations. The tower equation rebuilds its layers from a path of
states, whose phase and propagators need not solve those equations. `KinData` keeps only the data,
a phase path and two propagator families, and the namespace `Raw` repeats the recipe on it: the
solution operator, the Duhamel integral, the passed on error `Ft`, the pieces and the layer fields
`thetaLayer`, `omegaLayer` and `uLayer`.

The `_kd` lemmas show, by unfolding the definitions, that for data coming from a `RecipeKin` the
raw objects are those of `BoussinesqBlowup.Layer`.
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

/-- The bare kinematic data of a recipe: its phase and its two propagators. -/
@[expose] def _root_.BoussinesqBlowup.Layer.RecipeKin.kd {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) : KinData M :=
  ⟨R.Xt, R.Phi, R.Rhat⟩

namespace KinData

variable {M : ℕ} (D : KinData M)

/-- The phase of the layer, the polynomial `D.Xt t` evaluated at `x`. -/
@[expose] def X (t : ℝ) (x : R2) : ℝ := Analysis.Poly.eval (D.Xt t) x
/-- The unit-frequency wave vector of the phase, its linear part. -/
@[expose] def xiN (t : ℝ) : R2 := Layer.xiN D.Xt t
/-- The point at time `s` that the linear flow carries to `x` at time `t`, that is `Φ(s, t) x`. -/
@[expose] def backLabel (t s : ℝ) (x : R2) : R2 := D.Phi s t x
/-- The growth of the layer, the first entry of `R̂(t, tIn) e₀`. -/
def growth (B : Background) (t : ℝ) : ℝ := D.Rhat t B.tIn (e 0) 0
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

/-- The quadratic interaction that piece `j` adds to the temperature equation,
`u_M(Z j) · ∇θ(Z 1 + ... + Z j) + u_M(Z 1 + ... + Z (j - 1)) · ∇θ(Z j)`, with the approximate
velocity `u_M`. -/
@[expose] def quadTh (D : KinData M) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.dot (fun m ↦ uMpres M D.X N (Z j).om m) (fun m ↦
      presGrad D.X N m (sumTo Z j).th))
    (Analysis.Pres.dot (fun m ↦ uMpres M D.X N (sumTo Z (j - 1)).om m) (fun m ↦
      presGrad D.X N m (Z j).th))

/-- The quadratic interaction that piece `j` adds to the vorticity equation, built as `quadTh` with
the vorticity in place of the temperature. -/
@[expose] def quadOm (D : KinData M) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.dot (fun m ↦ uMpres M D.X N (Z j).om m)
      (fun m ↦ presGrad D.X N m (omToTrig (sumTo Z j).om)))
    (Analysis.Pres.dot (fun m ↦ uMpres M D.X N (sumTo Z (j - 1)).om m)
      (fun m ↦ presGrad D.X N m (omToTrig (Z j).om)))

/-- The oscillating harmonics of the quadratic interaction `quadTh`, passed on to the next piece. -/
@[expose] def FtTh_quad (D : KinData M) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.Ppos (quadTh D N Z j)

/-- The background temperature gradient beyond its linear part, `∇(PMTh M - PMTh 1)`, against the
approximate velocity of piece `j`. -/
@[expose]
def FtTh_taylor (B : Background) (D : KinData M) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ pd 0 (B.PMTh M t) x - pd 0 (B.PMTh 1 t) x)
      (uMpres M D.X N (Z j).om 0))
    (Analysis.Pres.smulFun (fun t x ↦ pd 1 (B.PMTh M t) x - pd 1 (B.PMTh 1 t) x)
      (uMpres M D.X N (Z j).om 1))

/-- The background gradient at the origin `G` against the difference between the approximate
velocity of piece `j` and its frozen plane-wave velocity. -/
@[expose]
def FtTh_frozen (B : Background) (D : KinData M) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t _ ↦ B.G t 0)
      (Analysis.Pres.add (uMpres M D.X N (Z j).om 0)
        (Analysis.Pres.neg (uFrPres (D.xi N) (Z j).om 0))))
    (Analysis.Pres.smulFun (fun t _ ↦ B.G t 1)
      (Analysis.Pres.add (uMpres M D.X N (Z j).om 1)
        (Analysis.Pres.neg (uFrPres (D.xi N) (Z j).om 1))))

/-- The transport of the temperature envelopes of piece `j` by the background velocity beyond its
linear part, `PMU M - PMU 1`. -/
@[expose] def FtTh_transport (B : Background) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0) (presGradCoeff 0 (Z j).th))
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1) (presGradCoeff 1 (Z j).th))

/-- The temperature error of piece `j` that is passed on to the next piece: quadratic, Taylor,
frozen and transport terms. -/
@[expose]
def FtTh (B : Background) (D : KinData M) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add (Analysis.Pres.add
    (Analysis.Pres.add (FtTh_quad D N Z j) (FtTh_taylor B D N Z j))
    (FtTh_frozen B D N Z j)) (FtTh_transport (M := M) B Z j)

/-- The oscillating harmonics of the vorticity quadratic interaction `quadOm`. -/
@[expose] def FtOm_quad (D : KinData M) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.Ppos (quadOm D N Z j)

/-- The gradient of the degree `M` Taylor polynomial of the background vorticity against the
approximate velocity of piece `j`. -/
@[expose]
def FtOm_taylor (B : Background) (D : KinData M) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ pd 0 (B.PMOm M t) x) (uMpres M D.X N (Z j).om 0))
    (Analysis.Pres.smulFun (fun t x ↦ pd 1 (B.PMOm M t) x) (uMpres M D.X N (Z j).om 1))

/-- The transport of the vorticity envelopes of piece `j` by the background velocity beyond its
linear part. -/
@[expose] def FtOm_transport (B : Background) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.add
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0)
      (presGradCoeff 0 (omToTrig (Z j).om)))
    (Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1)
      (presGradCoeff 1 (omToTrig (Z j).om)))

/-- The torque from the curvature of the phase: `-κ` times the temperature coefficients times
`N l (∂₀X(x) - ∂₀X(0))`, in the cosine slot. -/
@[expose]
def FtOm_torqueCurv (κ : ℝ) (D : KinData M) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  ⟨(Z j).th.L, fun l s t x ↦ ∑ q : Fin 2,
    requad q 0 (-(κ * ((Z j).th.g l q t x * (N * l * (pd 0 (D.X t) x - pd 0 (D.X t) 0))))) s⟩

/-- The torque from the derivative of the envelope: `-κ ∂₀` of the temperature coefficients, in the
sine slot. -/
@[expose] def FtOm_torqueEnv (κ : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Analysis.Pres :=
  ⟨(Z j).th.L, fun l s t x ↦ ∑ q : Fin 2, requad q (-(κ * pd 0 ((Z j).th.g l q t) x)) 0 s⟩

/-- The vorticity error of piece `j` that is passed on, in the sine form: quadratic, Taylor,
transport and the two torque terms. -/
@[expose] def FtOmTrig (B : Background) (κ : ℝ) (D : KinData M) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) :
    Analysis.Pres :=
  Analysis.Pres.add (Analysis.Pres.add
    (Analysis.Pres.add (Analysis.Pres.add (FtOm_quad D N Z j) (FtOm_taylor B D N Z j))
    (FtOm_transport (M := M) B Z j)) (FtOm_torqueCurv κ D N Z j)) (FtOm_torqueEnv κ Z j)

/-- The error of piece `j` passed on to the next piece, temperature and vorticity parts as one
presentation. -/
@[expose] def Ft (B : Background) (κ : ℝ) (D : KinData M) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Pres2 :=
  ⟨FtTh B D N Z j, trigToOm (FtOmTrig B κ D N Z j)⟩

/-- The next Duhamel piece, the Duhamel integral of minus the error `Ft` passed on by piece `j`. -/
@[expose]
def nextPiece (B : Background) (κ : ℝ) (D : KinData M) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) : Pres2 :=
  duhamel B κ D N (Pres2.neg (Ft B κ D N Z j))

end Def46

/-- The main piece: the seed evolved from `tIn` by `solOp`, multiplied by the ramp. -/
@[expose] def mainPiece (Pr : Profiles) (p : LayerParams) (B : Background) (κ : ℝ) (D : KinData M)
    (Nprev : ℝ) : Pres2 :=
  Pres2.smulTime (ramp Pr B Nprev) (solOp B κ D p.N B.tIn (seedMode Pr p))

/-- The family of the first `j` pieces: piece `0` is zero, piece `1` the main piece, piece `i + 1`
for `i ≥ 1` the Duhamel piece `nextPiece` of the family before it, and zero beyond `j`. -/
@[expose] def pieceFam (Pr : Profiles) (p : LayerParams) (B : Background) (κ : ℝ)
    (D : KinData M) (Nprev : ℝ) :
    ℕ → (ℕ → Pres2)
  | 0 => fun _ ↦ Pres2.zero
  | j + 1 => fun i ↦
      if i ≤ j then pieceFam Pr p B κ D Nprev j i
      else if i = j + 1 then
        (if j =
            0 then
            mainPiece Pr p B κ D Nprev else
             Def46.nextPiece B κ D p.N (pieceFam Pr p B κ D Nprev j) j)
      else Pres2.zero

/-- The `j`-th piece of the layer. -/
@[expose] def piece (Pr : Profiles) (p : LayerParams) (B : Background) (κ : ℝ) (D : KinData M)
    (Nprev : ℝ) (j : ℕ) :
    Pres2 :=
  pieceFam Pr p B κ D Nprev j j

/-- The error passed on by piece `j` of the layer. -/
@[expose] def Ftilde (Pr : Profiles) (p : LayerParams) (B : Background) (κ : ℝ) (D : KinData M)
    (Nprev : ℝ) (j : ℕ) :
    Pres2 :=
  Def46.Ft B κ D p.N (pieceFam Pr p B κ D Nprev j) j

/-- The temperature of the layer, the sum of the realised temperatures of pieces `0` to `M`. -/
@[expose] def thetaLayer (Pr : Profiles) (p : LayerParams) (B : Background) (κ : ℝ) (D : KinData M)
    (Nprev : ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  ∑ j ∈ Finset.range (p.M + 1), Pres2.realTh D.X p.N (piece Pr p B κ D Nprev j) t x

/-- The vorticity of the pieces of the layer, the sum of the realised vorticities of pieces `0` to
`M`. -/
@[expose] def omegaPieces (Pr : Profiles) (p : LayerParams) (B : Background) (κ : ℝ) (D : KinData M)
    (Nprev : ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  ∑ j ∈ Finset.range (p.M + 1), Pres2.realOm D.X p.N (piece Pr p B κ D Nprev j) t x

/-- The correction coefficient `c(t)`, minus the integral of the vorticity of the pieces. -/
@[expose] def corrCoeff (Pr : Profiles) (p : LayerParams) (B : Background) (κ : ℝ) (D : KinData M)
    (Nprev : ℝ) (t : ℝ) : ℝ :=
  -(∫ x, omegaPieces Pr p B κ D Nprev t x)

/-- The vorticity of the layer: the vorticity of the pieces plus `corrCoeff` times the corrector
profile `Pr.χc`. -/
@[expose] def omegaLayer (Pr : Profiles) (p : LayerParams) (B : Background) (κ : ℝ) (D : KinData M)
    (Nprev : ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  omegaPieces Pr p B κ D Nprev t x + corrCoeff Pr p B κ D Nprev t * Pr.χc x

/-- The velocity of the layer, the Biot–Savart velocity of its vorticity. -/
@[expose] def uLayer (Pr : Profiles) (p : LayerParams) (B : Background) (κ : ℝ) (D : KinData M)
    (Nprev : ℝ) (t : ℝ) :
    R2 → R2 :=
  biotSavart (omegaLayer Pr p B κ D Nprev t)

end Raw

namespace Def46

/-- The Duhamel piece of a recipe is the raw one built from its kinematic data. -/
private theorem nextPiece_kd {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (N : ℝ)
    (Z : ℕ → Pres2) (j : ℕ) :
    Layer.Def46.nextPiece R N Z j = Raw.Def46.nextPiece B κ R.kd N Z j := by rfl

end Def46

/-- The main piece of a recipe is the raw one built from its kinematic data. -/
private theorem mainPiece_kd (Pr : Profiles) (p : LayerParams) {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (Nprev : ℝ) :
    Layer.mainPiece Pr p R Nprev = Raw.mainPiece Pr p B κ R.kd Nprev := by rfl

/-- The piece family of a recipe is the raw one built from its kinematic data, by induction on
the number of pieces. -/
theorem pieceFam_kd (Pr : Profiles) (p : LayerParams) {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (Nprev : ℝ) (j : ℕ) :
    Layer.pieceFam Pr p R Nprev j = Raw.pieceFam Pr p B κ R.kd Nprev j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    simp only [Layer.pieceFam, Raw.pieceFam, ih, mainPiece_kd, Def46.nextPiece_kd]

/-- The pieces of a recipe are the raw pieces of its kinematic data. -/
private theorem piece_kd (Pr : Profiles) (p : LayerParams) {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (Nprev : ℝ) (j : ℕ) :
    Layer.piece Pr p R Nprev j = Raw.piece Pr p B κ R.kd Nprev j := by
  unfold Layer.piece Raw.piece; rw [pieceFam_kd]

/-- The layer temperature of a recipe is the raw one of its kinematic data. -/
theorem thetaLayer_kd (Pr : Profiles) (p : LayerParams) {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (Nprev : ℝ) (t : ℝ) (x : R2) :
    Layer.thetaLayer Pr p R Nprev t x = Raw.thetaLayer Pr p B κ R.kd Nprev t x := by
  unfold Layer.thetaLayer Raw.thetaLayer; simp only [piece_kd]; rfl

/-- The vorticity of the pieces of a recipe is the raw one of its kinematic data. -/
private theorem omegaPieces_kd (Pr : Profiles) (p : LayerParams) {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (Nprev : ℝ) (t : ℝ) (x : R2) :
    Layer.omegaPieces Pr p R Nprev t x = Raw.omegaPieces Pr p B κ R.kd Nprev t x := by
  unfold Layer.omegaPieces Raw.omegaPieces; simp only [piece_kd]; rfl

/-- The correction coefficient of a recipe is the raw one of its kinematic data. -/
private theorem corrCoeff_kd (Pr : Profiles) (p : LayerParams) {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (Nprev : ℝ) (t : ℝ) :
    Layer.corrCoeff Pr p R Nprev t = Raw.corrCoeff Pr p B κ R.kd Nprev t := by
  unfold Layer.corrCoeff Raw.corrCoeff; simp only [omegaPieces_kd]

/-- The layer vorticity of a recipe is the raw one of its kinematic data. -/
theorem omegaLayer_kd (Pr : Profiles) (p : LayerParams) {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (Nprev : ℝ) (t : ℝ) (x : R2) :
    Layer.omegaLayer Pr p R Nprev t x = Raw.omegaLayer Pr p B κ R.kd Nprev t x := by
  unfold Layer.omegaLayer Raw.omegaLayer; rw [omegaPieces_kd, corrCoeff_kd]

/-- The layer velocity of a recipe is the raw one of its kinematic data. -/
theorem uLayer_kd (Pr : Profiles) (p : LayerParams) {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (Nprev : ℝ) (t : ℝ) :
    Layer.uLayer Pr p R Nprev t = Raw.uLayer Pr p B κ R.kd Nprev t := by
  unfold Layer.uLayer Raw.uLayer; congr 1; funext x; exact omegaLayer_kd Pr p R Nprev t x

end Evolution
end BoussinesqBlowup
