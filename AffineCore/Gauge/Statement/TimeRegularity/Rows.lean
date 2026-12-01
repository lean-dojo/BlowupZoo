/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.Ladders
public import AffineCore.Design.Statement.Rates
public import AffineCore.Gauge.Statement.TimeRegularity.Letters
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
# The ladder rows of Proposition 4.11

Each row other than E6 is a statement `IsLaddered` about one family of skeleton quantities at stage
`l`: the quantity is smooth on the window, bounded by a stated size, and its `k`-th time derivative
is at most `C k` times a ladder sum `∑_j a_j X_j^k` over the clock rates `X_j` of the stages so far.
The rows are E1 (angle gaps `ϑ_q`), E2 (`log ‖ζ_q‖`, `‖ζ_q‖` and its inverse), E3 (amplitudes
`-Θ_q`), E4 (vorticities `Ω_p`), E5 (tilts by phase), E6 (the top pair, through a linear
propagator), E7 (angles between layers, gradient amplitudes, effective gradients and the stirring
angle). `Table` collects them into Proposition 4.11.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace TimeRegularity

open BoussinesqBlowup Ladders

/-- Row E1: for `2 ≤ q ≤ l` the angle gap `ϑ_q` is bounded by `C_ϑ s_q` and laddered with weights
`s_q σ_{q-1}/σ_{j-1}` on the stages `j ≥ q`. -/
@[expose] def RowE1 (W : StageWindows) (C : ℕ → ℝ) (n l : ℕ) (t₁ t₂ : ℝ) (X sig s : ℕ → ℝ)
    (vartheta : ℕ → ℝ → ℝ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → q ≤ l →
    IsLaddered C n t₁ t₂ (vartheta q) (W.Cvth * s q) X
      (fun j ↦ if q ≤ j then s q * clockQuot sig (q - 1) j else 0) l

/-- Row E2 for `ρ_q = log ‖ζ_q‖`: bounded by `ρ_+` and laddered with weights `(Γ_q / X_j)
σ_{q-1}/σ_{j-1}` on the stages `j ≥ q`. -/
@[expose] def RowE2rho (W : StageWindows) (C : ℕ → ℝ) (n l : ℕ) (t₁ t₂ : ℝ) (X sig Gam : ℕ → ℝ)
    (rho : ℕ → ℝ → ℝ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → q ≤ l →
    IsLaddered C n t₁ t₂ (rho q) W.rhoPlus X
      (fun j ↦ if q ≤ j then Gam q / X j * clockQuot sig (q - 1) j else 0) l

/-- Row E2 for the covector lengths: `‖ζ_q‖` is bounded by `ζ_hi` and `‖ζ_q‖⁻¹` by `ζ_lo⁻¹`, both
laddered with the weights of `RowE2rho`. -/
@[expose] def RowE2zeta (W : StageWindows) (C : ℕ → ℝ) (n l : ℕ) (t₁ t₂ : ℝ) (X sig Gam : ℕ → ℝ)
    (zetaAbs : ℕ → ℝ → ℝ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → q ≤ l →
    IsLaddered C n t₁ t₂ (zetaAbs q) W.zetaHi X
        (fun j ↦ if q ≤ j then Gam q / X j * clockQuot sig (q - 1) j else 0) l ∧
      IsLaddered C n t₁ t₂ (fun t ↦ (zetaAbs q t)⁻¹) W.zetaLo⁻¹ X
        (fun j ↦ if q ≤ j then Gam q / X j * clockQuot sig (q - 1) j else 0) l

/-- Row E3: for the landed layers `q < l` the amplitude `-Θ_q` stays below `(1 + 2ε)` times its
landing value and is laddered with weights proportional to that value. -/
@[expose] def RowE3 (eps : ℝ) (C : ℕ → ℝ) (n l : ℕ) (t₁ t₂ : ℝ) (X sig tB : ℕ → ℝ)
    (P : ℕ → ℝ → ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → q + 1 ≤ l →
    IsLaddered C n t₁ t₂ (P q) ((1 + 2 * eps) * P q (tB q)) X
      (fun j ↦ if q ≤ j then
        (1 + 2 * eps) * P q (tB q) * (sig (q - 1) / sig q) * clockQuotPlus sig q j else 0) l

/-- Row E4: for the landed layers `p < l` the vorticity `Ω_p` is bounded by `C_W σ_p` and laddered
with weights `σ_p σ_p/σ_{j-1}` on the later stages. -/
@[expose] def RowE4 (W : StageWindows) (C : ℕ → ℝ) (n l : ℕ) (t₁ t₂ : ℝ) (X sig : ℕ → ℝ)
    (Omega : ℕ → ℝ → ℝ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → p + 1 ≤ l →
    IsLaddered C n t₁ t₂ (Omega p) (W.CW * sig p) X
      (fun j ↦ if p + 1 ≤ j then sig p * clockQuot sig p j else 0) l

/-- Row E5, the tilts by phase: the tilt of the previous layer is zero in growth (and in the blend
for `l ≤ 2`) and at most `ε s_l` in the blend for `l ≥ 3`, and the new tilt is bounded by `C_φ ϖ_l`
in the steer for `l ≥ 2` (by `6/5 z_+` at the first stage), each with ladder weights only at the
clock of stage `l`. -/
@[expose] def RowE5 (W : StageWindows) (P : DesignParams) (eps : ℝ) (C : ℕ → ℝ) (n l : ℕ)
    (tIn tA t1 tB : ℕ → ℝ) (X s varpi : ℕ → ℝ) (phi : ℕ → ℝ → ℝ) : Prop :=
  IsLaddered C n (tIn l) (tA l) (phi (l - 1)) 0 X (fun _ ↦ 0) l ∧
    (l ≤ 2 → IsLaddered C n (tA l) (t1 l) (phi (l - 1)) 0 X (fun _ ↦ 0) l) ∧
      (3 ≤ l → IsLaddered C n (tA l) (t1 l) (phi (l - 1)) (eps * s l) X
        (fun j ↦ if j = l then s l else 0) l) ∧
        (2 ≤ l → IsLaddered C n (t1 l) (tB l) (phi l) (W.Cphi * varpi l) X
          (fun j ↦ if j = l then steerWeight P.cLam P.sStar varpi l else 0) l) ∧
          (l = 1 → IsLaddered C n (t1 l) (tB l) (phi l) (6 / 5 * P.zPlus) X
            (fun j ↦ if j = 1 then P.sStar else 0) l)

/-- Row E6, the top pair `Y = (Θ, OmegaHat)` of stage `l`: smooth, bounded by `(1 + Ĉ_Ω)` times the
amplitude, and each derivative of order `k ≤ n` is a linear map of `Y` of norm at most `C k
X_l^k`. -/
@[expose] def RowE6 (W : StageWindows) (C : ℕ → ℝ) (n l : ℕ) (t₁ t₂ : ℝ) (X : ℕ → ℝ)
    (P : ℕ → ℝ → ℝ) (Y : ℕ → ℝ → R2) : Prop :=
  ContDiffOn ℝ ∞ (Y l) (Icc t₁ t₂) ∧
    (∀ t ∈ Icc t₁ t₂, ‖Y l t‖ ≤ (1 + W.COmHat) * P l t) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ Pcal : ℝ → (R2 →L[ℝ] R2), ContDiffOn ℝ ∞ Pcal (Icc t₁ t₂) ∧
        ∀ t ∈ Icc t₁ t₂, ‖Pcal t‖ ≤ C k * X l ^ k ∧
          iteratedDerivWithin k (Y l) (Icc t₁ t₂) t = Pcal t (Y l t)

/-- Row E7 for the angle `θ_{p,k}` between layers `p < k ≤ l`: bounded by `(1 + ε) s_*` when `p = 0`
and by `(1 + ε) C_ϑ s_{p+1}` otherwise, with ladder weights `C_ϑ ŝ`. -/
@[expose] def RowE7theta (W : StageWindows) (P : DesignParams) (eps : ℝ) (C : ℕ → ℝ)
    (n l : ℕ) (t₁ t₂ : ℝ) (X sig s : ℕ → ℝ) (theta : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ p k : ℕ, p < k → k ≤ l →
    IsLaddered C n t₁ t₂ (theta p k)
      (if p = 0 then (1 + eps) * P.sStar else (1 + eps) * W.Cvth * s (p + 1)) X
      (fun j ↦ if max (p + 1) 2 ≤ j then cSharpTheta W * sHat s sig k j else 0) l

/-- Row E7 for the gradient amplitudes: for landed layers `q < l`, `Aamp q` is at most `(1 + ε)
σ_q^2`, laddered with weights built from `Γ_q / X_j` and the clock quotients. -/
@[expose] def RowE7A (W : StageWindows) (eps : ℝ) (C : ℕ → ℝ) (n l : ℕ) (t₁ t₂ : ℝ)
    (X sig Gam : ℕ → ℝ) (Aamp : ℕ → ℝ → ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → q + 1 ≤ l →
    IsLaddered C n t₁ t₂ (Aamp q) ((1 + eps) * sig q ^ 2) X
      (fun j ↦ if q ≤ j then
        cSharpA W * sig q ^ 2 *
          ((if 2 ≤ q then Gam q / X j * clockQuot sig (q - 1) j else 0) +
            sig (q - 1) / sig q * clockQuotPlus sig q j)
        else 0) l

/-- Row E7 for the effective gradients: for `1 ≤ q ≤ l`, `calG q` is at most `(1 + ε)` times the
unit `σ_{q-1} Γ_q` and laddered with weights `σ_{q-1} Γ_q e_j`, where `e_j ≥ 0` is at most
`(1 + ε) C_ϑ σ_{q-1}/σ_{j-1}` for `q ≤ j ≤ l`, at most `ε` on the previous layer and of total at
most `ε` on the older ones (all zero for `q = 1`). -/
@[expose] def RowE7G (W : StageWindows) (eps : ℝ) (C : ℕ → ℝ) (n l : ℕ) (t₁ t₂ : ℝ)
    (X sig Gam : ℕ → ℝ) (G : ℕ → ℝ → ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → q ≤ l → ∃ e : ℕ → ℝ,
    (∀ j, 0 ≤ e j) ∧
      (∀ j, q ≤ j → j ≤ l → e j ≤ cSharpG W eps * clockQuot sig (q - 1) j) ∧
        (2 ≤ q → e (q - 1) ≤ epsGPrev eps) ∧
          (∑ j ∈ Finset.range (q - 1), e j ≤ epsGOld eps) ∧
            (q = 1 → ∀ j, e j = 0) ∧
              IsLaddered C n t₁ t₂ (G q) ((1 + eps) * unitU sig Gam q) X
                (fun j ↦ unitU sig Gam q * e j) l

/-- Row E7 for the stirring angle: `ψ` is bounded by `ψ_+` and laddered with the steering weights
`ϖ_j` of all stages. -/
@[expose] def RowE7psi (P : DesignParams) (C : ℕ → ℝ) (n l : ℕ) (t₁ t₂ : ℝ) (X varpi : ℕ → ℝ)
    (psi : ℝ → ℝ) : Prop :=
  IsLaddered C n t₁ t₂ psi P.psiPlus X
    (fun j ↦ if 1 ≤ j then steerWeight P.cLam P.sStar varpi j else 0) l

end TimeRegularity

end AffineCore
