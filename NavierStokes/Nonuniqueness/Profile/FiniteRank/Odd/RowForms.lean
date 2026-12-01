/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.NodeFormulas
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.AngularLaurent

/-!
# The tables of an odd field at a fixed `β` as series in `θ`

At a fixed `β` every table of an odd field is a trigonometric series in `θ` whose coefficients
are combinations of the stored arrays with values of radial modes at `β`. A *mode transform*
`κ : ℕ → ℝ → ℝ` replaces the odd cosines `c_m(β) = cos ((2m+1)β)` (`cosMode`); the
column-dependent family takes `κ_m` in the first column and `κ_m - κ_{m+1}` in the later ones
(`oddModeOf`), as `c_m` and `h_m = c_m - c_{m+1}` in `oddRadialMode`. The row coefficients of
the radial, polar and swirl arrays at `β` are `radialRowOf κ`, `polarRowOf κ` and
`swirlRowOf κ`. The transforms used are the modes, their derivatives (`cosModeDeriv`), the
modes times `tan β` (`cosModeTan`, a finite sine sum valid at every `β`) and the weighted
combination `sin β (cos β ∂_β - sin β)` (`cosModeWeighted`).

With the angular rows of `AngularLaurent`:

* the velocity tables and their `β` and `θ` derivatives are combinations of the angular
  functions with these row coefficients (`eval_velocityTrig_zero` and its companions);
* the weighted velocity tables and the nine weighted derivative tables, whose node sums are the
  mass and gradient pairings, are series `laurentCos (2L)` or `laurentSin (2L)` with explicit
  coefficients at every `(β, θ)` (`eval_weightedVelocityTrig_eq_laurent`,
  `eval_weightedGradientTrig_eq_laurent`), the quotients by `cos β` and `sin θ` included.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset Set
open NavierStokes.SpectralProfile.Eigenpair (scalarAngularBasis polarAngularBasis evenSineMode
  oddCosineMode hasDerivAt_scalarAngularBasis)

/-! ### Mode transforms -/

/-- The odd cosine modes `cos ((2m+1)β)`. -/
def cosMode (m : ℕ) (β : ℝ) : ℝ := Real.cos ((2 * (m : ℝ) + 1) * β)

/-- Their derivatives `-(2m+1) sin ((2m+1)β)`. -/
def cosModeDeriv (m : ℕ) (β : ℝ) : ℝ := -(2 * (m : ℝ) + 1) * Real.sin ((2 * (m : ℝ) + 1) * β)

/-- `tan β cos ((2m+1)β)` as a sine sum: `T_0 = sin β`, `T_{m+1} = -T_m - sin ((2m+1)β) +
sin ((2m+3)β)`. -/
def cosModeTan : ℕ → ℝ → ℝ
  | 0, β => Real.sin β
  | m + 1, β => -cosModeTan m β - Real.sin ((2 * (m : ℝ) + 1) * β) +
      Real.sin ((2 * (m : ℝ) + 3) * β)

/-- The weighted combination `sin β (cos β ∂_β - sin β)` of the modes. -/
def cosModeWeighted (m : ℕ) (β : ℝ) : ℝ :=
  Real.sin β * (Real.cos β * cosModeDeriv m β - Real.sin β * cosMode m β)

/-- The column-dependent family of a transform: `κ_m` in the first column, `κ_m - κ_{m+1}` in
the later ones. -/
def oddModeOf (κ : ℕ → ℝ → ℝ) (l m : ℕ) (β : ℝ) : ℝ :=
  if l = 0 then κ m β else κ m β - κ (m + 1) β

/-- Multiplying the continuous tangent-mode expression by `cos β` gives `sin β` times the cosine
mode, including at zeros of cosine. -/
theorem cos_mul_cosModeTan (m : ℕ) (β : ℝ) :
    Real.cos β * cosModeTan m β = Real.sin β * cosMode m β := by
  induction m with
  | zero => simp [cosModeTan, cosMode, mul_comm]
  | succ n ih =>
    simp only [cosModeTan, cosMode] at ih ⊢
    push_cast
    set x := (2 * (n : ℝ) + 2) * β
    rw [show (2 * ((n : ℝ) + 1) + 1) * β = x + β by ring,
      show (2 * (n : ℝ) + 1) * β = x - β by ring, show (2 * (n : ℝ) + 3) * β = x + β by ring]
    rw [show (2 * (n : ℝ) + 1) * β = x - β by ring] at ih
    rw [mul_add, mul_sub, mul_neg, ih, Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub]
    ring

/-- The division-free tangent-mode expression is continuous on ℝ. -/
theorem continuous_cosModeTan (m : ℕ) : Continuous (cosModeTan m) := by
  induction m with
  | zero => exact Real.continuous_sin
  | succ n ih =>
    exact (ih.neg.sub (Real.continuous_sin.comp (continuous_const.mul continuous_id))).add
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))

/-- The derivative of the cosine mode is its specified cosine-mode derivative. -/
theorem hasDerivAt_cosMode (m : ℕ) (β : ℝ) : HasDerivAt (cosMode m) (cosModeDeriv m β) β := by
  have h := ((hasDerivAt_id β).const_mul (2 * (m : ℝ) + 1)).cos
  rw [show cosMode m = fun x ↦ Real.cos ((2 * (m : ℝ) + 1) * id x) from rfl]
  convert h using 1
  simp only [cosModeDeriv, id_eq]
  ring

/-- The coefficient-stencil cosine mode equals the odd radial basis mode. -/
theorem oddModeOf_cosMode (l m : ℕ) (β : ℝ) :
    oddModeOf cosMode l m β = oddRadialMode l m β :=
  rfl

/-- The odd coefficient-stencil mode differentiates by replacing each cosine mode with its
derivative. -/
theorem hasDerivAt_oddModeOf_cosMode (l m : ℕ) (β : ℝ) :
    HasDerivAt (oddModeOf cosMode l m) (oddModeOf cosModeDeriv l m β) β := by
  unfold oddModeOf
  by_cases hl : l = 0
  · simp only [hl, ↓reduceIte]
    exact hasDerivAt_cosMode m β
  · simp only [hl, ↓reduceIte]
    exact (hasDerivAt_cosMode m β).sub (hasDerivAt_cosMode (m + 1) β)

/-- The coefficients `∑_l H_l row_l` of a combination of angular rows. -/
def rowCombination {L : ℕ} (H : Fin L → ℝ) (row : Fin L → ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ l, H l * row l i

/-- Cosine Laurent evaluation commutes with a finite linear combination of angular rows. -/
theorem laurentCos_rowCombination {L T : ℕ} (H : Fin L → ℝ) (row : Fin L → ℕ → ℝ) (θ : ℝ) :
    laurentCos T (rowCombination H row) θ = ∑ l, H l * laurentCos T (row l) θ := by
  rw [show rowCombination H row = fun i ↦ ∑ l, H l * row l i from rfl, laurentCos_sum]
  exact sum_congr rfl fun l _ ↦ laurentCos_smul T (H l) (row l) θ

/-- Sine Laurent evaluation commutes with a finite linear combination of angular rows. -/
theorem laurentSin_rowCombination {L T : ℕ} (H : Fin L → ℝ) (row : Fin L → ℕ → ℝ) (θ : ℝ) :
    laurentSin T (rowCombination H row) θ = ∑ l, H l * laurentSin T (row l) θ := by
  rw [show rowCombination H row = fun i ↦ ∑ l, H l * row l i from rfl, laurentSin_sum]
  exact sum_congr rfl fun l _ ↦ laurentSin_smul T (H l) (row l) θ

/-- A linear combination of symmetric angular rows is symmetric. -/
theorem IsLaurentSymm.rowCombination {L T : ℕ} {row : Fin L → ℕ → ℝ}
    (h : ∀ l, IsLaurentSymm T (row l)) (H : Fin L → ℝ) :
    IsLaurentSymm T (FiniteRank.rowCombination H row) :=
  isLaurentSymm_sum _ fun l _ ↦ (h l).smul (H l)

/-- A linear combination of antisymmetric angular rows is antisymmetric. -/
theorem IsLaurentAnti.rowCombination {L T : ℕ} {row : Fin L → ℕ → ℝ}
    (h : ∀ l, IsLaurentAnti T (row l)) (H : Fin L → ℝ) :
    IsLaurentAnti T (FiniteRank.rowCombination H row) :=
  isLaurentAnti_sum _ fun l _ ↦ (h l).smul (H l)

/-- A linear combination of angular rows supported on one slot parity retains that parity. -/
theorem HasLaurentParity.rowCombination {L r : ℕ} {row : Fin L → ℕ → ℝ}
    (h : ∀ l, HasLaurentParity r (row l)) (H : Fin L → ℝ) :
    HasLaurentParity r (FiniteRank.rowCombination H row) :=
  hasLaurentParity_sum _ fun l _ ↦ (h l).smul (H l)

/-! ### Row coefficients -/

variable {M L : ℕ} (B : OddCoefficients M L)

namespace OddCoefficients

/-- The radial row coefficients `∑_m a_{ml} κ̃_{lm}(β)`. -/
def radialRowOf (κ : ℕ → ℝ → ℝ) (l : Fin L) (β : ℝ) : ℝ :=
  ∑ m : Fin M, B.radial m l * oddModeOf κ l m β

/-- The polar row coefficients `∑_{m ≤ M} p_{ml} κ̃_{lm}(β)`. -/
def polarRowOf (κ : ℕ → ℝ → ℝ) (l : Fin L) (β : ℝ) : ℝ :=
  ∑ m : Fin (M + 1), B.polar m l * oddModeOf κ l m β

/-- The swirl row coefficients `∑_m s_{ml} (κ_m - κ_{m+1})(β)`. -/
def swirlRowOf (κ : ℕ → ℝ → ℝ) (l : Fin L) (β : ℝ) : ℝ :=
  ∑ m : Fin M, B.swirl m l * oddModeOf κ 1 m β

/-- An odd radial row differentiates termwise by replacing cosine modes with their derivatives. -/
theorem hasDerivAt_radialRowOf (l : Fin L) (β : ℝ) :
    HasDerivAt (B.radialRowOf cosMode l) (B.radialRowOf cosModeDeriv l β) β := by
  unfold radialRowOf
  exact HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_oddModeOf_cosMode l m β).const_mul _

/-- An odd polar row differentiates termwise by replacing cosine modes with their derivatives. -/
theorem hasDerivAt_polarRowOf (l : Fin L) (β : ℝ) :
    HasDerivAt (B.polarRowOf cosMode l) (B.polarRowOf cosModeDeriv l β) β := by
  unfold polarRowOf
  exact HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_oddModeOf_cosMode l m β).const_mul _

/-- An odd swirl row differentiates termwise by replacing cosine modes with their derivatives. -/
theorem hasDerivAt_swirlRowOf (l : Fin L) (β : ℝ) :
    HasDerivAt (B.swirlRowOf cosMode l) (B.swirlRowOf cosModeDeriv l β) β := by
  unfold swirlRowOf
  exact HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_oddModeOf_cosMode 1 m β).const_mul _

/-! ### The velocity tables -/

/-- The radial velocity table at `(β, θ)`. -/
theorem eval_velocityTrig_zero (β θ : ℝ) :
    (B.velocityTrig 0).eval β θ =
      ∑ l : Fin L, B.radialRowOf cosMode l β * scalarAngularBasis L l θ := by
  simp only [velocityTrig, Matrix.cons_val_zero, eval_radialTrig, radialComponent,
    oddRadialEvaluation, LinearMap.coe_mk, AddHom.coe_mk, radialRowOf, oddModeOf_cosMode]

/-- The polar velocity table at `(β, θ)`. -/
theorem eval_velocityTrig_one (β θ : ℝ) :
    (B.velocityTrig 1).eval β θ =
      ∑ l : Fin L, B.polarRowOf cosMode l β * polarAngularBasis L l θ := by
  simp only [velocityTrig, Matrix.cons_val_one, Matrix.cons_val_zero, eval_polarTrig,
    polarComponent, oddRadialEvaluation, LinearMap.coe_mk, AddHom.coe_mk, polarRowOf,
    oddModeOf_cosMode]

/-- The swirl velocity table at `(β, θ)`. -/
theorem eval_velocityTrig_two (β θ : ℝ) :
    (B.velocityTrig 2).eval β θ =
      ∑ l : Fin L, B.swirlRowOf cosMode l β * Real.sin ((2 * (l : ℝ) + 2) * θ) := by
  rw [show B.velocityTrig 2 = B.swirlTrig from rfl, eval_swirlTrig, swirlComponent, sum_comm]
  simp only [swirlRowOf, oddModeOf_cosMode, oddRadialMode, one_ne_zero, ↓reduceIte, evenSineMode,
    sum_mul]

/-- A table with a separable representation in `β` and `θ` has the `β` derivative of the
representation. -/
theorem eval_dβ_of_eq_sum {Mβ Mθ : ℕ} {ι : Type*} (s : Finset ι) (p : TrigPoly2 Mβ Mθ ℝ)
    (f f' : ι → ℝ → ℝ) (g : ι → ℝ → ℝ) (hp : ∀ β θ, p.eval β θ = ∑ x ∈ s, f x β * g x θ)
    (hf : ∀ x β, HasDerivAt (f x) (f' x β) β) (β θ : ℝ) :
    p.dβ.eval β θ = ∑ x ∈ s, f' x β * g x θ := by
  have h1 := p.hasDerivAt_eval_β β θ
  have h2 : HasDerivAt (fun t ↦ p.eval t θ) (∑ x ∈ s, f' x β * g x θ) β := by
    simp only [hp]
    exact HasDerivAt.fun_sum fun x _ ↦ (hf x β).mul_const _
  exact h1.unique h2

/-- A table with a separable representation in `β` and `θ` has the `θ` derivative of the
representation. -/
theorem eval_dθ_of_eq_sum {Mβ Mθ : ℕ} {ι : Type*} (s : Finset ι) (p : TrigPoly2 Mβ Mθ ℝ)
    (f : ι → ℝ → ℝ) (g g' : ι → ℝ → ℝ) (hp : ∀ β θ, p.eval β θ = ∑ x ∈ s, f x β * g x θ)
    (hg : ∀ x θ, HasDerivAt (g x) (g' x θ) θ) (β θ : ℝ) :
    p.dθ.eval β θ = ∑ x ∈ s, f x β * g' x θ := by
  have h1 := p.hasDerivAt_eval_θ β θ
  have h2 : HasDerivAt (p.eval β) (∑ x ∈ s, f x β * g' x θ) θ := by
    have : p.eval β = fun t ↦ ∑ x ∈ s, f x β * g x t := funext (hp β)
    rw [this]
    exact HasDerivAt.fun_sum fun x _ ↦ (hg x θ).const_mul _
  exact h1.unique h2

/-- The β derivative of radial velocity is the sum of differentiated radial rows times the scalar
angular basis. -/
theorem eval_dβ_velocityTrig_zero (β θ : ℝ) :
    (B.velocityTrig 0).dβ.eval β θ =
      ∑ l : Fin L, B.radialRowOf cosModeDeriv l β * scalarAngularBasis L l θ :=
  eval_dβ_of_eq_sum _ _ _ _ _ B.eval_velocityTrig_zero (fun l β ↦ B.hasDerivAt_radialRowOf l β)
    β θ

/-- The β derivative of polar velocity is the sum of differentiated polar rows times the polar
angular basis. -/
theorem eval_dβ_velocityTrig_one (β θ : ℝ) :
    (B.velocityTrig 1).dβ.eval β θ =
      ∑ l : Fin L, B.polarRowOf cosModeDeriv l β * polarAngularBasis L l θ :=
  eval_dβ_of_eq_sum _ _ _ _ _ B.eval_velocityTrig_one (fun l β ↦ B.hasDerivAt_polarRowOf l β)
    β θ

/-- The β derivative of swirl velocity is the sum of differentiated swirl rows times the
even-frequency sine modes. -/
theorem eval_dβ_velocityTrig_two (β θ : ℝ) :
    (B.velocityTrig 2).dβ.eval β θ =
      ∑ l : Fin L, B.swirlRowOf cosModeDeriv l β * Real.sin ((2 * (l : ℝ) + 2) * θ) :=
  eval_dβ_of_eq_sum _ _ _ _ _ B.eval_velocityTrig_two (fun l β ↦ B.hasDerivAt_swirlRowOf l β)
    β θ

/-- The θ derivative of radial velocity replaces the scalar angular basis by the negative polar
angular basis. -/
theorem eval_dθ_velocityTrig_zero (β θ : ℝ) :
    (B.velocityTrig 0).dθ.eval β θ =
      ∑ l : Fin L, B.radialRowOf cosMode l β * -polarAngularBasis L l θ :=
  eval_dθ_of_eq_sum _ _ _ _ _ B.eval_velocityTrig_zero
    (fun l θ ↦ hasDerivAt_scalarAngularBasis L l θ) β θ

/-- The θ derivative of polar velocity is represented by the polar-derivative Laurent rows. -/
theorem eval_dθ_velocityTrig_one (β θ : ℝ) :
    (B.velocityTrig 1).dθ.eval β θ =
      ∑ l : Fin L, B.polarRowOf cosMode l β * laurentCos (2 * L) (polarDerivLaurent L l) θ :=
  eval_dθ_of_eq_sum _ _ _ _ _ B.eval_velocityTrig_one
    (fun l θ ↦ hasDerivAt_polarAngularBasis l θ) β θ

/-- The θ derivative of swirl velocity differentiates each even-frequency sine mode. -/
theorem eval_dθ_velocityTrig_two (β θ : ℝ) :
    (B.velocityTrig 2).dθ.eval β θ =
      ∑ l : Fin L, B.swirlRowOf cosMode l β *
        ((2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ)) := by
  refine eval_dθ_of_eq_sum _ _ _ _
    (fun (l : Fin L) θ ↦ (2 * ((l : ℕ) : ℝ) + 2) * Real.cos ((2 * ((l : ℕ) : ℝ) + 2) * θ))
    B.eval_velocityTrig_two (fun l θ ↦ ?_) β θ
  have h := ((hasDerivAt_id θ).const_mul (2 * ((l : ℕ) : ℝ) + 2)).sin
  rw [show (fun x ↦ Real.sin ((2 * ((l : ℕ) : ℝ) + 2) * x)) =
    fun x ↦ Real.sin ((2 * ((l : ℕ) : ℝ) + 2) * id x) from rfl]
  convert h using 1
  simp only [id_eq]
  ring

/-! ### Linearity of the row coefficients in the transform -/

/-- The weighted odd mode equals `sin β` times its cosine-weighted derivative minus its
sine-weighted value. -/
theorem oddModeOf_cosModeWeighted (l m : ℕ) (β : ℝ) :
    oddModeOf cosModeWeighted l m β = Real.sin β * (Real.cos β * oddModeOf cosModeDeriv l m β -
      Real.sin β * oddModeOf cosMode l m β) := by
  unfold oddModeOf cosModeWeighted
  split_ifs <;> ring

/-- Away from zeros of cosine, the tangent odd mode equals `sin β / cos β` times the original odd
mode. -/
theorem oddModeOf_cosModeTan {β : ℝ} (hc : Real.cos β ≠ 0) (l m : ℕ) :
    oddModeOf cosModeTan l m β = Real.sin β / Real.cos β * oddModeOf cosMode l m β := by
  have h : ∀ n, cosModeTan n β = Real.sin β / Real.cos β * cosMode n β := fun n ↦ by
    field_simp
    rw [mul_comm, cos_mul_cosModeTan]
  unfold oddModeOf
  split_ifs
  · rw [h]
  · rw [h, h]
    ring

/-- The weighted radial row is `sin β` times its cosine-weighted derivative minus its sine-weighted
value. -/
theorem radialRowOf_cosModeWeighted (l : Fin L) (β : ℝ) :
    B.radialRowOf cosModeWeighted l β = Real.sin β * (Real.cos β *
      B.radialRowOf cosModeDeriv l β - Real.sin β * B.radialRowOf cosMode l β) := by
  simp only [radialRowOf, oddModeOf_cosModeWeighted, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ ↦ by ring

/-- The weighted polar row is `sin β` times its cosine-weighted derivative minus its sine-weighted
value. -/
theorem polarRowOf_cosModeWeighted (l : Fin L) (β : ℝ) :
    B.polarRowOf cosModeWeighted l β = Real.sin β * (Real.cos β *
      B.polarRowOf cosModeDeriv l β - Real.sin β * B.polarRowOf cosMode l β) := by
  simp only [polarRowOf, oddModeOf_cosModeWeighted, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ ↦ by ring

/-- The weighted swirl row is `sin β` times its cosine-weighted derivative minus its sine-weighted
value. -/
theorem swirlRowOf_cosModeWeighted (l : Fin L) (β : ℝ) :
    B.swirlRowOf cosModeWeighted l β = Real.sin β * (Real.cos β *
      B.swirlRowOf cosModeDeriv l β - Real.sin β * B.swirlRowOf cosMode l β) := by
  simp only [swirlRowOf, oddModeOf_cosModeWeighted, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ ↦ by ring

/-- Away from zeros of cosine, the tangent radial row equals `tan β` times the cosine-mode radial
row. -/
theorem radialRowOf_cosModeTan {β : ℝ} (hc : Real.cos β ≠ 0) (l : Fin L) :
    B.radialRowOf cosModeTan l β = Real.sin β / Real.cos β * B.radialRowOf cosMode l β := by
  simp only [radialRowOf, oddModeOf_cosModeTan hc, mul_sum]
  exact sum_congr rfl fun m _ ↦ by ring

/-- Away from zeros of cosine, the tangent polar row equals `tan β` times the cosine-mode polar
row. -/
theorem polarRowOf_cosModeTan {β : ℝ} (hc : Real.cos β ≠ 0) (l : Fin L) :
    B.polarRowOf cosModeTan l β = Real.sin β / Real.cos β * B.polarRowOf cosMode l β := by
  simp only [polarRowOf, oddModeOf_cosModeTan hc, mul_sum]
  exact sum_congr rfl fun m _ ↦ by ring

/-- Away from zeros of cosine, the tangent swirl row equals `tan β` times the cosine-mode swirl
row. -/
theorem swirlRowOf_cosModeTan {β : ℝ} (hc : Real.cos β ≠ 0) (l : Fin L) :
    B.swirlRowOf cosModeTan l β = Real.sin β / Real.cos β * B.swirlRowOf cosMode l β := by
  simp only [swirlRowOf, oddModeOf_cosModeTan hc, mul_sum]
  exact sum_congr rfl fun m _ ↦ by ring

/-- The division-free tangent expression for an odd mode is continuous, including at zeros of
cosine. -/
theorem continuous_oddModeOf_cosModeTan (l m : ℕ) : Continuous (oddModeOf cosModeTan l m) := by
  unfold oddModeOf
  split_ifs
  · exact continuous_cosModeTan m
  · exact (continuous_cosModeTan m).sub (continuous_cosModeTan (m + 1))

/-- The tangent radial row has a continuous expression on ℝ. -/
theorem continuous_radialRowOf_cosModeTan (l : Fin L) :
    Continuous (B.radialRowOf cosModeTan l) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_oddModeOf_cosModeTan _ _)

/-- The tangent polar row has a continuous expression on ℝ. -/
theorem continuous_polarRowOf_cosModeTan (l : Fin L) :
    Continuous (B.polarRowOf cosModeTan l) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_oddModeOf_cosModeTan _ _)

/-- The tangent swirl row has a continuous expression on ℝ. -/
theorem continuous_swirlRowOf_cosModeTan (l : Fin L) :
    Continuous (B.swirlRowOf cosModeTan l) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_oddModeOf_cosModeTan _ _)

/-! ### The weighted tables of the mass and gradient pairings -/

/-- The exponential coefficients of the weighted velocity tables at `β`. -/
def massLaurent : Fin 3 → ℝ → ℕ → ℝ
  | 0, β => rowCombination (B.radialRowOf cosModeTan · β) (scalarLaurent L)
  | 1, β => rowCombination (B.polarRowOf cosModeTan · β) (polarLaurent L)
  | 2, β => rowCombination (B.swirlRowOf cosModeTan · β) (swirlLaurent L)

/-- Whether the weighted velocity table `k` is a cosine series in `θ`. -/
def massIsCos : Fin 3 → Bool
  | 0 => true
  | 1 => false
  | 2 => false

/-- `laurentCos` or `laurentSin`. -/
def laurentEval (isCos : Bool) (T : ℕ) (φ : ℕ → ℝ) (θ : ℝ) : ℝ :=
  cond isCos (laurentCos T φ θ) (laurentSin T φ θ)

/-- `laurentEval` of a row combination is the combination of the `laurentEval` of the rows. -/
theorem laurentEval_rowCombination {L T : ℕ} (isCos : Bool) (H : Fin L → ℝ)
    (row : Fin L → ℕ → ℝ) (θ : ℝ) :
    laurentEval isCos T (rowCombination H row) θ = ∑ l, H l * laurentEval isCos T (row l) θ := by
  cases isCos
  · exact laurentSin_rowCombination H row θ
  · exact laurentCos_rowCombination H row θ

/-- The weighted velocity tables at every `(β, θ)`, the quotient by `cos β` included. -/
theorem eval_weightedVelocityTrig_eq_laurent (k : Fin 3) (β θ : ℝ) :
    (B.weightedVelocityTrig k).eval β θ =
      laurentEval (massIsCos k) (2 * L) (B.massLaurent k β) θ := by
  have hrhs : Continuous fun β ↦ laurentEval (massIsCos k) (2 * L) (B.massLaurent k β) θ := by
    fin_cases k
    · simp only [laurentEval, massIsCos, massLaurent, Bool.cond_true,
        laurentCos_rowCombination]
      exact continuous_finsetSum _ fun l _ ↦
        (B.continuous_radialRowOf_cosModeTan l).mul continuous_const
    · simp only [laurentEval, massIsCos, massLaurent, Bool.cond_false,
        laurentSin_rowCombination]
      exact continuous_finsetSum _ fun l _ ↦
        (B.continuous_polarRowOf_cosModeTan l).mul continuous_const
    · simp only [laurentEval, massIsCos, massLaurent, Bool.cond_false,
        laurentSin_rowCombination]
      exact continuous_finsetSum _ fun l _ ↦
        (B.continuous_swirlRowOf_cosModeTan l).mul continuous_const
  have h := Continuous.ext_on dense_cos_ne_zero
    ((B.weightedVelocityTrig k).continuous_eval_β θ) hrhs (fun β (hc : Real.cos β ≠ 0) ↦ by
      rw [B.eval_weightedVelocityTrig hc]
      fin_cases k
      · simp only [laurentEval, massIsCos, massLaurent, Fin.zero_eta, Bool.cond_true,
          laurentCos_rowCombination, laurentCos_scalarLaurent, eval_velocityTrig_zero,
          B.radialRowOf_cosModeTan hc, mul_sum]
        exact sum_congr rfl fun l _ ↦ by ring
      · simp only [laurentEval, massIsCos, massLaurent, Fin.mk_one, Bool.cond_false,
          laurentSin_rowCombination, laurentSin_polarLaurent, eval_velocityTrig_one,
          B.polarRowOf_cosModeTan hc, mul_sum]
        exact sum_congr rfl fun l _ ↦ by ring
      · simp only [laurentEval, massIsCos, massLaurent, Fin.reduceFinMk, Bool.cond_false,
          laurentSin_rowCombination, laurentSin_swirlLaurent, eval_velocityTrig_two,
          B.swirlRowOf_cosModeTan hc, mul_sum]
        exact sum_congr rfl fun l _ ↦ by ring)
  exact congrFun h β

/-- The exponential coefficients of the weighted derivative tables at `β`. -/
def gradientLaurent : Fin 3 → Fin 3 → ℝ → ℕ → ℝ
  | 0, 0, β => rowCombination (fun l ↦ 1 / B.scale * B.radialRowOf cosModeWeighted l β)
      (scalarLaurent L)
  | 1, 0, β => rowCombination (fun l ↦ 1 / B.scale * B.polarRowOf cosModeWeighted l β)
      (polarLaurent L)
  | 2, 0, β => rowCombination (fun l ↦ 1 / B.scale * B.swirlRowOf cosModeWeighted l β)
      (swirlLaurent L)
  | 0, 1, β => rowCombination
      (fun l ↦ -(1 / B.scale) * (B.radialRowOf cosMode l β + B.polarRowOf cosMode l β))
      (polarLaurent L)
  | 0, 2, β => rowCombination (fun l ↦ -(1 / B.scale) * B.swirlRowOf cosMode l β)
      (swirlLaurent L)
  | 1, 1, β => rowCombination (fun l ↦ 1 / B.scale * B.polarRowOf cosMode l β)
      (polarDerivLaurent L) +
      rowCombination (fun l ↦ 1 / B.scale * B.radialRowOf cosMode l β) (scalarLaurent L)
  | 2, 1, β => rowCombination (fun l ↦ 1 / B.scale * B.swirlRowOf cosMode l β)
      (swirlDerivLaurent L)
  | 1, 2, β => rowCombination (fun l ↦ -(1 / B.scale) * B.swirlRowOf cosMode l β)
      (swirlQuotientLaurent L)
  | 2, 2, β => rowCombination (fun l ↦ 1 / B.scale * B.radialRowOf cosMode l β)
      (scalarLaurent L) +
      rowCombination (fun l ↦ 1 / B.scale * B.polarRowOf cosMode l β) (polarQuotientLaurent L)

/-- Whether the weighted derivative table `(i, j)` is a cosine series in `θ`. -/
def gradientIsCos : Fin 3 → Fin 3 → Bool
  | 0, 0 => true
  | 1, 0 => false
  | 2, 0 => false
  | 0, 1 => false
  | 0, 2 => false
  | 1, 1 => true
  | 2, 1 => true
  | 1, 2 => true
  | 2, 2 => true

/-- A finite Laurent cosine series with fixed coefficients is continuous. -/
theorem continuous_laurentCos (T : ℕ) (φ : ℕ → ℝ) : Continuous (laurentCos T φ) := by
  unfold laurentCos
  fun_prop

/-- The weighted derivative tables at every `(β, θ)`, the quotients by `sin θ` included. -/
theorem eval_weightedGradientTrig_eq_laurent (i j : Fin 3) (β θ : ℝ) :
    (B.weightedGradientTrig i j).eval β θ =
      laurentEval (gradientIsCos i j) (2 * L) (B.gradientLaurent i j β) θ := by
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, laurentEval, gradientIsCos, gradientLaurent, Bool.cond_true,
      laurentCos_rowCombination, laurentCos_scalarLaurent, eval_weightedGradientTrig_col_zero,
      eval_dβ_velocityTrig_zero, eval_velocityTrig_zero, B.radialRowOf_cosModeWeighted, mul_sum,
      ← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  · simp only [Fin.zero_eta, Fin.mk_one, laurentEval, gradientIsCos, gradientLaurent,
      Bool.cond_false, laurentSin_rowCombination, laurentSin_polarLaurent,
      eval_weightedGradientTrig_zero_one, eval_dθ_velocityTrig_zero, eval_velocityTrig_one,
      mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  · simp only [Fin.zero_eta, Fin.reduceFinMk, laurentEval, gradientIsCos, gradientLaurent,
      Bool.cond_false, laurentSin_rowCombination, laurentSin_swirlLaurent,
      eval_weightedGradientTrig_zero_two, eval_velocityTrig_two, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  · simp only [Fin.zero_eta, Fin.mk_one, laurentEval, gradientIsCos, gradientLaurent,
      Bool.cond_false, laurentSin_rowCombination, laurentSin_polarLaurent,
      eval_weightedGradientTrig_col_zero, eval_dβ_velocityTrig_one, eval_velocityTrig_one,
      B.polarRowOf_cosModeWeighted, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  · simp only [Fin.mk_one, laurentEval, gradientIsCos, gradientLaurent, Bool.cond_true,
      laurentCos_add, laurentCos_rowCombination, laurentCos_scalarLaurent,
      eval_weightedGradientTrig_one_one, eval_dθ_velocityTrig_one, eval_velocityTrig_zero,
      mul_add, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  · have hcont : Continuous fun θ ↦ laurentEval (gradientIsCos 1 2) (2 * L)
        (B.gradientLaurent 1 2 β) θ := continuous_laurentCos _ _
    refine congrFun (Continuous.ext_on dense_sin_ne_zero
      ((B.weightedGradientTrig 1 2).continuous_eval_θ β) hcont fun θ (hθ : Real.sin θ ≠ 0) ↦ ?_) θ
    simp only [laurentEval, gradientIsCos, gradientLaurent, Bool.cond_true,
      laurentCos_rowCombination, B.eval_weightedGradientTrig_one_two β θ hθ, eval_velocityTrig_two,
      mul_sum, sum_div]
    refine sum_congr rfl fun l _ ↦ ?_
    have h : laurentCos (2 * L) (swirlQuotientLaurent L l) θ =
        Real.cos θ * Real.sin ((2 * (l : ℝ) + 2) * θ) / Real.sin θ := by
      rw [eq_div_iff hθ]
      exact laurentCos_swirlQuotientLaurent l θ
    rw [h]
    ring
  · simp only [Fin.reduceFinMk, Fin.zero_eta, laurentEval, gradientIsCos, gradientLaurent,
      Bool.cond_false, laurentSin_rowCombination, laurentSin_swirlLaurent,
      eval_weightedGradientTrig_col_zero, eval_dβ_velocityTrig_two, eval_velocityTrig_two,
      B.swirlRowOf_cosModeWeighted, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  · simp only [Fin.reduceFinMk, Fin.mk_one, laurentEval, gradientIsCos, gradientLaurent,
      Bool.cond_true, laurentCos_rowCombination, laurentCos_swirlDerivLaurent,
      eval_weightedGradientTrig_two_one, eval_dθ_velocityTrig_two, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  · have hcont : Continuous fun θ ↦ laurentEval (gradientIsCos 2 2) (2 * L)
        (B.gradientLaurent 2 2 β) θ := continuous_laurentCos _ _
    refine congrFun (Continuous.ext_on dense_sin_ne_zero
      ((B.weightedGradientTrig 2 2).continuous_eval_θ β) hcont fun θ (hθ : Real.sin θ ≠ 0) ↦ ?_) θ
    simp only [laurentEval, gradientIsCos, gradientLaurent, Bool.cond_true, laurentCos_add,
      laurentCos_rowCombination, laurentCos_scalarLaurent,
      B.eval_weightedGradientTrig_two_two β θ hθ, eval_velocityTrig_zero, eval_velocityTrig_one,
      mul_sum, sum_div, mul_add, ← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    have h : laurentCos (2 * L) (polarQuotientLaurent L l) θ =
        Real.cos θ * polarAngularBasis L l θ / Real.sin θ := by
      rw [eq_div_iff hθ]
      exact laurentCos_polarQuotientLaurent l θ
    rw [h]
    ring

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
