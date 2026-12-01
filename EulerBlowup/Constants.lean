/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Constants.Propagate
import EulerBlowup.Num.Cert.FinalPrime
import EulerBlowup.SolutionConstruction.ForceSum.DesignedFields

/-!
# The numbers of the forced Euler blowup in the web of constants

## Motivation

The forced Euler blowup of level 6 (`euler_smooth_force_blowup`, the construction of Alpöge and
Buckmaster) prints numbers that its theorems do not connect. The ring theorem
`EulerBlowup.Ring.LocalizedRingBlowup` confines the flow to a torus of tube radius
`r₀ / 4 + r₀ / 10⁷` around the ring, keeps the datum off the axis where `cylR x < r₀ / 2`, and asks
only for some `δ > 0` near the axis where the force vanishes. The ring design is built from the
radius `r₀ = 4` on. The term `r₀ / 10⁷` of the tube radius is the budget for the travel of the
centre of the layers, and the explicit ring thresholds of the frequencies keep that travel far
below it. This module registers these numbers in the web of constants of `Constants.Web`, with
the theorems that link them, so that `propagate_constants` proves the values that follow and the
site shows what depends on what.

## The idea

Every constant is a predicate on a real number about the construction. The geometry of the ring
theorem is read at every radius `r₀ > 0` from forced Euler flows that blow up (`AtEveryRadius`):
`ring.tube` and `ring.forceTube` are the tube radii, in ring radii, of tori outside which the
datum, the angular momentum and the vorticity, or the force, vanish (`Confined`,
`ForceConfined`), and `ring.axis` and `ring.forceAxis` are distances to the axis, in ring radii,
below which the datum or the force vanish (`AxisClear`, `ForceAxisClear`). A point closer than
`(1 - ρ) r₀` to the axis is farther than `ρ r₀` from the circle of radius `r₀`, so a torus gives a
distance to the axis (`axis_of_tube`, `forceAxis_of_forceTube`). `ring.radius` is the radius from
which on a ring design exists.

The travel of the centre is read through the explicit ring thresholds
`EulerBlowup.Ring.Tower.AbsExplicitRing`, which every frequency of the tower passes. `ring.logN`
is a lower bound for `log N` over the frequencies `N` that pass them at an exponent
`0 < β ≤ 1/80`; `ring.logTravel` is the logarithm of a bound, in ring radii, for every travel
`dtot ≤ N^(-2+2β) (log N)^C` that such a frequency books (`Booked`), the bound that the ring
specification `TowerSpecRing.dtot` gives the distance travelled by the centre. The floor
`log N ≥ L` books every travel below `e^(-L) r₀` (`logTravel_le`), and the condition `ring.travel`
asks for the budget `10⁻⁷ r₀` (`travel_closes`). Logarithms keep the numbers in floating-point
range: the travel is below `e^(-17617) r₀`.

## Main results

The constants: `ring.tube` (proved `1/4 + 1/10⁷`, `tube_le`), `ring.axis` (proved `1/2`,
`axis_half`), `ring.forceTube` (proved `3/4 + 1/10⁷`, `forceTube_le`), `ring.forceAxis`,
`ring.radius` (proved `4`, `radius_le`), `ring.logN` (proved `80 (32 log 80 + 80) ≈ 17618`,
`logN_ge`) and `ring.logTravel` (proved `log 10⁻⁷` by the library's own booking,
`logTravel_library`). The condition: `ring.travel`.

The relations, each for every value of its input:
* `axis_of_tube`: a torus of tube radius `ρ r₀` keeps the datum off the axis below `(1 - ρ) r₀`.
* `forceAxis_of_forceTube`: the same for the force.
* `logTravel_le`: `log N ≥ L` for every thresholded frequency books every travel below
  `e^(-L) r₀`.
* `travel_closes`: a travel bound `e^x r₀` with `x ≤ log 10⁻⁷` closes the budget `10⁻⁷ r₀`, with
  margin `log 10⁻⁷ - x` in natural-log units.

`propagate_constants` at the end of the module proves, in the namespace
`EulerBlowup.Constants.certified`: `ring.axis` at `7499999/10000000`, which the clause
`cylR x < r₀ / 2` of the ring theorem states as `1/2`; `ring.forceAxis` at `2499999/10000000`,
where the ring theorem states only some `δ > 0`; `ring.logTravel` at `-17617.9881`, against the
library's `log 10⁻⁷ ≈ -16.12`; and the condition `ring.travel`, with margin about `17601.87`.

`log_le_of_tower` and `dTot_le_of_booked` carry `ring.logN` and `ring.logTravel` to every ring
tower with the ring specification and a threshold above the explicit ring thresholds (the
hypotheses of `SolutionConstruction.node_near_ring`): its frequencies and the travel of its centre
before the blowup time. `logN_logTravel_proper` shows that neither predicate holds at every value:
some frequency passes the thresholds and books a positive travel.

## Relations

The geometry is read off `Num.Cert.theorem01prime` (`geometry`, the clauses of
`LocalizedRingBlowup`), the radius off `Ring.SolutionConstruction.ringDesignExists` at the
certified windows, the frequency floor off `AbsExplicitRing.abs14`, the booking off
`AbsExplicitRing.abs9_dtot` and `Ring.Tower.dTot_booked`, and the towers through
`SolutionConstruction.gamma_near_base_layer_aux`, `SolutionConstruction.layerRes_frame_stage_aux`
and `TowerSpecRing.dtot`. No module of the library imports this one; `scripts/ConstantsWeb.lean`
reads its record.

## What stays open

The tube radius `1/4 + 1/10⁷` has no derivation: the travel budget `10⁻⁷ r₀` is fixed in
`RingDesignOutput.R₀_le` and in the statement, so a value of `ring.logTravel` does not shrink it,
although the travel of the centre is below `e^(-17617) r₀`. The ring radius `4` comes from the core
radius `1 ≤ R₀ ≤ r₀ / 4` of `RingGeom`; the design fixes `R₀ = 1`, so it is not derived either.
The constants of the stage step (the parking window `[1.47, 1.60]`, the landing windows, the slot
bounds of the dressing) are numbers of the ring specification shared with the planar tower of
level 5 and are not registered here. The exponent `1/80` of the first layer enters `ring.logN`
inside its meaning, not as an input.
-/

noncomputable section

namespace EulerBlowup.Constants

open Real Set Filter Topology
open BoussinesqBlowup (R2)
open BoussinesqBlowup.Tower (gaugeP)
open EulerBlowup.Ring.Tower (AbsExplicitRing ThrConsts)

/-! ## The geometry of the ring theorem -/

/-- `AtEveryRadius Q`: at every ring radius `r₀ > 0` there is a forced Euler flow on `[0, T)`,
`T > 0`, that blows up as in `euler_smooth_force_blowup` and satisfies `Q r₀ T u f`: `(u, p)` is a
classical solution with the force `f`, the datum `u 0` has compact support, every component of `f`
is a smooth force, and some `g → ∞` at `T` lies below `‖curl u(τ)‖` at some point at every time
`τ ∈ [0, T)`. -/
def AtEveryRadius (Q : ℝ → ℝ → (ℝ → R3 → R3) → (ℝ → R3 → R3) → Prop) : Prop :=
  ∀ r₀ : ℝ, 0 < r₀ → ∃ (T : ℝ) (u f : ℝ → R3 → R3) (p : ℝ → R3 → ℝ), 0 < T ∧
    ClassicalEuler T u f p ∧ HasCompactSupport (u 0) ∧
    (∀ i : Fin 3, SmoothForce T (fun z ↦ (f z.1 z.2) i)) ∧
    (∃ g : ℝ → ℝ, Tendsto g (𝓝[<] T) atTop ∧ ∀ τ ∈ Ico 0 T, ∃ x, ‖curl3 (u τ) x‖ ≥ g τ) ∧
    Q r₀ T u f

/-- A property `Q'` that follows from `Q` at every radius `r₀ > 0` for every flow holds at every
radius when `Q` does. -/
theorem AtEveryRadius.mono {Q Q' : ℝ → ℝ → (ℝ → R3 → R3) → (ℝ → R3 → R3) → Prop}
    (h : ∀ r₀ T u f, 0 < r₀ → Q r₀ T u f → Q' r₀ T u f) (hQ : AtEveryRadius Q) :
    AtEveryRadius Q' := by
  intro r₀ hr
  obtain ⟨T, u, f, p, hT, h1, h2, h3, h4, hq⟩ := hQ r₀ hr
  exact ⟨T, u, f, p, hT, h1, h2, h3, h4, h r₀ T u f hr hq⟩

/-- `Confined ρ`: at every radius `r₀ > 0` some forced Euler flow blows up whose datum, and whose
angular momentum and vorticity at every time, vanish at every point farther than `ρ r₀` from the
circle of radius `r₀` around the axis in the plane `z = 0`. -/
def Confined (ρ : ℝ) : Prop :=
  AtEveryRadius fun r₀ T u _ ↦ ∀ x : R3, ρ * r₀ < √((cylR x - r₀) ^ 2 + (x 2) ^ 2) →
    u 0 x = 0 ∧ ∀ t ∈ Ico 0 T, angMom (u t) x = 0 ∧ curl3 (u t) x = 0

/-- `AxisClear a`: at every radius `r₀ > 0` some forced Euler flow blows up whose datum vanishes at
every point closer than `a r₀` to the axis. -/
def AxisClear (a : ℝ) : Prop :=
  AtEveryRadius fun r₀ _ u _ ↦ ∀ x : R3, cylR x < a * r₀ → u 0 x = 0

/-- `ForceConfined ρ`: at every radius `r₀ > 0` some forced Euler flow blows up whose force
vanishes at every time at every point farther than `ρ r₀` from the circle of radius `r₀`. -/
def ForceConfined (ρ : ℝ) : Prop :=
  AtEveryRadius fun r₀ T _ f ↦ ∀ t ∈ Ico 0 T, ∀ x : R3,
    ρ * r₀ < √((cylR x - r₀) ^ 2 + (x 2) ^ 2) → f t x = 0

/-- `ForceAxisClear a`: at every radius `r₀ > 0` some forced Euler flow blows up whose force
vanishes at every time at every point closer than `a r₀` to the axis. -/
def ForceAxisClear (a : ℝ) : Prop :=
  AtEveryRadius fun r₀ T _ f ↦ ∀ t ∈ Ico 0 T, ∀ x : R3, cylR x < a * r₀ → f t x = 0

register_constant ring.tube "the tube radius, in ring radii, of a torus around the ring outside \
  which the datum, and the angular momentum and the vorticity at every time, of a forced Euler \
  flow that blows up vanish" upper unit "r₀"
  mono (by
    intro v w hv hvw
    refine AtEveryRadius.mono ?_ hv
    intro r₀ _ _ _ hr hq x hx
    exact hq x ((mul_le_mul_of_nonneg_right hvw hr.le).trans_lt hx))
  := Confined
register_constant ring.axis "the distance to the axis, in ring radii, below which the datum of a \
  forced Euler flow that blows up vanishes" lower unit "r₀"
  mono (by
    intro v w hv hwv
    refine AtEveryRadius.mono ?_ hv
    intro r₀ _ _ _ hr hq x hx
    exact hq x (hx.trans_le (mul_le_mul_of_nonneg_right hwv hr.le)))
  := AxisClear
register_constant ring.forceTube "the tube radius, in ring radii, of a torus around the ring \
  outside which the force of a forced Euler flow that blows up vanishes at every time" upper
  unit "r₀"
  mono (by
    intro v w hv hvw
    refine AtEveryRadius.mono ?_ hv
    intro r₀ _ _ _ hr hq t ht x hx
    exact hq t ht x ((mul_le_mul_of_nonneg_right hvw hr.le).trans_lt hx))
  := ForceConfined
register_constant ring.forceAxis "the distance to the axis, in ring radii, below which the force \
  of a forced Euler flow that blows up vanishes at every time" lower unit "r₀"
  mono (by
    intro v w hv hwv
    refine AtEveryRadius.mono ?_ hv
    intro r₀ _ _ _ hr hq t ht x hx
    exact hq t ht x (hx.trans_le (mul_le_mul_of_nonneg_right hwv hr.le)))
  := ForceAxisClear

/-- The geometry of the ring theorem at every radius: `Num.Cert.theorem01prime` gives at every
radius `r₀ > 0` a forced Euler flow that blows up whose datum vanishes where `cylR x < r₀ / 2`,
whose datum, angular momentum and vorticity vanish outside the torus of tube radius
`r₀ / 4 + r₀ / 10 ^ 7`, and whose force vanishes outside the torus of tube radius
`3 r₀ / 4 + r₀ / 10 ^ 7`. These are the clauses 1, 3 to 6, 8, 11, 13 and 14 of
`LocalizedRingBlowup`; the minorant of the vorticity is `A / (2 r₀)` of its staircase. -/
theorem geometry : AtEveryRadius fun r₀ T u f ↦ (∀ x, cylR x < r₀ / 2 → u 0 x = 0) ∧
    (∀ x, (r₀ / 4 + r₀ / 10 ^ 7) ^ 2 < (cylR x - r₀) ^ 2 + (x 2) ^ 2 →
      u 0 x = 0 ∧ ∀ t ∈ Ico 0 T, angMom (u t) x = 0 ∧ curl3 (u t) x = 0) ∧
    ∀ t ∈ Ico 0 T, ∀ x, (3 * r₀ / 4 + r₀ / 10 ^ 7) ^ 2 < (cylR x - r₀) ^ 2 + (x 2) ^ 2 →
      f t x = 0 := by
  intro r₀ hr
  obtain ⟨T, hT, S, u, f, p, h1, -, h3, h4, h5, h6, -, h8, -, -, h11, -, h13, h14, -⟩ :=
    Num.Cert.theorem01prime r₀ hr
  refine ⟨T, u, f, p, hT, h1, h3, h8, ⟨fun τ ↦ S.A (S.stage τ) / (2 * r₀),
    h14.atTop_div_const (by positivity), fun τ hτ ↦ ?_⟩, h4,
    fun x hx ↦ ⟨h5 x hx, fun t ht ↦ h6 t ht x hx⟩, h11⟩
  obtain ⟨x, -, hx⟩ := h13 τ hτ
  exact ⟨x, hx⟩

/-- The datum, the angular momentum and the vorticity of the ring theorem vanish farther than
`(1/4 + 1/10⁷) r₀` from the circle of radius `r₀` (clauses 5 and 6 of
`LocalizedRingBlowup`). -/
@[bounds ring.tube] theorem tube_le : Confined (1 / 4 + 1 / 10 ^ 7) := by
  refine geometry.mono ?_
  rintro r₀ _ _ _ hr ⟨-, h, -⟩ x hx
  have h0 : 0 ≤ (1 / 4 + 1 / 10 ^ 7 : ℝ) * r₀ := by positivity
  have h2 := (Real.lt_sqrt h0).1 hx
  exact h x (by rw [show r₀ / 4 + r₀ / 10 ^ 7 = (1 / 4 + 1 / 10 ^ 7) * r₀ by ring]; exact h2)

/-- The datum of the ring theorem vanishes closer than `r₀ / 2` to the axis (clause 4 of
`LocalizedRingBlowup`). -/
@[bounds ring.axis] theorem axis_half : AxisClear (1 / 2) := by
  refine geometry.mono ?_
  rintro r₀ _ _ _ _ ⟨h, -, -⟩ x hx
  exact h x (by linarith)

/-- The force of the ring theorem vanishes at every time farther than `(3/4 + 1/10⁷) r₀` from the
circle of radius `r₀` (clause 11 of `LocalizedRingBlowup`). -/
@[bounds ring.forceTube] theorem forceTube_le : ForceConfined (3 / 4 + 1 / 10 ^ 7) := by
  refine geometry.mono ?_
  rintro r₀ _ _ _ hr ⟨-, -, h⟩ t ht x hx
  have h0 : 0 ≤ (3 / 4 + 1 / 10 ^ 7 : ℝ) * r₀ := by positivity
  have h2 := (Real.lt_sqrt h0).1 hx
  exact h t ht x
    (by rw [show 3 * r₀ / 4 + r₀ / 10 ^ 7 = (3 / 4 + 1 / 10 ^ 7) * r₀ by ring]; exact h2)

/-- A point closer than `(1 - ρ) r₀` to the axis is farther than `ρ r₀` from the circle of radius
`r₀` in the plane `z = 0`. -/
theorem lt_ringDist {ρ r₀ : ℝ} {x : R3} (hx : cylR x < (1 - ρ) * r₀) :
    ρ * r₀ < √((cylR x - r₀) ^ 2 + (x 2) ^ 2) := by
  have h1 : ρ * r₀ < r₀ - cylR x := by linarith [show (1 - ρ) * r₀ = r₀ - ρ * r₀ by ring]
  have h2 : r₀ - cylR x ≤ √((cylR x - r₀) ^ 2) := by
    rw [Real.sqrt_sq_eq_abs, abs_sub_comm]
    exact le_abs_self _
  exact h1.trans_le (h2.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))

/-- **The axis from the torus.** If the datum vanishes farther than `ρ r₀` from the circle of
radius `r₀`, it vanishes closer than `(1 - ρ) r₀` to the axis (`lt_ringDist`). -/
@[derives ring.axis] theorem axis_of_tube (ρ : ℝ) (hρ : Confined ρ) : AxisClear (1 - ρ) := by
  refine AtEveryRadius.mono ?_ hρ
  intro r₀ _ _ _ _ h x hx
  exact (h x (lt_ringDist hx)).1

/-- **The axis of the force from its torus.** If the force vanishes farther than `ρ r₀` from the
circle of radius `r₀`, it vanishes closer than `(1 - ρ) r₀` to the axis (`lt_ringDist`). -/
@[derives ring.forceAxis] theorem forceAxis_of_forceTube (ρ : ℝ) (hρ : ForceConfined ρ) :
    ForceAxisClear (1 - ρ) := by
  refine AtEveryRadius.mono ?_ hρ
  intro r₀ _ _ _ _ h t ht x hx
  exact h t ht x (lt_ringDist hx)

/-! ## The radius of the ring design -/

register_constant ring.radius "the ring radius from which on the ring tower builds a ring design \
  for every velocity law with the interface KaxiFacts; smaller radii follow by scaling" upper
  mono (fun _ _ hv hvw r₀ hr ↦ hv r₀ (hvw.trans hr))
  := fun v ↦ ∀ r₀ : ℝ, v ≤ r₀ → ∀ K : (R2 → ℝ) → R2 → R2, Ring3D.KaxiFacts r₀ K →
    Nonempty (Ring3D.RingDesignOutput r₀ K)

/-- A ring design exists at every radius `r₀ ≥ 4`: `Ring.SolutionConstruction.ringDesignExists`
at the certified landing windows `Num.Cert.landingWindowsW_cert`. -/
@[bounds ring.radius] theorem radius_le : ring.radius.holds 4 :=
  Ring.SolutionConstruction.ringDesignExists Num.Cert.landingWindowsW_cert

/-! ## The frequency of the layers and the travel of the centre -/

/-- `Booked ρ`: every travel that the explicit ring thresholds book for the centre is at most
`ρ` ring radii. A travel `dtot ≥ 0` is booked at an exponent `0 < β ≤ 1/80`, a gauge constant `C`
and a frequency `N > 0` that pass the thresholds `AbsExplicitRing β C N K` of the ring constants
`K` when `dtot ≤ N^(-2+2β) (log N)^C`. This is the bound `TowerSpecRing.dtot` of the distance
travelled by the centre, read at the first layer (`dTot_le_of_booked`). -/
def Booked (ρ : ℝ) : Prop :=
  ∀ (β C N dtot : ℝ) (K : ThrConsts), 0 < β → β ≤ 1 / 80 → 0 < N → AbsExplicitRing β C N K →
    0 ≤ dtot → dtot ≤ N ^ (-2 + 2 * β) * gaugeP C N → dtot ≤ ρ * K.r₀

register_constant ring.logN "the natural logarithm of every frequency N > 0 that passes the \
  explicit ring thresholds at an exponent 0 < β ≤ 1/80" lower
  mono (fun _ _ hv hwv β C N K hβ hβ' hN h ↦ hwv.trans (hv β C N K hβ hβ' hN h))
  := fun v ↦ ∀ (β C N : ℝ) (K : ThrConsts), 0 < β → β ≤ 1 / 80 → 0 < N →
    AbsExplicitRing β C N K → v ≤ Real.log N
register_constant ring.logTravel "the natural logarithm of a bound, in ring radii, for every \
  travel of the centre of the layers that the explicit ring thresholds book" upper
  mono (by
    intro v w hv hvw β C N dtot K hβ hβ' hN h h0 hd
    exact (hv β C N dtot K hβ hβ' hN h h0 hd).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hvw) K.r₀_pos.le))
  := fun v ↦ Booked (Real.exp v)
register_condition ring.travel "the centre of the layers stays within 10^-7 r₀ of the middle of \
  the core, the budget of the support radius r₀/4 + r₀/10^7 of the ring design"
  := Booked (1 / 10 ^ 7)

/-- **The frequency floor.** Every frequency `N > 0` that passes the explicit ring thresholds at
an exponent `0 < β ≤ 1/80` has `log N ≥ 80 (32 log 80 + 80)`, about `17618`: the threshold
`AbsExplicitRing.abs14` says `32 log (1/β) + 80 ≤ β log N`, and `1/β ≥ 80`. -/
@[bounds ring.logN] theorem logN_ge : ring.logN.holds (80 * (32 * Real.log 80 + 80)) := by
  intro β _ N _ hβ hβ' _ h
  have h14 := h.abs14
  have hlog : Real.log 80 ≤ Real.log (1 / β) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hβ]; linarith)
  have hlog80 : 0 ≤ Real.log 80 := Real.log_nonneg (by norm_num)
  have hpos : 0 < β * Real.log N := by linarith
  have hL : 0 ≤ Real.log N := (pos_of_mul_pos_right hpos hβ.le).le
  have e1 : 32 * Real.log 80 + 80 ≤ β * Real.log N := by linarith
  have e2 : 80 * (β * Real.log N) ≤ Real.log N := by
    nlinarith [mul_nonneg (sub_nonneg.2 hβ') hL]
  linarith

/-- **The travel from the frequency floor.** If every frequency that passes the explicit ring
thresholds has `log N ≥ L`, every travel that they book is at most `e^(-L) r₀`: it is at most
`N^(-2+2β) P = N⁻¹ · N^(-1+2β) P ≤ N⁻¹ r₀` by the threshold `AbsExplicitRing.abs9_dtot`, and
`N⁻¹ ≤ e^(-L)`. -/
@[derives ring.logTravel] theorem logTravel_le (L : ℝ) (hL : ring.logN.holds L) :
    Booked (Real.exp (-L)) := by
  intro β C N dtot K hβ hβ' hN h _ hd
  have hsplit : N ^ (-2 + 2 * β) = N⁻¹ * N ^ (-1 + 2 * β) := by
    rw [show (-2 + 2 * β : ℝ) = -1 + (-1 + 2 * β) by ring, Real.rpow_add hN, Real.rpow_neg_one]
  have hinv : N⁻¹ ≤ Real.exp (-L) := by
    rw [← Real.exp_log hN, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (neg_le_neg (hL β C N K hβ hβ' hN h))
  calc dtot ≤ N⁻¹ * (N ^ (-1 + 2 * β) * gaugeP C N) := by rw [← mul_assoc, ← hsplit]; exact hd
    _ ≤ N⁻¹ * K.r₀ := mul_le_mul_of_nonneg_left h.abs9_dtot (inv_nonneg.2 hN.le)
    _ ≤ Real.exp (-L) * K.r₀ := mul_le_mul_of_nonneg_right hinv K.r₀_pos.le

/-- **The library's booking.** `Ring.Tower.dTot_booked` with `N₀ = 10⁵` books every travel below
`10⁻⁷ r₀` at a frequency `N ≥ 10¹⁰`, which `logN_ge` gives, as in
`SolutionConstruction.node_near_ring`. -/
@[bounds ring.logTravel] theorem logTravel_library :
    ring.logTravel.holds (Real.log (1 / 10 ^ 7)) := by
  intro β C N dtot K hβ hβ' hN h h0 hd
  rw [Real.exp_log (by norm_num)]
  have h6400 : (6400 : ℝ) ≤ Real.log N := by
    have := logN_ge β C N K hβ hβ' hN h
    have : 0 ≤ Real.log 80 := Real.log_nonneg (by norm_num)
    linarith
  have hexp : (6400 : ℝ) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp 6400 :=
    Real.pow_div_factorial_le_exp 6400 (by norm_num) 3
  have h6 : Nat.factorial 3 = 6 := rfl
  rw [h6] at hexp
  norm_num at hexp
  have hN10 : (1e5 : ℝ) ^ 2 ≤ N := by
    have hle : Real.exp 6400 ≤ N := by
      rw [← Real.exp_log hN]
      exact Real.exp_le_exp.2 h6400
    norm_num
    linarith
  have hb := Ring.Tower.dTot_booked dtot K.r₀ 1e5 N β (gaugeP C N) K.r₀_pos le_rfl hN10
    h.abs9_dtot ⟨h0, hd⟩
  have h7 := hb.1.trans hb.2
  rw [div_le_iff₀ K.r₀_pos] at h7
  calc dtot ≤ 1e-7 * K.r₀ := h7
    _ = 1 / 10 ^ 7 * K.r₀ := by norm_num

/-- **The travel budget closes.** A bound `e^x r₀` with `x ≤ log 10⁻⁷` for every booked travel
gives the budget `10⁻⁷ r₀` of the support radius `r₀ / 4 + r₀ / 10⁷` of the ring design
(`RingDesignOutput.R₀_le`, `SolutionConstruction.node_near_ring`). The margin is `log 10⁻⁷ - x`,
in natural-log units. -/
@[closes ring.travel] theorem travel_closes (x : ℝ) (hx : ring.logTravel.holds x)
    (h : x ≤ Real.log (1 / 10 ^ 7)) : Booked (1 / 10 ^ 7) := by
  have h1 : Real.exp x ≤ 1 / 10 ^ 7 := by
    rw [← Real.exp_log (show (0 : ℝ) < 1 / 10 ^ 7 by norm_num)]
    exact Real.exp_le_exp.2 h
  intro β C N dtot K hβ hβ' hN hA h0 hd
  exact (hx β C N dtot K hβ hβ' hN hA h0 hd).trans (mul_le_mul_of_nonneg_right h1 K.r₀_pos.le)

/-! ## The two numbers of the centre on the ring towers -/

section Towers

variable {g : Ring.RingGeom} {κc : ℝ} {Pr : BoussinesqBlowup.Layer.Profiles}
  {pde : Ring.Tower.PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2} {b : Ring.Tower.RingBaseParams g}

/-- **The frequency floor on the towers.** Every layer `j ≥ 1` of a ring tower with the ring
specification and a threshold `NStar` above the explicit ring thresholds of the ring constants
`Kc` has `log N_j ≥ v` for every value `v` of `ring.logN`. -/
theorem log_le_of_tower (NStar Cr Cg thr4 : ℝ → ℝ) (Kc : ThrConsts)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Ring.Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (T : Ring.Tower.TowerData g κc Pr)
    (hT : Ring.Tower.TowerSpecRing pde K NStar Cr Cg b T) {v : ℝ} (hv : ring.logN.holds v)
    (j : ℕ) (hj : 1 ≤ j) : v ≤ Real.log (T.pl.N j) := by
  obtain ⟨hβ, hβ', hN, -, -, -, hA⟩ :=
    Ring.SolutionConstruction.gamma_near_base_layer_aux NStar Cr Cg thr4 Kc hNring hCg T hT j hj
  exact hv _ _ _ _ hβ hβ' hN hA

/-- **The travel on the towers.** For a ring tower as in `log_le_of_tower` whose ring constants
`Kc` have its ring radius, every value `ρ` of `Booked` bounds the distance that the centre travels
before the blowup time by `ρ r₀`: `TowerSpecRing.dtot` books that distance at the first layer. -/
theorem dTot_le_of_booked (NStar Cr Cg thr4 : ℝ → ℝ) (Kc : ThrConsts) (hKc : Kc.r₀ = g.r₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Ring.Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (T : Ring.Tower.TowerData g κc Pr)
    (hT : Ring.Tower.TowerSpecRing pde K NStar Cr Cg b T) {ρ : ℝ} (hρ : Booked ρ) :
    ∀ τ ∈ Ico 0 T.pl.Tstar, T.dTot 0 τ ≤ ρ * g.r₀ := by
  intro τ hτ
  obtain ⟨n, hnI, -⟩ := Ring.SolutionConstruction.layerRes_frame_stage_aux NStar Cr Cg T hT τ hτ
  obtain ⟨hβ, hβ', hN, -, -, -, hA⟩ :=
    Ring.SolutionConstruction.gamma_near_base_layer_aux NStar Cr Cg thr4 Kc hNring hCg T hT 1
      le_rfl
  have h0 : 0 ≤ T.dTot 0 τ := intervalIntegral.integral_nonneg hτ.1 fun _ _ ↦ norm_nonneg _
  rw [← hKc]
  exact hρ _ _ _ _ Kc hβ hβ' hN hA h0 (hT.dtot n τ hnI)

end Towers

/-- **Neither predicate of the centre holds at every value.** For the ring constants with
`r₀ = R₀ = 1`, some frequency `N ≥ 2` passes the explicit ring thresholds at `β = 1/80` and the
gauge constant `1` (`Ring.Tower.nstarRing_spec`). So `log N + 1` is no value of `ring.logN`, and
the positive travel `N^(-2+2/80) log N` that it books makes `log` of that travel minus `1` no value
of `ring.logTravel`. -/
theorem logN_logTravel_proper : (∃ v, ¬ ring.logN.holds v) ∧ ∃ v, ¬ ring.logTravel.holds v := by
  let K : ThrConsts :=
    ⟨1, 1, 0, 0, 1, 2e-4, [], one_pos, one_pos, le_rfl, le_rfl, one_pos, by norm_num, rfl⟩
  obtain ⟨N, hN2, hA⟩ : ∃ N : ℝ, 2 ≤ N ∧ AbsExplicitRing (1 / 80) 1 N K :=
    ⟨max (Ring.Tower.NStarRing (fun _ ↦ 0) (fun _ ↦ 1) K (1 / 80)) 2, le_max_right _ _,
      (Ring.Tower.nstarRing_spec (fun _ ↦ 0) (fun _ ↦ 1) K (1 / 80) _ (by norm_num) le_rfl
        one_pos (le_max_left _ _)).2⟩
  have hN : 0 < N := by linarith
  have hP : 0 < gaugeP 1 N := by
    unfold gaugeP
    rw [Real.rpow_one]
    exact Real.log_pos (by linarith)
  have hd : 0 < N ^ (-2 + 2 * (1 / 80 : ℝ)) * gaugeP 1 N := mul_pos (Real.rpow_pos_of_pos hN _) hP
  refine ⟨⟨Real.log N + 1, fun h ↦ ?_⟩, ⟨Real.log (N ^ (-2 + 2 * (1 / 80 : ℝ)) * gaugeP 1 N) - 1,
    fun h ↦ ?_⟩⟩
  · have := h (1 / 80) 1 N K (by norm_num) le_rfl hN hA
    linarith
  · have h1 := h (1 / 80) 1 N _ K (by norm_num) le_rfl hN hA hd.le le_rfl
    have hK : K.r₀ = 1 := rfl
    rw [hK, mul_one, Real.exp_sub, Real.exp_log hd] at h1
    have h2 := div_lt_self hd (Real.one_lt_exp_iff.2 one_pos)
    linarith

propagate_constants

end EulerBlowup.Constants
