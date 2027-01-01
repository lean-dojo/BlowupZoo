/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.LabelComparison

/-!
# Freezing inactive angles on a local support

Let `L` be an idempotent linear map of norm at most one on the label space, with `L p ∈ S` exactly
when `p ∈ S` (`Freeze`). This module estimates `f - f ∘ L`. `Freeze.Trace` says that near every
point of `S` this difference agrees with one globally defined function that has a given Gevrey
bound. The property is stable under differences, products, label derivatives and linear changes of
the label, and `Trace.localize` turns it into a global bound when `f` vanishes outside the closed
set `S`.

For the scalar initial value and two-endpoint problems, `shiftBound` and `Freeze.resolve` bound the
change of the solution by the changes of the force and of the coefficients, in the weighted norm and
without the reciprocal of the smallest weight. `Slots.stableOffset` provides the projections used
for the translated supports of an insertion.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Set ContinuousLinearMap

open scoped ContDiff

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {T K A B D E M r : ℝ} {bc : Bool} {S : Set P} {ρ : Clock T}
  {f g : Field P T} {a d v : Jet P T} {U : P → Transverse.Datum T K bc}

/-- Weighted local bounds under a linear change of the label. Let `L : Q → P` be linear of norm at
most one with `q ∈ H` whenever `L q ∈ S`. If the field `f` on `P` vanishes outside `S` and has the
weighted bound `Fast S ρ r A f`, then `f ∘ L` satisfies `Fast H ρ r A`, with the same weight, radius
and constant. The main case is a projection that sets unused angles to zero. -/
lemma pullFast {H : Set Q} (L : Hom Q P) (k : ‖L‖ ≤ 1)
    (s : ∀ q, L q ∈ S → q ∈ H) (h : Fast S ρ r A f) :
    Fast H ρ r A (f ∘ L) := by
  refine ⟨fun q n => h.support _ (fun e => n (s q e)),?_⟩
  exact h.bound.restrict L h.rad (mul_le_of_le_one_right h.rad.le k)

/-- The composition of a jet `(v, v', v'')` of fields with a map `L` of the label space: `(v ∘ L, v'
∘ L, v'' ∘ L)`. -/
def project (L : P → P) (v : Jet P T) : Jet P T :=
  (v.1 ∘ L, v.2.1 ∘ L, v.2.2 ∘ L)

/-- If `L` is a linear map of the label space of norm at most one with `p ∈ S` whenever `L p ∈ S`,
then the weighted local bound `FastJet S ρ r A` of a jet `v` passes to `v ∘ L` with the same
constants. -/
lemma pullFastJet (L : Hom P P) (k : ‖L‖ ≤ 1)
    (s : ∀ p, L p ∈ S → p ∈ S) (h : FastJet S ρ r A v) :
    FastJet S ρ r A (project L v) :=
  ⟨pullFast L k s h.a, pullFast L k s h.b, pullFast L k s h.c⟩

/-- The jet `d` agrees on the set `S` with the change `a - a ∘ L` of the coefficient jet `a`, in
each of the three entries. Nothing is required of `d` outside `S`, so that `d` may be chosen with
global bounds even if `a - a ∘ L` has none. -/
def RepresentsDifference (S : Set P) (L : P → P) (a d : Jet P T) :=
  ∀ p ∈ S, d.1 p = a.1 p - a.1 (L p) ∧
    d.2.1 p = a.2.1 p - a.2.1 (L p) ∧ d.2.2 p = a.2.2 p - a.2.2 (L p)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The scalar equation for a projected solution. Suppose that `ode a v = f`, that `d` represents `a
- a ∘ L` on `S`, and that `v ∘ L` vanishes outside `S`. Then `ode a (v ∘ L) = f ∘ L + ode d (v ∘ L)`
at every label. Here `ode a v = a₀ v + a₁ v' + a₂ v''`. -/
lemma shiftEquation (L : P → P) (h : RepresentsDifference S L a d)
    (y : Three (Inside S) (project L v)) (e : ode a v = f) :
    ode a (project L v) = (f ∘ L) + ode d (project L v) := by
  rw [← e]
  funext p
  by_cases i : p ∈ S
  · obtain ⟨h₀,h₁,h₂⟩ := h p i
    simp only [ode, Pi.add_apply, Pi.mul_apply, Function.comp_apply, project, h₀,h₁,h₂]
    ring
  · have h₀ : v.1 (L p) = 0 := y.a p i
    have h₁ : v.2.1 (L p) = 0 := y.b p i
    have h₂ : v.2.2 (L p) = 0 := y.c p i
    simp [ode, project, h₀,h₁,h₂]

/-- An identity for the change of a scalar solution under `L`. Let `y = answer U f` be the solution
of the scalar problems with coefficients `a` and force `f`, under the hypotheses `ModeBound`, let
`d` represent `a - a ∘ L` on `S`, and let `y ∘ L` vanish outside `S`. Then `y - y ∘ L` is the
solution of the same problems with the force `(f - f ∘ L) - ode d (y ∘ L)`. It holds for both
boundary conditions: zero value and velocity at the initial time, or zero values at both ends. -/
lemma shiftAnswer (b : ModeBound S ρ r B M a U)
    (L : P → P) (h : RepresentsDifference S L a d)
    (y : Three (Inside S) (project L (answer U f))) :
    answer U f - project L (answer U f) =
      answer U ((f - f ∘ L) - ode d (project L (answer U f))) := by
  obtain ⟨w,e,_⟩ := answer_spec b.time b.data f
  have z : Ends b.time bc (project L (answer U f)) :=
    Ends.of_domain _ (fun p => w.domain (L p))
  have u := (answer_spec b.time b.data _).2.2 _ z (shiftEquation L h y e)
  rw [← sub_add_eq_sub_sub,answer_sub]
  exact congrArg (answer U f - ·) u

/-- If the three entries of `d` have Gevrey bounds of radius `r` and size `D` and the jet `v`
satisfies `FastJet S ρ r A`, then `ode d v = d₀ v + d₁ v' + d₂ v''` satisfies `Fast S ρ r (3 D
A)`. -/
lemma productFast (hd : Three (Bound r D) d) (hy : FastJet S ρ r A v) :
    Fast S ρ r (3*D*A) (ode d v) := by
  exact (((hy.a.mul' hd.a).add (hy.b.mul' hd.b)).add (hy.c.mul' hd.c)).mono (by
    exact le_of_eq (by ring))

/-- Change of a scalar solution under a projection of the label. Let `ModeBound S ρ r B M a U` hold,
let `L` be linear of norm at most one with `p ∈ S` whenever `L p ∈ S`, and let `d` represent `a - a
∘ L` on `S` with Gevrey bounds of size `D` and radius `r`. If the force satisfies `Fast S ρ r A f`
and its change satisfies `Fast S ρ r E (f - f ∘ L)`, then the solution jet `y = answer U f`
satisfies `FastJet S ρ r (C (E + 3 D C A)) (y - y ∘ L)` with `C = modeCost T K M`.

The bound is linear in the changes `E` of the force and `D` of the coefficients, and it does not
involve the reciprocal of the smallest value of the weight. -/
theorem shiftBound (b : ModeBound S ρ r B M a U) (L : Hom P P)
    (k : ‖L‖ ≤ 1) (s : ∀ p, L p ∈ S → p ∈ S)
    (h : RepresentsDifference S L a d) (hd : Three (Bound r D) d)
    (hf : Fast S ρ r A f) (he : Fast S ρ r E (f - f ∘ L)) :
    FastJet S ρ r (modeCost T K M * (E + 3*D*(modeCost T K M*A)))
      (answer U f - project L (answer U f)) := by
  have w := pullFastJet L k s (b.solve hf)
  have y : Three (Inside S) (project L (answer U f)) :=
    ⟨w.a.support,w.b.support,w.c.support⟩
  rw [shiftAnswer b L h y]
  exact b.solve (he.sub (productFast hd w))

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Set ContinuousLinearMap

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T r s A B D E : ℝ} {S : Set P} {ρ : Clock T}
  {f g h : Field P T} {L : Hom P P} {ι : Hom Plane P}

/-- The linear map `L` of the label space is a projection compatible with the set `S`: it has norm
at most one, it is idempotent, and `L p ∈ S` holds exactly when `p ∈ S`. In the applications `L`
sets inactive angles to zero and `S` is the support of a wave. -/
structure Freeze (S : Set P) (L : Hom P P) : Prop where
  /-- The operator norm of `L` is at most one. -/
  small : ‖L‖ ≤ 1
  /-- The map `L` is idempotent. -/
  twice : ∀ p, L (L p) = L p
  /-- A label belongs to `S` exactly when its image under `L` does. -/
  sat : ∀ p, L p ∈ S ↔ p ∈ S

namespace Freeze

variable (u : Freeze S L)

include u

/-- Replacing a local field by its frozen version. Let `L` be a projection compatible with `S`, let
`S` satisfy the tiling bound `Tile ι S B`, and let `Fast S ρ r A f` and `Bound s D (f - f ∘ L)`
hold. Then `f ∘ L` satisfies `Fast S ρ r A` and is invariant under `L`, and `f - f ∘ L` has the
energy bound `B D` and the multiplier bound `D` at the radius `s`. -/
lemma error (w : Tile ι S B) (b : Fast S ρ r A f) (d : Bound s D (f - f ∘ L)) :
    Fast S ρ r A (f ∘ L) ∧ (f ∘ L) ∘ L = f ∘ L ∧
    Energy ι s (B*D) (f - f ∘ L) ∧ Mult ι s D (f - f ∘ L) := by
  have j : Inside S (f - f ∘ L) := by
    intro p n
    rw [Pi.sub_apply,Function.comp_apply,b.support _ n,b.support _ (mt (u.sat p).mp n),sub_zero]
  exact ⟨pullFast L u.small (fun p => (u.sat p).mp) b,funext fun p => congrArg f (u.twice p),
    j.energy w d,j.mult w d⟩

/-- The extension of `L` to the label space with one more angle which keeps this angle: `(p, z) ↦ (L
p, z)`. -/
def withAngle (L : Hom P P) := L.prodMap (ContinuousLinearMap.id ℝ ℝ)

/-- If `L` is a projection compatible with `S`, then `(p, z) ↦ (L p, z)` is a projection compatible
with the cylinder `S × ℝ`. -/
lemma active : Freeze (tube S) (withAngle L) := by
  refine ⟨?_,fun p => Prod.ext (u.twice _) rfl,fun p => ?_⟩
  · apply opNorm_le_bound _ zero_le_one
    intro p
    have a := L.le_of_opNorm_le u.small p.1
    rw [one_mul] at a ⊢
    exact max_le_max a le_rfl
  exact and_congr (u.sat _) Iff.rfl

end Freeze

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Freeze

noncomputable section

open Filter Topology Endpoint Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Hom Plane P} {π : Hom P Plane} {Γ S W : Set P}
  {T T' A B D E K r s : ℝ} {ρ ν : Clock T} {L : Hom P P}
  {f g h : Field P T}

/-- Local bound for the change of `f` under `L`: there is a globally defined field `h` with the
Gevrey bound `Bound r E h` such that near every point of `S` the fields `f - f ∘ L` and `h`
coincide. The field `f` itself need not be bounded or supported in `S`. -/
def Trace (S : Set P) (L : Hom P P) (r E : ℝ) (f : Field P T) :=
  ∃ h, Bound r E h ∧ ∀ p ∈ S, f - f ∘ L =ᶠ[𝓝 p] h

/-- A global Gevrey bound `Bound r E (f - f ∘ L)` gives `Trace S L r E f` for every set `S`. -/
lemma Trace.of_bound (S : Set P) (e : Bound r E (f - f ∘ L)) :
    Trace S L r E f := ⟨_,e,fun _ _ => EventuallyEq.rfl⟩

/-- If `f` and `g` satisfy `Trace S L r` with constants `E` and `D`, then `f - g` satisfies it with
the constant `E + D`. -/
lemma Trace.sub (a : Trace S L r E f) (b : Trace S L r D g) :
    Trace S L r (E+D) (f-g) := by
  obtain ⟨x,u,v⟩ := a
  obtain ⟨y,j,k⟩ := b
  refine ⟨_,u.sub j,?_⟩
  intro p i
  have e : f-g - (f-g) ∘ L = (f - f ∘ L) - (g - g ∘ L) := by
    funext q
    simp only [Pi.sub_apply,Function.comp_apply]
    abel
  rw [e]
  exact (v p i).sub (k p i)

/-- Products: let `‖L‖ ≤ 1`, let `f` and `g` have global Gevrey bounds of radius `r` and sizes `A`
and `B`, and let them satisfy `Trace S L r` with constants `E` and `D`. Then `f g` satisfies `Trace
S L r (E B + A D)`. -/
lemma Trace.mul (k : ‖L‖ ≤ 1) (a : Trace S L r E f) (b : Trace S L r D g)
    (j : Bound r A f) (u : Bound r B g) :
    Trace S L r (E*B + A*D) (f*g) := by
  obtain ⟨x,v,w⟩ := a
  obtain ⟨y,d,l⟩ := b
  refine ⟨_,(v.mul u).add ((j.restrict L j.rad (mul_le_of_le_one_right j.rad.le k)).mul d),?_⟩
  intro p i
  filter_upwards [w p i,l p i] with q c e
  rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply,←c,←e]
  simp only [Pi.sub_apply,Function.comp_apply,Pi.mul_apply]
  ring

/-- Derivatives in the label: let `L` be idempotent of norm at most one and map `S` into itself, let
`f` be smooth with `Trace S L r E f`, and let `0 < s < r`. Then for every vector `v` of the label
space the directional derivative of `f` along `v` satisfies `Trace S L s` with the constant `2 ‖v‖ ·
tax r s · E`, where `tax r s = 4 r/(r-s)²`. The factor two accounts for one term at the label `p`
and one at `L p`. -/
lemma Trace.derivative (k : ‖L‖ ≤ 1) (z : ∀ p, L (L p) = L p)
    (o : ∀ p ∈ S, L p ∈ S) (a : Reg f) (e : Trace S L r E f)
    (v : P) (i : 0<s) (j : s<r) :
    Trace S L s (2*(‖v‖*(tax r s*E))) (column v f) := by
  obtain ⟨h,m,n⟩ := e
  have d := m.col v i j le_rfl
  rw [two_mul]
  refine ⟨_,d.sub (d.restrict L i (mul_le_of_le_one_right i.le k)),?_⟩
  intro p u
  have y (p : P) (u : p ∈ S) : column v (f - f ∘ L) =ᶠ[𝓝 p] column v h := by
    filter_upwards [(n p u).eventuallyEq_nhds] with q c
    exact congrArg (fun F : Hom P (Line T) => F v) c.fderiv_eq
  have eq : column v (f - f ∘ L) - column v (f - f ∘ L) ∘ L =
      column v f - column v f ∘ L := by
    rw [col_sub v a (a.comp L.contDiff),column_pull a]
    funext q
    simp only [Pi.sub_apply,Function.comp_apply,z,sub_sub_sub_cancel_right]
  rw [←eq]
  exact (y p u).sub ((y (L p) (o p u)).comp_tendsto (L.continuous.tendsto p))

/-- For a field with support in `S` the local bound is global: if `Trace S L r E f` holds, `f`
vanishes outside the closed set `S`, and `p ∈ S` whenever `L p ∈ S`, then `f - f ∘ L` satisfies
`Bound r E` on the whole label space. -/
lemma Trace.localize (e : Trace S L r E f) (h : Inside S f)
    (s : IsClosed S) (o : ∀ p, L p ∈ S → p ∈ S) :
    Bound r E (f - f ∘ L) := by
  obtain ⟨g,j,k⟩ := e
  have m : Inside S (f - f ∘ L) := by
    intro p i
    simp only [Pi.sub_apply,Function.comp_apply,h p i,h _ (fun z => i (o p z)),sub_zero]
  rw [←one_mul E]
  apply j.local_map
  intro p
  by_cases i : p ∈ S
  · exact ⟨ContinuousLinearMap.id ℝ _,ContinuousLinearMap.norm_id_le,k p i⟩
  exact ⟨0,by simp,m.near s i⟩

/-- Change of the label space: let `R : Q → P` be linear of norm at most one, mapping `U` into `S`,
and let `R ∘ M = L ∘ R` for a linear map `M` of `Q`. If `Trace S L r E f` holds, then `f ∘ R`
satisfies `Trace U M r E`. -/
lemma Trace.lift {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {U : Set Q} (e : Trace S L r E f) (R : Hom Q P) (M : Hom Q Q)
    (i : ‖R‖ ≤ 1) (h : MapsTo R U S) (k : ∀ p, R (M p) = L (R p)) :
    Trace U M r E (f ∘ R) := by
  obtain ⟨g,j,v⟩ := e
  refine ⟨_,j.restrict R j.rad (mul_le_of_le_one_right j.rad.le i),?_⟩
  intro p u
  have w := (v _ (h u)).comp_tendsto (R.continuous.tendsto p)
  filter_upwards [w] with q eq
  simpa only [Pi.sub_apply,Function.comp_apply,k] using eq

/-- If `f` vanishes outside a closed set `W` disjoint from `S`, and `L` maps `S` into itself, then
`f` satisfies `Trace S L r 0` for every `r > 0`: near the points of `S` both `f` and `f ∘ L`
vanish. -/
lemma Trace.off (i : 0 < r) (h : Inside W f) (k : IsClosed W)
    (s : Disjoint S W) (m : MapsTo L S S) : Trace S L r 0 f := by
  refine ⟨0,(Bound.const i (0 : Line T)).mono norm_zero.le,?_⟩
  intro p hp
  have a := h.near k (Set.disjoint_left.mp s hp)
  have b := (h.near k (Set.disjoint_left.mp s (m hp))).comp_tendsto (L.continuous.tendsto p)
  filter_upwards [a,b] with q u v
  rw [Pi.sub_apply,u,v]
  exact sub_self _

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Freeze

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Slots

noncomputable section

open Endpoint Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Hom Plane P} {π : Hom P Plane} {Γ S : Set P}
  {T A B E K r s : ℝ} {ρ ν : Clock T} {f : Field P T}
  (a : Slots ι Γ π) {d k : ℕ}

/-- Let `d ≤ k` and let `t` be a label. The map `erase d` is a projection compatible with the
translated set `{p | p + t ∈ disk r k}`: this set is unchanged when the last `d` mirror angles are
set to zero, for every translation `t`. -/
lemma stableOffset (t : P) (j : d ≤ k) (r : ℝ) :
    Freeze {p | p + t ∈ a.disk r k} (a.erase d) := by
  refine ⟨a.norm _,a.nested le_rfl,?_⟩
  intro p
  change (a.erase k (a.erase d p+t) ∈ patchSet Γ r) ↔ a.erase k (p+t) ∈ patchSet Γ r
  rw [map_add,a.nested j,← map_add]

/-- Let `d ≤ k`. If a field `f` is invariant under `erase k`, then for every label `t` the
translated field `p ↦ f (p + t)` is invariant under `erase d`. -/
lemma frozenOffset (t : P) (j : d ≤ k) (h : ∀ p, f (a.erase k p) = f p) :
    offset t f ∘ a.erase d = offset t f := by
  funext p
  simp only [Function.comp_apply,offset]
  rw [←h (a.erase d p+t),←h (p+t),map_add,a.nested j,map_add]

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Slots

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Freeze

noncomputable section

open Endpoint Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {S : Set P} {L : Hom P P}
  {T A B E K D M r : ℝ} {ρ : Clock T} {f : Field P T}
  {a : Jet P T} {bc : Bool} {U : P → Transverse.Datum T K bc}

/-- The estimate of `shiftBound` with local hypotheses on the coefficients. Let `L` be a projection
compatible with `S`, let `ModeBound S ρ r B M a U` hold, and let each of the three coefficient
fields satisfy `Trace S L r D`. If the force satisfies `Fast S ρ r A f` and `Fast S ρ r E (f - f ∘
L)`, then the solution jet `y = answer U f` satisfies `FastJet S ρ r (C (E + 3 D C A)) (y - y ∘ L)`
with `C = modeCost T K M`. -/
lemma resolve (v : Freeze S L) (c : ModeBound S ρ r B M a U)
    (d : Three (Trace S L r D) a)
    (h : Fast S ρ r A f) (j : Fast S ρ r E (f - f ∘ L)) :
    FastJet S ρ r (modeCost T K M * (E + 3*D*(modeCost T K M*A)))
      (answer U f - project L (answer U f)) := by
  obtain ⟨x,hx,ix⟩ := d.a
  obtain ⟨y,hy,iy⟩ := d.b
  obtain ⟨z,hz,iz⟩ := d.c
  refine shiftBound (d:=(x,y,z)) c L v.small (fun p => (v.sat p).mp) ?_ ⟨hx,hy,hz⟩ h j
  intro p i
  exact ⟨(ix p i).eq_of_nhds.symm,(iy p i).eq_of_nhds.symm,(iz p i).eq_of_nhds.symm⟩

open Transverse.Positive

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Freeze
