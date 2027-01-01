/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Packets

/-!
# Transverse corrections on two carriers

The correction of the Jacobi equation on one new angle, and the combination of two such corrections.
`RaySide` holds the amplitude, displacement, net acceleration, scalar coefficients and angular slope
of one carrier, and `RaySide.Valid` lists the hypotheses made on them. The slope is assumed
continuous only on each angular fiber, so the estimates concern its products with localized fields.
`RaySide.Valid.packet` solves the scalar side equation with zero values at both ends of the time
interval and constructs from its solution a divergence-free correction, the slow remainder and the
potential part of the equation, together with the endpoint conditions.

`RaySide.repair` treats a load that is separated in the two angles. It makes a single projected
solve on the old deck, with the averaged loads of both carriers on the right side, and adds the two
corrections, whose supports are disjoint. `RaySide.principal` places the joint leading coefficients
in the class on both angles.
-/

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Scales Endpoint CompactRepair CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] {C : Space D} {S : Cover D}
    {L : D.Erasure} {n : ℕ → Plane} {δ d μ : ℕ → ℝ} {J : D.J4} {G : D.F4}

/-- The data of one carrier on the deck `D`: the covectors `n k ∈ ℝ²` and wavelength parameters `δ
k` define the new angle with phase `y ↦ (n k · y) / δ k` (`freq n δ`), and the fields give the
amplitude, displacement and slope of the wave on it. The leading coefficients of the Jacobi equation
on the new deck are `F + z Y ⊗ n` and `C + z y ⊗ n`. No relation between the fields is part of the
structure; these are collected in `RaySide.Valid`. -/
structure RaySide (D : Deck m) [D.Anchored] (n : ℕ → Plane) (δ : ℕ → ℝ) where
  /-- The scalar amplitude with the slots of its first two time derivatives, `(c, c', c'')`. -/
  c : D.J1
  /-- The displacement triple `Y`; under `Valid.point` it is the Leibniz product of `c` with `(F
  n^⊥, F' n^⊥, F'' n^⊥)`, where `n^⊥ = (-n₂, n₁)`. -/
  Y : D.J2
  /-- The vector `H₀` of the leading matrix `C + z H₀ ⊗ n`; for the actual carriers it is the net
  acceleration of the wave, its acceleration minus its buoyancy. -/
  y : D.F2
  /-- The coefficient triple `(a₀, a₁, a₂)` of the scalar side equation `a₀ i + a₁ i' + a₂ i'' =
  l`. -/
  a : D.J1
  /-- The angular slope, a scalar family on the deck with the new angle. It is allowed to be
  discontinuous in the old label. -/
  z : (D.push (Phase.freq n δ)).Fn

namespace RaySide

variable (p : RaySide D n δ)

/-- Hypotheses under which the Jacobi equation can be corrected on the carrier `p`. Here `C` is the
old class, `S` the cover that contains the support of the wave, `L` the erasure of inactive angles,
`J` and `G` the old coefficients `(F, F', F'')` and `C` of the Jacobi operator, `d` the
normalization of the slow derivative and `μ` the small ratio with `μ d = δ`. The slope `p.z` is not
assumed bounded or jointly continuous; bounds are assumed only for its products with `p.c`, `p.Y`
and `p.y`. For the constructed insertions all hypotheses are proved in
`Start.RegularOld.bandValid`. -/
structure Valid (C : Space D) (S : Cover D) (L : D.Erasure) (J : D.J4) (G : D.F4)
    (d μ : ℕ → ℝ) : Prop where
  /-- The cover `S` is saturated under `L`: eventually `L` has norm at most one, satisfies `L (L x)
  = L x`, preserves membership in the support in both directions, and maps periods to periods. -/
  sat : Saturated S L
  /-- Every scalar family localized for `S` and `L` belongs to the energy version of the old
  class. -/
  absorb : ∀ ⦃f⦄, Weighted S L f → InSpace C true f
  /-- For every member of the old class, in either version, the change under `L` is rapidly small
  near the support (`RapidTrace`). -/
  trace : ∀ ⦃η f⦄, InSpace C η f → RapidTrace S L f
  /-- The side equation with coefficients `p.a` satisfies the solvability hypothesis `Modes` for
  zero values at both ends of the time interval. -/
  mode : Modes S p.a
  /-- The changes under `L` of the three slots of `p.a` are rapidly small near the support, with
  common radii and constants. -/
  jet : JetTrace S L p.a
  /-- All entries of the old coefficient triple `J` belong to the multiplier version of the old
  class. -/
  frame : Flow C J
  /-- All entries of the old matrix coefficient `G` belong to the multiplier version of the old
  class. -/
  force : Coef C G
  /-- The norms of the covectors `n k` have rate at most zero. -/
  size : Cost m 0 (fun k => ‖n k‖)
  /-- The reciprocals `1 / (n k · n k)` have rate at most zero. -/
  inv : Cost m 0 (fun k => (pair (n k) (n k))⁻¹)
  /-- The slow embeddings `y ↦ (d k • ι k y, 0)` have operator norms of rate at most zero. -/
  slow : Cost m 0 (fun k => ‖Split.slow (D.ι k) (d k)‖)
  /-- The embeddings `δ k • (ι k, freq n δ k)` of the plane in the new label spaces have operator
  norms of rate at most zero. -/
  normal : Cost m 0 (fun k => ‖δ k • (D.push (Phase.freq n δ)).ι k‖)
  /-- The three slots of the amplitude `p.c` are local for `S`. -/
  coeff : LJ S p.c
  /-- All components of the displacement triple `p.Y` are local for `S`. -/
  motion : LB S p.Y
  /-- Both components of `p.y` are local for `S`. -/
  net : L2 S p.y
  /-- The products of the slope `p.z` with the lifted slots of `p.c` are localized on the deck with
  the new angle. -/
  zc : WJ (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ))
    (fun k => mark (p.z k) (upJ (p.c k)))
  /-- The products of the slope `p.z` with the lifted components of `p.Y` are localized on the deck
  with the new angle. -/
  zY : WB (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ))
    (fun k => veil (p.z k) (upB (p.Y k)))
  /-- The products of the slope `p.z` with the lifted components of `p.y` are localized on the deck
  with the new angle. -/
  zy : W2 (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ))
    (fun k => byScalar (p.z k) (upV (p.y k)))
  /-- Pointwise relations that hold for eventually every index `k`: the covector `n k` and the
  wavelength parameter `δ k` are nonzero; `μ k * d k = δ k`; the algebraic relations `Split.Leading`
  hold between `J`, `G`, `n`, `p.c`, `p.Y`, `p.y` and `p.a`; the slots of `p.c` are successive time
  derivatives; the slope `p.z` has zero time derivative; it is continuous in the new angle for each
  fixed label; its mean over one period of the angle is zero; and the projection `D.π k` maps the
  support `S.set k` into the open ball of radius 2 of the physical plane. -/
  point : ∀ᶠ k in m.along, n k ≠ 0 ∧ δ k ≠ 0 ∧ μ k * d k = δ k ∧
    Split.Leading (J k) (G k) (n k) (p.c k) (p.Y k) (p.y k) (p.a k) ∧
    Varies (D.ht k) (p.c k) ∧ Step (D.ht k) (p.z k) 0 ∧
    (∀ x, Continuous (fun t : ℝ => p.z k (x,t))) ∧ mean (p.z k) = 0 ∧
    ∀ x ∈ S.set k, ‖D.π k x‖ < 2

end RaySide

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase.RaySide

noncomputable section

open Filter Scales Endpoint CompactRepair CompactRepair.Paired CompactRepair.Paired.Balance

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] {S R : Cover D} {L M : D.Erasure}
    {n n' : ℕ → Plane} {δ : ℕ → ℝ}

/-- The principal operator on two new angles, built from the carriers `p` and `q` with the same
wavelength parameters `δ`. Its coefficients are the lifted old coefficients plus one rank-one term
for each carrier: `F + z_p Y_p ⊗ n + z_q Y_q ⊗ n'` in each of the three slots and `C + z_p y_p ⊗ n +
z_q y_q ⊗ n'`. In the definition each carrier contributes its own full coefficient and one copy of
the old coefficient is subtracted. The class on the new deck is `paired`, built from `C` and the two
saturated covers, and `δ`, `μ` are recorded as scales. -/
def coupled (p : RaySide D n δ) (q : RaySide D n' δ) (C : Space D)
    (a : Saturated S L) (b : Saturated R M) (J : D.J4) (G : D.F4) (μ : ℕ → ℝ) :
    Coupling ((D.push (Phase.freq n δ)).push (Phase.freq n' δ)) where
  next := paired C a b (Phase.freq n δ) (Phase.freq n' δ)
  leading k := upT (Split.star (J k) (p.Y k) (n k) (p.z k)) +
    on3 (on4 (fun f => f ∘ secondDrop)) (Split.star (J k) (q.Y k) (n' k) (q.z k)) -
    upT (upT (J k))
  stress k := upM (Split.stress (G k) (p.y k) (n k) (p.z k)) +
    on4 (fun f => f ∘ secondDrop) (Split.stress (G k) (q.y k) (n' k) (q.z k)) -
    upM (upM (G k))
  δ := δ
  μ := μ

end

end BoussinesqWholePlane.Fiber.Phase.RaySide

namespace BoussinesqWholePlane.Fiber.Split

noncomputable section

open Filter Endpoint

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {T : ℝ} {c : Jet P T} {V Y : Body P T} {y : Vec P T}
    {J : Tensor P T} {G : Mat P T} {n : Plane}
    {u v : Field (P × ℝ) T} {i : Jet (P × ℝ) T} {ξ : Vec (P × ℝ) T}

section

omit [NormedSpace ℝ P]

/-- The field `u` on `P × ℝ` is continuous in the angle for each fixed label `x`: every map `r ↦ u
(x, r)` is continuous, with values in the continuous functions of time. Continuity in the label is
not required. -/
def FiberContinuous (u : Field (P × ℝ) T) := ∀ x, Continuous (fun r : ℝ => u (x,r))

/-- The product of a field that is continuous on each angular fiber and a jointly continuous field
is continuous on each angular fiber. -/
lemma FiberContinuous.mul (h : FiberContinuous u) (a : Continuous v) : FiberContinuous (u*v) :=
  fun x => (h x).mul (a.comp (continuous_const.prodMk continuous_id))

omit [NormedAddCommGroup P] in
/-- If `u` is continuous on each angular fiber, then a factor `f` that does not depend on the angle
comes out of the angular mean: the mean of `f u` is `f` times the mean of `u`. -/
lemma FiberContinuous.mean_left (h : FiberContinuous u) (f : Field P T) :
    mean (up f * u) = f * mean u := by
  funext p
  let L := ContinuousLinearMap.mul ℝ (Line T) (f p)
  exact L.intervalIntegral_comp_comm (f:=fun s => u (p,s)) ((h p).intervalIntegrable _ _)

omit [NormedAddCommGroup P] in
/-- If `u` is continuous on each angular fiber, then a factor `f` that does not depend on the angle
comes out of the oscillatory part: the oscillatory part of `f u` is `f` times that of `u`. -/
lemma FiberContinuous.osc_left (h : FiberContinuous u) (f : Field P T) :
    osc (up f * u) = up f * osc u := by
  rw [osc,h.mean_left,osc,mul_sub]
  rfl

/-- Let `u` be continuous on each angular fiber with angular mean zero, let `f` be independent of
the angle, and let the product `u f` be jointly continuous. Then `u f` is `Flat`: continuous with
angular mean zero. -/
lemma FiberContinuous.flat (h : FiberContinuous u) (m : mean u = 0) (f : Field P T)
    (b : Continuous (u * up f)) : Flat (u * up f) := by
  refine ⟨b,?_⟩
  rw [mul_comm,h.mean_left,m,mul_zero]

/-- Let the slots of the scalar triple `i` be continuous with angular mean zero, let `u` be
continuous on each angular fiber with angular mean zero, and let the products of `u` with the three
slots of `c (n · V)` be continuous. Then the slots of the corrected amplitude `i - u c (n · V)`
(`Split.side`) are continuous with angular mean zero. -/
lemma FiberContinuous.side (a : Three Flat i) (h : FiberContinuous u) (m : mean u = 0)
    (b : Three Continuous (mark u (upJ (offset c (face n) V)))) :
    Three Flat (Split.side n c u V i) :=
  ⟨a.a.sub (h.flat m _ b.a),a.b.sub (h.flat m _ b.b),a.c.sub (h.flat m _ b.c)⟩

omit [NormedAddCommGroup P] in
/-- For every field `u` on `P × ℝ`, multiplying each slot of the lifted triple of `c (n · V)` by `u`
gives the Leibniz product of the triple `(u c, u c', u c'')` with the lifted triple `n · V`. No
condition is imposed on `u`. If `u` does not depend on time and `c'`, `c''` are the time derivatives
of `c`, then `(u c, u c', u c'')` is the triple of time derivatives of `u c`. This moves the angular
factor `u` onto the localized amplitude `c`. -/
lemma masked_offset (u : Field (P × ℝ) T) (c : Jet P T) (n : Plane) (V : Body P T) :
    mark u (upJ (offset c (face n) V)) =
      jetMul (mark u (upJ c)) (upJ (jdot (face n) V)) := by
  ext x t <;> simp only [mark,offset,jetMul,upJ,on3,Pi.mul_apply,Pi.add_apply,up] <;> ring

omit [NormedAddCommGroup P] in
/-- The product of `u` with `Y₀ · (F V)'' - y · (F V)` (`Split.spill`), where `Y₀` is the first slot
of `Y`, equals `(u Y₀) · (F V)'' - (u y) · (F V)`. This moves the angular factor `u` onto the
localized vectors `Y₀` and `y`. -/
lemma masked_spill (u : Field (P × ℝ) T) (J : Tensor P T) (Y : Body P T) (y : Vec P T)
    (V : Body P T) :
    u * up (spill J Y y V) =
      pair (byScalar u (upV Y.1)) (upV (actOn J V).2.2) -
      pair (byScalar u (upV y)) (upV (actOn J V).1) := by
  funext x
  simp only [up,spill,pair,byScalar,upV,on2,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  ring

end

/-- If both components of the vector field `ξ` on `P × ℝ` are smooth, then the transverse load `n^⊥
· ξ°`, where `ξ°` is the oscillatory part of `ξ` in the angle, is continuous with angular mean
zero. -/
lemma loadSide_flat (e : Good ξ) (n : Plane) : Flat (loadSide n ξ) :=
  (FlatV.osc e).pair (good_face n).perp

/-- Let `u` be continuous on each angular fiber, `ξ` smooth and `f` independent of the angle. Then
`f` times the angular mean of `u l`, where `l = n^⊥ · ξ°` is the transverse load, equals the angular
mean of `(u f) l`. -/
lemma FiberContinuous.mixMean (h : FiberContinuous u) (e : Good ξ) (n : Plane) (f : Field P T) :
    f * mean (mixing n u ξ) = mean ((u * up f) * loadSide n ξ) := by
  rw [mixing,←(h.mul (loadSide_flat e n).cont).mean_left,mul_comm u (up f), mul_assoc]

/-- Let `u` be continuous on each angular fiber, `ξ` smooth and `f` independent of the angle. Then
`f` times the oscillatory part of `u l`, where `l = n^⊥ · ξ°` is the transverse load, equals the
oscillatory part of `(u f) l`. -/
lemma FiberContinuous.mixOsc (h : FiberContinuous u) (e : Good ξ) (n : Plane) (f : Field P T) :
    up f * osc (mixing n u ξ) = osc ((u * up f) * loadSide n ξ) := by
  rw [mixing,←(h.mul (loadSide_flat e n).cont).osc_left,mul_comm u (up f), mul_assoc]

/-- The coefficient `Split.potential` of the pressure correction is continuous with angular mean
zero under these conditions: the slots of `i` are continuous with mean zero, the entries of `J`, `G`
and the components of `ξ` are smooth, `u` is continuous on each angular fiber with mean zero, and
the products of `u` with `Split.spill J Y y V` and with the first slot of `c` are continuous. -/
lemma FiberContinuous.potential (a : Three Flat i) (s : Three RegularMat J) (k : RegularMat G)
    (e : Good ξ) (n : Plane) (h : FiberContinuous u) (m : mean u = 0)
    (b : Continuous (u * up (spill J Y y V))) (d : Continuous (u * up c.1)) :
    Flat (Split.potential J G n c Y y u ξ V i) := by
  have t := (excess_flat a s k e n).pair (good_face n)
  have f : Reg (lit (P:=P) (T:=T) (pair n n)⁻¹) := contDiff_const
  rw [Split.potential,h.mixOsc e]
  exact ((t.mul f).add (h.flat m _ b)).add (Flat.osc (d.mul (loadSide_flat e n).cont))

end

end BoussinesqWholePlane.Fiber.Split

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Scales Endpoint CompactRepair CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] {C : Space D} {S : Cover D}
    {L : D.Erasure} {n : ℕ → Plane} {δ d μ : ℕ → ℝ} {J : D.J4} {G : D.F4}

section

variable (tr : ∀ ⦃η f⦄, InSpace C η f → RapidTrace S L f)
    {η : Bool} {x : D.F2} {f : D.Fn} {i : D.J1}

include tr

omit [D.Anchored] in
/-- If every member of the class `C` has a rapidly small change under `L` near `S`, then every
member of `C`, in either version, belongs to the multiplier class `TMul S L`. -/
lemma InSpace.multOn (q : InSpace C η f) : TMul S L f := by
  cases η
  · exact ⟨q.order,tr q⟩
  exact ⟨q.forget.order,tr q⟩

omit [D.Anchored] in
/-- If every member of the class `C` has a rapidly small change under `L` near `S`, then a vector
family with both components in `C`, in either version, has both components in the multiplier class
`TMul S L`. -/
lemma Part.multOn (q : Part C η x) : M2 S L x :=
  ⟨q.x.multOn tr,q.y.multOn tr⟩

omit [D.Anchored] in
/-- If every member of the class `C` has a rapidly small change under `L` near `S`, then a matrix
family with entries in the multiplier version of `C` has entries in the multiplier class `TMul S
L`. -/
lemma Coef.multOn (q : Coef C G) : M4 S L G :=
  ⟨q.x.multOn tr,q.y.multOn tr⟩

omit [D.Anchored] in
/-- If every member of the class `C` has a rapidly small change under `L` near `S`, then a family of
matrix triples with entries in the multiplier version of `C` has entries in the multiplier class
`TMul S L`. -/
lemma Flow.multOn (q : Flow C J) : MT S L J :=
  ⟨q.a.multOn tr,q.b.multOn tr,q.c.multOn tr⟩

omit [D.Anchored] in
/-- If every member of the class `C` has a rapidly small change under `L` near `S`, then a family of
scalar triples with slots in `C`, in either version, has slots in the multiplier class `TMul S
L`. -/
lemma Trio.multOn (q : Trio C η i) : MJ S L i :=
  ⟨q.a.multOn tr,q.b.multOn tr,q.c.multOn tr⟩

end

namespace RaySide

/-- The averaged load that the carrier `p` contributes to the old projected equation when the force
on the new deck is `ξ`: the angular mean of `ξ` minus `(c₀ · mean (z l)) n`, where `c₀` is the first
slot of `p.c`, `z` the slope and `l = n^⊥ · ξ°` the transverse load (`Split.old` with zero old
force). -/
def branchLoad (p : RaySide D n δ) (ξ : (D.push (Phase.freq n δ)).F2) : D.F2 :=
  fun k => Split.old (n k) (p.c k) (p.z k) 0 (ξ k)

/-- The transverse amplitude `i - z c (n · V)` as a scalar triple on the new deck (`Split.side`),
where `i` is the solution of the side equation, `V` the solution of the old projected equation and
`z`, `c` the slope and amplitude of `p`. -/
def shifted (p : RaySide D n δ) (V : D.J2) (i : (D.push (Phase.freq n δ)).J1) :
    (D.push (Phase.freq n δ)).J1 :=
  fun k => Split.side (n k) (p.c k) (p.z k) (V k) (i k)

/-- The scalar `Split.potential` attached to the carrier `p`, the force `ξ`, the old solution `V`
and the solution `i` of the side equation: the coefficient of `n` that remains in the Jacobi
equation after the transverse correction. Multiplied by `n` it is the field `RaySide.axial`, which
is a gradient up to `μ` times the slow term `RaySide.gradError`. -/
def pressure (p : RaySide D n δ) (J : D.J4) (G : D.F4) (ξ : (D.push (Phase.freq n δ)).F2)
    (V : D.J2) (i : (D.push (Phase.freq n δ)).J1) :
    (D.push (Phase.freq n δ)).Fn := fun k => Split.potential (J k) (G k) (n k) (p.c k) (p.Y k)
      (p.y k)
    (p.z k) (ξ k) (V k) (i k)

/-- The transverse load `n^⊥ · ξ°` for each index, where `ξ°` is the oscillatory part of `ξ` in the
new angle and `n^⊥ = (-n₂, n₁)`. -/
def loadSide (n : ℕ → Plane) {δ : ℕ → ℝ} (ξ : (D.push (Phase.freq n δ)).F2) :
    (D.push (Phase.freq n δ)).Fn := fun k => Split.loadSide (n k) (ξ k)

end RaySide

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Scales Endpoint CompactRepair CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] {C : Space D} {S : Cover D}
    {L : D.Erasure} {n : ℕ → Plane} {δ d μ : ℕ → ℝ} {J : D.J4} {G : D.F4}

namespace RaySide

namespace Valid

variable {p : RaySide D n δ} (h : p.Valid C S L J G d μ)
    {ξ : (D.push (Phase.freq n δ)).F2} {V : D.J2} {i : (D.push (Phase.freq n δ)).J1}

include h

/-- For a valid carrier, the constant covector fields `n k` have components in the multiplier class
on the deck with the new angle. -/
lemma axis : M2 (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) (fun k =>
    Fiber.face (n k)) := M2.face (S.push (Phase.freq n δ)) (keepActive L
    (Phase.freq n δ)) (n:=n) h.size

/-- For a valid carrier, the cover on the deck with the new angle is saturated under the erasure
that keeps this angle. -/
lemma satUp : Saturated (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) := h.sat.active
    (Phase.freq n δ)

/-- For a valid carrier, if both components of the force `ξ` on the new deck are localized, then so
is the transverse load `n^⊥ · ξ°`. -/
lemma load (l : W2 (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) ξ) : Weighted
    (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) (loadSide (D:=D) (δ:=δ) n ξ) :=
  l.osc.pair h.satUp h.axis.perp

/-- For a valid carrier and a force `ξ` with localized components, the product `z c₀ l` of the
slope, the lifted first slot of the amplitude and the transverse load `l = n^⊥ · ξ°` is
localized. -/
lemma mix (l : W2 (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) ξ) :
    Weighted (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) (fun k =>
      (show Field (D.P k × ℝ) (D.T k) from p.z k) * up (p.c k).1 * Split.loadSide (T:=D.T k)
      (n k) (ξ k)) :=
  h.zc.a.mul h.satUp (h.load l)

/-- For a valid carrier and a force `ξ` with localized components, both components of the averaged
load `p.branchLoad ξ` belong to the energy version of the old class. -/
lemma baseForce (l : W2 (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) ξ) : Part C true
    (p.branchLoad ξ) := by
  have b : Weighted S L (fun k =>
    (p.c k).1 * mean (Split.mixing (T:=D.T k) (n k) (p.z k) (ξ k))) := by
    apply (h.mix l).mean.congr
    filter_upwards [l.loc.reg,h.point] with k t v
    exact (Split.FiberContinuous.mixMean v.2.2.2.2.2.2.1 t (n k) (p.c k).1).symm
  have a : Part C true (fun k => meanV (ξ k)) := ⟨h.absorb l.mean.x,h.absorb l.mean.y⟩
  exact ((Part.zero C true).add a).sub ((Part.face C (n:=n) h.size).by' (h.absorb b))

/-- For a valid carrier and a force `ξ` with localized components there is a scalar triple `i` on
the new deck with localized slots such that, for eventually every index, its slots are continuous
with angular mean zero, they are successive time derivatives, `i` vanishes at both ends of the time
interval, and `a₀ i + a₁ i' + a₂ i'' = n^⊥ · ξ°`. -/
lemma solve (l : W2 (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) ξ) :
    ∃ i : (D.push (Phase.freq n δ)).J1, WJ (S.push (Phase.freq n δ))
      (keepActive L (Phase.freq n δ)) i ∧ ∀ᶠ k in m.along, Three Split.Flat (i k) ∧
      Ends (D.ht k) true (i k) ∧ ode (upJ (p.a k)) (i k) = Split.loadSide (n k) (ξ k) := by
  apply h.mode.solveWeighted h.sat h.jet (h.load l)
  filter_upwards [l.loc.reg] with k e
  exact Split.loadSide_flat e _

end Valid

end RaySide

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Scales Endpoint CompactRepair CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] {C : Space D} {S : Cover D}
    {L : D.Erasure} {n : ℕ → Plane} {δ d μ : ℕ → ℝ} {J : D.J4} {G : D.F4}

namespace RaySide

namespace Valid

variable {p : RaySide D n δ} (h : p.Valid C S L J G d μ)
    {ξ : (D.push (Phase.freq n δ)).F2} {V : D.J2} {i : (D.push (Phase.freq n δ)).J1}

include h

/-- For a valid carrier and a vector triple `V` in the energy version of the old class, the triple
of the products `z c (n · V)` has localized slots on the new deck. -/
lemma offset (l : Curve C true V) :
    WJ (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) (fun k =>
      mark (p.z k) (upJ (Split.offset (p.c k) (face (n k)) (V k)))) := by
  have w := ((l.jdot (Part.face C (n:=n) h.size)).multOn h.trace).up (Phase.freq n δ)
  apply (h.zc.mul h.satUp w).congr
  exact Eventually.of_forall fun k => (Split.masked_offset (p.z k) (p.c k) (n k) (V k)).symm

/-- For a valid carrier, a vector triple `V` in the energy version of the old class and a scalar
triple `i` with localized slots, the transverse amplitude `i - z c (n · V)` has localized slots. -/
lemma transverse (l : Curve C true V)
    (b : WJ (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) i) : WJ
    (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) (p.shifted V i) :=
  b.sub (h.offset l)

/-- For a valid carrier and a vector triple `V` in the energy version of the old class, the product
of the slope `z` with `Y₀ · (F V)'' - y · (F V)` is localized on the new deck. -/
lemma spill (l : Curve C true V) :
    Weighted (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) (fun k =>
      (show Field (D.P k × ℝ) (D.T k) from p.z k) * up
      (Split.spill (J k) (p.Y k) (p.y k) (V k))) := by
  have w := h.frame.act l
  have t := h.zY.a.dot h.satUp ((w.c.multOn h.trace).up (Phase.freq n δ))
  have s := h.zy.dot h.satUp ((w.a.multOn h.trace).up (Phase.freq n δ))
  apply (t.sub s).congr
  exact Eventually.of_forall fun k => (Split.masked_spill (p.z k) (J k) (p.Y k) (p.y k) (V k)).symm

/-- For a valid carrier, a vector triple `V` in the energy version of the old class, a force `ξ`
with localized components and a scalar triple `i` with localized slots, the scalar `p.pressure J G ξ
V i` is localized on the new deck. -/
lemma pressure (l : Curve C true V)
    (e : W2 (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) ξ)
    (b : WJ (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) i) :
    Weighted (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) (p.pressure J G ξ V i) := by
  have t := ((b.line h.satUp h.axis.perp).linear h.satUp
    ((h.frame.multOn h.trace).up (Phase.freq n δ))
      ((h.force.multOn h.trace).up (Phase.freq n δ))).sub e.osc
  have k := (t.pair h.satUp h.axis).times' h.satUp
    (TMul.lit (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) h.inv)
  have r : Weighted (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) (fun k =>
    up (p.c k).1 * osc (Split.mixing (T:=D.T k) (n k) (p.z k) (ξ k))) := by
    apply (h.mix e).osc.congr
    filter_upwards [e.loc.reg,h.point] with k t v
    exact (Split.FiberContinuous.mixOsc v.2.2.2.2.2.2.1 t (n k) (p.c k).1).symm
  exact (k.add (h.spill l)).add r

end Valid

end RaySide

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Scales Endpoint CompactRepair CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] {C : Space D} {S : Cover D}
    {L : D.Erasure} {n : ℕ → Plane} {δ d μ : ℕ → ℝ} {J : D.J4} {G : D.F4}

namespace RaySide

namespace Valid

variable {p : RaySide D n δ} (h : p.Valid C S L J G d μ)
    {ξ : (D.push (Phase.freq n δ)).F2} {V : D.J2} {i : (D.push (Phase.freq n δ)).J1}

include h

/-- For a valid carrier let `V` lie in the energy version of the old class, let `ξ` and `i` be
localized, and let the slots of `i` eventually be continuous with angular mean zero. Then, for
eventually every index, the three slots of the transverse amplitude and the scalar `p.pressure J G ξ
V i` have usable primitives in the new angle (`Split.Primitive`): they are continuous, periodic and
of angular mean zero, with a Gevrey bound, and their mean-zero primitives have an energy bound. -/
lemma primitives (l : Curve C true V)
    (e : W2 (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) ξ)
    (b : WJ (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) i)
    (g : ∀ᶠ k in m.along, Three Split.Flat (i k)) :
    ∀ᶠ k in m.along,
      Split.IntegrableJet (D.ι k) (Phase.freq n δ k) (p.shifted V i k) ∧
      Split.Primitive (D.ι k) (Phase.freq n δ k) (p.pressure J G ξ V i k) := by
  apply Eventually.and
  · apply (h.transverse l b).loc.primitive
    filter_upwards [g,h.point,(h.offset l).loc.reg] with k u v w
    exact Split.FiberContinuous.side (c:=p.c k) (V:=V k) (n:=n k)
      (u:=p.z k) u v.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.1
      ⟨w.a.continuous,w.b.continuous,w.c.continuous⟩
  apply (h.pressure l e b).loc.primitive
  filter_upwards [g,h.frame.reg,h.force.reg,e.loc.reg,h.zc.a.loc.reg,h.point,(h.spill l).loc.reg]
    with k a j f x t v y
  exact Split.FiberContinuous.potential (c:=p.c k) (V:=V k) (Y:=p.Y k) (y:=p.y k)
    (u:=p.z k) a j f x (n k) v.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.1
    y.continuous t.continuous

end Valid

end RaySide

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase.RaySide

noncomputable section

open Filter Scales Endpoint CompactRepair CompactRepair.Paired CompactRepair.Paired.Balance

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] {C : Space D} {S : Cover D}
    {L : D.Erasure} {n : ℕ → Plane} {δ d μ : ℕ → ℝ} {J : D.J4} {G : D.F4}
    {p : RaySide D n δ}

/-- The divergence-free correction `δ • ∇^⊥ (prim b)`, where `b = p.shifted V i` is the transverse
amplitude, `prim` the mean-zero primitive in the new angle and `∇^⊥` the rotated gradient along the
full embedding of the plane in the new deck. It is applied to each of the three time slots. -/
def fresh (p : RaySide D n δ) (V : D.J2) (i : (D.push (Phase.freq n δ)).J1) :
    (D.push (Phase.freq n δ)).J2 :=
  fun k => δ k • coil ((D.push (Phase.freq n δ)).ι k) (primJ (p.shifted V i k))

/-- The rotated gradient, along the slow embedding `y ↦ (d • ι y, 0)`, of the mean-zero angular
primitive of the transverse amplitude `p.shifted V i`. It is the remainder in `p.fresh V i = p.shift
V i + μ • p.residual d V i`, which `Valid.boundary` asserts. -/
def residual (p : RaySide D n δ) (d : ℕ → ℝ) (V : D.J2) (i : (D.push (Phase.freq n δ)).J1) :
    (D.push (Phase.freq n δ)).J2 :=
  fun k => coil (P:=D.P k × ℝ) (T:=D.T k) (Split.slow (D.ι k) (d k)) (primJ (p.shifted V i k))

/-- The gradient, along the slow embedding `y ↦ (d • ι y, 0)`, of the mean-zero angular primitive of
`p.pressure J G ξ V i`. By `Valid.boundary`, adding `μ` times this field to `p.axial J G ξ V i`
gives a field orthogonal to the divergence-free fields. -/
def gradError (p : RaySide D n δ) (d : ℕ → ℝ) (J : D.J4) (G : D.F4)
    (ξ : (D.push (Phase.freq n δ)).F2) (V : D.J2) (i : (D.push (Phase.freq n δ)).J1) :
      (D.push (Phase.freq n δ)).F2 :=
  fun k => grad (P:=D.P k × ℝ) (T:=D.T k) (Split.slow (D.ι k) (d k)) (prim (p.pressure J G ξ V i k))

/-- The leading part of the correction: the vector triple whose slots are those of the transverse
amplitude `p.shifted V i` times the constant vector `n^⊥ = (-n₂, n₁)`. -/
def shift (p : RaySide D n δ) (V : D.J2) (i : (D.push (Phase.freq n δ)).J1) :
    (D.push (Phase.freq n δ)).J2 :=
  fun k => Split.line (perp (face (n k))) (p.shifted V i k)

/-- The vector field `p.pressure J G ξ V i` times the constant covector `n`: the part of the
corrected equation that is parallel to `n`. -/
def axial (p : RaySide D n δ) (J : D.J4) (G : D.F4)
    (ξ : (D.push (Phase.freq n δ)).F2) (V : D.J2) (i : (D.push (Phase.freq n δ)).J1) :
      (D.push (Phase.freq n δ)).F2 :=
  fun k => byScalar (p.pressure J G ξ V i k) (face (n k))

namespace Valid

variable (h : p.Valid C S L J G d μ) {ξ : (D.push (Phase.freq n δ)).F2} {V : D.J2}
  {i : (D.push (Phase.freq n δ)).J1}

include h

/-- For a valid carrier, a vector triple `V` in the energy version of the old class and a scalar
triple `i` with localized slots, all components of the correction `p.fresh V i` are localized on the
new deck. -/
lemma fresh (l : Curve C true V)
    (b : WJ (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) i) : WB
    (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) (p.fresh V i) := by
  apply ((h.transverse l b).prim.coil h.satUp (I:=fun k =>
    δ k • (D.push (Phase.freq n δ)).ι k) h.normal).congr
  exact Eventually.of_forall fun k => Split.coil_scaled (δ k) ((D.push (Phase.freq n δ)).ι k)
    (primJ (p.shifted V i k))

/-- For a valid carrier, a vector triple `V` in the energy version of the old class and a scalar
triple `i` with localized slots, all components of the slow remainder `p.residual d V i` are
localized on the new deck. -/
lemma residual (l : Curve C true V)
    (b : WJ (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) i) : WB
    (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) (p.residual d V i) :=
  (h.transverse l b).prim.coil h.satUp (I:=Phase.activeSlow D (Phase.freq n δ) d)
    (Phase.activeSlow_bound (D:=D) (d:=d) (Phase.freq n δ) h.slow)

/-- For a valid carrier, a vector triple `V` in the energy version of the old class, a force `ξ`
with localized components and a scalar triple `i` with localized slots, both components of
`p.gradError d J G ξ V i` are localized on the new deck. -/
lemma gradError (l : Curve C true V)
    (e : W2 (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) ξ)
    (b : WJ (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) i) :
    W2 (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) (p.gradError d J G ξ V i) :=
  (h.pressure l e b).prim.grad h.satUp (I:=Phase.activeSlow D (Phase.freq n δ) d)
    (Phase.activeSlow_bound (D:=D) (d:=d) (Phase.freq n δ) h.slow)

/-- For a valid carrier let `V` lie in the energy version of the old class and solve the old
projected Jacobi problem with some force `x` and the cutoff endpoint condition (`MixedProjects`).
Let `ξ` and `i` be localized, and let `i` eventually have continuous slots of angular mean zero and
vanish at both ends of the time interval. Then, for eventually every index, the correction satisfies
`Remedy`: `p.fresh V i` is a divergence-free path that starts at zero and satisfies the cutoff
endpoint condition, it equals `p.shift V i + μ • p.residual d V i`, and `p.axial J G ξ V i + μ •
p.gradError d J G ξ V i` is orthogonal to the divergence-free fields. -/
lemma boundary {x : D.F2} (l : Curve C true V) (v : MixedProjects D J G x V)
    (e : W2 (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) ξ)
      (b : WJ (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) i)
    (g : ∀ᶠ k in m.along, Three Split.Flat (i k) ∧ Ends (D.ht k) true (i k)) :
    ∀ᶠ k in m.along,
      Remedy ((D.push (Phase.freq n δ)).ι k) ((D.push (Phase.freq n δ)).π k) (D.ht k) (μ k)
        (p.fresh V i k)
        (p.shift V i k) (p.residual d V i k) (p.axial J G ξ V i k)
        (p.gradError d J G ξ V i k) := by
  have a := h.primitives l e b (g.mono fun _ u => u.1)
  have r := (h.transverse l b).prim.b.loc.support
  filter_upwards [g,a,v,h.point,r,h.coeff.a.support] with k j t w q z y
  obtain ⟨_,del,rat,_,run,steady,_,_,mask⟩ := q
  have u := Split.anchored_ends w.1 w.2 y mask j.2 run steady (n k)
  exact Remedy.packet (n:=n k) (f:=p.pressure J G ξ V i k) (S:=S.set k)
    u del rat t.1 t.2 (D.anchor k) (S.closed k) z mask

/-- The correction on one carrier. Let the carrier be valid, let `V` lie in the energy version of
the old class and solve the old projected Jacobi problem with some force and the cutoff endpoint
condition, and let the force `ξ` on the new deck have localized components. Then there is a scalar
triple `i` for which the correction, its slow remainder and the slow gradient term are localized
and, for eventually every index, two statements hold. First, the data of the carrier form a
`Branch`: the relations `Split.Leading` hold, `n ≠ 0`, `i` solves the side equation with load `n^⊥ ·
ξ°`, and outside the support of the cover the new coefficients and the corrected solution agree with
the old ones. Second, the correction satisfies `Remedy`, as in `Valid.boundary`. -/
lemma packet {x : D.F2} (l : Curve C true V) (v : MixedProjects D J G x V)
    (e : W2 (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) ξ) :
    ∃ i : (D.push (Phase.freq n δ)).J1, WB (S.push (Phase.freq n δ))
      (keepActive L (Phase.freq n δ)) (p.fresh V i) ∧ WB (S.push (Phase.freq n δ))
      (keepActive L (Phase.freq n δ)) (p.residual d V i) ∧
      W2 (S.push (Phase.freq n δ)) (keepActive L (Phase.freq n δ)) (p.gradError d J G ξ V i) ∧
      ∀ᶠ k in m.along,
      (∃ j : Split.Leading (J k) (G k) (n k) (p.c k) (p.Y k) (p.y k) (p.a k),
       ∃ t : n k ≠ 0, ∃ w : ode (upJ (p.a k)) (i k) = Split.loadSide (n k) (ξ k),
       let a : Branch (J k) (G k) :=
         ⟨n k,p.c k,p.Y k,p.y k,p.a k,p.z k,ξ k,i k,j,t,w⟩
       a.localOn (S.set k) (V k)) ∧
      Remedy ((D.push (Phase.freq n δ)).ι k) ((D.push (Phase.freq n δ)).π k) (D.ht k) (μ k)
        (p.fresh V i k)
        (p.shift V i k) (p.residual d V i k) (p.axial J G ξ V i k)
        (p.gradError d J G ξ V i k) := by
  obtain ⟨i,b,g⟩ := h.solve e
  refine ⟨i,h.fresh l b,h.residual l b,h.gradError l e b,Eventually.and ?_
    (h.boundary l v e b (g.mono fun _ w => ⟨w.1,w.2.1⟩))⟩
  filter_upwards [g,h.point,h.coeff.inside,h.motion.inside,h.net.inside,b.loc.inside]
    with k u w c y z t
  let a : Branch (J k) (G k) :=
    ⟨n k,p.c k,p.Y k,p.y k,p.a k,p.z k,ξ k,i k,w.2.2.2.1,w.1,u.2.2⟩
  exact ⟨w.2.2.2.1,w.1,u.2.2,a.supported (V k) c t y z⟩

end Valid

end

end BoussinesqWholePlane.Fiber.Phase.RaySide

namespace BoussinesqWholePlane.Fiber.Phase.RaySide

noncomputable section

open Filter Scales Endpoint CompactRepair CompactRepair.Paired CompactRepair.Paired.Balance

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] {C : Space D} {S R : Cover D} {L M : D.Erasure}
    {n n' : ℕ → Plane} {δ d μ : ℕ → ℝ} {J : D.J4} {G : D.F4}
    {p : RaySide D n δ} {q : RaySide D n' δ}

/-- Solution of the Jacobi equation on two new angles for a separated load. Let `p` and `q` be valid
carriers over the same old coefficients `J`, `G`, with eventually disjoint supports, and let the old
projected inverse with the cutoff endpoint condition preserve the class `C` (`MixedPreserves`). Then
every vector load whose components have a separated representation `PairRep` in the energy mode is
`Repairable` for the operator `p.coupled q`. The proof solves one projected problem on the old deck,
whose force is the old part of the load plus the averaged loads of the two carriers, and adds the
corrections given by `Valid.packet` on each carrier. -/
theorem repair (a : p.Valid C S L J G d μ) (b : q.Valid C R M J G d μ)
    (disj : ∀ᶠ k in m.along, Disjoint (S.set k) (R.set k))
    (keep : MixedPreserves C J G) :
    ∀ ⦃x⦄, Two (PairRep C S R L M (Phase.freq n δ) (Phase.freq n' δ) true) x →
      (p.coupled q C a.sat b.sat J G μ).Repairable x := by
  intro x r
  obtain ⟨f,ξ,η,h,u,v,e⟩ := pairRep_force r
  have tr : Traced C S R L M := fun _ _ w => ⟨a.trace w,b.trace w⟩
  refine Coupling.repairOld (φ:=Phase.freq n δ) (ψ:=Phase.freq n' δ)
    (p:=p.coupled q C a.sat b.sat J G μ) tr a.sat b.sat rfl keep
    ((h.add (a.baseForce u)).add (b.baseForce v)) ?_
  intro V t l
  obtain ⟨i,c,y,g,h₁⟩ := a.packet l t u
  obtain ⟨j,c',y',g',h₂⟩ := b.packet l t v
  refine ⟨_,fun k => joinBody (p.shift V i k) (q.shift V j k),_,
    fun k => liftV (T:=D.T k) firstDrop (p.axial J G ξ V i k) + liftV (T:=D.T k) secondDrop
      (q.axial J G η V j k),
    _,c.pairLift c' C a.sat b.sat disj,y.pairLift y' C a.sat b.sat disj,
    g.pairLift g' C a.sat b.sat disj,?_⟩
  filter_upwards [h₁,h₂,disj] with k hp hq d
  obtain ⟨⟨p₁,p₂,p₃,p₄⟩,rp⟩ := hp
  obtain ⟨⟨q₁,q₂,q₃,q₄⟩,rq⟩ := hq
  let A : Branch (J k) (G k) :=
    ⟨n k,p.c k,p.Y k,p.y k,p.a k,p.z k,ξ k,i k,p₁,p₂,p₃⟩
  let B : Branch (J k) (G k) :=
    ⟨n' k,q.c k,q.Y k,q.y k,q.a k,q.z k,η k,j k,q₁,q₂,q₃⟩
  rw [e k]
  exact localPair (ι:=D.ι k) (π:=D.π k) (δ:=δ k) (V:=V k)
    A B d p₄ q₄ (f k) rp rq

end

end BoussinesqWholePlane.Fiber.Phase.RaySide

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Scales Endpoint CompactRepair CompactRepair.Paired CompactRepair.Paired.Balance

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] {C : Space D} {S R : Cover D} {L M : D.Erasure}
    {n n' : ℕ → Plane} {δ d μ : ℕ → ℝ} {J : D.J4} {G : D.F4}
    {p : RaySide D n δ} {q : RaySide D n' δ}

omit [D.Anchored] in
/-- The difference of two families of matrix triples with entries in the multiplier version of a
class `C` again has its entries in that version of `C`. -/
lemma Flow.sub {K : D.J4} (x : Flow C J) (y : Flow C K) : Flow C (J-K) :=
  ⟨x.a.sub y.a,x.b.sub y.b,x.c.sub y.c⟩

section

variable {φ ψ : ℕ → Hom Plane ℝ}
    {x : (D.push φ).F2} {y : (D.push ψ).F2}
    {X : (D.push φ).J2} {Y : (D.push ψ).J2}

omit [D.Anchored] in
/-- Let the vector family `x` be localized on the deck with the angle `φ`, for `S` and `L`, and let
`S` and `R` be saturated and eventually disjoint. Then the lift of `x` to the deck with both angles,
constant in the second one, has components in the multiplier version of the class `paired`. -/
lemma W2.onLeft (u : W2 (S.push φ) (keepActive L φ) x)
    (C : Space D) (a : Saturated S L) (b : Saturated R M)
    (s : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) (ψ : ℕ → Hom Plane ℝ) :
    Part (paired C a b φ ψ) false (fun i => liftV firstDrop (x i)) :=
  ⟨(u.x.pairedLeft C a b s ψ).forget,(u.y.pairedLeft C a b s ψ).forget⟩

omit [D.Anchored] in
/-- Let the vector family `y` be localized on the deck with the angle `ψ`, for `R` and `M`, and let
`S` and `R` be saturated and eventually disjoint. Then the lift of `y` to the deck with both angles,
constant in the first one, has components in the multiplier version of the class `paired`. -/
lemma W2.onRight (v : W2 (R.push ψ) (keepActive M ψ) y)
    (C : Space D) (a : Saturated S L) (b : Saturated R M)
    (s : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) (φ : ℕ → Hom Plane ℝ) :
    Part (paired C a b φ ψ) false (fun i => liftV secondDrop (y i)) :=
  ⟨(v.x.pairedRight C a b s φ).forget,(v.y.pairedRight C a b s φ).forget⟩

omit [D.Anchored] in
/-- Let every member of the old class `C` have rapidly small changes under `L` near `S` and under
`M` near `R` (`Traced`). Then the lift to both new angles of a matrix family with entries in the
multiplier version of `C` has entries in the multiplier version of the class `paired`. -/
lemma Coef.liftBoth (x : Coef C G) (tr : Traced C S R L M)
    (a : Saturated S L) (b : Saturated R M) (φ ψ : ℕ → Hom Plane ℝ) :
    Coef (paired C a b φ ψ) (fun i => upM (upM (G i))) :=
  ⟨⟨tr.lift x.x.x,tr.lift x.x.y⟩,⟨tr.lift x.y.x,tr.lift x.y.y⟩⟩

omit [D.Anchored] in
/-- Let every member of the old class `C` have rapidly small changes under `L` near `S` and under
`M` near `R` (`Traced`). Then the lift to both new angles of a family of matrix triples with entries
in the multiplier version of `C` has entries in the multiplier version of the class `paired`. -/
lemma Flow.liftBoth (x : Flow C J) (tr : Traced C S R L M)
    (a : Saturated S L) (b : Saturated R M) (φ ψ : ℕ → Hom Plane ℝ) :
    Flow (paired C a b φ ψ) (fun i => upT (upT (J i))) :=
  ⟨x.a.liftBoth tr a b φ ψ,x.b.liftBoth tr a b φ ψ,x.c.liftBoth tr a b φ ψ⟩

end

namespace RaySide

/-- If `p` and `q` are valid carriers over the same old class and coefficients and their supports
are eventually disjoint, then all entries of the leading triple and of the leading matrix of
`p.coupled q` belong to the multiplier version of the class on both new angles. -/
theorem principal (a : p.Valid C S L J G d μ) (b : q.Valid C R M J G d μ)
    (s : ∀ᶠ k in m.along, Disjoint (S.set k) (R.set k)) :
    let w := p.coupled q C a.sat b.sat J G μ
    Flow w.next w.leading ∧ Coef w.next w.stress := by
  intro w
  let φ := Phase.freq n δ
  let ψ := Phase.freq n' δ
  have t : Traced C S R L M := fun _ _ h => ⟨a.trace h,b.trace h⟩
  have j := a.frame.liftBoth t a.sat b.sat φ ψ
  have g := a.force.liftBoth t a.sat b.sat φ ψ
  have l := Part.face w.next (n:=n) a.size
  have r := Part.face w.next (n:=n') b.size
  have c := (a.zy.onLeft C a.sat b.sat s ψ).outer l
  have e := (b.zy.onRight C a.sat b.sat s φ).outer r
  have x : Flow w.next (fun i => Split.wave (face (n i))
      (on3 (liftV firstDrop) (veil (p.z i) (upB (p.Y i))))) :=
    ⟨(a.zY.a.onLeft C a.sat b.sat s ψ).outer l,(a.zY.b.onLeft C a.sat b.sat s ψ).outer l,
      (a.zY.c.onLeft C a.sat b.sat s ψ).outer l⟩
  have y : Flow w.next (fun i => Split.wave (face (n' i))
      (on3 (liftV secondDrop) (veil (q.z i) (upB (q.Y i))))) :=
    ⟨(b.zY.a.onRight C a.sat b.sat s φ).outer r,(b.zY.b.onRight C a.sat b.sat s φ).outer r,
      (b.zY.c.onRight C a.sat b.sat s φ).outer r⟩
  exact ⟨((j.add x).add (j.add y)).sub j,((g.add c).add (g.add e)).sub g⟩

end RaySide

end

end BoussinesqWholePlane.Fiber.Phase
