/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.CutInduction

/-!
# Joint principal balance of the two packets

The principal Jacobi balance for two packets with disjoint supports and separate angles. The Jacobi
expression is nonlinear in the triple consisting of the deformation tensor, the stress matrix and
the displacement, but at each label at most one packet changes the old data, so `op_union` is an
exact inclusion and exclusion formula. `pairedPrincipal` combines the two balances for single
packets: the old Jacobi expression and the global old load occur once, together with the averaged
load of each packet.

`localPair` adds the remedies of the two packets on the common deck and records the resulting
balance. `Coupling.repairOld` solves the old projected problem once, with a right side that includes
the averaged loads, lets both local corrections depend on that solution, and concludes that the
combined load is `Repairable`. No support condition is imposed on the old solution.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Balance

noncomputable section

open Endpoint Set

variable {P : Type} {T : ℝ}

/-- The data of the Jacobi operator on the label space `P` over the time interval `[0, T]`: a tensor
`(F, F_t, F_tt)`, a stress matrix `C` and a displacement triple `V`, in this order. -/
abbrev SceneData (P : Type) (T : ℝ) := Tensor P T × Mat P T × Body P T

/-- The values of `SceneData` at one label: the same arrays with entries that are continuous
functions on `[0, T]` instead of fields on the label space. -/
abbrev Point (T : ℝ) := Triple (Quad (Line T)) × Quad (Line T) × Triple (Duo (Line T))

/-- The values at the label `p` of all entries of the data `(J, C, V)`. -/
def atLabel (p : P) (z : SceneData P T) : Point T :=
  (on3 (on4 (fun f => f p)) z.1, on4 (fun f => f p) z.2.1, on3 (fun x => atVector x p) z.2.2)

/-- The Jacobi expression `linear J C V = Fᵀ (F V)_tt - Cᵀ F V` of the data `z = (J, C, V)`, with `J
= (F, F_t, F_tt)` and `(F V)_tt` expanded by the Leibniz rule. -/
def op (z : SceneData P T) := linear z.1 z.2.1 z.2.2

/-- The Jacobi expression evaluated on the data at one label. Since the operator contains only
products and sums of the entries, the value of `op z` at `p` is `alg (atLabel p z)`. -/
def alg (z : Point T) :=
  jac z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

/-- The data `a` agree with the data `z` at every label outside the set `S`, at all times and in all
entries. -/
def ChangesOnly (S : Set P) (z a : SceneData P T) :=
  ∀ p ∉ S, atLabel p a = atLabel p z

variable {A B : Set P} {z a b : SceneData P T}

/-- Two vector fields that have equal values at every label are equal. -/
lemma at_inj {x y : Vec P T} (h : ∀ p, atVector x p = atVector y p) : x = y :=
  Prod.ext (funext fun p => congrArg Prod.fst (h p)) (funext fun p => congrArg Prod.snd (h p))

set_option synthInstance.maxSize 2048 in
-- The search for addition on `SceneData`, a product of nested products of function spaces, exceeds
-- the default size.
/-- Inclusion and exclusion for the Jacobi expression. If the data `a` agree with `z` outside `A`,
the data `b` agree with `z` outside `B`, and `A` and `B` are disjoint, then `op (a + b - z) = op a +
op b - op z`. The expression is nonlinear in the data, but the identity is exact because at each
label at least one of `a` and `b` equals `z`. -/
lemma op_union (s : Disjoint A B) (ha : ChangesOnly A z a) (hb : ChangesOnly B z b) :
    op (a+b-z) = op a + op b - op z := by
  apply at_inj
  intro p
  change alg (atLabel p a + atLabel p b - atLabel p z) =
    alg (atLabel p a) + alg (atLabel p b) - alg (atLabel p z)
  by_cases i : p ∈ A
  · rw [hb p (fun j => Set.disjoint_left.mp s i j),add_sub_cancel_right,add_sub_cancel_right]
  · rw [ha p i,add_sub_cancel_left,add_sub_cancel_left]

set_option synthInstance.maxSize 2048 in
-- The search for addition on `SceneData`, a product of nested products of function spaces, exceeds
-- the default size.
/-- Combination of two balances with a common old expression. Let `A` and `B` be disjoint, let `a`
agree with `z` outside `A` and `b` agree with `z` outside `B`. If `op a - ξ = (op z - q) + u` and
`op b - η = (op z - r) + v`, then for every vector field `x` one has `op (a + b - z) - (x + ξ + η) =
(op z - (x + q + r)) + u + v`. The old expression `op z` and the additional load `x` occur once. -/
theorem combine (s : Disjoint A B) (ha : ChangesOnly A z a) (hb : ChangesOnly B z b)
    (x : Vec P T) {ξ η q r u v : Vec P T}
    (HA : op a - ξ = (op z - q) + u)
    (HB : op b - η = (op z - r) + v) :
    op (a+b-z) - (x+ξ+η) = (op z - (x+q+r)) + u + v := by
  rw [op_union s ha hb,sub_eq_iff_eq_add.mp HA,sub_eq_iff_eq_add.mp HB]
  abel

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Balance

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Balance

noncomputable section

open Endpoint Set

variable {P Q : Type} {T : ℝ}

/-- The composition of both components of a vector field on `P` with a map `l` from `Q` to `P`. -/
def liftV (l : Q → P) (x : Vec P T) : Vec Q T := (x.1 ∘ l,x.2 ∘ l)

/-- The composition of all entries of the data `(J, C, V)` on `P` with a map `l` from `Q` to `P`. -/
def liftScene (l : Q → P) (z : SceneData P T) : SceneData Q T :=
  (on3 (on4 (fun f => f ∘ l)) z.1,on4 (fun f => f ∘ l) z.2.1,on3 (liftV l) z.2.2)

/-- The projection `((p, x), y) ↦ p` that forgets both new angles. -/
def oldDrop (p : (P × ℝ) × ℝ) := p.1.1

/-- The projection `((p, x), y) ↦ (p, x)` that keeps the first new angle and forgets the second. -/
def firstDrop (p : (P × ℝ) × ℝ) := p.1

/-- The projection `((p, x), y) ↦ (p, y)` that keeps the second new angle and forgets the first. -/
def secondDrop (p : (P × ℝ) × ℝ) := (p.1.1,p.2)

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J : Tensor P T} {C : Mat P T}

/-- The data of the principal balance for one packet over the old coefficients `(J, C)`: a carrier
covector, the amplitudes that change the old coefficients, an oscillatory load on `P × ℝ`, and a
solution of the scalar equation for the transverse amplitude. The structure contains no support
condition; that is stated separately by `Branch.localOn`. -/
structure Branch (J : Tensor P T) (C : Mat P T) where
  /-- The carrier covector of the packet, a constant vector of the plane. -/
  n : Plane
  /-- The amplitude triple of the packet: a scalar field on the old labels with the slots of its
  first two time derivatives. -/
  c : Jet P T
  /-- The displacement amplitude triple, a triple of vector fields on the old labels. The new tensor
  adds to each slot of `J` the outer product of `z` times the slot of `Y` with `n`. -/
  Y : Body P T
  /-- The vector amplitude of the change of the stress matrix: the outer product of `z y` with `n`
  is added to `C`. -/
  y : Vec P T
  /-- The three coefficients of the scalar second order equation for the transverse amplitude. -/
  a : Jet P T
  /-- The scalar profile on `P × ℝ` that multiplies the amplitudes `Y` and `y`. -/
  z : Field (P × ℝ) T
  /-- The oscillatory load of the packet, a vector field on `P × ℝ`. Its angular mean need not
  vanish. -/
  ξ : Vec (P × ℝ) T
  /-- The transverse amplitude triple on `P × ℝ`, before the correction by the old displacement. -/
  i : Jet (P × ℝ) T
  /-- The algebraic relations `Split.Leading` between the old coefficients `(J, C)`, the covector
  `n`, the amplitudes `c`, `Y`, `y` and the scalar coefficients `a`. -/
  leading : Split.Leading J C n c Y y a
  /-- The carrier covector is nonzero. -/
  ne : n ≠ 0
  /-- The triple `i` solves the scalar equation with the lifted coefficients `a` and the right side
  `n^⊥ · ξ°`, where `ξ°` is the oscillatory part of `ξ`. Endpoint conditions are not part of this
  field. -/
  sideODE : ode (upJ a) i = Split.loadSide n ξ

namespace Branch

variable (l : Branch J C)

/-- The data of the principal problem on `P × ℝ` for the packet `l` and an old displacement triple
`V`: the deformation tensor of `J` with the added outer products of `z Y` with `n`, the stress
matrix of `C` with the added outer product of `z y` with `n`, and the lift of `V` plus the
transverse correction along `n^⊥ = (-n₂, n₁)`. -/
def scene (V : Body P T) : SceneData (P × ℝ) T :=
  (Split.star J l.Y l.n l.z, Split.stress C l.y l.n l.z,
    upB V + Split.line (perp (face l.n)) (Split.side l.n l.c l.z V l.i))

/-- The averaged load that the packet contributes to the old equation: the angular mean of `ξ` minus
`c` times the angular mean of `z (n^⊥ · ξ°)` times `n`, where `c` is the first slot of the amplitude
triple and `ξ°` is the oscillatory part of `ξ`. -/
def load := Split.old l.n l.c l.z 0 l.ξ

/-- The axial term of the balance for the displacement triple `V`: the scalar potential coefficient
`Split.potential` times the constant covector `n`. -/
def axial (V : Body P T) :=
  byScalar (Split.potential J C l.n l.c l.Y l.y l.z l.ξ V l.i) (face l.n)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The principal balance for one packet. For every old displacement triple `V`, the Jacobi
expression of `l.scene V` minus the load `l.ξ` equals the lift of the old expression `linear J C V -
l.load` plus the axial term `l.axial V`. -/
lemma principal (V : Body P T) :
    op (l.scene V) - l.ξ = upV (linear J C V - l.load) + l.axial V := by
  have e := l.leading.balance l.ne l.sideODE l.z V 0
  rw [show upV (0 : Vec P T) = 0 from rfl, zero_add] at e
  exact e

/-- At every label `p` outside `S`, and for every value of the new angle, the data `l.scene V` have
the same values as the old data `(J, C, V)` at `p`. -/
def localOn (S : Set P) (V : Body P T) :=
  ∀ p ∉ S, ∀ z, atLabel (p,z) (l.scene V) = atLabel p (J,C,V)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If the amplitude triples `c` and `Y` and the vector field `y` of a packet vanish outside `S`,
and its transverse amplitude `i` vanishes outside `S × ℝ`, then `l.localOn S V` holds for every
displacement triple `V`. No condition is imposed on `V` or on the profile `z`. -/
lemma supported {S : Set P} (V : Body P T)
    (hc : Three (Inside S) l.c) (hi : Three (Inside (tube S)) l.i)
    (hY : Three (Both (Inside S)) l.Y) (hy : Both (Inside S) l.y) : l.localOn S V := by
  intro p hp z
  have e : (p,z) ∉ tube S := fun i => hp i.1
  simp only [atLabel,atVector,scene,Split.star,Split.stress,flowHat,netHat,
    Split.line,Split.side,Split.offset,mark,veil,jetMul,upB,upV,upT,upM,upJ,
    on2,on3,on4,outer,byScalar,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Pi.add_apply,Pi.mul_apply,Pi.sub_apply,up,
    hc.a p hp,hc.b p hp,hc.c p hp,hi.a _ e,hi.b _ e,hi.c _ e,
    hY.a.x p hp,hY.a.y p hp,hY.b.x p hp,hY.b.y p hp,hY.c.x p hp,hY.c.y p hp,
    hy.x p hp,hy.y p hp,mul_zero,zero_mul,add_zero,sub_zero]

end Branch

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
set_option synthInstance.maxSize 2048 in
-- The search for addition on `SceneData`, a product of nested products of function spaces, exceeds
-- the default size.
/-- The joint principal balance of two packets on `(P × ℝ) × ℝ`. Let `A` and `B` be disjoint sets of
old labels, and let the scenes of the packets `a` and `b` agree with the old data `(J, C, V)`
outside `A` and `B`, respectively. Take the sum of the two lifted scenes minus the lifted old data.
Its Jacobi expression, minus the sum of the lifts of an arbitrary old load `x` and of the loads of
the two packets, equals the lift of `linear J C V - (x + a.load + b.load)` plus the lifted axial
terms of the two packets. There is no relation assumed between the two carriers, and no condition on
`x`. -/
theorem pairedPrincipal {A B : Set P} (s : Disjoint A B)
    (a b : Branch J C) (V : Body P T) (x : Vec P T)
    (ha : a.localOn A V) (hb : b.localOn B V) :
    op (liftScene firstDrop (a.scene V) + liftScene secondDrop (b.scene V)
      - liftScene oldDrop (J,C,V)) -
      (liftV oldDrop x + liftV firstDrop a.ξ + liftV secondDrop b.ξ) =
    liftV oldDrop (linear J C V - (x + a.load + b.load)) +
      liftV firstDrop (a.axial V) + liftV secondDrop (b.axial V) := by
  have d : Disjoint (tube (tube A)) (tube (tube B)) :=
    Set.disjoint_left.mpr (fun _ i j => Set.disjoint_left.mp s i.1.1 j.1.1)
  have u : ChangesOnly (tube (tube A)) (liftScene oldDrop (J,C,V))
      (liftScene firstDrop (a.scene V)) :=
    fun p i => ha p.1.1 (fun e => i ⟨⟨e,mem_univ _⟩,mem_univ _⟩) p.1.2
  have v : ChangesOnly (tube (tube B)) (liftScene oldDrop (J,C,V))
      (liftScene secondDrop (b.scene V)) :=
    fun p i => hb p.1.1 (fun e => i ⟨⟨e,mem_univ _⟩,mem_univ _⟩) p.2
  exact combine d u v (liftV oldDrop x)
    (ξ := liftV firstDrop a.ξ) (η := liftV secondDrop b.ξ)
    (q := liftV oldDrop a.load) (r := liftV oldDrop b.load)
    (u := liftV firstDrop (a.axial V)) (v := liftV secondDrop (b.axial V))
    (congrArg (liftV firstDrop) (a.principal V))
    (congrArg (liftV secondDrop) (b.principal V))

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Balance

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Balance

noncomputable section

open Endpoint Set Split

open scoped RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {T μ δ : ℝ} {ht : 0<T}
    {J : Tensor P T} {C : Mat P T} {V : Body P T} {x : Vec P T}
    {A B : Set P}
    {X Y U W : Body (P × ℝ) T} {u v : Vec (P × ℝ) T}

/-- The transverse displacement triple of a packet over the old displacement triple `V`: the
corrected scalar amplitude `Split.side`, which is `i` minus `z` times the Leibniz triple of `c (n ·
V)`, multiplied by `n^⊥`. -/
def Branch.shift (l : Branch J C) (V : Body P T) :=
  line (perp (face l.n)) (side l.n l.c l.z V l.i)

set_option synthInstance.maxSize 2048 in
-- The search for addition on `SceneData`, a product of nested products of function spaces, exceeds
-- the default size.
/-- The data of the joint principal problem on `(P × ℝ) × ℝ`: the scene of the first packet lifted
in the first angle, plus the scene of the second packet lifted in the second angle, minus the lifted
old data `(J, C, V)`. -/
def together (a b : Branch J C) (V : Body P T) :=
  liftScene firstDrop (a.scene V) + liftScene secondDrop (b.scene V)
      - liftScene oldDrop (J,C,V)

/-- The joint load on `(P × ℝ) × ℝ`: the lift of the old load `x` plus the load of the first packet
in the first angle plus the load of the second packet in the second angle. -/
def loadPair (a b : Branch J C) (x : Vec P T) :=
  liftV oldDrop x + liftV firstDrop a.ξ + liftV secondDrop b.ξ

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Balance

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Scales Endpoint CompactRepair CompactRepair.Paired Split

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] {C : Space D} {S R : Cover D}
    {L M : D.Erasure} {φ ψ : ℕ → Hom Plane ℝ}
    {p : Coupling ((D.push φ).push ψ)}
    {G : D.F4} {J : D.J4}

/-- Assume that members of the class `C` have rapidly small traces on the two covers, and that the
class of the coupling `p` is the paired class over `C`. If a sequence of displacement triples `V`
lies in the energy version of `C`, then its lift to the deck with two more angles, constant in both,
lies in the energy version of the class of `p`. -/
lemma Traced.curveUp (tr : Traced C S R L M)
    (a : Saturated S L) (b : Saturated R M)
    (e : p.next = paired C a b φ ψ)
    {V : D.J2} (v : Curve C true V) :
    Curve p.next true (fun i => upB (upB (V i))) := by
  rw [e]
  exact ⟨⟨tr.lift v.a.x,tr.lift v.a.y⟩,⟨tr.lift v.b.x,tr.lift v.b.y⟩,
    ⟨tr.lift v.c.x,tr.lift v.c.y⟩⟩

namespace Coupling

variable {x : ((D.push φ).push ψ).F2}

/-- Repair of a leading problem on a deck with two new angles by a single solve on the old deck.
Assume that members of the old class `C` have rapidly small traces on the two covers, that the class
of the coupling `p` is the paired class over `C`, that the mixed projected inverse with old
coefficients `(J, G)` preserves `C`, and that the vector load `u` lies in the energy version of `C`.
Assume further that for every solution `V` of the old projected problem with load `u` that lies in
the energy version of `C` there are corrections `X`, `Y`, `W`, `f`, `g`, with `X`, `W`, `g` in the
energy version of the class of `p`, which eventually form a `Remedy` and for which the leading
operator applied to the lift of `V` plus `Y`, minus `x`, equals the lift of the old residual plus
`f`. Then the load `x` is `Repairable` for `p`.

The corrections may depend on `V`, and no support condition is imposed on `V`. In the application
`u` is the old load together with the averaged loads of the two packets. -/
theorem repairOld (tr : Traced C S R L M)
    (a : Saturated S L) (b : Saturated R M)
    (e : p.next = paired C a b φ ψ)
    (q : MixedPreserves C J G) {u : D.F2} (t : Part C true u)
    (localSolve : ∀ V, MixedProjects D J G u V → Curve C true V →
      ∃ (X Y W : ((D.push φ).push ψ).J2) (f g : ((D.push φ).push ψ).F2),
        Curve p.next true X ∧ Curve p.next true W ∧ Part p.next true g ∧
        ∀ᶠ i in m.along, Remedy (((D.ι i).prod (φ i)).prod (ψ i))
          (liftAnchor (liftAnchor (D.π i))) (D.ht i) (p.μ i) (X i) (Y i) (W i) (f i) (g i) ∧
          linear (p.leading i) (p.stress i)
            ((show Body (((D.push φ).push ψ).P i) (((D.push φ).push ψ).T i) from upB (upB (V i))) +
            Y i) - x i =
            (show Vec (((D.push φ).push ψ).P i) (((D.push φ).push ψ).T i) from
        upV (upV (linear (J i) (G i) (V i) - u i))) + f i) :
    p.Repairable x := by
  obtain ⟨V,w,v⟩ := q.solve t
  obtain ⟨X,Y,W,f,g,r,h,j,l⟩ := localSolve V w v
  refine ⟨_,X,Y,W,f,g,fun i => upV (upV (linear (J i) (G i) (V i)-u i)),
    tr.curveUp a b e v,r,h,j,?_⟩
  filter_upwards [w,l] with i z d
  exact ⟨d.1,((AnchoredPath.of_solution z.1).up _).up _,(z.1.eq.up _).up _,d.2⟩

end Coupling

end

end BoussinesqWholePlane.Fiber.Phase
