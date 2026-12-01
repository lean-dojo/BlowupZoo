/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.A
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6U
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6V
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Small
public import NavierStokes.Nonuniqueness.Ball.EvenEigenvectorData
public import CAS.Numerics.PackedLinearAlgebra
public import CAS.Numerics.PackedSlots
public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public meta import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.A
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6U
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6V
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Small
public meta import NavierStokes.Nonuniqueness.Ball.EvenEigenvectorData
public meta import CAS.Numerics.PackedLinearAlgebra
public meta import CAS.Numerics.PackedSlots
public meta import CAS.Numerics.CompactRows
public meta import CAS.Numerics.Binary64

/-!
# The data of the even ε₃ certificate

The dense check of the even ε₃ certificate needs a factor, a diagonal and two Gram matrices of the
coefficient columns `C` and the product columns `V`, and they are stored here. `evenE3L` and
`evenE3D` are the factor and the diagonal, read from hexadecimal files embedded with `include_str`.
`evenE3G1Rows` and `evenE3G2Rows` are the rows of `Cᵀ V` and of `Cᵀ diag(dg + 356) C`, computed
during elaboration by `computed_nat%`.
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E3Check` runs the check, and the shards
`E3G10`, `E3G11`, `E3G20` and `E3G21` prove that the stored rows are these products.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The factor of the dense check. -/
def evenE3L : Binary64WordTree 19 :=
  hex_rows% 431 19 (include_str "../../Data/CaptureCertificates/even-e3-L.hex")

/-- The diagonal of the dense check. -/
def evenE3D : Binary64WordTree 1 :=
  hex_rows% 431 19 (include_str "../../Data/CaptureCertificates/even-e3-d.hex")

/-- Entry `(i, k)` of the factor `evenE3L` of the dense check, as a signed integer. -/
def evenE3Lf (i k : Fin 19) : ℤ := signedSlot 431 k.val (evenE3L.getNat i.val)
/-- Entry `k` of the diagonal `evenE3D` of the dense check, as a natural number. -/
def evenE3Df (k : Fin 19) : ℕ := Int.toNat (signedSlot 431 k.val (evenE3D.getNat 0))

/-- The Gram rows `1`, computed during elaboration. -/
def evenE3G1Lit : ℕ := computed_nat% (packSlots (158 * 19) 19 fun i ↦
  if h : i < 19 then packedMatMulRow 158
    (fun (i : Fin 19) (k : Fin 1257) ↦ evenK6Cnum k i * 2 ^ evenCapP k)
    (fun (k : Fin 1257) (j : Fin 19) ↦ signedSlot 106 k.val (evenK6V.getNat j.val)) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows `1`. -/
def evenE3G1Rows (i : ℕ) : ℕ := slot (158 * 19) i evenE3G1Lit

/-- The Gram rows `2`, computed during elaboration. -/
def evenE3G2Lit : ℕ := computed_nat% (packSlots (279 * 19) 19 fun i ↦
  if h : i < 19 then packedMatMulRow 279
    (fun (i : Fin 19) (k : Fin 1257) ↦ evenK6Cnum k i * 2 ^ evenCapP k)
    (fun (k : Fin 1257) (j : Fin 19) ↦
      (((evenCapDg k + 356 : ℕ) : ℤ)) * (evenK6Cnum k j * 2 ^ evenCapP k)) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows `2`. -/
def evenE3G2Rows (i : ℕ) : ℕ := slot (279 * 19) i evenE3G2Lit

end NavierStokes.Nonuniqueness.Ball
