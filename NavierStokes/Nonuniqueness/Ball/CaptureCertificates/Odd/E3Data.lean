/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.A
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6U
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6V
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Small
public import NavierStokes.Nonuniqueness.Ball.OddEigenvectorData
public import CAS.Numerics.PackedLinearAlgebra
public import CAS.Numerics.PackedSlots
public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public meta import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.A
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6U
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6V
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Small
public meta import NavierStokes.Nonuniqueness.Ball.OddEigenvectorData
public meta import CAS.Numerics.PackedLinearAlgebra
public meta import CAS.Numerics.PackedSlots
public meta import CAS.Numerics.CompactRows
public meta import CAS.Numerics.Binary64

/-!
# The data of the odd ε₃ certificate

The dense check of the odd ε₃ certificate needs a factor, a diagonal and two Gram matrices of the
coefficient columns `C` and the product columns `V`, and they are stored here. `oddE3L` and `oddE3D`
are the factor and the diagonal, read from hexadecimal files embedded with `include_str`.
`oddE3G1Rows` and `oddE3G2Rows` are the rows of `Cᵀ V` and of `Cᵀ diag(dg + 118) C`, computed during
elaboration by `computed_nat%`. `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3Check`
runs the check, and the shards `E3G10`, `E3G11`, `E3G20` and `E3G21` prove that the stored rows are
these products.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The factor of the dense check. -/
def oddE3L : Binary64WordTree 25 :=
  hex_rows% 425 25 (include_str "../../Data/CaptureCertificates/odd-e3-L.hex")

/-- The diagonal of the dense check. -/
def oddE3D : Binary64WordTree 1 :=
  hex_rows% 425 25 (include_str "../../Data/CaptureCertificates/odd-e3-d.hex")

/-- Entry `(i, k)` of the factor `oddE3L` of the dense check, as a signed integer. -/
def oddE3Lf (i k : Fin 25) : ℤ := signedSlot 425 k.val (oddE3L.getNat i.val)
/-- Entry `k` of the diagonal `oddE3D` of the dense check, as a natural number. -/
def oddE3Df (k : Fin 25) : ℕ := Int.toNat (signedSlot 425 k.val (oddE3D.getNat 0))

/-- The Gram rows `1`, computed during elaboration. -/
def oddE3G1Lit : ℕ := computed_nat% (packSlots (154 * 25) 25 fun i ↦
  if h : i < 25 then packedMatMulRow 154
    (fun (i : Fin 25) (k : Fin 1260) ↦ oddK6Cnum k i * 2 ^ oddCapP k)
    (fun (k : Fin 1260) (j : Fin 25) ↦ signedSlot 109 k.val (oddK6V.getNat j.val)) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows `1`. -/
def oddE3G1Rows (i : ℕ) : ℕ := slot (154 * 25) i oddE3G1Lit

/-- The Gram rows `2`, computed during elaboration. -/
def oddE3G2Lit : ℕ := computed_nat% (packSlots (268 * 25) 25 fun i ↦
  if h : i < 25 then packedMatMulRow 268
    (fun (i : Fin 25) (k : Fin 1260) ↦ oddK6Cnum k i * 2 ^ oddCapP k)
    (fun (k : Fin 1260) (j : Fin 25) ↦
      (((oddCapDg k + 118 : ℕ) : ℤ)) * (oddK6Cnum k j * 2 ^ oddCapP k)) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows `2`. -/
def oddE3G2Rows (i : ℕ) : ℕ := slot (268 * 25) i oddE3G2Lit

end NavierStokes.Nonuniqueness.Ball
