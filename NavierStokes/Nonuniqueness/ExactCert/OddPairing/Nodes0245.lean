/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0233
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1960` to `1967` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1960` to `1967`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node1960` to `node1967`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1960_first`, `_second` to `node1967_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `1960`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1960 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffe1f67fffffffffffffffffffe7bc800000000000000000001709 <|
  consChunk 288 0x7fffffffffffffffffffe8f880000000000000000000180e8000000000000000000019f5 <|
  consChunk 288 0x80000000000000000000141c7ffffffffffffffffffff8a380000000000000000000140b <|
  consChunk 288 0x7ffffffffffffffffffff736800000000000000000000dd47fffffffffffffffffffeeb7 <|
  consChunk 288 0x800000000000000000000a1d7fffffffffffffffffffff567ffffffffffffffffffff42b <|
  consChunk 288 0x8000000000000000000007de7ffffffffffffffffffffa788000000000000000000004d5 <|
  consChunk 288 0x7ffffffffffffffffffffbb37ffffffffffffffffffff9327fffffffffffffffffffff7b <|
  consChunk 288 0x8000000000000000000001bf7ffffffffffffffffffffbd38000000000000000000003d0 <|
  consChunk 288 0x800000000000000058c6e4a580000000000000005652313e800000000000000000000394 <|
  consChunk 288 0x800000000000000030817b8a80000000000000003cad6f1e80000000000000005113bdb1 <|
  consChunk 288 0x800000000000000003aeb38880000000000000001da24688800000000000000028629d83 <|
  consChunk 288 0x80000000000000000b3c663480000000000000001202c51b8000000000000000187fed65 <|
  consChunk 288 0x80000000000000000035520e800000000000000007f40af38000000000000000044a881e <|
  consChunk 288 0x80000000000000000274cdfc800000000000000000cf8a42800000000000000005f47215 <|
  consChunk 288 0x800000000000000002d75cba80000000000000000048cbfe800000000000000002cd2d7c <|
  consChunk 288 0x800000000000000000a168fd8000000000000000016cced880000000000000000098177b <|
  consChunk 288 0x8000000000000000000000d18000000000000000006ce108800000000000000000abc797 <|
  0x80000000000001c6552a9b4280000000000000018881b11880000000000000005a0feae5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1960` pass. -/
theorem node1960_first : firstCheck 1960 node1960 = true := by
  cega

/-- The fields `13` to `24` of the node `1960` pass. -/
theorem node1960_second : fieldsCheck 13 12 1960 node1960 = true := by
  cega

/-- The stored value of the node `1961`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1961 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffdbb07fffffffffffffffffffe086800000000000000000001dba <|
  consChunk 288 0x7fffffffffffffffffffe3ef800000000000000000001d69800000000000000000001fc1 <|
  consChunk 288 0x8000000000000000000018327ffffffffffffffffffff70f80000000000000000000188c <|
  consChunk 288 0x7ffffffffffffffffffff55f8000000000000000000010c87fffffffffffffffffffeb0e <|
  consChunk 288 0x800000000000000000000c457fffffffffffffffffffff457ffffffffffffffffffff1a2 <|
  consChunk 288 0x8000000000000000000009797ffffffffffffffffffff9478000000000000000000005ca <|
  consChunk 288 0x7ffffffffffffffffffffadb7ffffffffffffffffffff7b57fffffffffffffffffffff6d <|
  consChunk 288 0x8000000000000000000002247ffffffffffffffffffffaf680000000000000000000049c <|
  consChunk 288 0x80000000000000008fde2bb0800000000000000083c699bb800000000000000000000446 <|
  consChunk 288 0x800000000000000050938e0c800000000000000063d1cbaa800000000000000083f37a54 <|
  consChunk 288 0x800000000000000006342dda8000000000000000324408f6800000000000000043cad560 <|
  consChunk 288 0x8000000000000000138c08f080000000000000001f161e3f800000000000000029d2bc75 <|
  consChunk 288 0x8000000000000000004dff2f80000000000000000deb9a7f8000000000000000077df7cd <|
  consChunk 288 0x80000000000000000413c02980000000000000000189bb7880000000000000000a5e3cef <|
  consChunk 288 0x800000000000000004ef95cf80000000000000000069e76e8000000000000000050d290a <|
  consChunk 288 0x80000000000000000133f3058000000000000000024c419380000000000000000124d616 <|
  consChunk 288 0x8000000000000000000000b8800000000000000000ce2df780000000000000000106af77 <|
  0x80000000000001e9c0c2bab98000000000000001cb8f1134800000000000000048ad1cae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1961` pass. -/
theorem node1961_first : firstCheck 1961 node1961 = true := by
  cega

/-- The fields `13` to `24` of the node `1961` pass. -/
theorem node1961_second : fieldsCheck 13 12 1961 node1961 = true := by
  cega

/-- The stored value of the node `1962`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1962 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffddec7fffffffffffffffffffe211800000000000000000001c3d <|
  consChunk 288 0x7fffffffffffffffffffe5a5800000000000000000001ba5800000000000000000001dde <|
  consChunk 288 0x8000000000000000000016ab7ffffffffffffffffffff79980000000000000000000170f <|
  consChunk 288 0x7ffffffffffffffffffff60b800000000000000000000fbc7fffffffffffffffffffec5b <|
  consChunk 288 0x800000000000000000000b817fffffffffffffffffffff567ffffffffffffffffffff287 <|
  consChunk 288 0x8000000000000000000008de7ffffffffffffffffffff9b1800000000000000000000568 <|
  consChunk 288 0x7ffffffffffffffffffffb337ffffffffffffffffffff8387fffffffffffffffffffff7a <|
  consChunk 288 0x8000000000000000000002047ffffffffffffffffffffb4a800000000000000000000454 <|
  consChunk 288 0x800000000000000091419e87800000000000000082fdf6328000000000000000000003fe <|
  consChunk 288 0x8000000000000000530fd4de800000000000000066064811800000000000000085ab7689 <|
  consChunk 288 0x8000000000000000067a0aaf800000000000000034c7db378000000000000000467e5828 <|
  consChunk 288 0x800000000000000014ec1ebf80000000000000002109732c80000000000000002c10596a <|
  consChunk 288 0x80000000000000000047755080000000000000000ef72c4980000000000000000808f2f3 <|
  consChunk 288 0x800000000000000004331607800000000000000001bfee8f80000000000000000b1a297a <|
  consChunk 288 0x800000000000000005488bce800000000000000000605cd98000000000000000058c23c9 <|
  consChunk 288 0x80000000000000000160a6528000000000000000024f232b800000000000000001504d18 <|
  consChunk 288 0x8000000000000000000000a1800000000000000000ea4cca800000000000000000fb74a3 <|
  0x80000000000002040e4128638000000000000001e9eb766a800000000000000040596c72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1962` pass. -/
theorem node1962_first : firstCheck 1962 node1962 = true := by
  cega

/-- The fields `13` to `24` of the node `1962` pass. -/
theorem node1962_second : fieldsCheck 13 12 1962 node1962 = true := by
  cega

/-- The stored value of the node `1963`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1963 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffe7317fffffffffffffffffffeadd8000000000000000000013fa <|
  consChunk 288 0x7fffffffffffffffffffeced8000000000000000000013fd8000000000000000000015a1 <|
  consChunk 288 0x8000000000000000000010837ffffffffffffffffffff9e48000000000000000000010a2 <|
  consChunk 288 0x7ffffffffffffffffffff8c9800000000000000000000b647ffffffffffffffffffff1bf <|
  consChunk 288 0x8000000000000000000008557fffffffffffffffffffff817ffffffffffffffffffff63e <|
  consChunk 288 0x8000000000000000000006717ffffffffffffffffffffb6c8000000000000000000003ed <|
  consChunk 288 0x7ffffffffffffffffffffc837ffffffffffffffffffffa617fffffffffffffffffffff9e <|
  consChunk 288 0x8000000000000000000001777ffffffffffffffffffffc98800000000000000000000328 <|
  consChunk 288 0x80000000000000005c0fceec80000000000000005533a4768000000000000000000002ea <|
  consChunk 288 0x80000000000000003633a887800000000000000041b9f53c800000000000000055194215 <|
  consChunk 288 0x80000000000000000448fae0800000000000000023604a1880000000000000002e8846d9 <|
  consChunk 288 0x80000000000000000e5609a48000000000000000166282a680000000000000001d7d6371 <|
  consChunk 288 0x80000000000000000027228980000000000000000a4e18868000000000000000058131f2 <|
  consChunk 288 0x800000000000000002bc36f380000000000000000147fce98000000000000000079b8927 <|
  consChunk 288 0x800000000000000003a0e32a800000000000000000340e0c800000000000000003e87d28 <|
  consChunk 288 0x800000000000000001058f1e800000000000000001742d78800000000000000000f8966e <|
  consChunk 288 0x80000000000000000000008c800000000000000000aaffa980000000000000000093bb80 <|
  0x80000000000001e9c068d85d8000000000000001b2ab802080000000000000004464f91d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1963` pass. -/
theorem node1963_first : firstCheck 1963 node1963 = true := by
  cega

/-- The fields `13` to `24` of the node `1963` pass. -/
theorem node1963_second : fieldsCheck 13 12 1963 node1963 = true := by
  cega

/-- The stored value of the node `1964`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1964 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffff4af7ffffffffffffffffffff80c80000000000000000000079e <|
  consChunk 288 0x7ffffffffffffffffffff78c8000000000000000000008cc800000000000000000000992 <|
  consChunk 288 0x8000000000000000000007967ffffffffffffffffffffd3b80000000000000000000073f <|
  consChunk 288 0x7ffffffffffffffffffffcc28000000000000000000005137ffffffffffffffffffff995 <|
  consChunk 288 0x8000000000000000000003b97fffffffffffffffffffffbc7ffffffffffffffffffffba6 <|
  consChunk 288 0x8000000000000000000002ef7ffffffffffffffffffffdf38000000000000000000001ca <|
  consChunk 288 0x7ffffffffffffffffffffe667ffffffffffffffffffffd877fffffffffffffffffffffcd <|
  consChunk 288 0x8000000000000000000000a77ffffffffffffffffffffe7b800000000000000000000172 <|
  consChunk 288 0x80000000000000001c2f0fbb800000000000000020782ef080000000000000000000015b <|
  consChunk 288 0x800000000000000011f42e9c800000000000000014f0930980000000000000001a5c3724 <|
  consChunk 288 0x8000000000000000016de9fb80000000000000000c98bdb180000000000000000fd28b93 <|
  consChunk 288 0x800000000000000005498b7c800000000000000007f9b26680000000000000000a2274b5 <|
  consChunk 288 0x80000000000000000007acbf800000000000000003d4743e800000000000000002007c6c <|
  consChunk 288 0x800000000000000000e5b34480000000000000000085e637800000000000000002ccbcce <|
  consChunk 288 0x8000000000000000015ba1b8800000000000000000097ef68000000000000000017fb08e <|
  consChunk 288 0x8000000000000000006fb5c280000000000000000070281080000000000000000066cc5f <|
  consChunk 288 0x80000000000000000000007a80000000000000000044942a800000000000000000254bbe <|
  0x80000000000001b42d09d598800000000000000173fdbdf580000000000000004b49673a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1964` pass. -/
theorem node1964_first : firstCheck 1964 node1964 = true := by
  cega

/-- The fields `13` to `24` of the node `1964` pass. -/
theorem node1964_second : fieldsCheck 13 12 1964 node1964 = true := by
  cega

/-- The stored value of the node `1965`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1965 : ℕ :=
  consChunk 288 0x8000000000000000000002f980000000000000000000061e7ffffffffffffffffffffa6f <|
  consChunk 288 0x8000000000000000000002cc7ffffffffffffffffffffcf07ffffffffffffffffffffcc9 <|
  consChunk 288 0x7ffffffffffffffffffffe268000000000000000000000c57ffffffffffffffffffffd4c <|
  consChunk 288 0x8000000000000000000000f57ffffffffffffffffffffe658000000000000000000001e1 <|
  consChunk 288 0x7ffffffffffffffffffffed87ffffffffffffffffffffff880000000000000000000015e <|
  consChunk 288 0x7fffffffffffffffffffff3a8000000000000000000000a07fffffffffffffffffffff8a <|
  consChunk 288 0x8000000000000000000000628000000000000000000000dc7ffffffffffffffffffffffe <|
  consChunk 288 0x7fffffffffffffffffffffca8000000000000000000000787fffffffffffffffffffffa2 <|
  consChunk 288 0x800000000000000006298f288000000000000000102e8b887fffffffffffffffffffffb7 <|
  consChunk 288 0x8000000000000000043cd1a58000000000000000048951e0800000000000000005ca8087 <|
  consChunk 288 0x8000000000000000003ef65480000000000000000351999e800000000000000003b8d0b9 <|
  consChunk 288 0x800000000000000001422635800000000000000001aeb9ca800000000000000001e39f4c <|
  consChunk 288 0x800000000000000000030233800000000000000000e473ec8000000000000000006932d1 <|
  consChunk 288 0x800000000000000000334fdf8000000000000000001943dd800000000000000000a6ebc5 <|
  consChunk 288 0x8000000000000000005aaf5880000000000000000003c7b08000000000000000004deae9 <|
  consChunk 288 0x8000000000000000001b48ef800000000000000000190d5680000000000000000012b2f7 <|
  consChunk 288 0x8000000000000000000000698000000000000000000ad1688000000000000000000b65c3 <|
  0x80000000000001bc3b0a3c0c8000000000000001816e6a2f80000000000000004460c0e0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1965` pass. -/
theorem node1965_first : firstCheck 1965 node1965 = true := by
  cega

/-- The fields `13` to `24` of the node `1965` pass. -/
theorem node1965_second : fieldsCheck 13 12 1965 node1965 = true := by
  cega

/-- The stored value of the node `1966`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1966 : ℕ :=
  consChunk 288 0x800000000000000000000ed48000000000000000000011c67fffffffffffffffffffef83 <|
  consChunk 288 0x800000000000000000000c227ffffffffffffffffffff31a7ffffffffffffffffffff22d <|
  consChunk 288 0x7ffffffffffffffffffff6508000000000000000000003b67ffffffffffffffffffff50c <|
  consChunk 288 0x8000000000000000000004717ffffffffffffffffffff8da8000000000000000000008c4 <|
  consChunk 288 0x7ffffffffffffffffffffacc80000000000000000000002a80000000000000000000061e <|
  consChunk 288 0x7ffffffffffffffffffffc278000000000000000000002d87ffffffffffffffffffffdac <|
  consChunk 288 0x80000000000000000000020980000000000000000000039f800000000000000000000027 <|
  consChunk 288 0x7fffffffffffffffffffff1380000000000000000000021f7ffffffffffffffffffffe21 <|
  consChunk 288 0x80000000000000002c1dca958000000000000000318941c27ffffffffffffffffffffe5a <|
  consChunk 288 0x80000000000000001866231680000000000000001e06622f80000000000000002851796e <|
  consChunk 288 0x800000000000000001b262b880000000000000000f42f4098000000000000000143dcf2c <|
  consChunk 288 0x80000000000000000595237a800000000000000008af49f980000000000000000b7fc177 <|
  consChunk 288 0x8000000000000000001d03ee800000000000000003eba30680000000000000000209e823 <|
  consChunk 288 0x800000000000000001382c508000000000000000005ae780800000000000000002f07ecf <|
  consChunk 288 0x800000000000000001738d5580000000000000000027b2d08000000000000000014e4618 <|
  consChunk 288 0x8000000000000000004df37f800000000000000000b6985680000000000000000040ee67 <|
  consChunk 288 0x80000000000000000000005a8000000000000000002ca1748000000000000000005bbe61 <|
  0x80000000000001c5c825f69580000000000000018f417f9f80000000000000003e0f79fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1966` pass. -/
theorem node1966_first : firstCheck 1966 node1966 = true := by
  cega

/-- The fields `13` to `24` of the node `1966` pass. -/
theorem node1966_second : fieldsCheck 13 12 1966 node1966 = true := by
  cega

/-- The stored value of the node `1967`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1967 : ℕ :=
  consChunk 288 0x8000000000000000000015f68000000000000000000018ab7fffffffffffffffffffe90a <|
  consChunk 288 0x8000000000000000000011be7fffffffffffffffffffed317fffffffffffffffffffebcd <|
  consChunk 288 0x7ffffffffffffffffffff19480000000000000000000057c7ffffffffffffffffffff018 <|
  consChunk 288 0x80000000000000000000068b7ffffffffffffffffffff583800000000000000000000cec <|
  consChunk 288 0x7ffffffffffffffffffff85b80000000000000000000004b8000000000000000000008fb <|
  consChunk 288 0x7ffffffffffffffffffffa4a80000000000000000000042e7ffffffffffffffffffffc8a <|
  consChunk 288 0x80000000000000000000030a800000000000000000000549800000000000000000000042 <|
  consChunk 288 0x7ffffffffffffffffffffea680000000000000000000031f7ffffffffffffffffffffd39 <|
  consChunk 288 0x80000000000000006f091e6e8000000000000000691f9c3c7ffffffffffffffffffffd85 <|
  consChunk 288 0x80000000000000003dfcebdc80000000000000004c9505e5800000000000000065b6ffd2 <|
  consChunk 288 0x80000000000000000497874d800000000000000026b44807800000000000000033e8a239 <|
  consChunk 288 0x80000000000000000ebc89d480000000000000001743e24880000000000000001f1a39df <|
  consChunk 288 0x80000000000000000040555b80000000000000000a723ea18000000000000000058e3cd2 <|
  consChunk 288 0x8000000000000000031f4704800000000000000001150903800000000000000007cc2aab <|
  consChunk 288 0x800000000000000003c1b2fc80000000000000000057c999800000000000000003af6042 <|
  consChunk 288 0x800000000000000000de5e81800000000000000001c7fe32800000000000000000cb8a25 <|
  consChunk 288 0x80000000000000000000004e8000000000000000008e33df800000000000000000d4b970 <|
  0x80000000000001db03a846c68000000000000001c2e77a958000000000000000339d3373

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1967` pass. -/
theorem node1967_first : firstCheck 1967 node1967 = true := by
  cega

/-- The fields `13` to `24` of the node `1967` pass. -/
theorem node1967_second : fieldsCheck 13 12 1967 node1967 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
