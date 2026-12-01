/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0161
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1384` to `1391` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1384` to `1391`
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

* `node1384` to `node1391`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1384_first`, `_second` to `node1391_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1384`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1384 : ℕ :=
  consChunk 288 0x8000000000000001841a304d80000000000000084f98e2787ffffffffffffff898f584f0 <|
  consChunk 288 0x80000000000000013bfb78017ffffffffffffffe50e61ef47ffffffffffffffdae04e54f <|
  consChunk 288 0x7fffffffffffffff491266e18000000000000000aa7905c87fffffffffffffff07deb6ee <|
  consChunk 288 0x800000000000000057240b3c7fffffffffffffffa2f7f49f8000000000000000aee92839 <|
  consChunk 288 0x7fffffffffffffffb8c590627fffffffffffffffbcb33a928000000000000000566da971 <|
  consChunk 288 0x7fffffffffffffffea9884c380000000000000004f9a723d7fffffffffffffffff931963 <|
  consChunk 288 0x7ffffffffffffffff620b9b380000000000000002fdb4d5b7fffffffffffffffd6faaae9 <|
  consChunk 288 0x7fffffffffffffffdca7960d7ffffffffffffffff58b073f7fffffffffffffffcd7d0c06 <|
  consChunk 288 0x80000000000000002cb43ad580000000000000002832fcfa7ffffffffffffffffe7b41f4 <|
  consChunk 288 0x80000000000000001b3f74e980000000000000002058a1db8000000000000000297b4286 <|
  consChunk 288 0x8000000000000000021a5187800000000000000012c382d6800000000000000017a57957 <|
  consChunk 288 0x800000000000000007864ef680000000000000000b51969180000000000000000e85897d <|
  consChunk 288 0x80000000000000000012d8b580000000000000000566218e800000000000000002c6d15d <|
  consChunk 288 0x8000000000000000015b70b9800000000000000000a8a9ec800000000000000003f9d7c2 <|
  consChunk 288 0x800000000000000001f7b47680000000000000000018610e8000000000000000020272f2 <|
  consChunk 288 0x80000000000000000092d51d800000000000000000b4a5a68000000000000000007fc5c7 <|
  consChunk 288 0x8000000000000000dbfdbedc800000000000000000566eb7800000000000000000484791 <|
  0x80000000000000fe5733d8ab800000000000047a48424b808000000000000001a78e9d50

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1384` pass. -/
theorem node1384_first : firstCheck 1384 node1384 = true := by
  cega

/-- The fields `13` to `24` of the node `1384` pass. -/
theorem node1384_second : fieldsCheck 13 12 1384 node1384 = true := by
  cega

/-- The stored value of the node `1385`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1385 : ℕ :=
  consChunk 288 0x80000000000000017d4ab82680000000000000082ebd880d7ffffffffffffff8b645ae92 <|
  consChunk 288 0x80000000000000013675c0957ffffffffffffffe5830670a7ffffffffffffffdb7cf3f70 <|
  consChunk 288 0x7fffffffffffffff4c791f2a8000000000000000a7ac34567fffffffffffffff0c49942c <|
  consChunk 288 0x8000000000000000558a86cc7fffffffffffffffa4d5a0168000000000000000abb5b4af <|
  consChunk 288 0x7fffffffffffffffba2ecbc17fffffffffffffffbdb0b6d8800000000000000054bb5fe6 <|
  consChunk 288 0x7fffffffffffffffeb2d457280000000000000004e3923a37fffffffffffffffffbd7113 <|
  consChunk 288 0x7ffffffffffffffff6228d6280000000000000002ee7b3167fffffffffffffffd7941518 <|
  consChunk 288 0x7fffffffffffffffdd3e18fc7ffffffffffffffff58efec67fffffffffffffffce5f48c8 <|
  consChunk 288 0x8000000000000000433c3db080000000000000003ec7c6247ffffffffffffffffe9ecbe7 <|
  consChunk 288 0x80000000000000002147f43080000000000000002ae286b080000000000000003b9fa97c <|
  consChunk 288 0x8000000000000000022149f98000000000000000132db60d80000000000000001a7d34da <|
  consChunk 288 0x8000000000000000061beed5800000000000000009ca1e3480000000000000000db390b8 <|
  consChunk 288 0x8000000000000000003b85e880000000000000000421719b800000000000000002207ce7 <|
  consChunk 288 0x800000000000000001ab6b9380000000000000000024ce8980000000000000000332c51d <|
  consChunk 288 0x800000000000000001a059dc80000000000000000051fa4b8000000000000000011577b9 <|
  consChunk 288 0x80000000000000000026a89480000000000000000118f04080000000000000000011f25c <|
  consChunk 288 0x8000000000000000d8b303eb8000000000000000000edd67800000000000000000a60d83 <|
  0x80000000000001008764352f80000000000004719a72feb48000000000000001a789a28d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1385` pass. -/
theorem node1385_first : firstCheck 1385 node1385 = true := by
  cega

/-- The fields `13` to `24` of the node `1385` pass. -/
theorem node1385_second : fieldsCheck 13 12 1385 node1385 = true := by
  cega

/-- The stored value of the node `1386`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1386 : ℕ :=
  consChunk 288 0x8000000000000001768859cc80000000000000080e546e7d7ffffffffffffff8d32f1a4b <|
  consChunk 288 0x800000000000000130fae6b07ffffffffffffffe5f69856b7ffffffffffffffdc17ff180 <|
  consChunk 288 0x7fffffffffffffff4fdb30678000000000000000a4e6d0447fffffffffffffff10acc073 <|
  consChunk 288 0x800000000000000053f397d27fffffffffffffffa6b22bca8000000000000000a886cc57 <|
  consChunk 288 0x7fffffffffffffffbb9710757fffffffffffffffbeaa2df18000000000000000530a30e7 <|
  consChunk 288 0x7fffffffffffffffebc327da80000000000000004cdab1827fffffffffffffffffe8f990 <|
  consChunk 288 0x7ffffffffffffffff622b6cc80000000000000002df4987a7fffffffffffffffd82b0e84 <|
  consChunk 288 0x7fffffffffffffffddd3410f7ffffffffffffffff59127407fffffffffffffffcf3fd2cf <|
  consChunk 288 0x8000000000000000752173e380000000000000006ca197027ffffffffffffffffec340de <|
  consChunk 288 0x80000000000000003b7c1aed80000000000000004c2613fa800000000000000068bb3c8e <|
  consChunk 288 0x80000000000000000408b25380000000000000002295932a80000000000000002fedf882 <|
  consChunk 288 0x80000000000000000bb6da8c800000000000000012e3bebe80000000000000001a4ecfec <|
  consChunk 288 0x8000000000000000005dc9718000000000000000080aa7f18000000000000000043fea69 <|
  consChunk 288 0x800000000000000002ffec2e8000000000000000007b6c178000000000000000062964e8 <|
  consChunk 288 0x8000000000000000030938aa800000000000000000812fcd80000000000000000263365c <|
  consChunk 288 0x80000000000000000067b06d800000000000000001e798858000000000000000004f7471 <|
  consChunk 288 0x8000000000000000d57544798000000000000000003c15538000000000000000010e631d <|
  0x80000000000001022219329d8000000000000468f66498328000000000000001a787d51f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1386` pass. -/
theorem node1386_first : firstCheck 1386 node1386 = true := by
  cega

/-- The fields `13` to `24` of the node `1386` pass. -/
theorem node1386_second : fieldsCheck 13 12 1386 node1386 = true := by
  cega

/-- The stored value of the node `1387`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1387 : ℕ :=
  consChunk 288 0x8000000000000001700d66478000000000000007ee9788987ffffffffffffff8ef7bbd46 <|
  consChunk 288 0x80000000000000012bb91e797ffffffffffffffe6660ba817ffffffffffffffdcae29ad3 <|
  consChunk 288 0x7fffffffffffffff531203688000000000000000a2374e757fffffffffffffff14df2c0c <|
  consChunk 288 0x8000000000000000527064387fffffffffffffffa871fdcf8000000000000000a57e7639 <|
  consChunk 288 0x7fffffffffffffffbcea3f8c7fffffffffffffffbfa0a73680000000000000005171a949 <|
  consChunk 288 0x7fffffffffffffffec4af52780000000000000004b8a172d8000000000000000000c7836 <|
  consChunk 288 0x7ffffffffffffffff629619c80000000000000002d0fc0167fffffffffffffffd8c07431 <|
  consChunk 288 0x7fffffffffffffffde63985c7ffffffffffffffff599bb107fffffffffffffffd01738b4 <|
  consChunk 288 0x8000000000000000994ba52a80000000000000008bfe16307ffffffffffffffffee1dda6 <|
  consChunk 288 0x800000000000000054319200800000000000000068b2905e80000000000000008ba2a733 <|
  consChunk 288 0x8000000000000000063f62658000000000000000342f64ce800000000000000046383ebd <|
  consChunk 288 0x800000000000000013ae14cc80000000000000001f1432c0800000000000000029ee1eb7 <|
  consChunk 288 0x8000000000000000005d95cd80000000000000000de12568800000000000000007629501 <|
  consChunk 288 0x8000000000000000043fb8c6800000000000000001642aba80000000000000000a67339f <|
  consChunk 288 0x80000000000000000505b55e8000000000000000007f5c32800000000000000004d60335 <|
  consChunk 288 0x8000000000000000011f17998000000000000000027671a380000000000000000104e517 <|
  consChunk 288 0x8000000000000000d24449f8800000000000000000b880d68000000000000000012b7967 <|
  0x80000000000001037bb20999800000000000046058c93dda8000000000000001a78a7598

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1387` pass. -/
theorem node1387_first : firstCheck 1387 node1387 = true := by
  cega

/-- The fields `13` to `24` of the node `1387` pass. -/
theorem node1387_second : fieldsCheck 13 12 1387 node1387 = true := by
  cega

/-- The stored value of the node `1388`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1388 : ℕ :=
  consChunk 288 0x80000000000000016a08d92e8000000000000007cfb5806e7ffffffffffffff90b005dda <|
  consChunk 288 0x800000000000000126d5a19d7ffffffffffffffe6ceec16c7ffffffffffffffdd3ccf4f3 <|
  consChunk 288 0x7fffffffffffffff55fe900a80000000000000009fa95bc07fffffffffffffff18bfbe7e <|
  consChunk 288 0x8000000000000000510eac787fffffffffffffffa9fee4238000000000000000a2b82248 <|
  consChunk 288 0x7fffffffffffffffbe1827e57fffffffffffffffc094f3c380000000000000005004c7e0 <|
  consChunk 288 0x7fffffffffffffffecb8703580000000000000004a502ca6800000000000000000208cd0 <|
  consChunk 288 0x7ffffffffffffffff63d165880000000000000002c4442bc7fffffffffffffffd954f394 <|
  consChunk 288 0x7fffffffffffffffdeec4d6e7ffffffffffffffff5af540f7fffffffffffffffd0df79d0 <|
  consChunk 288 0x800000000000000091f6d5b68000000000000000830c56207ffffffffffffffffef5345e <|
  consChunk 288 0x8000000000000000571002e0800000000000000069077ee18000000000000000879b70bc <|
  consChunk 288 0x800000000000000006f3294a8000000000000000397aaf7a80000000000000004b009496 <|
  consChunk 288 0x80000000000000001771741d80000000000000002451b87280000000000000002fb54059 <|
  consChunk 288 0x8000000000000000003b068b800000000000000010d598de800000000000000008f36cd4 <|
  consChunk 288 0x800000000000000004638c208000000000000000021f470480000000000000000c6d991a <|
  consChunk 288 0x800000000000000005f2bc4b8000000000000000004df90580000000000000000669864d <|
  consChunk 288 0x800000000000000001b5906c8000000000000000024fef468000000000000000019cc4a7 <|
  consChunk 288 0x8000000000000000cf1fdec88000000000000000011db117800000000000000000e5610e <|
  0x8000000000000133a094817e8000000000000457c49d20548000000000000001a790692e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1388` pass. -/
theorem node1388_first : firstCheck 1388 node1388 = true := by
  cega

/-- The fields `13` to `24` of the node `1388` pass. -/
theorem node1388_second : fieldsCheck 13 12 1388 node1388 = true := by
  cega

/-- The stored value of the node `1389`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1389 : ℕ :=
  consChunk 288 0x8000000000000001649445b58000000000000007b1c759c07ffffffffffffff925a627a7 <|
  consChunk 288 0x80000000000000012264b3737ffffffffffffffe72fe41307ffffffffffffffddc27f1b4 <|
  consChunk 288 0x7fffffffffffffff5890005e80000000000000009d4357f87fffffffffffffff1c3c6e09 <|
  consChunk 288 0x80000000000000004fd5da717fffffffffffffffab4cd1e78000000000000000a042c9cb <|
  consChunk 288 0x7fffffffffffffffbf17fb8b7fffffffffffffffc18785a580000000000000004ecdee54 <|
  consChunk 288 0x7fffffffffffffffed04f11d80000000000000004931c0d18000000000000000002142f5 <|
  consChunk 288 0x7ffffffffffffffff661575b80000000000000002b9830a17fffffffffffffffd9e8e7f9 <|
  consChunk 288 0x7fffffffffffffffdf6bcecf7ffffffffffffffff5d584c97fffffffffffffffd1954fc4 <|
  consChunk 288 0x8000000000000000652343a68000000000000000591e50947ffffffffffffffffefa5416 <|
  consChunk 288 0x800000000000000041c78e1d80000000000000004ce2061680000000000000005ff2cfda <|
  consChunk 288 0x8000000000000000058fc9dd80000000000000002e2d2bed80000000000000003a64d5fb <|
  consChunk 288 0x800000000000000013eec4c880000000000000001e532148800000000000000026e63f8f <|
  consChunk 288 0x80000000000000000012442880000000000000000e7e3ac8800000000000000007aa3aa0 <|
  consChunk 288 0x8000000000000000034e565a8000000000000000021348f580000000000000000a954b26 <|
  consChunk 288 0x8000000000000000050f4602800000000000000000155d9f800000000000000005d3469e <|
  consChunk 288 0x800000000000000001afd02c80000000000000000193a2278000000000000000019a70a5 <|
  consChunk 288 0x8000000000000000cc07ce378000000000000000011897e280000000000000000075a052 <|
  0x800000000000012d657a3ebf800000000000044f48bbd4788000000000000001a793fd96

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1389` pass. -/
theorem node1389_first : firstCheck 1389 node1389 = true := by
  cega

/-- The fields `13` to `24` of the node `1389` pass. -/
theorem node1389_second : fieldsCheck 13 12 1389 node1389 = true := by
  cega

/-- The stored value of the node `1390`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1390 : ℕ :=
  consChunk 288 0x80000000000000015fae8504800000000000000794cae5de7ffffffffffffff93f6fb69f <|
  consChunk 288 0x80000000000000011e6569a47ffffffffffffffe7890429c7ffffffffffffffde3f493c4 <|
  consChunk 288 0x7fffffffffffffff5ac72cd980000000000000009b04fe927fffffffffffffff1f55fee5 <|
  consChunk 288 0x80000000000000004ec5786c7fffffffffffffffac5c5bfa80000000000000009e1dd476 <|
  consChunk 288 0x7fffffffffffffffbfea21217fffffffffffffffc2785bfe80000000000000004dccbbb2 <|
  consChunk 288 0x7fffffffffffffffed30c3778000000000000000482e99338000000000000000000ee116 <|
  consChunk 288 0x7ffffffffffffffff695e9a080000000000000002b0b50a57fffffffffffffffda7c4a18 <|
  consChunk 288 0x7fffffffffffffffdfe21f757ffffffffffffffff60c1dcb7fffffffffffffffd238dcdf <|
  consChunk 288 0x800000000000000037b9bc89800000000000000030b724c77ffffffffffffffffef16309 <|
  consChunk 288 0x800000000000000025fbde6180000000000000002b7d638080000000000000003556b478 <|
  consChunk 288 0x80000000000000000339462580000000000000001bb91b2a8000000000000000222fb74c <|
  consChunk 288 0x80000000000000000c17388480000000000000001215917a800000000000000016c8cdce <|
  consChunk 288 0x8000000000000000000482a6800000000000000008d1f61a80000000000000000499471a <|
  consChunk 288 0x800000000000000001e567878000000000000000014af34980000000000000000669d8ea <|
  consChunk 288 0x8000000000000000031abce580000000000000000003c35880000000000000000391ebc3 <|
  consChunk 288 0x80000000000000000113b2d6800000000000000000dc95e5800000000000000001006a79 <|
  consChunk 288 0x8000000000000000c8fbe47a800000000000000000adafc980000000000000000038273a <|
  0x800000000000010ebcbd74b38000000000000446fce497f88000000000000001a78be2c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1390` pass. -/
theorem node1390_first : firstCheck 1390 node1390 = true := by
  cega

/-- The fields `13` to `24` of the node `1390` pass. -/
theorem node1390_second : fieldsCheck 13 12 1390 node1390 = true := by
  cega

/-- The stored value of the node `1391`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1391 : ℕ :=
  consChunk 288 0x80000000000000015b3c3bfe800000000000000778a32b937ffffffffffffff95878917b <|
  consChunk 288 0x80000000000000011ac215d17ffffffffffffffe7dbbc1c77ffffffffffffffdeb4b843c <|
  consChunk 288 0x7fffffffffffffff5cb63b71800000000000000098e7831c7fffffffffffffff221fa653 <|
  consChunk 288 0x80000000000000004dd5607c7fffffffffffffffad3a72fa80000000000000009c39649d <|
  consChunk 288 0x7fffffffffffffffc09802587fffffffffffffffc367083280000000000000004cf64114 <|
  consChunk 288 0x7fffffffffffffffed42ffc7800000000000000047418b777fffffffffffffffffedcb15 <|
  consChunk 288 0x7ffffffffffffffff6d6ee8b80000000000000002a973f577fffffffffffffffdb0eb517 <|
  consChunk 288 0x7fffffffffffffffe050d2b27ffffffffffffffff64f45037fffffffffffffffd2cd9bc3 <|
  consChunk 288 0x80000000000000002f4ca45080000000000000002b442eae7ffffffffffffffffedd8c08 <|
  consChunk 288 0x80000000000000001ac77ebe80000000000000002084c91480000000000000002b0c3af3 <|
  consChunk 288 0x800000000000000001dc6de180000000000000001185b32e80000000000000001682be3c <|
  consChunk 288 0x80000000000000000671f413800000000000000009c11fff80000000000000000caf4f37 <|
  consChunk 288 0x8000000000000000001ce879800000000000000004893c9c8000000000000000024b5c88 <|
  consChunk 288 0x8000000000000000015433648000000000000000006c07128000000000000000036358e0 <|
  consChunk 288 0x800000000000000001b6e6a080000000000000000027863b800000000000000001844eb0 <|
  consChunk 288 0x8000000000000000006300d0800000000000000000c245c78000000000000000004dfa4c <|
  consChunk 288 0x8000000000000000c5fbeeb6800000000000000000351fcf800000000000000000600cf0 <|
  0x8000000000000113bdd1d22b800000000000043ec3270adb8000000000000001a7836ea1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1391` pass. -/
theorem node1391_first : firstCheck 1391 node1391 = true := by
  cega

/-- The fields `13` to `24` of the node `1391` pass. -/
theorem node1391_second : fieldsCheck 13 12 1391 node1391 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
