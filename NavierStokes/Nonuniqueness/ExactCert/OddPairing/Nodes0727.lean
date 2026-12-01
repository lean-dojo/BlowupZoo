/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0715
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5816` to `5823` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5816` to `5823`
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

* `node5816` to `node5823`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5816_first`, `_second` to `node5823_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5816`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5816 : ℕ :=
  consChunk 288 0x8000000000000000003375f8800000000000000000b4de447ffffffffffffffffd800e65 <|
  consChunk 288 0x8000000000000000001b72bd7fffffffffffffffffcf074a7fffffffffffffffffca673d <|
  consChunk 288 0x7ffffffffffffffffff2fd1080000000000000000019a18b7fffffffffffffffffe8e2a1 <|
  consChunk 288 0x80000000000000000007fdfa7ffffffffffffffffffa1aea80000000000000000010d0f5 <|
  consChunk 288 0x7ffffffffffffffffffad49f7ffffffffffffffffff7f98080000000000000000007227d <|
  consChunk 288 0x7fffffffffffffffffffb3c580000000000000000007e65280000000000000000001938b <|
  consChunk 288 0x7ffffffffffffffffffd25db80000000000000000003be127ffffffffffffffffffb6e21 <|
  consChunk 288 0x7ffffffffffffffffffc96c07ffffffffffffffffffdcf237ffffffffffffffffffb17a6 <|
  consChunk 288 0x80000000000031a694afae9e80000000000939b06b47948280000000000000000000bae3 <|
  consChunk 288 0x800000000000006210a936a880000000000000eaa3c1ed9780000000000002f1025d1ce1 <|
  consChunk 288 0x80000000000000d1ca98b6b680000000000000008df8c39c800000000000001d3d14633e <|
  consChunk 288 0x8000000000000003d49af86d800000000000000656604751800000000000001321256399 <|
  consChunk 288 0x8000000000000000023be0a580000000000000008874afb58000000000000000712c7cda <|
  consChunk 288 0x800000000000000023983fe5800000000000000027812d0680000000000000004a3ff43a <|
  consChunk 288 0x800000000000000004472a758000000000000000819ef6b7800000000000000009117cfb <|
  consChunk 288 0x8000000000000000248d5ae28000000000000000111856188000000000000000a1b42e53 <|
  consChunk 288 0x8000000000000000001a1313800000000000000018445ddc80000000000000002b3ebd7c <|
  0x800000000000432efb61158f80000000000008e6a472ad6b800000000000000004964d48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5816` pass. -/
theorem node5816_first : firstCheck 5816 node5816 = true := by
  cega

/-- The fields `13` to `24` of the node `5816` pass. -/
theorem node5816_second : fieldsCheck 13 12 5816 node5816 = true := by
  cega

/-- The stored value of the node `5817`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5817 : ℕ :=
  consChunk 288 0x8000000000000000002e4b44800000000000000000abc5667ffffffffffffffffd961ed9 <|
  consChunk 288 0x80000000000000000017bed07fffffffffffffffffd385dc7fffffffffffffffffcf49bd <|
  consChunk 288 0x7ffffffffffffffffff5c91580000000000000000017f7e97fffffffffffffffffec20e9 <|
  consChunk 288 0x80000000000000000006aefd7ffffffffffffffffffbfe048000000000000000000e3161 <|
  consChunk 288 0x7ffffffffffffffffffc3be07ffffffffffffffffff827948000000000000000000574c3 <|
  consChunk 288 0x80000000000000000000a86680000000000000000006fae7800000000000000000021a07 <|
  consChunk 288 0x7ffffffffffffffffffcba0180000000000000000002c6a57ffffffffffffffffffb84d2 <|
  consChunk 288 0x7ffffffffffffffffffce9827ffffffffffffffffffd5db47ffffffffffffffffffbb3b5 <|
  consChunk 288 0x80000000000031219980768e80000000000921150b53462680000000000000000001207b <|
  consChunk 288 0x800000000000006133b50c5280000000000000e846000f4e80000000000002e97e807c9d <|
  consChunk 288 0x80000000000000cfa26823a08000000000000000a02df7d9800000000000001d04ce0fe8 <|
  consChunk 288 0x8000000000000003d1d2eb358000000000000006542077938000000000000012fc507f94 <|
  consChunk 288 0x8000000000000000024a575480000000000000008d54e09380000000000000007370c883 <|
  consChunk 288 0x800000000000000024dbacfb800000000000000027cb095780000000000000004db5e703 <|
  consChunk 288 0x800000000000000006567db58000000000000000805df1c680000000000000000b543f9c <|
  consChunk 288 0x800000000000000024d770e5800000000000000011c64fe18000000000000000a077fe76 <|
  consChunk 288 0x800000000000000000194ef78000000000000000187575a280000000000000002b0d4690 <|
  0x800000000000430017614f9480000000000008da06c4e5ba8000000000000000048b7ec9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5817` pass. -/
theorem node5817_first : firstCheck 5817 node5817 = true := by
  cega

/-- The fields `13` to `24` of the node `5817` pass. -/
theorem node5817_second : fieldsCheck 13 12 5817 node5817 = true := by
  cega

/-- The stored value of the node `5818`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5818 : ℕ :=
  consChunk 288 0x8000000000000000002c0da1800000000000000000a5c03f7ffffffffffffffffda8f838 <|
  consChunk 288 0x8000000000000000001659357fffffffffffffffffd591497fffffffffffffffffd1883d <|
  consChunk 288 0x7ffffffffffffffffff6ab46800000000000000000170a8a7fffffffffffffffffed5401 <|
  consChunk 288 0x800000000000000000063b417ffffffffffffffffffc85258000000000000000000d42ee <|
  consChunk 288 0x7ffffffffffffffffffca5007ffffffffffffffffff85f7b80000000000000000004f146 <|
  consChunk 288 0x80000000000000000000dd7e800000000000000000069be6800000000000000000022caa <|
  consChunk 288 0x7ffffffffffffffffffcb413800000000000000000027d437ffffffffffffffffffba400 <|
  consChunk 288 0x7ffffffffffffffffffd0eb77ffffffffffffffffffd52f77ffffffffffffffffffbf110 <|
  consChunk 288 0x800000000000309dfa7af68d800000000009089a52ac36788000000000000000000131cc <|
  consChunk 288 0x800000000000006029d3b53780000000000000e5dda594ef80000000000002e19f7a0d98 <|
  consChunk 288 0x80000000000000cd73be72f780000000000000009fff0b15800000000000001cba9ac462 <|
  consChunk 288 0x8000000000000003c94e7e5c8000000000000006436b08318000000000000012ccf4349e <|
  consChunk 288 0x800000000000000002372d2c80000000000000008c7446fb800000000000000072815642 <|
  consChunk 288 0x80000000000000002469d364800000000000000027a7183080000000000000004d944bea <|
  consChunk 288 0x80000000000000000682e79b80000000000000007eee804580000000000000000ba5df77 <|
  consChunk 288 0x8000000000000000249a831d8000000000000000117d9b8e80000000000000009f0b8bfa <|
  consChunk 288 0x800000000000000000188fc58000000000000000184e566f80000000000000002a7edc09 <|
  0x80000000000042d0f9a5a13480000000000008cd63829a7980000000000000000480c2dc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5818` pass. -/
theorem node5818_first : firstCheck 5818 node5818 = true := by
  cega

/-- The fields `13` to `24` of the node `5818` pass. -/
theorem node5818_second : fieldsCheck 13 12 5818 node5818 = true := by
  cega

/-- The stored value of the node `5819`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5819 : ℕ :=
  consChunk 288 0x8000000000000000002cc2ee800000000000000000a2d5327ffffffffffffffffdb896fa <|
  consChunk 288 0x8000000000000000001746c17fffffffffffffffffd524847fffffffffffffffffd11d01 <|
  consChunk 288 0x7ffffffffffffffffff59fc580000000000000000016db057fffffffffffffffffec778c <|
  consChunk 288 0x80000000000000000006a4577ffffffffffffffffffbad768000000000000000000e0942 <|
  consChunk 288 0x7ffffffffffffffffffc0de67ffffffffffffffffff8a158800000000000000000059a96 <|
  consChunk 288 0x80000000000000000000517880000000000000000006ca6f80000000000000000001caa8 <|
  consChunk 288 0x7ffffffffffffffffffd14ce80000000000000000002e3677ffffffffffffffffffbcbc0 <|
  consChunk 288 0x7ffffffffffffffffffd05fa7ffffffffffffffffffdafb67ffffffffffffffffffbceea <|
  consChunk 288 0x800000000000301bba916262800000000008f0449e35a4a980000000000000000000ee20 <|
  consChunk 288 0x800000000000005ef5c02a2380000000000000e36a32ef2780000000000002d96ff0c655 <|
  consChunk 288 0x80000000000000cb3fa1a6c980000000000000008ce36b5b800000000000001c5dada5bc <|
  consChunk 288 0x8000000000000003ba38dcb5800000000000000623bfcc1b800000000000001291b8a3d6 <|
  consChunk 288 0x8000000000000000020d72ab800000000000000085590de480000000000000006e20c8fa <|
  consChunk 288 0x800000000000000022520800800000000000000026e66b4a8000000000000000497884b6 <|
  consChunk 288 0x800000000000000004a56f9d80000000000000007d60f0db800000000000000009b2868a <|
  consChunk 288 0x800000000000000023b53e3880000000000000001056543c80000000000000009d4684a6 <|
  consChunk 288 0x80000000000000000017d562800000000000000017b86293800000000000000029abe42e <|
  0x80000000000042a1be0bccb980000000000008c0c36c973a8000000000000000047613e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5819` pass. -/
theorem node5819_first : firstCheck 5819 node5819 = true := by
  cega

/-- The fields `13` to `24` of the node `5819` pass. -/
theorem node5819_second : fieldsCheck 13 12 5819 node5819 = true := by
  cega

/-- The stored value of the node `5820`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5820 : ℕ :=
  consChunk 288 0x8000000000000000002fd033800000000000000000a266867ffffffffffffffffdc590e1 <|
  consChunk 288 0x8000000000000000001a0cf37fffffffffffffffffd2c0f77fffffffffffffffffce9346 <|
  consChunk 288 0x7ffffffffffffffffff30cb18000000000000000001743017fffffffffffffffffe9f817 <|
  consChunk 288 0x80000000000000000007bc7f7ffffffffffffffffff9bf99800000000000000000102a6e <|
  consChunk 288 0x7ffffffffffffffffffaab8f7ffffffffffffffffff8ead58000000000000000000732a2 <|
  consChunk 288 0x7fffffffffffffffffff2c69800000000000000000076965800000000000000000010c6c <|
  consChunk 288 0x7ffffffffffffffffffdc6b080000000000000000003d4d37ffffffffffffffffffbfa1f <|
  consChunk 288 0x7ffffffffffffffffffcd8aa7ffffffffffffffffffe5e557ffffffffffffffffffb60e0 <|
  consChunk 288 0x8000000000002f9ae0069dae800000000008d81909c0fffe80000000000000000000671e <|
  consChunk 288 0x800000000000005db6569ed080000000000000e1053ca90680000000000002d12c0a2f05 <|
  consChunk 288 0x80000000000000c90a84023b8000000000000000767f0acc800000000000001c016cc729 <|
  consChunk 288 0x8000000000000003aa1840078000000000000005ff9b64248000000000000012562b3cc0 <|
  consChunk 288 0x800000000000000001ea61d180000000000000007c6be4c9800000000000000068b7bfda <|
  consChunk 288 0x80000000000000001ff0e8ec800000000000000025ed7c6c800000000000000044797599 <|
  consChunk 288 0x8000000000000000024462f980000000000000007bde5229800000000000000006fd6063 <|
  consChunk 288 0x80000000000000002283833180000000000000000f1992d280000000000000009b6a51ff <|
  consChunk 288 0x800000000000000000171fb2800000000000000016f08ec8800000000000000028ee7375 <|
  0x8000000000004272e000708680000000000008b445ad40a18000000000000000046b6205

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5820` pass. -/
theorem node5820_first : firstCheck 5820 node5820 = true := by
  cega

/-- The fields `13` to `24` of the node `5820` pass. -/
theorem node5820_second : fieldsCheck 13 12 5820 node5820 = true := by
  cega

/-- The stored value of the node `5821`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5821 : ℕ :=
  consChunk 288 0x800000000000000000341fd0800000000000000000a359377ffffffffffffffffdd0f098 <|
  consChunk 288 0x8000000000000000001dd02d7fffffffffffffffffcf4ea27fffffffffffffffffcae4e8 <|
  consChunk 288 0x7fffffffffffffffffefa8f580000000000000000017fda07fffffffffffffffffe69859 <|
  consChunk 288 0x8000000000000000000931ed7ffffffffffffffffff73db880000000000000000013051f <|
  consChunk 288 0x7ffffffffffffffffff8dcfb7ffffffffffffffffff937bd800000000000000000094a08 <|
  consChunk 288 0x7ffffffffffffffffffdb6298000000000000000000844a1800000000000000000001d99 <|
  consChunk 288 0x7ffffffffffffffffffea34380000000000000000005107f7ffffffffffffffffffc2b9e <|
  consChunk 288 0x7ffffffffffffffffffc97a07fffffffffffffffffff38207ffffffffffffffffffaca24 <|
  consChunk 288 0x8000000000002f1b55a4df02800000000008c01c2fac83bb7fffffffffffffffffffbc71 <|
  consChunk 288 0x800000000000005c8ff5b2ba80000000000000dec8f1501d80000000000002c919bf246e <|
  consChunk 288 0x80000000000000c6da1b3ab180000000000000006f8b7d49800000000000001bbbfc405e <|
  consChunk 288 0x80000000000000039ff063778000000000000005e44f25be8000000000000012283fff16 <|
  consChunk 288 0x800000000000000001e561718000000000000000776b5bd280000000000000006569255c <|
  consChunk 288 0x80000000000000001ed668108000000000000000255b98738000000000000000428a6ac5 <|
  consChunk 288 0x80000000000000000151b12a80000000000000007a875d95800000000000000005a3bd36 <|
  consChunk 288 0x80000000000000002196d1e080000000000000000e9def23800000000000000099e3115e <|
  consChunk 288 0x800000000000000000166e9b800000000000000016577ec980000000000000002895ee5c <|
  0x800000000000424444880e5280000000000008a7e21084d180000000000000000460b191

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5821` pass. -/
theorem node5821_first : firstCheck 5821 node5821 = true := by
  cega

/-- The fields `13` to `24` of the node `5821` pass. -/
theorem node5821_second : fieldsCheck 13 12 5821 node5821 = true := by
  cega

/-- The stored value of the node `5822`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5822 : ℕ :=
  consChunk 288 0x80000000000000000038611c800000000000000000a455ae7ffffffffffffffffddbf91f <|
  consChunk 288 0x80000000000000000021860b7fffffffffffffffffcbe6ec7fffffffffffffffffc74129 <|
  consChunk 288 0x7fffffffffffffffffec525b80000000000000000018b74b7fffffffffffffffffe3448b <|
  consChunk 288 0x8000000000000000000aa1887ffffffffffffffffff4c5b280000000000000000015d599 <|
  consChunk 288 0x7ffffffffffffffffff715627ffffffffffffffffff982ed8000000000000000000b59a2 <|
  consChunk 288 0x7ffffffffffffffffffc45db800000000000000000091ce27fffffffffffffffffff3300 <|
  consChunk 288 0x7fffffffffffffffffff7bee8000000000000000000647837ffffffffffffffffffc5c02 <|
  consChunk 288 0x7ffffffffffffffffffc5751800000000000000000000e307ffffffffffffffffffa3566 <|
  consChunk 288 0x8000000000002e9ccfb6d2a0800000000008a8510467b5fa7fffffffffffffffffff1481 <|
  consChunk 288 0x800000000000005b926a497d80000000000000dcb42ae1d880000000000002c15cb87c94 <|
  consChunk 288 0x80000000000000c4b2b25a7f80000000000000007e207793800000000000001b91e8abe8 <|
  consChunk 288 0x80000000000000039e0a966b8000000000000005d7b59eb180000000000000120b71b77f <|
  consChunk 288 0x800000000000000001fce92d800000000000000078ce3d6e80000000000000006593b3c3 <|
  consChunk 288 0x80000000000000001f836b038000000000000000257f31278000000000000000452128b8 <|
  consChunk 288 0x800000000000000002908fd28000000000000000795a8102800000000000000006a22830 <|
  consChunk 288 0x800000000000000021448f3180000000000000000f19c07a800000000000000098e0ba92 <|
  consChunk 288 0x80000000000000000015c2048000000000000000162569ac800000000000000028a2150e <|
  0x80000000000042155d55a33a800000000000089b7397e16380000000000000000456155b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5822` pass. -/
theorem node5822_first : firstCheck 5822 node5822 = true := by
  cega

/-- The fields `13` to `24` of the node `5822` pass. -/
theorem node5822_second : fieldsCheck 13 12 5822 node5822 = true := by
  cega

/-- The stored value of the node `5823`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5823 : ℕ :=
  consChunk 288 0x8000000000000000003b52e3800000000000000000a413b57ffffffffffffffffde7dec7 <|
  consChunk 288 0x8000000000000000002430547fffffffffffffffffc996647fffffffffffffffffc4c98f <|
  consChunk 288 0x7fffffffffffffffffe9dc7880000000000000000019202d7fffffffffffffffffe0de26 <|
  consChunk 288 0x8000000000000000000bacda7ffffffffffffffffff2ee2780000000000000000017e105 <|
  consChunk 288 0x7ffffffffffffffffff5c2b87ffffffffffffffffff9c7818000000000000000000ce06b <|
  consChunk 288 0x7ffffffffffffffffffb2ea180000000000000000009b5ce7ffffffffffffffffffe7ef6 <|
  consChunk 288 0x800000000000000000002447800000000000000000072e8d7ffffffffffffffffffc8742 <|
  consChunk 288 0x7ffffffffffffffffffc2b4780000000000000000000b3ca7ffffffffffffffffff9cb6a <|
  consChunk 288 0x8000000000002e1ed477ea4380000000000890b8246854547ffffffffffffffffffe93f3 <|
  consChunk 288 0x800000000000005ab00e1d3980000000000000daa470a10380000000000002b9e72562db <|
  consChunk 288 0x80000000000000c295bafe01800000000000000096615c84800000000000001b70288210 <|
  consChunk 288 0x80000000000000039f9cc3828000000000000005d41bbc9d8000000000000011f46b5425 <|
  consChunk 288 0x80000000000000000217f45180000000000000007ddd1dbf800000000000000067ca57ae <|
  consChunk 288 0x80000000000000002107358e8000000000000000260c397c800000000000000049e82575 <|
  consChunk 288 0x800000000000000004f4e372800000000000000078362993800000000000000009083c07 <|
  consChunk 288 0x80000000000000002166b35180000000000000000ff9a118800000000000000098205c8c <|
  consChunk 288 0x8000000000000000001519d58000000000000000163fd7c3800000000000000028bf028c <|
  0x80000000000041e6190ad5bb800000000000088ef5f76b378000000000000000044b8f61

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5823` pass. -/
theorem node5823_first : firstCheck 5823 node5823 = true := by
  cega

/-- The fields `13` to `24` of the node `5823` pass. -/
theorem node5823_second : fieldsCheck 13 12 5823 node5823 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
