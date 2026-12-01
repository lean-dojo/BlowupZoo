/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0864
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7008` to `7015` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7008` to `7015`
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

* `node7008` to `node7015`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7008_first`, `_second` to `node7015_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7008`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7008 : ℕ :=
  consChunk 288 0x8000000000003d6b97f3de2c800000000000584e37f776a77fffffffffffc87530ad2323 <|
  consChunk 288 0x80000000000018876af53f587fffffffffffdbef6fa332437fffffffffffde7184e48af9 <|
  consChunk 288 0x7fffffffffffed501cac7134800000000000058a37e7595f7fffffffffffed4356c3911e <|
  consChunk 288 0x7fffffffffffff00235900d27fffffffffffefdd376ec119800000000000078b5466c2ff <|
  consChunk 288 0x7ffffffffffff47a589f40ea7ffffffffffffcc40969b9b680000000000003c77879a37a <|
  consChunk 288 0x80000000000000d50fbd76b18000000000000306d83fd86a80000000000002cc27338fa0 <|
  consChunk 288 0x7ffffffffffffbc58cdc3abf800000000000085dd2e85b637ffffffffffffed4eb45262d <|
  consChunk 288 0x7ffffffffffffb3ef5d8ca8c8000000000000050a85b25757ffffffffffffedab63d831d <|
  consChunk 288 0x80000000a8727e69ba996edd800000004101aab344dc1b757fffffffffffff410eeaae88 <|
  consChunk 288 0x8000000019ca1205183dce3180000000193891242dee01068000000044c5ed66cf0e30ac <|
  consChunk 288 0x8000000000c8ba438b7e5ca780000000093467835f63672c800000000a99cee9a50db7fc <|
  consChunk 288 0x80000000022e5a3fb550282380000000031ad6106bcc607c800000000489e90da496632f <|
  consChunk 288 0x800000000056b7d7a3ad7f76800000000160565e4be6f4c380000000001c9b254a52d8bd <|
  consChunk 288 0x80000000007b552e6fef7f81800000000025f80a3e38f41f8000000000e09b6bd2f0f662 <|
  consChunk 288 0x800000000069dc3e945785848000000000246c9fab6387718000000000300a17c9364f40 <|
  consChunk 288 0x80000000000dc72d59db589880000000003fa47dd1c68dbf80000000003509befcfc4821 <|
  consChunk 288 0x80000000000008652ce0ae6380000000000b9c12c0dd3e6a80000000002ec69e5da16edb <|
  0x800000000005c000a6365adf800000000005fa537ccc00f480000000000000022ca8a116

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7008` pass. -/
theorem node7008_first : firstCheck 7008 node7008 = true := by
  cega

/-- The fields `13` to `24` of the node `7008` pass. -/
theorem node7008_second : fieldsCheck 13 12 7008 node7008 = true := by
  cega

/-- The stored value of the node `7009`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7009 : ℕ :=
  consChunk 288 0x800000000000400c652b1aa88000000000005cb9d84c0cd97fffffffffffc6799f34bb6d <|
  consChunk 288 0x80000000000019de1133c6847fffffffffffda77efc520c77fffffffffffdc9c04c3cb74 <|
  consChunk 288 0x7fffffffffffec6067a8238780000000000005fddd5648be7fffffffffffec91fad2097f <|
  consChunk 288 0x7fffffffffffff37cbfc05a67fffffffffffef2e545b897080000000000007dd2df029ff <|
  consChunk 288 0x7ffffffffffff3f360566c507ffffffffffffc8ec611386580000000000003d40a1ed74c <|
  consChunk 288 0x80000000000000f354dba814800000000000033b1eebbe8780000000000002c74422865b <|
  consChunk 288 0x7ffffffffffffbb616c78f2c80000000000008b81c9056de7ffffffffffffebc7109afff <|
  consChunk 288 0x7ffffffffffffb11265029ef80000000000000323cacdfdb7ffffffffffffec1b628d598 <|
  consChunk 288 0x80000000b028e96af35a582880000000448eb64cb0943e5a7fffffffffffff20fa0b82ef <|
  consChunk 288 0x800000001b061a25d5afda72800000001a5082be0b6aca5c8000000047fbe3168def7329 <|
  consChunk 288 0x8000000000d202f4be918dcd8000000009a32b314069be63800000000b11e86dd0a93b94 <|
  consChunk 288 0x8000000002482f2cc4ba4e6080000000033f34a08e90f5068000000004befe7b655a8278 <|
  consChunk 288 0x80000000005a9aab1d76a1ed80000000016fc5231f84ca3f80000000001ca95f8fd8fb6b <|
  consChunk 288 0x80000000008084b8314406c18000000000274b261a1a9f508000000000ebfb02ce1b50f8 <|
  consChunk 288 0x80000000006f6b6fd617882b800000000025e771615f1845800000000031ebd301c30bd4 <|
  consChunk 288 0x80000000000e0708eb3278eb800000000041f274bb0117ae800000000036f5db68a94aec <|
  consChunk 288 0x80000000000008be632212b280000000000bceea170041ca80000000003133470e549552 <|
  0x800000000005e03a0e4a1a158000000000061f543668e77480000000000000023a589824

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7009` pass. -/
theorem node7009_first : firstCheck 7009 node7009 = true := by
  cega

/-- The fields `13` to `24` of the node `7009` pass. -/
theorem node7009_second : fieldsCheck 13 12 7009 node7009 = true := by
  cega

/-- The stored value of the node `7010`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7010 : ℕ :=
  consChunk 288 0x80000000000042b7b0a09773800000000000613bf0d5154f7fffffffffffc483a797107c <|
  consChunk 288 0x8000000000001b3f288ea2e07fffffffffffd8fd4547761d7fffffffffffdab9e0960111 <|
  consChunk 288 0x7fffffffffffeb69d54759bd8000000000000676a4c0a9e07fffffffffffebe1646f4a68 <|
  consChunk 288 0x7fffffffffffff74f75532c87fffffffffffee7be079b6c6800000000000082e8cf63327 <|
  consChunk 288 0x7ffffffffffff368ebf480a17ffffffffffffc579d6d419b80000000000003dd50931813 <|
  consChunk 288 0x800000000000011475108e4c80000000000003714222e70380000000000002bf6baf41a8 <|
  consChunk 288 0x7ffffffffffffba8ed28f08f80000000000009140672b90d7ffffffffffffea2f5caec4c <|
  consChunk 288 0x7ffffffffffffae332e79cc9800000000000001046ed2b297ffffffffffffea7a443fef8 <|
  consChunk 288 0x80000000b864f7d08fb4e6798000000048651593f7dc05c27ffffffffffffefdf840a2bd <|
  consChunk 288 0x800000001c58aa8bae8fb12a800000001b7a8a349f02ffe6800000004b69e8ba4601b2a3 <|
  consChunk 288 0x8000000000dbf060c242d283800000000a19f9aeb962a562800000000b91938e88c8ffd8 <|
  consChunk 288 0x8000000002637b733741f15a800000000366410a8f9f996e8000000004f75eac093a3c52 <|
  consChunk 288 0x80000000005ec5166e74a74380000000018053e88061107380000000001cc2a5ce12339e <|
  consChunk 288 0x800000000086123a9a777eb2800000000028b40783d3822c8000000000f8013bdfdec73b <|
  consChunk 288 0x8000000000754b3f6f6e67108000000000277eda4d3b72b0800000000033ef2989ae4ed3 <|
  consChunk 288 0x80000000000e4a5aa438978c800000000044685673d5a620800000000038f772b706a79a <|
  consChunk 288 0x800000000000091bc0c953ee80000000000c052d9d4217c3800000000033c8000546cabd <|
  0x8000000000060116fb9cf5e3800000000006452f431aeec5800000000000000248777178

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7010` pass. -/
theorem node7010_first : firstCheck 7010 node7010 = true := by
  cega

/-- The fields `13` to `24` of the node `7010` pass. -/
theorem node7010_second : fieldsCheck 13 12 7010 node7010 = true := by
  cega

/-- The stored value of the node `7011`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7011 : ℕ :=
  consChunk 288 0x800000000000456ac68c688b80000000000065d013ecb0937fffffffffffc297cfc5e5b3 <|
  consChunk 288 0x8000000000001ca9fc9d17157fffffffffffd781698e76a67fffffffffffd8cc62c75ce1 <|
  consChunk 288 0x7fffffffffffea6ce91a635180000000000006f48087e59e7fffffffffffeb32dec1d0c2 <|
  consChunk 288 0x7fffffffffffffb802508a587fffffffffffedc66267b63d800000000000087ec4ba09ad <|
  consChunk 288 0x7ffffffffffff2db49234b557ffffffffffffc1ea715a41580000000000003e2b1c7cf40 <|
  consChunk 288 0x8000000000000138af536e6a80000000000003a9261f401380000000000002b44140aa57 <|
  consChunk 288 0x7ffffffffffffb9e719b6258800000000000097144e3e8f07ffffffffffffe88835cda82 <|
  consChunk 288 0x7ffffffffffffab55ae7f8d67fffffffffffffea7c8c71e87ffffffffffffe8c8c06f6b7 <|
  consChunk 288 0x80000000c1350a07f0e1f29e800000004c8e297c730a6bbb7ffffffffffffed7d23e69ad <|
  consChunk 288 0x800000001dc45e3033d3f247800000001cb87b2e99f54ee4800000004f1632dc993a40e3 <|
  consChunk 288 0x8000000000e69118d81150f3800000000a99c72f501e69dc800000000c198a3e137c72d3 <|
  consChunk 288 0x800000000280618b5c0308bd8000000003904d2fdababd9280000000053359b5036529b7 <|
  consChunk 288 0x8000000000633ef8a8171e5e800000000192258bbbf81d0680000000001ce92c518d5cad <|
  consChunk 288 0x80000000008c0843e05ae0be80000000002a35ab92097443800000000104bc2dd5cd9010 <|
  consChunk 288 0x80000000007b82e4b6633ad68000000000293651ff3d634c80000000003617d275ba4968 <|
  consChunk 288 0x80000000000e91dcb1e12e938000000000470aca0880df4080000000003b111e38b0b653 <|
  consChunk 288 0x800000000000097d74ebb13f80000000000c3f8b739e7f6f8000000000368949380fd9d2 <|
  0x80000000000623657c43d657800000000006780ce911c02880000000000000025708e8f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7011` pass. -/
theorem node7011_first : firstCheck 7011 node7011 = true := by
  cega

/-- The fields `13` to `24` of the node `7011` pass. -/
theorem node7011_second : fieldsCheck 13 12 7011 node7011 = true := by
  cega

/-- The stored value of the node `7012`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7012 : ℕ :=
  consChunk 288 0x80000000000048226972a21e8000000000006a70dd7f208b7fffffffffffc0bb5c030838 <|
  consChunk 288 0x8000000000001e1da421bba87fffffffffffd606b1f65d077fffffffffffd6d529de6fc8 <|
  consChunk 288 0x7fffffffffffe96a4afabc9e8000000000000777552750577fffffffffffea87eb1857f2 <|
  consChunk 288 0x80000000000000014c8c65bb7fffffffffffed0e7dae65cb80000000000008cd0be9ac8f <|
  consChunk 288 0x7ffffffffffff24ad8e32ed97ffffffffffffbe4033d2e8880000000000003e380aad087 <|
  consChunk 288 0x800000000000016047360c7380000000000003e2a5b0c53680000000000002a55f924873 <|
  consChunk 288 0x7ffffffffffffb97102ff02780000000000009cf7d490cbd7ffffffffffffe6d28004dbf <|
  consChunk 288 0x7ffffffffffffa87e7c1111d7fffffffffffffc08eececd87ffffffffffffe707e071d99 <|
  consChunk 288 0x80000000caaa00fbee8144f48000000051150002651417277ffffffffffffeae4dac9b03 <|
  consChunk 288 0x800000001f4c3f306784b26c800000001e0c76dc0c9dc229800000005307fc112ab5b080 <|
  consChunk 288 0x8000000000f1f5ead90d108a800000000b23af8849a12114800000000caaa4cd85abf2dc <|
  consChunk 288 0x80000000029f0a44e0793d728000000003bdb7cd177fbfdb8000000005734cfea3066216 <|
  consChunk 288 0x800000000068117b8395d29c8000000001a562251362017b80000000001d1f45f2881baa <|
  consChunk 288 0x800000000092730637414a0e80000000002bd38b45fd9afa8000000001123c8b984a93a0 <|
  consChunk 288 0x8000000000821b009e55088b80000000002b11e3f9eba86580000000003869ed317708fa <|
  consChunk 288 0x80000000000ede5b6c4ba096800000000049df2ac5f8fcf680000000003d4600ffb4f0b9 <|
  consChunk 288 0x80000000000009e3af70fd0f80000000000c7ec97ccf84ec8000000000397c80cf3333e6 <|
  0x8000000000064a73f83a8c49800000000006b01ebc527ffb80000000000000026610c976

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7012` pass. -/
theorem node7012_first : firstCheck 7012 node7012 = true := by
  cega

/-- The fields `13` to `24` of the node `7012` pass. -/
theorem node7012_second : fieldsCheck 13 12 7012 node7012 = true := by
  cega

/-- The stored value of the node `7013`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7013 : ℕ :=
  consChunk 288 0x8000000000004adac1fe10998000000000006f17d40f04f37fffffffffffbef4639980b1 <|
  consChunk 288 0x8000000000001f98fa0711eb7fffffffffffd48fda30d6eb7fffffffffffd4d633757bb9 <|
  consChunk 288 0x7fffffffffffe862cbafec5280000000000007fef72081a47fffffffffffe9e246b6669f <|
  consChunk 288 0x800000000000005137efc42a7fffffffffffec54f6190d068000000000000918798e9526 <|
  consChunk 288 0x7ffffffffffff1b811e235b37ffffffffffffba7dbf5d07980000000000003defb7beaf9 <|
  consChunk 288 0x800000000000018b8504df9c800000000000041d90f1c19a8000000000000292581baa84 <|
  consChunk 288 0x7ffffffffffffb9340391ad28000000000000a2e446ee2d67ffffffffffffe50f7190e50 <|
  consChunk 288 0x7ffffffffffffa5b2e17738a7fffffffffffff922b877dff7ffffffffffffe5390b8884b <|
  consChunk 288 0x80000000d4d7cdf7f57c7b23800000005606aaf6a9a2ba297ffffffffffffe812d2b070c <|
  consChunk 288 0x8000000020f3dcb0bb8a5ee2800000001f78fdaccf23fce6800000005747b96dbb49142d <|
  consChunk 288 0x8000000000fe327d34e6a25d800000000bb8fd9103cdc2ac800000000d45e11ca1572976 <|
  consChunk 288 0x8000000002bfa655e02cd6a68000000003eeeed0e5753e6e8000000005b7a6729c964d76 <|
  consChunk 288 0x80000000006d475a9a8750fd8000000001ba37e0cdbeb08380000000001d6763a8f7499e <|
  consChunk 288 0x80000000009960ae19cf726980000000002d91abde8197468000000001209653456965dd <|
  consChunk 288 0x8000000000891df693edac9680000000002d164ddb05ac7a80000000003aea0c550a4da1 <|
  consChunk 288 0x80000000000f30b3e870ce7e80000000004cebab2a5c94d980000000003f99e01e343f15 <|
  consChunk 288 0x8000000000000a4ea0da4cf280000000000cc3c7285e830a80000000003ca8130e10d26a <|
  0x800000000006726d83bd3d39800000000006eb662d59f59280000000000000027592e9ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7013` pass. -/
theorem node7013_first : firstCheck 7013 node7013 = true := by
  cega

/-- The fields `13` to `24` of the node `7013` pass. -/
theorem node7013_second : fieldsCheck 13 12 7013 node7013 = true := by
  cega

/-- The stored value of the node `7014`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7014 : ℕ :=
  consChunk 288 0x8000000000004d8f4db4180b80000000000073bd4782f9dd7fffffffffffbd49e6c78468 <|
  consChunk 288 0x800000000000211a95ac097d7fffffffffffd3200f639ce07fffffffffffd2d1e82c79e0 <|
  consChunk 288 0x7fffffffffffe7576a0f47b1800000000000088b28ae06b77fffffffffffe943f1157c40 <|
  consChunk 288 0x80000000000000a828165ca77fffffffffffeb9ab35fdb7f800000000000096001b15a75 <|
  consChunk 288 0x7ffffffffffff12383103ab47ffffffffffffb6a668b1bdf80000000000003d449fe6994 <|
  consChunk 288 0x80000000000001bab5efb6f68000000000000459abd6c15c800000000000027ab28463d7 <|
  consChunk 288 0x7ffffffffffffb93850ce7bf8000000000000a8d1cbad7807ffffffffffffe3409f0ad51 <|
  consChunk 288 0x7ffffffffffffa2f8edeb2fd7fffffffffffff5efc18d2637ffffffffffffe35e14888f5 <|
  consChunk 288 0x80000000dfd623d2f17b6e7e800000005b72a7bfa9d98fb87ffffffffffffe5030683d76 <|
  consChunk 288 0x8000000022bf655ee48977f0800000002101058fbe81f418800000005bdf5a24dedf4fa3 <|
  consChunk 288 0x80000000010b5e1a3556f5a5800000000c5b341587afab59800000000dec6bb91bc07a60 <|
  consChunk 288 0x8000000002e2704cf823a452800000000424723e8566635e800000000600e8852159fe31 <|
  consChunk 288 0x800000000072ed3a975bea2c8000000001d0dc089af746e380000000001dc418209308c0 <|
  consChunk 288 0x8000000000a0e1cf21b8ff3e80000000002f74af46f56e7b80000000012fe1aaa54145ae <|
  consChunk 288 0x800000000090985a7cf1c92b80000000002f4923e9ee137d80000000003d9d452ef38164 <|
  consChunk 288 0x80000000000f89d21db78af780000000005037812cb95325800000000042113cfd50934c <|
  consChunk 288 0x8000000000000abe79fe59ea80000000000d0f7ea66c97d880000000004013b3e5592d08 <|
  0x8000000000069b4d088ab03e8000000000072a23b2f3570f8000000000000002859329d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7014` pass. -/
theorem node7014_first : firstCheck 7014 node7014 = true := by
  cega

/-- The fields `13` to `24` of the node `7014` pass. -/
theorem node7014_second : fieldsCheck 13 12 7014 node7014 = true := by
  cega

/-- The stored value of the node `7015`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7015 : ℕ :=
  consChunk 288 0x800000000000503acc95c85a80000000000078582dfee5257fffffffffffbbc3e5b34a82 <|
  consChunk 288 0x80000000000022a0c28497667fffffffffffd1bafbfb528b7fffffffffffd0cb2883a502 <|
  consChunk 288 0x7fffffffffffe6495897a5db800000000000091b9737f20c7fffffffffffe8af32917d0b <|
  consChunk 288 0x8000000000000106818c95547fffffffffffeae0c5269b8f80000000000009a271b65e98 <|
  consChunk 288 0x7ffffffffffff08dd67044027ffffffffffffb2be4f05bfb80000000000003c27b89d3fc <|
  consChunk 288 0x80000000000001ee2c3bd19f8000000000000496ac986b67800000000000025dec2aae06 <|
  consChunk 288 0x7ffffffffffffb986eb7f1ce8000000000000aeb743903977ffffffffffffe1680837493 <|
  consChunk 288 0x7ffffffffffffa05787b33167fffffffffffff26a6d60ab17ffffffffffffe1794946ea9 <|
  consChunk 288 0x80000000ebc14f715eac4bcd80000000616b5a865e83789a7ffffffffffffe1b144b6905 <|
  consChunk 288 0x8000000024b3c7495d62de918000000022a8159a93d190248000000060da9406f52d37f9 <|
  consChunk 288 0x80000000011994b573747e4b800000000d0c18975e4ac9ba800000000e9fab4e91d90b3c <|
  consChunk 288 0x800000000307aef86c919ab880000000045ed7b1d869154180000000064faf425a4ab1e3 <|
  consChunk 288 0x800000000079121379c33d2b8000000001e98c43598af19a80000000001e38209eec8743 <|
  consChunk 288 0x8000000000a909eba0707f6a80000000003181e4343dd9b78000000001403bf1e7d68cc5 <|
  consChunk 288 0x8000000000989977ca8231ec800000000031b0fd4960ddd480000000004089444d2a0f94 <|
  consChunk 288 0x80000000000feaae9bb17c28800000000053cb1d921dc1e8800000000044b171808f89f9 <|
  consChunk 288 0x8000000000000b336bbae86680000000000d63055a764548800000000043c8a398238a15 <|
  0x800000000006c50b677e48568000000000076c9bc84a8c22800000000000000296156d25

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7015` pass. -/
theorem node7015_first : firstCheck 7015 node7015 = true := by
  cega

/-- The fields `13` to `24` of the node `7015` pass. -/
theorem node7015_second : fieldsCheck 13 12 7015 node7015 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
