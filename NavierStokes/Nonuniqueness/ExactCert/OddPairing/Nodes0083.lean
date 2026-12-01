/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0071
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `664` to `671` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `664` to `671`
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

* `node0664` to `node0671`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0664_first`, `_second` to `node0671_first`, `_second`: the two tests of a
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

/-- The stored value of the node `664`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0664 : ℕ :=
  consChunk 288 0x80000000000001f2c46c748380000000000002c9defc6aac80000000000002f4cb31447c <|
  consChunk 288 0x8000000000000195eef216ea7fffffffffffffc80ca9bb4a8000000000000194506bf627 <|
  consChunk 288 0x80000000000000a2e7fd68987fffffffffffffa7e45246858000000000000053809a77b6 <|
  consChunk 288 0x7ffffffffffffff264fa973f7fffffffffffffcb2faf2509800000000000010fe6fdfc3c <|
  consChunk 288 0x7fffffffffffffb489adf4b97fffffffffffffe977a6a50e7fffffffffffff348229664a <|
  consChunk 288 0x7fffffffffffff708fa8c8018000000000000046396ac3ec7fffffffffffffd68ab1e249 <|
  consChunk 288 0x7fffffffffffff8af53b73af7fffffffffffff9ca861e8787ffffffffffffffa3935b71c <|
  consChunk 288 0x7fffffffffffffb8b2c3d0a980000000000000215ee97b34800000000000001d99f85224 <|
  consChunk 288 0x80000000006dae99fa8aec048000000003b160142d197fe57fffffffffffff8f5a4a2768 <|
  consChunk 288 0x8000000000060dc9eb7af8cd8000000000db6756230908748000000000a3c0eca90c66be <|
  consChunk 288 0x80000000000f3fc28584d4d780000000001142edf17ddf9b80000000006ddb2484f8d60a <|
  consChunk 288 0x8000000000068eed2bdeda4780000000003754a510f0c4b2800000000023d77c9430595d <|
  consChunk 288 0x8000000000015396cc58369780000000002e52927a99639980000000000186704ee600c1 <|
  consChunk 288 0x80000000000ca9cb057f777a8000000000043eafa18f863880000000000fb96994a1cbb0 <|
  consChunk 288 0x8000000000103c7ff80f075b8000000000063053fcb29d7d80000000001340575fe1770c <|
  consChunk 288 0x80000000000344e2c113958a800000000006e0ff1f31961e80000000000cc2af14e4e8d9 <|
  consChunk 288 0x8000000000000024eb84f5d280000000000d357f1eff1d28800000000005f4b91d2f1870 <|
  0x8000000000011dd53128dffa8000000000008f186bff84cd800000000000000059d5d528

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `664` pass. -/
theorem node0664_first : firstCheck 664 node0664 = true := by
  cega

/-- The fields `13` to `24` of the node `664` pass. -/
theorem node0664_second : fieldsCheck 13 12 664 node0664 = true := by
  cega

/-- The stored value of the node `665`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0665 : ℕ :=
  consChunk 288 0x80000000000001f513ebdbaa80000000000002d8365a6d5180000000000002f7d4ac9e43 <|
  consChunk 288 0x8000000000000199450962a87fffffffffffffc0f1dd03138000000000000198dfd77292 <|
  consChunk 288 0x800000000000009f2c3395317fffffffffffffa63bb3c7d480000000000000591d1b3a52 <|
  consChunk 288 0x7fffffffffffffef393367b97fffffffffffffd045784bf780000000000001159a83bc81 <|
  consChunk 288 0x7fffffffffffffade382e5d67fffffffffffffe9802fe8d17fffffffffffff341f07b8ba <|
  consChunk 288 0x7fffffffffffff732e5cedf680000000000000465629ace37fffffffffffffd3e6a5b82e <|
  consChunk 288 0x7fffffffffffff8af5f263e07fffffffffffff976eba19177ffffffffffffff94986fdf5 <|
  consChunk 288 0x7fffffffffffffb782fddfcd800000000000002695d34d8e8000000000000019c51cfd47 <|
  consChunk 288 0x80000000006f77282b6d64b68000000003b0ca612d13a23a7fffffffffffff8f751da033 <|
  consChunk 288 0x800000000005f5a0ffccaf948000000000dd124ef553e0018000000000a16ad1a02ed4b9 <|
  consChunk 288 0x80000000000f7aa575093bcc8000000000126e175376b70c80000000006d297bfab25b93 <|
  consChunk 288 0x8000000000066141a568e12380000000003868d49095b2038000000000225636872a8763 <|
  consChunk 288 0x800000000001517de8e97e3980000000002dabe626fb7aee800000000001b1e1e839bd5c <|
  consChunk 288 0x80000000000ccd3c93571e018000000000045399962427ff800000000010886a1dd0a798 <|
  consChunk 288 0x800000000011001b350d71a580000000000635fee02e413c80000000001229fd1a9f2501 <|
  consChunk 288 0x80000000000386d53fe91b36800000000006d5ea4654cca280000000000c83f01a3621fd <|
  consChunk 288 0x8000000000000025bc19ead280000000000cedba210e3ff080000000000613c2746e16bc <|
  0x8000000000011e28d5b1e2ee8000000000008f18609e979b80000000000000005ac86bea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `665` pass. -/
theorem node0665_first : firstCheck 665 node0665 = true := by
  cega

/-- The fields `13` to `24` of the node `665` pass. -/
theorem node0665_second : fieldsCheck 13 12 665 node0665 = true := by
  cega

/-- The stored value of the node `666`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0666 : ℕ :=
  consChunk 288 0x80000000000001f7653dca3e80000000000002e6d8cb06f180000000000002fac9138663 <|
  consChunk 288 0x800000000000019c8e6af9e87fffffffffffffb9ad2ea87f800000000000019d686b0b0b <|
  consChunk 288 0x800000000000009b3e6bc0267fffffffffffffa49a48a2e6800000000000005ec1a144dc <|
  consChunk 288 0x7fffffffffffffec125d99547fffffffffffffd57f622d58800000000000011b3f13e088 <|
  consChunk 288 0x7fffffffffffffa7289666507fffffffffffffe98b1762077fffffffffffff33f2c18982 <|
  consChunk 288 0x7fffffffffffff7603f017b58000000000000046506ea07f7fffffffffffffd14dcb137a <|
  consChunk 288 0x7fffffffffffff8b2107b4ae7fffffffffffff924de2014b7ffffffffffffff854a0f041 <|
  consChunk 288 0x7fffffffffffffb6848fe87e800000000000002bd66aedef8000000000000015c386d9ae <|
  consChunk 288 0x80000000007144e78959f7138000000003b0346de6c49b517fffffffffffff8fc74b0449 <|
  consChunk 288 0x800000000005eb0d10dae9ea8000000000deb426942528a280000000009f1800abb49c92 <|
  consChunk 288 0x80000000000fb3d665a4a574800000000013a223c97eac6780000000006c6bd89e6c7288 <|
  consChunk 288 0x800000000006415d5154b601800000000039708aa74b66d8800000000020d7a6cbdd8fce <|
  consChunk 288 0x8000000000014f8309a1fa3380000000002cf42d6edf08df800000000001e15042bb29a4 <|
  consChunk 288 0x80000000000cee635d49f4a280000000000469abac6b5e2480000000001162396c6bc7c5 <|
  consChunk 288 0x800000000011c0a3607592188000000000063bf1bfa1a7dc80000000001113af4c884cb7 <|
  consChunk 288 0x800000000003d2175032c64c800000000006d07fa963a7bd80000000000c3e788fe42337 <|
  consChunk 288 0x800000000000002691d9500d80000000000c9d26755d9e478000000000062e9d3b139623 <|
  0x8000000000011e7f950e409d8000000000008f181168979580000000000000005bbc792e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `666` pass. -/
theorem node0666_first : firstCheck 666 node0666 = true := by
  cega

/-- The fields `13` to `24` of the node `666` pass. -/
theorem node0666_second : fieldsCheck 13 12 666 node0666 = true := by
  cega

/-- The stored value of the node `667`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0667 : ℕ :=
  consChunk 288 0x80000000000001f9b87a90e680000000000002f5c7f9713b80000000000002fda74ea07a <|
  consChunk 288 0x800000000000019fcaae42c67fffffffffffffb23e1055ea80000000000001a1e995f4c3 <|
  consChunk 288 0x80000000000000971e1cfc6c7fffffffffffffa3008d41c380000000000000646d77a6c8 <|
  consChunk 288 0x7fffffffffffffe8f19da7d77fffffffffffffdadcd5e4bb8000000000000120d36f8690 <|
  consChunk 288 0x7fffffffffffffa05a92d91c7fffffffffffffe9983f59e67fffffffffffff33fe87dd9a <|
  consChunk 288 0x7fffffffffffff791033b6058000000000000046277a1fed7fffffffffffffcec134f139 <|
  consChunk 288 0x7fffffffffffff8b772161697fffffffffffff8d48c1f8897ffffffffffffff75a804cff <|
  consChunk 288 0x7fffffffffffffb5b91c83de80000000000000311e5caba1800000000000001196647a94 <|
  consChunk 288 0x800000000073181c3e8b928f8000000003af9dd21b929b9d7fffffffffffff9051cc7eeb <|
  consChunk 288 0x800000000005ee2e915087b28000000000e04c786240bc6d80000000009cc8c386747b1f <|
  consChunk 288 0x80000000000feb3f05bc37bf800000000014de8ce914e63780000000006ba29093a540d9 <|
  consChunk 288 0x8000000000062f949d7d83c080000000003a6b369bafdc9180000000001f5c82c2ba1f52 <|
  consChunk 288 0x8000000000014da7087fbf8780000000002c2bf4442844a78000000000021464a6ebaa13 <|
  consChunk 288 0x80000000000d0d69a341753c80000000000480a06a1aa907800000000012463dc66425a1 <|
  consChunk 288 0x8000000000127cd54c49861d800000000006422b392436b580000000000ffe9354dff3f9 <|
  consChunk 288 0x800000000004260c3949e173800000000006d1357025d9b280000000000bf2a8992f9f1c <|
  consChunk 288 0x80000000000000276ce81e3c80000000000c444eb323c3938000000000064548a99fbc9c <|
  0x8000000000011ed67c4827b88000000000008f178748ee6f80000000000000005cb1ef85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `667` pass. -/
theorem node0667_first : firstCheck 667 node0667 = true := by
  cega

/-- The fields `13` to `24` of the node `667` pass. -/
theorem node0667_second : fieldsCheck 13 12 667 node0667 = true := by
  cega

/-- The stored value of the node `668`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0668 : ℕ :=
  consChunk 288 0x80000000000001fc0d1f90cf800000000000030505002f6c80000000000003006ed495e1 <|
  consChunk 288 0x80000000000001a2f8f08c357fffffffffffffaaa47392b980000000000001a6634dacda <|
  consChunk 288 0x8000000000000092cb27efe87fffffffffffffa16eda98a8800000000000006a204f1e93 <|
  consChunk 288 0x7fffffffffffffe5d7ef2d627fffffffffffffe05d7662cc800000000000012655fbb125 <|
  consChunk 288 0x7fffffffffffff997b654ecb7fffffffffffffe9a7864cbf7fffffffffffff344344ae1b <|
  consChunk 288 0x7fffffffffffff7c5309d36f8000000000000045da7a3c0d7fffffffffffffcc420eaa92 <|
  consChunk 288 0x7fffffffffffff8bf8bfed557fffffffffffff8862224a2f7ffffffffffffff65b2118d3 <|
  consChunk 288 0x7fffffffffffffb522395b0480000000000000366b302690800000000000000d3f150005 <|
  consChunk 288 0x800000000074f0ab4aa816fc8000000003af073decfeacfc7fffffffffffff911592d09f <|
  consChunk 288 0x800000000005ff269a965bb98000000000e1db5af08e7f9e80000000009a7cee75d05bb8 <|
  consChunk 288 0x80000000001020cf7c07002680000000001622e30025dfbc80000000006acdb1e563de2f <|
  consChunk 288 0x8000000000062c2c1e90647580000000003b582a1363bd6f80000000001de59ff7e8d0c4 <|
  consChunk 288 0x8000000000014beaa58d418480000000002b53ea83e67c0e8000000000024acadf3182f3 <|
  consChunk 288 0x80000000000d2a7c407d4ed98000000000049831df07b07e80000000001333c9fc31e2bf <|
  consChunk 288 0x800000000013337a7d13fc7080000000000648a9a16f859e80000000000eebc3010b908d <|
  consChunk 288 0x80000000000482071954ce52800000000006d876ea15913b80000000000ba0ec55d2b815 <|
  consChunk 288 0x80000000000000284d6c740b80000000000be3c95940f6af80000000000657d246548280 <|
  0x8000000000011f2d8d76e59f8000000000008f16e8888b1b80000000000000005da8ad8e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `668` pass. -/
theorem node0668_first : firstCheck 668 node0668 = true := by
  cega

/-- The fields `13` to `24` of the node `668` pass. -/
theorem node0668_second : fieldsCheck 13 12 668 node0668 = true := by
  cega

/-- The stored value of the node `669`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0669 : ℕ :=
  consChunk 288 0x80000000000001fe6228bb6a80000000000003149085e11480000000000003031f92eb9a <|
  consChunk 288 0x80000000000001a617e985777fffffffffffffa2e0b4a44580000000000001aad5f5807f <|
  consChunk 288 0x800000000000008e45c6ce597fffffffffffff9fe56c30c7800000000000006fda2bf156 <|
  consChunk 288 0x7fffffffffffffe2c62bdec37fffffffffffffe60115213f800000000000012bc4d08935 <|
  consChunk 288 0x7fffffffffffff928d34e42b7fffffffffffffe9b8c6e3ae7fffffffffffff34c1a4b12b <|
  consChunk 288 0x7fffffffffffff7fcc5e681b8000000000000045688fc2337fffffffffffffc9d1982996 <|
  consChunk 288 0x7fffffffffffff8ca640bec67fffffffffffff839cb01c457ffffffffffffff5567e755a <|
  consChunk 288 0x7fffffffffffffb4c16b76fb800000000000003bba4c53a48000000000000008bf251c1a <|
  consChunk 288 0x800000000076ce21004a8aa88000000003ae7257b2c23e707fffffffffffff9213818192 <|
  consChunk 288 0x8000000000061e114e86c9878000000000e361550d3c26aa80000000009833f18b97accc <|
  consChunk 288 0x800000000010547dd61b897c8000000000176eceb2e731d5800000000069ed0b63970ac2 <|
  consChunk 288 0x800000000006375b6dbd05ce80000000003c369c643f015680000000001c73ecf7870014 <|
  consChunk 288 0x8000000000014a4ea521304d80000000002a6cdfba5463b48000000000028432766e108e <|
  consChunk 288 0x80000000000d45ca2cc90c27800000000004b019bfb26ac28000000000142a1d337f27e7 <|
  consChunk 288 0x800000000013e36b1689a7fa8000000000064f6b6c5c2a9180000000000ddc4dc08f47f5 <|
  consChunk 288 0x800000000004e54b8696e0ca800000000006e6a2ff301e1280000000000b49ba5c245408 <|
  consChunk 288 0x8000000000000029338d9feb80000000000b7c385773ca7c8000000000066655d7baf6d2 <|
  0x8000000000011f84ca1eef0a8000000000008f16668785c880000000000000005ea08904

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `669` pass. -/
theorem node0669_first : firstCheck 669 node0669 = true := by
  cega

/-- The fields `13` to `24` of the node `669` pass. -/
theorem node0669_second : fieldsCheck 13 12 669 node0669 = true := by
  cega

/-- The stored value of the node `670`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0670 : ℕ :=
  consChunk 288 0x8000000000000200b646526480000000000003246af5bb218000000000000305b9badd02 <|
  consChunk 288 0x80000000000001a92615ccb67fffffffffffff9af36e0b3780000000000001af422d3303 <|
  consChunk 288 0x80000000000000898e6ae40d7fffffffffffff9e646d341080000000000000759b403bec <|
  consChunk 288 0x7fffffffffffffdfbd1b07fd7fffffffffffffebc799dba480000000000001311dd8df90 <|
  consChunk 288 0x7fffffffffffff8b92509fe57fffffffffffffe9cbd84bb37fffffffffffff357a2c4b5a <|
  consChunk 288 0x7fffffffffffff837c196ee18000000000000044d0d8b1997fffffffffffffc7711d9829 <|
  consChunk 288 0x7fffffffffffff8d7fe46c257fffffffffffff7efb08c84f7ffffffffffffff44c92c573 <|
  consChunk 288 0x7fffffffffffffb49821d5fc800000000000004108ff7e3b800000000000000418488754 <|
  consChunk 288 0x800000000078afcb8044fc008000000003ade1645425db777fffffffffffff934c67feb4 <|
  consChunk 288 0x8000000000064b01817721988000000000e4df3a3c58e96d800000000095ecff8df05471 <|
  consChunk 288 0x80000000001086444275cf10800000000018c20c2b0ee8fd8000000000690044139e80c5 <|
  consChunk 288 0x80000000000651503efae39580000000003d05b5ca21308e80000000001b0864891b19ae <|
  consChunk 288 0x80000000000148d3e809ef7980000000002977bae2324480800000000002c04eb34373d7 <|
  consChunk 288 0x80000000000d5f84b82a0079800000000004c8120ea0d997800000000015286462c82095 <|
  consChunk 288 0x8000000000148b8dfd892642800000000006566f89b15e3280000000000cd13b278cccf7 <|
  consChunk 288 0x8000000000054f0ee21a9dd4800000000006fc0a8cc13d5580000000000aed9184c617e5 <|
  consChunk 288 0x800000000000002a1f742a4080000000000b0e49104d89d180000000000670fd787c8a9a <|
  0x8000000000011fdc3313cd068000000000008f164c3358a280000000000000005f9944ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `670` pass. -/
theorem node0670_first : firstCheck 670 node0670 = true := by
  cega

/-- The fields `13` to `24` of the node `670` pass. -/
theorem node0670_second : fieldsCheck 13 12 670 node0670 = true := by
  cega

/-- The stored value of the node `671`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0671 : ℕ :=
  consChunk 288 0x80000000000002030824458b800000000000033494c8787280000000000003083d7c3b1a <|
  consChunk 288 0x80000000000001ac21ef25417fffffffffffff92dd3d707c80000000000001b3a8908bba <|
  consChunk 288 0x8000000000000084a58e8fdb7fffffffffffff9cec09e689800000000000007b63ba3586 <|
  consChunk 288 0x7fffffffffffffdcbd866c9a7ffffffffffffff1b0e2132480000000000001365efbb63f <|
  consChunk 288 0x7fffffffffffff848d1759357fffffffffffffe9e08ed7ab7fffffffffffff366d5362a3 <|
  consChunk 288 0x7fffffffffffff87620c6d2b8000000000000044127e03857fffffffffffffc521ec19ad <|
  consChunk 288 0x7fffffffffffff8e85d79cb67fffffffffffff7a7fc925b67ffffffffffffff33d58175a <|
  consChunk 288 0x7fffffffffffffb4a7af0da580000000000000465489e0a37fffffffffffffff4c512c7e <|
  consChunk 288 0x80000000007a94e34dd80f1e8000000003ad56cd947263ca7fffffffffffff94c0f8c98d <|
  consChunk 288 0x80000000000685fef260981f8000000000e655f653fbbb62800000000093a7415dca00be <|
  consChunk 288 0x800000000010b61e7928ed4780000000001a1c609d6b0f6d80000000006806fbb90af01a <|
  consChunk 288 0x8000000000067a30aef2ef2e80000000003dc4a0193f0c6f800000000019a3fe5db5d628 <|
  consChunk 288 0x800000000001477b780ddb63800000000028756fecfd09c6800000000002fed551ff322b <|
  consChunk 288 0x80000000000d77e058ff2781800000000004dfd6436f7f518000000000162dbd746dd98f <|
  consChunk 288 0x8000000000152ad787d466388000000000065db5a194c47b80000000000bcb8dc2fbc011 <|
  consChunk 288 0x800000000005be7a60d94ccd80000000000718eee88146cc80000000000a8cf667bb478a <|
  consChunk 288 0x800000000000002b1149dfee80000000000a9ab4870330798000000000067801b5fb02b5 <|
  0x8000000000012033c881fff88000000000008f16d9b1fcb280000000000000006092a7fa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `671` pass. -/
theorem node0671_first : firstCheck 671 node0671 = true := by
  cega

/-- The fields `13` to `24` of the node `671` pass. -/
theorem node0671_second : fieldsCheck 13 12 671 node0671 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
