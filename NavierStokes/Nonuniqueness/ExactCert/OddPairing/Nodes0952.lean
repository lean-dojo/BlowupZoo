/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0940
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7616` to `7623` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7616` to `7623`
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

* `node7616` to `node7623`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7616_first`, `_second` to `node7623_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7616`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7616 : ℕ :=
  consChunk 288 0x8000000000000046f79b3c35800000000000007ff37201a47fffffffffffff41d77e236d <|
  consChunk 288 0x800000000000002b0f3bf9b97fffffffffffffde08ddc1517fffffffffffffded948c92a <|
  consChunk 288 0x7fffffffffffffee542c916b800000000000000a04ae8da07fffffffffffffdd274d0522 <|
  consChunk 288 0x80000000000000046e9227477ffffffffffffffa2722b1de8000000000000003f1d80f55 <|
  consChunk 288 0x7ffffffffffffff20894f2a67ffffffffffffffb08c8faee800000000000000e38e7648b <|
  consChunk 288 0x7ffffffffffffffc89ff50538000000000000007d57de5c17ffffffffffffff975bdb75f <|
  consChunk 288 0x7ffffffffffffff7f97421f67fffffffffffffffd9666b497ffffffffffffffdb1aa6691 <|
  consChunk 288 0x7ffffffffffffffc04d22bb37ffffffffffffffbb6ab28c57ffffffffffffffeb630b599 <|
  consChunk 288 0x80000005fbfe15e2c722cac2800000066c899c098864fe187fffffffffffffff0377ea8e <|
  consChunk 288 0x8000000137d028501aa802b3800000023ca3f2eabd8ed7348000000441d6ec3d1ba2e9b7 <|
  consChunk 288 0x800000000c16bbf7d97be16f800000006b5e243d8bded17180000000b993f91b929e0022 <|
  consChunk 288 0x80000000192492fd5d7e75718000000030cd5a8d0c50531e800000004df360dac9cb62a6 <|
  consChunk 288 0x800000000869766e8e0c4bdd800000000ca614daf9cc297180000000073ff78811d4f9a8 <|
  consChunk 288 0x800000000928890d68abc2cb8000000000b471aed2884b01800000000ade8aea9b1ea2b9 <|
  consChunk 288 0x8000000003fbe2edb2dfcaa48000000002f318bf842631a980000000017eade60e34c51a <|
  consChunk 288 0x80000000001079661fdf116080000000040e8602bbefba4f80000000001d60327c2d0ecb <|
  consChunk 288 0x80000000000000005bd08a2f80000000002280a0b9aeeea68000000002a6c7ae41a792e3 <|
  0x80000000000a458b0b16dd3880000000000a44e31bb8945b8000000000000000034a4792

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7616` pass. -/
theorem node7616_first : firstCheck 7616 node7616 = true := by
  cega

/-- The fields `13` to `24` of the node `7616` pass. -/
theorem node7616_second : fieldsCheck 13 12 7616 node7616 = true := by
  cega

/-- The stored value of the node `7617`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7617 : ℕ :=
  consChunk 288 0x800000000000004dd2a2daee8000000000000086e6cc1c3d7fffffffffffff3c2dd9362a <|
  consChunk 288 0x800000000000002dac7a7f2f7fffffffffffffda466ace117fffffffffffffd972ef2be2 <|
  consChunk 288 0x7fffffffffffffec3bc4c39f800000000000000acff957a47fffffffffffffdb0ff45df8 <|
  consChunk 288 0x8000000000000004da0d46a17ffffffffffffff927f07a2d8000000000000005a468896d <|
  consChunk 288 0x7ffffffffffffff173d7a3db7ffffffffffffffa5f3d4a94800000000000000eb93b1f71 <|
  consChunk 288 0x7ffffffffffffffc0e97a67c8000000000000008873939597ffffffffffffff99c60ab56 <|
  consChunk 288 0x7ffffffffffffff80f803f60800000000000000081b535e47ffffffffffffffd6185f408 <|
  consChunk 288 0x7ffffffffffffffbd43756f77ffffffffffffffb8b89ee3c7ffffffffffffffe4c6a5fbd <|
  consChunk 288 0x80000005fd1675f47c74587a800000066c5193e701ab4c307fffffffffffffff50e633f5 <|
  consChunk 288 0x80000001392de9e2d9a7ad8d800000023e91fdcacfb369298000000443e6a001f7141e6d <|
  consChunk 288 0x800000000c1b762991418dcc800000006b96d5370115452880000000ba4ad781e60bcd01 <|
  consChunk 288 0x8000000019420807c8fcf68b8000000030e8d952ae2a3ba5800000004e03cb6b06e3fd7d <|
  consChunk 288 0x80000000086c1f666611ba56800000000cb7328d7ba5f0d180000000074b22128a64f891 <|
  consChunk 288 0x80000000093240665541c29d8000000000b685ea9664db52800000000ae7af3c0d755596 <|
  consChunk 288 0x8000000003fac941881c504a8000000002f973802c9c84aa80000000017bba41875a1dbb <|
  consChunk 288 0x8000000000103b13d2c16c4a80000000040fb8926d1eb86a80000000001d5ee54e7f7544 <|
  consChunk 288 0x80000000000000005a69e82b8000000000211e233d82c15a8000000002a875a832e201cf <|
  0x80000000000a46c12c656ddc80000000000a461afa168e908000000000000000033efb9d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7617` pass. -/
theorem node7617_first : firstCheck 7617 node7617 = true := by
  cega

/-- The fields `13` to `24` of the node `7617` pass. -/
theorem node7617_second : fieldsCheck 13 12 7617 node7617 = true := by
  cega

/-- The stored value of the node `7618`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7618 : ℕ :=
  consChunk 288 0x800000000000005487e2892c800000000000008dad8d6f217fffffffffffff36aeaeeafa <|
  consChunk 288 0x80000000000000303d2af0a47fffffffffffffd6937353257fffffffffffffd4254a643e <|
  consChunk 288 0x7fffffffffffffea2f9e51ef800000000000000b967c41c17fffffffffffffd9054fc488 <|
  consChunk 288 0x80000000000000054488b4e17ffffffffffffff82b86abe780000000000000074fbfc772 <|
  consChunk 288 0x7ffffffffffffff0e41820817ffffffffffffff9b8990166800000000000000f37131b71 <|
  consChunk 288 0x7ffffffffffffffb978458eb8000000000000009347417837ffffffffffffff9c417dbfd <|
  consChunk 288 0x7ffffffffffffff8273315998000000000000001279331a47ffffffffffffffd12bc4b4e <|
  consChunk 288 0x7ffffffffffffffba432df037ffffffffffffffb64028a617ffffffffffffffde2fe8c26 <|
  consChunk 288 0x80000005fe2051c9746574b8800000066c0ab01726dc01be7fffffffffffffff9c599d3b <|
  consChunk 288 0x800000013a8a5d0317a608f480000002407b8fef0c2bdbba8000000445ec3d5410f0a533 <|
  consChunk 288 0x800000000c202b5e593ae876800000006bcf8aa37f4707c580000000bb01ad58caa8add0 <|
  consChunk 288 0x80000000195f16b97542463f8000000031035a36c4019ef6800000004e1389c170e3f8f4 <|
  consChunk 288 0x80000000086ea40ba94ccfa4800000000cc8688731a34abb80000000075642ba1e253697 <|
  consChunk 288 0x80000000093c09a00fd34de18000000000b89193fe8b2b03800000000af0f7d10799320b <|
  consChunk 288 0x8000000003f98e3408cf5f728000000002ffe64099859298800000000178d76a7efdc98d <|
  consChunk 288 0x8000000000100b6365b390e9800000000410c15d4543e7c680000000001d5b3eec0d0dd4 <|
  consChunk 288 0x8000000000000000590ade2680000000001fc05ab0a7b9da8000000002aa1c3197bf8e85 <|
  0x80000000000a47e032fe636b80000000000a473bb3fa033680000000000000000333c553

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7618` pass. -/
theorem node7618_first : firstCheck 7618 node7618 = true := by
  cega

/-- The fields `13` to `24` of the node `7618` pass. -/
theorem node7618_second : fieldsCheck 13 12 7618 node7618 = true := by
  cega

/-- The stored value of the node `7619`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7619 : ℕ :=
  consChunk 288 0x800000000000005b17d01e3e8000000000000094485917387fffffffffffff3159507330 <|
  consChunk 288 0x8000000000000032c19332a27fffffffffffffd2efc022d37fffffffffffffcef015fc4e <|
  consChunk 288 0x7fffffffffffffe82f8c75b7800000000000000c584f396c7fffffffffffffd707177a6d <|
  consChunk 288 0x8000000000000005ae102b1b7ffffffffffffff731de3d8c8000000000000008f3e6ad0e <|
  consChunk 288 0x7ffffffffffffff0592679117ffffffffffffff914d52eb3800000000000000fb294f22a <|
  consChunk 288 0x7ffffffffffffffb24bcbf878000000000000009dd43f7007ffffffffffffff9ecd36487 <|
  consChunk 288 0x7ffffffffffffff8406ea87a8000000000000001caeb966c7ffffffffffffffcc5416a11 <|
  consChunk 288 0x7ffffffffffffffb74ab2a6f7ffffffffffffffb400818fd7ffffffffffffffd79f3bfd9 <|
  consChunk 288 0x80000005ff1bdf887d958b93800000066bb52b06339603487fffffffffffffffe5b8598f <|
  consChunk 288 0x800000013be591d23d1229c8800000024260c0d8408b7bbc8000000447e7ec5f921dc7fa <|
  consChunk 288 0x800000000c24dd4d588ed25f800000006c085131032864e980000000bbb8892360bd4590 <|
  consChunk 288 0x80000000197bbf8917d6643980000000311ce40bce8c21e8800000004e22a953111f5e8b <|
  consChunk 288 0x800000000871045f3b952975800000000cd9b772cb9b3ca580000000076159759a17ffe8 <|
  consChunk 288 0x800000000945e5e6ff9a59d08000000000ba93f0c5270923800000000afa6595ac14b49c <|
  consChunk 288 0x8000000003f835205bfd3db3800000000306711a88057a66800000000176069e2ea49db6 <|
  consChunk 288 0x80000000000fe99cb135f8ce800000000411a0c47d20d13080000000001d54fd51fa9d32 <|
  consChunk 288 0x800000000000000057b3486a80000000001e6851933fe7498000000002abba48fbbdd056 <|
  0x80000000000a48e830666ea480000000000a48455b0997b08000000000000000032d8b90

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7619` pass. -/
theorem node7619_first : firstCheck 7619 node7619 = true := by
  cega

/-- The fields `13` to `24` of the node `7619` pass. -/
theorem node7619_second : fieldsCheck 13 12 7619 node7619 = true := by
  cega

/-- The stored value of the node `7620`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7620 : ℕ :=
  consChunk 288 0x80000000000000618305b669800000000000009ab7f7d45b7fffffffffffff2c2cebacb7 <|
  consChunk 288 0x80000000000000353a11b90f7fffffffffffffcf5afe9ecb7fffffffffffffc9d2ee2db1 <|
  consChunk 288 0x7fffffffffffffe63b4e71e2800000000000000d1591b2b57fffffffffffffd514ee84a9 <|
  consChunk 288 0x800000000000000616b6aa747ffffffffffffff63ae3b032800000000000000a90f70eca <|
  consChunk 288 0x7fffffffffffffefd2c98cca7ffffffffffffff873e97fe980000000000000102beff18d <|
  consChunk 288 0x7ffffffffffffffab630ad81800000000000000a81c52e8a7ffffffffffffffa16804f38 <|
  consChunk 288 0x7ffffffffffffff85b174a1680000000000000026bb14cbc7ffffffffffffffc7907ef47 <|
  consChunk 288 0x7ffffffffffffffb458502ab7ffffffffffffffb1f8eb52f7ffffffffffffffd114c75e2 <|
  consChunk 288 0x8000000600095e43f97361c8800000066b5147773f0f9c9480000000000000002ce868b4 <|
  consChunk 288 0x800000013d3f9a8a558dbb87800000024441ac92700b49b88000000449d9dd3f3f52e9bb <|
  consChunk 288 0x800000000c298dc85057dd69800000006c41362e9dd0235080000000bc6f7a403f5ac5f3 <|
  consChunk 288 0x8000000019980368662d2a2f8000000031357eb5bb872ed4800000004e31389cc00de859 <|
  consChunk 288 0x80000000087340713592388e800000000ceb1fff996c284780000000076c664d514e9bc6 <|
  consChunk 288 0x80000000094fd664273f058e8000000000bc8c4769d62772800000000b03f9642e1a7987 <|
  consChunk 288 0x8000000003f6c1840d315da080000000030d142f818aefe8800000000173490251dbc4a6 <|
  consChunk 288 0x80000000000fd4f9dafdba458000000004125765d7bccae580000000001d4bed34029998 <|
  consChunk 288 0x8000000000000000566303dc80000000001d16ff38bcca598000000002ad4ef1e2fc97c0 <|
  0x80000000000a49d939ab2e5080000000000a4938047481b58000000000000000032df3be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7620` pass. -/
theorem node7620_first : firstCheck 7620 node7620 = true := by
  cega

/-- The fields `13` to `24` of the node `7620` pass. -/
theorem node7620_second : fieldsCheck 13 12 7620 node7620 = true := by
  cega

/-- The stored value of the node `7621`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7621 : ℕ :=
  consChunk 288 0x8000000000000067ca28898880000000000000a0fd3d27c37fffffffffffff2728a4e214 <|
  consChunk 288 0x8000000000000037a70d3ca07fffffffffffffcbd4d324a77fffffffffffffc4cd651ecd <|
  consChunk 288 0x7fffffffffffffe4529b56db800000000000000dce6602767fffffffffffffd32e70243d <|
  consChunk 288 0x80000000000000067e9207507ffffffffffffff5467e7c44800000000000000c2711fd00 <|
  consChunk 288 0x7fffffffffffffef50c47d5b7ffffffffffffff7d5cde22d8000000000000010a3570446 <|
  consChunk 288 0x7ffffffffffffffa4bcb7b99800000000000000b2216c81b7ffffffffffffffa41097193 <|
  consChunk 288 0x7ffffffffffffff877134538800000000000000309db32cc7ffffffffffffffc2e030cc2 <|
  consChunk 288 0x7ffffffffffffffb16a640947ffffffffffffffb028ae4a37ffffffffffffffca90a785e <|
  consChunk 288 0x8000000600e904052b2e4efe800000066adf401b8721920a800000000000000071d02457 <|
  consChunk 288 0x800000013e9884f23375491980000002461e697767495c02800000044bc2384036432b73 <|
  consChunk 288 0x800000000c2e3e60d21c1307800000006c7a449fbc678b5780000000bd268c856b21a244 <|
  consChunk 288 0x8000000019b3e2d92a8aa1d780000000314d3169d4d68f85800000004e3f44aa9319daf9 <|
  consChunk 288 0x8000000008755855aca227c0800000000cfca26d2d8819d480000000077769142d1beac0 <|
  consChunk 288 0x800000000959dc0183ffb5018000000000be79e7b54db264800000000b0db3ade76a548e <|
  consChunk 288 0x8000000003f536c560fa9115800000000313cf9dff54f0e98000000001709f89cd8f28b6 <|
  consChunk 288 0x80000000000fccac07791325800000000412e5f2ea931a5280000000001d3fea08867139 <|
  consChunk 288 0x80000000000000005519edf780000000001bcd4c364f2cc68000000002aed92291ee2bac <|
  0x80000000000a4ab361cd5aa280000000000a4a13c35cb3a88000000000000000032e8884

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7621` pass. -/
theorem node7621_first : firstCheck 7621 node7621 = true := by
  cega

/-- The fields `13` to `24` of the node `7621` pass. -/
theorem node7621_second : fieldsCheck 13 12 7621 node7621 = true := by
  cega

/-- The stored value of the node `7622`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7622 : ℕ :=
  consChunk 288 0x800000000000006dedcd65b180000000000000a718ea16d67fffffffffffff224bb2bae4 <|
  consChunk 288 0x800000000000003a08e277ff7fffffffffffffc85ced85fd7fffffffffffffbfdf1a4887 <|
  consChunk 288 0x7fffffffffffffe2752f79f9800000000000000e82ec160c7fffffffffffffd1533f155e <|
  consChunk 288 0x8000000000000006e5b5abf47ffffffffffffff45499bbf3800000000000000db6548a0f <|
  consChunk 288 0x7fffffffffffffeed2dd0a0b7ffffffffffffff73a7c0b9f800000000000001118f988bb <|
  consChunk 288 0x7ffffffffffffff9e577cba6800000000000000bbe55de047ffffffffffffffa6c58c113 <|
  consChunk 288 0x7ffffffffffffff8944a1a238000000000000003a55fc23b7ffffffffffffffbe4285df0 <|
  consChunk 288 0x7ffffffffffffffae7f893be7ffffffffffffffae8f0969d7ffffffffffffffc41328522 <|
  consChunk 288 0x8000000601baedd420bf74c2800000066a5f38ef69c5dc348000000000000000b45724c7 <|
  consChunk 288 0x800000013ff054bae3acdd7d8000000247f6ff21c7c3e0e3800000044da10fd41fa04b5c <|
  consChunk 288 0x800000000c32f01b3bee09f8800000006cb382cd8355540180000000bdddc498dc3d2c5c <|
  consChunk 288 0x8000000019cf5d19c6c5e038800000003164011a78288926800000004e4cd6f0e515590f <|
  consChunk 288 0x8000000008774c191e342729800000000d0e3e2b502f76d0800000000782612a59566c1b <|
  consChunk 288 0x800000000963f739ec2b78fa8000000000c05c324530059b800000000b17943a9040dd67 <|
  consChunk 288 0x8000000003f39801058044e380000000031aa3765be4917380000000016e0ae1253655eb <|
  consChunk 288 0x80000000000fcfdf0a0dcd4a8000000004134d0a7b0cc5d380000000001d30dcdb37d9d5 <|
  consChunk 288 0x800000000000000053d7e4c880000000001a8c16d9c0382c8000000002b057b25b5c6d22 <|
  0x80000000000a4b76adeaa1cf80000000000a4ad89d00ba848000000000000000032f4294

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7622` pass. -/
theorem node7622_first : firstCheck 7622 node7622 = true := by
  cega

/-- The fields `13` to `24` of the node `7622` pass. -/
theorem node7622_second : fieldsCheck 13 12 7622 node7622 = true := by
  cega

/-- The stored value of the node `7623`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7623 : ℕ :=
  consChunk 288 0x8000000000000073ee60df2380000000000000ad0b94033c7fffffffffffff1d95763598 <|
  consChunk 288 0x800000000000003c5fd3f5f87fffffffffffffc4f31b066f7fffffffffffffbb07cedaa9 <|
  consChunk 288 0x7fffffffffffffe0a2d8a589800000000000000f333cb3527fffffffffffffcf831336a2 <|
  consChunk 288 0x80000000000000074c2dbd557ffffffffffffff3652c25cb800000000000000f3ecd89bb <|
  consChunk 288 0x7fffffffffffffee58e16c167ffffffffffffff6a1f097b980000000000000118cfcacf2 <|
  consChunk 288 0x7ffffffffffffff98323304b800000000000000c569986257ffffffffffffffa9858d4e9 <|
  consChunk 288 0x7ffffffffffffff8b2a37daa80000000000000043e310f6c7ffffffffffffffb9b713d55 <|
  consChunk 288 0x7ffffffffffffffab96bc7ff7ffffffffffffffad2b1f4dc7ffffffffffffffbd9cf6c49 <|
  consChunk 288 0x80000006027f1539e91023f08000000669d135906944048c8000000000000000f46749ed <|
  consChunk 288 0x8000000141470002d95626658000000249cb608c317b382e800000044f765745317ec1d5 <|
  consChunk 288 0x800000000c37a34062094c4c800000006cecf0defa443e0e80000000be951dd2d7e8a005 <|
  consChunk 288 0x8000000019ea6f97b3a580d6800000003179ef677311e0d6800000004e59f3eff315201a <|
  consChunk 288 0x8000000008791bb6fa903a4b800000000d1ff1a3009909ba80000000078d4d5705bc190e <|
  consChunk 288 0x80000000096e27ff03f759e28000000000c2329d7c27145e800000000b219a0badb57448 <|
  consChunk 288 0x8000000003f1e7e9daa6ad268000000003218fb1fa1470a580000000016b8b6713ad1849 <|
  consChunk 288 0x80000000000fddbb94a8f7048000000004138d1c97d372b280000000001d1eba3c8e1d97 <|
  consChunk 288 0x8000000000000000529cc6e48000000000195436686eb6f68000000002b1c94c916dcf7f <|
  0x80000000000a4c231baebde280000000000a4b868f2cd4ac800000000000000003301617

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7623` pass. -/
theorem node7623_first : firstCheck 7623 node7623 = true := by
  cega

/-- The fields `13` to `24` of the node `7623` pass. -/
theorem node7623_second : fieldsCheck 13 12 7623 node7623 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
