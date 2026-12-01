/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0937
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7592` to `7599` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7592` to `7599`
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

* `node7592` to `node7599`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7592_first`, `_second` to `node7599_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7592`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7592 : ℕ :=
  consChunk 288 0x7fffffffffffff7602e7b0887fffffffffffffa32646cce37ffffffffffffffe04fc4131 <|
  consChunk 288 0x7fffffffffffffdd7c0000798000000000000049780bdcd0800000000000007c5455872a <|
  consChunk 288 0x800000000000002e954072d37ffffffffffffff138747041800000000000001ecc3baf1d <|
  consChunk 288 0x7ffffffffffffff944993f9b80000000000000148dcb40727fffffffffffffd41d0726e5 <|
  consChunk 288 0x8000000000000006d0b01c2a800000000000000e4446c7127ffffffffffffffe8495d22f <|
  consChunk 288 0x800000000000000caa0881e47ffffffffffffff1f93a8da57ffffffffffffff789678868 <|
  consChunk 288 0x7ffffffffffffff8fd1d39c57fffffffffffffeee37f62158000000000000006f18bb8ca <|
  consChunk 288 0x80000000000000022fcdc6c48000000000000004173e94e380000000000000087b8164f4 <|
  consChunk 288 0x80000005d1f5e950d3438a6680000006612ad3fda54062b27ffffffffffffff6d3791fa2 <|
  consChunk 288 0x800000011611902a90792101800000020a0ff2745cb5eeeb8000000405e98d260b7b5727 <|
  consChunk 288 0x800000000b9ec5a2dccb545480000000661d314bac75ab5e80000000a8a4083cb6a73605 <|
  consChunk 288 0x800000001611c9870038d692800000002d26b5d7bc3c5f85800000004b8e3999cdca4d64 <|
  consChunk 288 0x800000000801c3043ac1b823800000000b35558f00c8179b800000000634f43a39f2c6af <|
  consChunk 288 0x800000000850c5cd0bdf0bf980000000007e924833e2b3a6800000000a33e81dc8e073a3 <|
  consChunk 288 0x8000000003dcf0be5227e61d800000000276d57a33b18c758000000001ccec9c5e4d6df4 <|
  consChunk 288 0x800000000029514c1c7a9c718000000003cb0ef81bb7bf1980000000001f5613c796d461 <|
  consChunk 288 0x800000000000000087edeb6380000000003cb25d6b0b53e480000000027fce3cd2d98b36 <|
  0x80000000000a0ced6c847c4480000000000a0c0edd304290800000000000000004742a10

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7592` pass. -/
theorem node7592_first : firstCheck 7592 node7592 = true := by
  cega

/-- The fields `13` to `24` of the node `7592` pass. -/
theorem node7592_second : fieldsCheck 13 12 7592 node7592 = true := by
  cega

/-- The stored value of the node `7593`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7593 : ℕ :=
  consChunk 288 0x7fffffffffffff8070676a637fffffffffffffae7f4023ad7ffffffffffffff41119a837 <|
  consChunk 288 0x7fffffffffffffe14eb82ffd8000000000000044598405898000000000000074b9432b84 <|
  consChunk 288 0x800000000000002b614ac7fc7ffffffffffffff27b4cb477800000000000001b704a3bfd <|
  consChunk 288 0x7ffffffffffffff9c87b5ec080000000000000135f481b6f7fffffffffffffd65639bac4 <|
  consChunk 288 0x8000000000000005a6504e26800000000000000d57158f9b7fffffffffffffff5ac71900 <|
  consChunk 288 0x800000000000000bd85441087ffffffffffffff31389ac547ffffffffffffff789e4eaf1 <|
  consChunk 288 0x7ffffffffffffff8cb602d8f7fffffffffffffef94b3b43c80000000000000067c0e4cf6 <|
  consChunk 288 0x8000000000000001d2ba10918000000000000003971c8e29800000000000000815efcdab <|
  consChunk 288 0x80000005d4462ba604d7773f800000066240f891b15089387ffffffffffffff7240f5f2e <|
  consChunk 288 0x80000001177e26f6e9af5683800000020c4d2bb79132e99a8000000408c402333e395896 <|
  consChunk 288 0x800000000ba4119ea766ddc780000000665472be4423a69080000000a954aeca26f85de2 <|
  consChunk 288 0x8000000016344a482fc404f8800000002d573d5833cefe2f800000004bb0dd6d56000901 <|
  consChunk 288 0x8000000008077fce25c248d8800000000b42aa3ef58ab33f80000000063fa80b89511594 <|
  consChunk 288 0x800000000859514f741f7247800000000080c3acc5c215eb800000000a38fd8099453cdc <|
  consChunk 288 0x8000000003e0d43abc8474b880000000027af43685c43b7b8000000001c9f0c253abda84 <|
  consChunk 288 0x800000000027aac47856b56f8000000003ceda661c3cfdb180000000001efd16c9a6a63b <|
  consChunk 288 0x800000000000000085a057e880000000003c453f41f1b22c80000000028127a9b1363c5b <|
  0x80000000000a105ba001589480000000000a0f7fe4086cc580000000000000000466acf5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7593` pass. -/
theorem node7593_first : firstCheck 7593 node7593 = true := by
  cega

/-- The fields `13` to `24` of the node `7593` pass. -/
theorem node7593_second : fieldsCheck 13 12 7593 node7593 = true := by
  cega

/-- The stored value of the node `7594`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7594 : ℕ :=
  consChunk 288 0x7fffffffffffff8ab724ff487fffffffffffffb9a6b540de7fffffffffffffea4e9ec667 <|
  consChunk 288 0x7fffffffffffffe5139b7e92800000000000003f49255aa6800000000000006d3505d92a <|
  consChunk 288 0x800000000000002838d77bf37ffffffffffffff3b8e383d7800000000000001822fe61f9 <|
  consChunk 288 0x7ffffffffffffffa4ae515e28000000000000012328febb47fffffffffffffd88b0a587f <|
  consChunk 288 0x800000000000000483591fd6800000000000000c6c9a80c980000000000000002bd9a396 <|
  consChunk 288 0x800000000000000b0929b6727ffffffffffffff429d965e97ffffffffffffff78c53eba2 <|
  consChunk 288 0x7ffffffffffffff89d8aae567ffffffffffffff0476a71cf8000000000000006085c8ddc <|
  consChunk 288 0x800000000000000179186eca800000000000000319b004ab8000000000000007b0573f7a <|
  consChunk 288 0x80000005d68ad4c5bd5d71ea80000006634a07452ac6f30b7ffffffffffffff776abc4ab <|
  consChunk 288 0x8000000118eaba1e9a693bbe800000020e8820de7d0ac6c5800000040b977b092c15f301 <|
  consChunk 288 0x800000000ba9561895c994bd80000000668bcaada70f4b3a80000000aa05dabb011de8e2 <|
  consChunk 288 0x800000001656c02f26637a47800000002d8708a1a3c1bfd2800000004bd2ac08cafb824a <|
  consChunk 288 0x80000000080d1fb6bbc72a6b800000000b503503a3360ab080000000064a6cb7dd2456da <|
  consChunk 288 0x800000000861e0dcc65377ef800000000082f9cc345d9134800000000a3e41f00e048183 <|
  consChunk 288 0x8000000003e47b797ed0517f80000000027f29928f3c5cdb8000000001c6e1cde2a21210 <|
  consChunk 288 0x8000000000260c58c233ebe08000000003d29bf5dec9089b80000000001eae10166a6021 <|
  consChunk 288 0x8000000000000000835e863d80000000003bc36f09ee759d80000000028289b596cf6248 <|
  0x80000000000a13b1ba1405e880000000000a12d8c4081d648000000000000000045948e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7594` pass. -/
theorem node7594_first : firstCheck 7594 node7594 = true := by
  cega

/-- The fields `13` to `24` of the node `7594` pass. -/
theorem node7594_second : fieldsCheck 13 12 7594 node7594 = true := by
  cega

/-- The stored value of the node `7595`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7595 : ℕ :=
  consChunk 288 0x7fffffffffffff94d78f516a7fffffffffffffc49d499d1e7fffffffffffffe0bcd2af03 <|
  consChunk 288 0x7fffffffffffffe8cb04e544800000000000003a46aa978c8000000000000065c759d1aa <|
  consChunk 288 0x80000000000000251bc211d87ffffffffffffff4f150f53a8000000000000014e408e8a8 <|
  consChunk 288 0x7ffffffffffffffacbf91a098000000000000011077febfc7fffffffffffffdabb863d72 <|
  consChunk 288 0x8000000000000003679f1867800000000000000b84d2533b8000000000000000f80ebc5d <|
  consChunk 288 0x800000000000000a3c9d653d7ffffffffffffff53c2b5af67ffffffffffffff790ad559b <|
  consChunk 288 0x7ffffffffffffff8739268897ffffffffffffff0fb8b0e8b80000000000000059669008c <|
  consChunk 288 0x800000000000000122b62a3e80000000000000029f1dc7b080000000000000074a9942b5 <|
  consChunk 288 0x80000005d8c4030666149de280000006644626425cbb83887ffffffffffffff7cb171786 <|
  consChunk 288 0x800000011a57516100e109808000000210c0dd311ea9f37a800000040e640d1f7847e4bd <|
  consChunk 288 0x800000000bae947354442f708000000066c342c417fb8e2280000000aab7946d6226a0c6 <|
  consChunk 288 0x8000000016792a6a6e4122cc800000002db6199893e7b01c800000004bf3af75b19d2747 <|
  consChunk 288 0x800000000812a27e4984aeb8800000000b5df607f6c5aef5800000000655421b915a3de7 <|
  consChunk 288 0x80000000086a763d0f36610680000000008534388cf2d4ed800000000a43b6a043841e60 <|
  consChunk 288 0x8000000003e7e6d49cea928880000000028375ddffd975e58000000001c3c21d15280b48 <|
  consChunk 288 0x80000000002477093ca285118000000003d652764398576580000000001e6877ca26c96f <|
  consChunk 288 0x8000000000000000812840df80000000003b2d39f9a35aa4800000000283f47ac990b1b8 <|
  0x80000000000a16efbff1c1b680000000000a16198290d03c8000000000000000044bfdc2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7595` pass. -/
theorem node7595_first : firstCheck 7595 node7595 = true := by
  cega

/-- The fields `13` to `24` of the node `7595` pass. -/
theorem node7595_second : fieldsCheck 13 12 7595 node7595 = true := by
  cega

/-- The stored value of the node `7596`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7596 : ℕ :=
  consChunk 288 0x7fffffffffffff9ed1fb8c377fffffffffffffcf638428817fffffffffffffd75b188086 <|
  consChunk 288 0x7fffffffffffffec753f9e8c800000000000003551e0d3d7800000000000005e7010a410 <|
  consChunk 288 0x800000000000002209ef31047ffffffffffffff624a93b448000000000000011b3265f7f <|
  consChunk 288 0x7ffffffffffffffb4bd62aa8800000000000000fddfc12957fffffffffffffdce7b2c401 <|
  consChunk 288 0x800000000000000252f9c8dd800000000000000a9fbc85c48000000000000001bfa2cabb <|
  consChunk 288 0x800000000000000972c3e8387ffffffffffffff64a7e1b067ffffffffffffff796e86cf2 <|
  consChunk 288 0x7ffffffffffffff84d6cef317ffffffffffffff1b0f96d378000000000000005262982ef <|
  consChunk 288 0x8000000000000000cf6420468000000000000002278980dd8000000000000006e49d1832 <|
  consChunk 288 0x80000005daf1b525c4cf722e8000000665355eedd9d3b0a77ffffffffffffff82119850f <|
  consChunk 288 0x800000011bc3e8cd133eec338000000212f75a2498aea398800000041129b295ceb38e0a <|
  consChunk 288 0x800000000bb3cd677b14c3ea8000000066fadf0afa825ae080000000ab69dc01f2ef389a <|
  consChunk 288 0x80000000169b869f947a2e9a800000002de46f54fe0db966800000004c13ed5f5e2283bb <|
  consChunk 288 0x80000000081807d7c10e9d1e800000000b6bec94121ef8918000000006602793ecd7d360 <|
  consChunk 288 0x80000000087312bc4ee4a6a38000000000877286a1035871800000000a495beedab29c04 <|
  consChunk 288 0x8000000003eb166eddfd8645800000000287d9589ca5555a8000000001c093cd503f554f <|
  consChunk 288 0x800000000022ebd3604861e48000000003d9fc78d85b8c4180000000001e2bc6b1d31c3a <|
  consChunk 288 0x80000000000000007efd532d80000000003a830c8882fad880000000028567eff608d35c <|
  0x80000000000a1a15ae63174880000000000a19421c96d0af8000000000000000043ecb5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7596` pass. -/
theorem node7596_first : firstCheck 7596 node7596 = true := by
  cega

/-- The fields `13` to `24` of the node `7596` pass. -/
theorem node7596_second : fieldsCheck 13 12 7596 node7596 = true := by
  cega

/-- The stored value of the node `7597`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7597 : ℕ :=
  consChunk 288 0x7fffffffffffffa8a693157b7fffffffffffffd9f9bc4ea77fffffffffffffce29015eb9 <|
  consChunk 288 0x7ffffffffffffff0127a903d80000000000000306ab55f1280000000000000572f20bfe5 <|
  consChunk 288 0x800000000000001f035648697ffffffffffffff752f8e908800000000000000e9029d2b2 <|
  consChunk 288 0x7ffffffffffffffbca9320c8800000000000000eb5f57efa7fffffffffffffdf0f853acb <|
  consChunk 288 0x8000000000000001454887d38000000000000009bd5c06a3800000000000000282c7eaa9 <|
  consChunk 288 0x8000000000000008abb4f4127ffffffffffffff754ca06747ffffffffffffff79efc54e4 <|
  consChunk 288 0x7ffffffffffffff82b0eb8447ffffffffffffff26792ba528000000000000004b7981de7 <|
  consChunk 288 0x80000000000000007ef87f538000000000000001b3147c5a80000000000000067e521c9f <|
  consChunk 288 0x80000005dd13c50549bc6ab180000006661798ecc4b21afe7ffffffffffffff8787bb8a4 <|
  consChunk 288 0x800000011d306f6532a2ce1b80000002152b7cacf024ad758000000413e8458f6c349632 <|
  consChunk 288 0x800000000bb900ec212cb3248000000067329d440956bf5680000000ac1ca8972a7a5f92 <|
  consChunk 288 0x8000000016bdd0b85b5c88c5800000002e12059b7f659f94800000004c336653034bbdc7 <|
  consChunk 288 0x80000000081d4f633ec28423800000000b7a17074c0a7f0980000000066b1bf6ca1b6871 <|
  consChunk 288 0x80000000087bb71d64827a20800000000089b44e12d494d8800000000a4f315e1fb95e59 <|
  consChunk 288 0x8000000003ee0a1e90b92ed880000000028c542d3df542628000000001bd58aee5efa1d1 <|
  consChunk 288 0x8000000000216bb5512d8de68000000003dd98436d90766580000000001df7774f7726fb <|
  consChunk 288 0x80000000000000007cdd8966800000000039c5769674d1e6800000000286e3e18d89f74b <|
  0x80000000000a1d238a944b6e80000000000a1c529771a6a080000000000000000431b18f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7597` pass. -/
theorem node7597_first : firstCheck 7597 node7597 = true := by
  cega

/-- The fields `13` to `24` of the node `7597` pass. -/
theorem node7597_second : fieldsCheck 13 12 7597 node7597 = true := by
  cega

/-- The stored value of the node `7598`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7598 : ℕ :=
  consChunk 288 0x7fffffffffffffb2554b6df57fffffffffffffe46011af5b7fffffffffffffc526542c82 <|
  consChunk 288 0x7ffffffffffffff3a2c1f123800000000000002b913c7992800000000000005004acb72a <|
  consChunk 288 0x800000000000001c0806d3467ffffffffffffff87c42f5ad800000000000000b7b026b70 <|
  consChunk 288 0x7ffffffffffffffc483c9674800000000000000d8f6e335e7fffffffffffffe132de4cab <|
  consChunk 288 0x80000000000000003e7538ad8000000000000008ddb717ec800000000000000341a2b2a9 <|
  consChunk 288 0x8000000000000007e78d5d4d7ffffffffffffff85affcb607ffffffffffffff7a8e1504f <|
  consChunk 288 0x7ffffffffffffff80c6a12c97ffffffffffffff31f2ba5f280000000000000044ab2f1db <|
  consChunk 288 0x8000000000000000314f63cd800000000000000141dc88cb800000000000000617b0cd37 <|
  consChunk 288 0x80000005df29ea791a9864518000000666ec9c8f5e1453117ffffffffffffff8d107df1b <|
  consChunk 288 0x800000011e9cc8945685195580000002175d170140a85c1480000004169f82892374aafd <|
  consChunk 288 0x800000000bbe2e49bc39422c80000000676a75a0d742edc680000000accfe978be8407cf <|
  consChunk 288 0x8000000016e0030d66ca6f3c800000002e3ed5154f5cd29a800000004c521622b101b778 <|
  consChunk 288 0x80000000082278ad1e50aa30800000000b887303b84c72008000000006761da640c353db <|
  consChunk 288 0x80000000088463a9cab8390480000000008bf927c0032e16800000000a5535bcc221c1c6 <|
  consChunk 288 0x8000000003f0c1719fc8a20e800000000290e670eed4b0358000000001ba124a3cdf762e <|
  consChunk 288 0x80000000001ff7ad7b1b63648000000003e123d229ec667b80000000001dcb04fab9daa5 <|
  consChunk 288 0x80000000000000007ac8b09d800000000038f52ca065fa7580000000028867f25471e228 <|
  0x80000000000a20195ce516c480000000000a1f4afbabd2c580000000000000000424b035

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7598` pass. -/
theorem node7598_first : firstCheck 7598 node7598 = true := by
  cega

/-- The fields `13` to `24` of the node `7598` pass. -/
theorem node7598_second : fieldsCheck 13 12 7598 node7598 = true := by
  cega

/-- The stored value of the node `7599`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7599 : ℕ :=
  consChunk 288 0x7fffffffffffffbbdde9e4277fffffffffffffee967077367fffffffffffffbc53093979 <|
  consChunk 288 0x7ffffffffffffff72600a39a8000000000000026c5af5a798000000000000048f1007f76 <|
  consChunk 288 0x8000000000000019182805f87ffffffffffffff9a080f4de800000000000000873baae0e <|
  consChunk 288 0x7ffffffffffffffcc4d4b1a0800000000000000c6a793bfd7fffffffffffffe3518a0c38 <|
  consChunk 288 0x7fffffffffffffff3e747c35800000000000000800d675128000000000000003fc49e563 <|
  consChunk 288 0x8000000000000007266fa7e17ffffffffffffff95d08d7b57ffffffffffffff7b4919357 <|
  consChunk 288 0x7ffffffffffffff7f16e57437ffffffffffffff3d7906bdc8000000000000003df7b4235 <|
  consChunk 288 0x7fffffffffffffffe64a36d58000000000000000d3fb305c8000000000000005b0ba2fe3 <|
  consChunk 288 0x80000005e133c593276655638000000667b41c1e09b1e4b47ffffffffffffff92a8a6026 <|
  consChunk 288 0x800000012008d0280eba2f6480000002198bee76b09f7d8480000004194f112edef29147 <|
  consChunk 288 0x800000000bc354532e1817d78000000067a25cb06ea278c580000000ad838902e7a6c218 <|
  consChunk 288 0x80000000170216e671a0fadb800000002e6ad43c80729449800000004c6ff555f2213029 <|
  consChunk 288 0x8000000008278331e1ae9c5d800000000b96fdc1db7fa1dc8000000006812abc5846fdcd <|
  consChunk 288 0x80000000088d185a87b7dc1780000000008e40aabd2b8df5800000000a5b67712b3930c4 <|
  consChunk 288 0x8000000003f33bca48f777bb80000000029590266ba979958000000001b6c1f4cbff326a <|
  consChunk 288 0x80000000001e90b656a1f30f8000000003e49cea31703efc80000000001da5e9ae459d59 <|
  consChunk 288 0x800000000000000078be96bf800000000038130580d4084d800000000289f3a2fb511839 <|
  0x80000000000a22f7312dad2080000000000a222b5547d74a80000000000000000417c728

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7599` pass. -/
theorem node7599_first : firstCheck 7599 node7599 = true := by
  cega

/-- The fields `13` to `24` of the node `7599` pass. -/
theorem node7599_second : fieldsCheck 13 12 7599 node7599 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
