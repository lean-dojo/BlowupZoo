/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0481
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3944` to `3951` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3944` to `3951`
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

* `node3944` to `node3951`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3944_first`, `_second` to `node3951_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3944`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3944 : ℕ :=
  consChunk 288 0x7ffffffffffffe92c4082bb47ffffffffffffe7304ee56e7800000000000018333bbbd65 <|
  consChunk 288 0x7fffffffffffff26864ffab480000000000000fdc508579d800000000000012c56959e52 <|
  consChunk 288 0x8000000000000091372b20837fffffffffffffc525e0f97580000000000000ad52570ad3 <|
  consChunk 288 0x7fffffffffffffcf21aaca2480000000000000543297318d7fffffffffffff8d5a04ce37 <|
  consChunk 288 0x8000000000000038caed32cc800000000000001929d1e8e57fffffffffffffbf819a1e99 <|
  consChunk 288 0x8000000000000018e5cc30b97fffffffffffffd0fc4393af8000000000000000699b5df3 <|
  consChunk 288 0x8000000000000004d0986d6f7fffffffffffffdcfa3a2e84800000000000001d6c5e2777 <|
  consChunk 288 0x800000000000001bf23b53778000000000000002bbcbc6c78000000000000023eb9aae8f <|
  consChunk 288 0x800000019a199add9d89236a800000018587e07b91e6f25d7ffffffffffffffd6f80e410 <|
  consChunk 288 0x80000000a9bfbe97d3dc558c80000000ec6870e751e645ed800000015bec715905a0f354 <|
  consChunk 288 0x800000000952fa502fc915ab80000000508113e7e8fe0865800000007d8e34661b4ba2a4 <|
  consChunk 288 0x8000000013e2c7518760db418000000024429b52ba7a71cd800000003939c95a8c264d58 <|
  consChunk 288 0x80000000019be6b6a641c161800000000c03a40367588cb48000000006d6d199fdc2dde6 <|
  consChunk 288 0x800000000604ddb1075919a6800000000038adca1c8a2de38000000009524db7fa142b0d <|
  consChunk 288 0x8000000003d2666f6695c5158000000002368ef87725ad7a800000000246b937d865a907 <|
  consChunk 288 0x8000000000443d2d6d3900398000000003a0a06d28480af7800000000043993c59e4ffe2 <|
  consChunk 288 0x8000000000000000063eb652800000000035a43f9dfb0ebe8000000002314aed074b5289 <|
  0x80000000000307a84390774f8000000000030744d0827ee9800000000000000000aa2280

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3944` pass. -/
theorem node3944_first : firstCheck 3944 node3944 = true := by
  cega

/-- The fields `13` to `24` of the node `3944` pass. -/
theorem node3944_second : fieldsCheck 13 12 3944 node3944 = true := by
  cega

/-- The stored value of the node `3945`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3945 : ℕ :=
  consChunk 288 0x7ffffffffffffe9a5a1be55d7ffffffffffffe7b641d850b800000000000017af9f17c59 <|
  consChunk 288 0x7fffffffffffff2abc72386b80000000000000f8b99a24ca800000000000012639e78b67 <|
  consChunk 288 0x800000000000008e94a625657fffffffffffffc63d498d2180000000000000aa10edd353 <|
  consChunk 288 0x7fffffffffffffcfee493bb88000000000000052c497f24f7fffffffffffff8f5b051ae3 <|
  consChunk 288 0x8000000000000037d7137bc180000000000000188686bf3d7fffffffffffffc08f9b6ffa <|
  consChunk 288 0x800000000000001896f92b3d7fffffffffffffd1e2972926800000000000000094bbadfa <|
  consChunk 288 0x800000000000000497692a7d7fffffffffffffdd8dc2d696800000000000001cbe4e79f5 <|
  consChunk 288 0x800000000000001b65e329188000000000000002932ced6e80000000000000233bda1a5c <|
  consChunk 288 0x80000001921e3815617fa2dc800000017ddaec6e0cfe08db7ffffffffffffffd8e6f810a <|
  consChunk 288 0x80000000a6bfa96b301a7ba480000000e811c5c2585b83ba8000000155523cf510553735 <|
  consChunk 288 0x80000000092cea36827226a9800000004f328d7977716cb0800000007b6ca88218d496cd <|
  consChunk 288 0x800000001398b6e1effa0ae68000000023b889751f0cfd1f800000003856a1746fae47f7 <|
  consChunk 288 0x800000000190cff36a3feca1800000000bd75f1e3a300ac88000000006bdff1487944f93 <|
  consChunk 288 0x8000000005ea673585f674d780000000003618941c99781480000000092e7bc4167ae2f7 <|
  consChunk 288 0x8000000003c27b336f69ed7d8000000002299b01cc04fc7380000000023daad9ade8b804 <|
  consChunk 288 0x800000000041716c5ea2e2788000000003901722f0c33e858000000000407679f4ef0d33 <|
  consChunk 288 0x80000000000000000617c508800000000033b034a6d41ac7800000000226e78950053c8e <|
  0x800000000002fd171d4229e9800000000002fcb4ebd48fdb800000000000000000a7cf49

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3945` pass. -/
theorem node3945_first : firstCheck 3945 node3945 = true := by
  cega

/-- The fields `13` to `24` of the node `3945` pass. -/
theorem node3945_second : fieldsCheck 13 12 3945 node3945 = true := by
  cega

/-- The stored value of the node `3946`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3946 : ℕ :=
  consChunk 288 0x7ffffffffffffea1efddd4cd7ffffffffffffe83c14845a48000000000000172c2ee3d6e <|
  consChunk 288 0x7fffffffffffff2ef6299f1d80000000000000f3ab89188580000000000001201bdcacc8 <|
  consChunk 288 0x800000000000008bedce34177fffffffffffffc75634234080000000000000a6cb857042 <|
  consChunk 288 0x7fffffffffffffd0bd2fbd878000000000000051532ff56f7fffffffffffff91602ff79d <|
  consChunk 288 0x8000000000000036e0fe9b438000000000000017e490864b7fffffffffffffc1a0866256 <|
  consChunk 288 0x8000000000000018462897e37fffffffffffffd2c9a1bc878000000000000000be16abda <|
  consChunk 288 0x80000000000000045f3799247fffffffffffffde22bbdda0800000000000001c10c8fceb <|
  consChunk 288 0x800000000000001ad8d0160c80000000000000026b4faae480000000000000228b5293be <|
  consChunk 288 0x800000018a1fbb5e6e403d5380000001762c0cf4dd421f537ffffffffffffffdace824ef <|
  consChunk 288 0x80000000a3bb60a42961660580000000e3b6acf5610c575a800000014eb3a3106659dae9 <|
  consChunk 288 0x8000000009068263a41d99c6800000004de1323f144a24298000000079475019cc3224e9 <|
  consChunk 288 0x80000000134dde3741e850a580000000232d01680bfa33358000000037714325562aa31c <|
  consChunk 288 0x800000000185d4dceef5bb75800000000baaaac9b7de6d3d8000000006a4e88d95375d34 <|
  consChunk 288 0x8000000005cfc8f998e9511080000000003399cac294be8e80000000090a5a8e8bdfe322 <|
  consChunk 288 0x8000000003b26e79b752163180000000021cab1251517f5c80000000023493e21134c315 <|
  consChunk 288 0x80000000003ea5f5636476d080000000037f6a1fb727e35f80000000003d5d40b3b0e59f <|
  consChunk 288 0x800000000000000005f123da800000000031b61c85c7baaa80000000021c65a2065d1b1f <|
  0x800000000002f28670404986800000000002f22581d7ca14800000000000000000a57bc5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3946` pass. -/
theorem node3946_first : firstCheck 3946 node3946 = true := by
  cega

/-- The fields `13` to `24` of the node `3946` pass. -/
theorem node3946_second : fieldsCheck 13 12 3946 node3946 = true := by
  cega

/-- The stored value of the node `3947`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3947 : ℕ :=
  consChunk 288 0x7ffffffffffffea984900edc7ffffffffffffe8c1ba60e52800000000000016a8f72a425 <|
  consChunk 288 0x7fffffffffffff3332fd199d80000000000000ee9b607da48000000000000119fd15f3e1 <|
  consChunk 288 0x800000000000008942f369a57fffffffffffffc8707fe76480000000000000a3827ecb6c <|
  consChunk 288 0x7fffffffffffffd18e45eccf800000000000004fde8a3ed57fffffffffffff936947f0c7 <|
  consChunk 288 0x8000000000000035e8c88c30800000000000001743fbecc77fffffffffffffc2b43c6e21 <|
  consChunk 288 0x8000000000000017f362e6c07fffffffffffffd3b14b84398000000000000000e5a94f79 <|
  consChunk 288 0x8000000000000004280c3e5c7fffffffffffffdeb914a494800000000000001b63e20bbb <|
  consChunk 288 0x800000000000001a4b1a8ae08000000000000002443a7a0f8000000000000021da1c1cea <|
  consChunk 288 0x80000001821ed1755e90b41a800000016e7be57f5f0ff3357ffffffffffffffdcae63cf9 <|
  consChunk 288 0x80000000a0b328ba0fdb93e680000000df5789241de69f7180000001481136abc2d39374 <|
  consChunk 288 0x8000000008dfc5e9ecb028d9800000004c8d1dfb487358da80000000771e5acf74680abd <|
  consChunk 288 0x8000000013024238bc48e1088000000022a00ca6ba197a56800000003689bfadd711d192 <|
  consChunk 288 0x80000000017af65f4b385822800000000b7d8a70a8607ec580000000068b8fa3fc25d691 <|
  consChunk 288 0x8000000005b505f072c6e17e800000000031320473e017a68000000008e5eda09db0af5d <|
  consChunk 288 0x8000000003a243e92227d60580000000020fc0ee1163280580000000022b767f3c48349d <|
  consChunk 288 0x80000000003bdcc1d56f2d8f80000000036e9cf3bfc5508080000000003a4f28ce92ba24 <|
  consChunk 288 0x800000000000000005cad48580000000002fb79a2e36e11c800000000211c83a068c74bb <|
  0x800000000002e7f79b548b3c800000000002e797f137493f800000000000000000a327f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3947` pass. -/
theorem node3947_first : firstCheck 3947 node3947 = true := by
  cega

/-- The fields `13` to `24` of the node `3947` pass. -/
theorem node3947_second : fieldsCheck 13 12 3947 node3947 = true := by
  cega

/-- The stored value of the node `3948`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3948 : ℕ :=
  consChunk 288 0x7ffffffffffffeb1178803cc7ffffffffffffe947282d5fc8000000000000162602b729d <|
  consChunk 288 0x7fffffffffffff37728041e880000000000000e9899d511c8000000000000113de23f06a <|
  consChunk 288 0x8000000000000086945ca6ae7fffffffffffffc98c0fa84380000000000000a036304a35 <|
  consChunk 288 0x7fffffffffffffd26177065b800000000000004e66cbdf1d7fffffffffffff957617439f <|
  consChunk 288 0x8000000000000034ee86d9d98000000000000016a4d482527fffffffffffffc3caa3ff81 <|
  consChunk 288 0x80000000000000179eadc9e67fffffffffffffd49980034c80000000000000010b6f9f52 <|
  consChunk 288 0x8000000000000003f1f069667fffffffffffffdf50bfd7e7800000000000001ab7acbefd <|
  consChunk 288 0x8000000000000019bcd8e95b80000000000000021df4e8b98000000000000021284bef2f <|
  consChunk 288 0x800000017a1c11a4189693f48000000166cb05d132ca670d7ffffffffffffffde86440ef <|
  consChunk 288 0x800000009da7392f938c993b80000000daf4ad39cac4645a80000001416b766ca1be942b <|
  consChunk 288 0x8000000008b8b6dc347db0bc800000004b3664502e5aed678000000074f1ed494457fd5a <|
  consChunk 288 0x8000000012b5e4d51fac3892800000002211afca29c8aa368000000035a0219d5e259746 <|
  consChunk 288 0x800000000170356322d99c45800000000b4fff772adba890800000000671f4d265fecff2 <|
  consChunk 288 0x80000000059a2074fd6723bd80000000002ee1b4bfe3b1fb8000000008c1370a0cb91606 <|
  consChunk 288 0x800000000391fe8651abc0e6800000000202de5f278b521e80000000022254462631307e <|
  consChunk 288 0x80000000003917e0dd7a8b7d80000000035db2d64bd5f11c8000000000374dd5656921f2 <|
  consChunk 288 0x800000000000000005a4d8c780000000002db66d802448868000000002071230a3a77653 <|
  0x800000000002dd6b12a8c0cb800000000002dd0cae2641a5800000000000000000a0d3db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3948` pass. -/
theorem node3948_first : firstCheck 3948 node3948 = true := by
  cega

/-- The fields `13` to `24` of the node `3948` pass. -/
theorem node3948_second : fieldsCheck 13 12 3948 node3948 = true := by
  cega

/-- The stored value of the node `3949`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3949 : ℕ :=
  consChunk 288 0x7ffffffffffffeb8a82d62e27ffffffffffffe9cc53dcfba800000000000015a35b2cfa3 <|
  consChunk 288 0x7fffffffffffff3bb452e4ef80000000000000e476aee6e2800000000000010dbf87a850 <|
  consChunk 288 0x8000000000000083e247c8377fffffffffffffcaa8c9bde1800000000000009ce6e621a0 <|
  consChunk 288 0x7fffffffffffffd336b1ddd2800000000000004cec1407997fffffffffffff97866fbc02 <|
  consChunk 288 0x8000000000000033f24ab22280000000000000160724dfe07fffffffffffffc4e3a86ac3 <|
  consChunk 288 0x8000000000000017480c2d037fffffffffffffd5822de26980000000000000012f6491b9 <|
  consChunk 288 0x8000000000000003bcee53127fffffffffffffdfe9b35c5b800000000000001a0c3b201f <|
  consChunk 288 0x80000000000000192e1fb6978000000000000001f887b080800000000000002075f4a9d9 <|
  consChunk 288 0x800000017217fb8bac176ef1800000015f19e7f82e65a3a07ffffffffffffffe055b9fd8 <|
  consChunk 288 0x800000009a97bb7eb79a8c2380000000d68e5b04ec20bd21800000013ac2caae9104cae7 <|
  consChunk 288 0x80000000089156390dad1b1c8000000049dd101865f941378000000072c2204e41c7590a <|
  consChunk 288 0x800000001268c4b882807ec0800000002181ea1a2cf4d9c18000000034b46c43f3865ed6 <|
  consChunk 288 0x80000000016592cc7e242e86800000000b2208ff72ce8fb28000000006581751bc5299c0 <|
  consChunk 288 0x80000000057f1a37b094bc7080000000002ca9237afe7fa680000000089c373186aa4696 <|
  consChunk 288 0x800000000381a09621bb53578000000001f605344565cf008000000002192e14c1fda9c0 <|
  consChunk 288 0x8000000000365968d53837b680000000034cae9a1d7c15ed8000000000345ae89b44fbac <|
  consChunk 288 0x8000000000000000057f326180000000002bb46785ae20ff8000000001fc463c9765be96 <|
  0x800000000002d2e0453ce858800000000002d283279f873c8000000000000000009e7f76

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3949` pass. -/
theorem node3949_first : firstCheck 3949 node3949 = true := by
  cega

/-- The fields `13` to `24` of the node `3949` pass. -/
theorem node3949_second : fieldsCheck 13 12 3949 node3949 = true := by
  cega

/-- The stored value of the node `3950`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3950 : ℕ :=
  consChunk 288 0x7ffffffffffffec035f4900d7ffffffffffffea5134385cf800000000000015210960024 <|
  consChunk 288 0x7fffffffffffff3ff81d6a7880000000000000df62faf9da8000000000000107a1b742e1 <|
  consChunk 288 0x80000000000000812cec44f57fffffffffffffcbc6970278800000000000009994e5509b <|
  consChunk 288 0x7fffffffffffffd40de7d80f800000000000004b6e7db8337fffffffffffff999a28876e <|
  consChunk 288 0x8000000000000032f42221ef80000000000000156af6f9ca7fffffffffffffc5ff38899c <|
  consChunk 288 0x8000000000000016ef7ef0257fffffffffffffd66b46032880000000000000015182490c <|
  consChunk 288 0x80000000000000038910f7127fffffffffffffe083e76de88000000000000019619e8e97 <|
  consChunk 288 0x80000000000000189f0231868000000000000001d3fc824d800000000000001fc32716da <|
  consChunk 288 0x800000016a12fb1c2b5ab4e3800000015768f3ea330b11487ffffffffffffffe21c4eb99 <|
  consChunk 288 0x800000009784cda79589fe9380000000d224c6478dd3b8628000000134178964af215a22 <|
  consChunk 288 0x800000000869a41b93a3bbb280000000488124fa2fdf353080000000708f02f046c9815a <|
  consChunk 288 0x80000000121addc4ed20d8ed8000000020f0b666ec1786778000000033c69cf0ddedff84 <|
  consChunk 288 0x80000000015b0f797897f71d800000000af3a42e277812df80000000063df54480747151 <|
  consChunk 288 0x800000000563f4525b57b76980000000002a8868f2ba50d9800000000876ed0072af9c54 <|
  consChunk 288 0x8000000003712ba42a157a258000000001e9373e2c2e17588000000002100414b9a2177f <|
  consChunk 288 0x800000000033a364a4084af180000000033b92b5e899e9e180000000003177f47eabe4f4 <|
  consChunk 288 0x80000000000000000559e316800000000029b35a69965c2c8000000001f166eeddc23fdb <|
  0x800000000002c855b1341df3800000000002c7f9dbc0cbab8000000000000000009c2ac7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3950` pass. -/
theorem node3950_first : firstCheck 3950 node3950 = true := by
  cega

/-- The fields `13` to `24` of the node `3950` pass. -/
theorem node3950_second : fieldsCheck 13 12 3950 node3950 = true := by
  cega

/-- The stored value of the node `3951`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3951 : ℕ :=
  consChunk 288 0x7ffffffffffffec7c05608147ffffffffffffead5c04c6d78000000000000149f15e2cdf <|
  consChunk 288 0x7fffffffffffff443d8b047e80000000000000da4ee426458000000000000101852560fe <|
  consChunk 288 0x800000000000007e747f89657fffffffffffffcce5611f578000000000000096407083e6 <|
  consChunk 288 0x7fffffffffffffd4e70b29198000000000000049ee229d127fffffffffffff9bb11a871f <|
  consChunk 288 0x8000000000000031f41a2e468000000000000014d054879f7fffffffffffffc71d445862 <|
  consChunk 288 0x8000000000000016950638217fffffffffffffd754ba0782800000000000000171c29bd8 <|
  consChunk 288 0x80000000000000035663b0937fffffffffffffe11f5527688000000000000018b7e83e17 <|
  consChunk 288 0x80000000000000180f9328a48000000000000001b05d90f9800000000000001f0ff35535 <|
  consChunk 288 0x80000001620d71c7278900e8800000014fb887ecd23a53857ffffffffffffffe3d9838d0 <|
  consChunk 288 0x80000000946e87c79082704b80000000cdb81b81ca3b3aa0800000012d69fede30016a7c <|
  consChunk 288 0x800000000841a0269bcf1076800000004722a2d7a141e02e800000006e589f41b79eb0ef <|
  consChunk 288 0x8000000011cc2a3380636d1380000000205e0cfa7aa10f128000000032d6adb5c14b6a4a <|
  consChunk 288 0x800000000150ac411c8df20e800000000ac4cce01be8a3bb8000000006238c21cbae5df8 <|
  consChunk 288 0x800000000548af7d8bafb95a8000000000287f7076c933f08000000008515661162ced41 <|
  consChunk 288 0x800000000360a0ac19e508648000000001dc764cada59a34800000000206d5deb0c81312 <|
  consChunk 288 0x800000000030f7c15fe68dd980000000032a615e9f29dcbf80000000002ea66c5a08994a <|
  consChunk 288 0x80000000000000000534ecaa800000000027b508b8e26c2a8000000001e676bc884a76b7 <|
  0x800000000002bdc91585ba75800000000002bd6e897bd8ad80000000000000000099d5d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3951` pass. -/
theorem node3951_first : firstCheck 3951 node3951 = true := by
  cega

/-- The fields `13` to `24` of the node `3951` pass. -/
theorem node3951_second : fieldsCheck 13 12 3951 node3951 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
