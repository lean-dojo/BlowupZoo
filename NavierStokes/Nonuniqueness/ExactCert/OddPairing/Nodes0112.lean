/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0100
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `896` to `903` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `896` to `903`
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

* `node0896` to `node0903`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0896_first`, `_second` to `node0903_first`, `_second`: the two tests of a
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

/-- The stored value of the node `896`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0896 : ℕ :=
  consChunk 288 0x800000000000968a2c2d0a5e800000000001f3f486dfafcd7ffffffffffdabe858439fa6 <|
  consChunk 288 0x8000000000006232db7c17c87fffffffffff879a26ac72417fffffffffff79ea7971fa12 <|
  consChunk 288 0x7fffffffffffafba007bded480000000000021e054ee03067fffffffffffd2fba0f12076 <|
  consChunk 288 0x8000000000001ebcea5bfaee7fffffffffffd1067aa4b5ba800000000000101defec9642 <|
  consChunk 288 0x7fffffffffffefbee2adc8887fffffffffffec338d47a43580000000000008e98740002b <|
  consChunk 288 0x7ffffffffffff5b1cafd0f7c8000000000001f00ccb3f8de7ffffffffffff8ce1f00b9b1 <|
  consChunk 288 0x80000000000001602c55ae147ffffffffffffcdac6e905b37ffffffffffff3e6cb28aaec <|
  consChunk 288 0x7fffffffffffffd823d538d080000000000002e01f5d719f7fffffffffffe5f5055f3087 <|
  consChunk 288 0x8000000001d90e26a525b702800000000280a78ede2f7e3280000000000008fba34fb5d9 <|
  consChunk 288 0x800000000007bdbc464935468000000000384345e28ffaf78000000000b43f5f458ab800 <|
  consChunk 288 0x800000000033cc9fadb27d9180000000002933ccbb405ff68000000000161d30647e9230 <|
  consChunk 288 0x80000000002e78e8a65dc39c80000000005382aa604b78f4800000000058e72874982afb <|
  consChunk 288 0x800000000000fe6fd79479258000000000131e893f53ae36800000000009e487cbcc6d7a <|
  consChunk 288 0x800000000009bd9aa39efb088000000000051878e45aa1ed800000000003639cf5103b52 <|
  consChunk 288 0x800000000016db75efaca090800000000004edfe3fcd44458000000000040d0f682a06cc <|
  consChunk 288 0x80000000000314dc2c2e9e6780000000001210c9bf7321f48000000000021ce2d15777de <|
  consChunk 288 0x8000000000003b57cb31b84a8000000000082aba14f71dad80000000001073380f1112f6 <|
  0x800000000000c04386701468800000000004a08af5c2043580000000000000075d776553

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `896` pass. -/
theorem node0896_first : firstCheck 896 node0896 = true := by
  cega

/-- The fields `13` to `24` of the node `896` pass. -/
theorem node0896_second : fieldsCheck 13 12 896 node0896 = true := by
  cega

/-- The stored value of the node `897`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0897 : ℕ :=
  consChunk 288 0x80000000000099bd4ed436b68000000000020253601704317ffffffffffd9e05d171e01b <|
  consChunk 288 0x80000000000063fe51bb10d67fffffffffff8415a654e96f7fffffffffff76412d7d6a10 <|
  consChunk 288 0x7fffffffffffae55f34b15df800000000000229ce52406b97fffffffffffd0e420542ccc <|
  consChunk 288 0x8000000000001f0ee5dd4f6f7fffffffffffcf9e7f34916c80000000000010f1dac7c783 <|
  consChunk 288 0x7fffffffffffee9478ef06b57fffffffffffebc0ab07175e80000000000008d52562cf18 <|
  consChunk 288 0x7ffffffffffff616e90fe9498000000000001f7a0dc4cff77ffffffffffff885b9d282d7 <|
  consChunk 288 0x80000000000001bb76ee0f737ffffffffffffd41385e3ae87ffffffffffff391e345a9e7 <|
  consChunk 288 0x7fffffffffffffffbd3b2a248000000000000276f86d25917fffffffffffe55ef408c3ff <|
  consChunk 288 0x8000000001cfe88cf7a64cf7800000000272cbc6b5093956800000000000091594390329 <|
  consChunk 288 0x800000000007b16213432e208000000000389f0a39c04c2d8000000000b20c6908ea120e <|
  consChunk 288 0x800000000033dcabd8983c81800000000026ac29392f07a780000000001450eff601818a <|
  consChunk 288 0x80000000002ffe4fc0841156800000000052fd18bf263fac800000000056b3461287e1b1 <|
  consChunk 288 0x800000000000f8ef8f30893d800000000014286bef394d148000000000095e109ff43593 <|
  consChunk 288 0x8000000000093a0ff505fa5b80000000000551566f8d1b0a80000000000321cb9c853070 <|
  consChunk 288 0x800000000016038e312ab655800000000004cb63364986b180000000000399cef2d78e12 <|
  consChunk 288 0x800000000002b4992d13e934800000000011d97740eb17d48000000000026a9becc80860 <|
  consChunk 288 0x8000000000003ce372dd3e4d80000000000824bc218d902d8000000000107b7cd8e95c14 <|
  0x800000000000bf1775fb486f800000000004ad36f91b0878800000000000000775d12935

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `897` pass. -/
theorem node0897_first : firstCheck 897 node0897 = true := by
  cega

/-- The fields `13` to `24` of the node `897` pass. -/
theorem node0897_second : fieldsCheck 13 12 897 node0897 = true := by
  cega

/-- The stored value of the node `898`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0898 : ℕ :=
  consChunk 288 0x8000000000009cf2a1392c3280000000000210d965045c5b7ffffffffffd900ecbab75eb <|
  consChunk 288 0x80000000000065cb09f51b9d7fffffffffff80893b3dd6d57fffffffffff728d8d425799 <|
  consChunk 288 0x7fffffffffffacf41f46f923800000000000235a3e5f5e717fffffffffffcec35bf8e339 <|
  consChunk 288 0x8000000000001f5b7ca946fd7fffffffffffce35b346a23080000000000011cd1f3eca6b <|
  consChunk 288 0x7fffffffffffed6415423e9d7fffffffffffeb4e4b85711480000000000008c45b6a5dac <|
  consChunk 288 0x7ffffffffffff6805f6187168000000000001fefd4541d8b7ffffffffffff8404988595e <|
  consChunk 288 0x80000000000002159e81a0fc7ffffffffffffdb15df63d787ffffffffffff33da3066c9d <|
  consChunk 288 0x800000000000002329ac47ab8000000000000208591aa9027fffffffffffe4ce03f71c12 <|
  consChunk 288 0x8000000001c6fcea41765c5780000000026553c934cda5058000000000000928ef991c34 <|
  consChunk 288 0x800000000007b0704a9695c4800000000038f740020dfda28000000000afe21e87f5af20 <|
  consChunk 288 0x800000000033f373932c17628000000000243dce351dd8ab8000000000129f693cb9e529 <|
  consChunk 288 0x8000000000318278bd5a7c0e8000000000526a95eb2cc7758000000000548371b5d8469e <|
  consChunk 288 0x800000000000f36c71b723c58000000000152e1700952921800000000008de3a179f0453 <|
  consChunk 288 0x800000000008b736abbfd5738000000000058680dad65d1c800000000002f640e853a86f <|
  consChunk 288 0x80000000001522bcaeddc3af800000000004a9bcd6f0ba3d80000000000336cedc054eb0 <|
  consChunk 288 0x8000000000025be162a509948000000000119902b36e3952800000000002bc3ac60b8e01 <|
  consChunk 288 0x8000000000003e72717130988000000000081743c629755c8000000000107f39699d5b5b <|
  0x800000000000bdec9f302089800000000004b9c2de45eee980000000000000078dfd0f46

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `898` pass. -/
theorem node0898_first : firstCheck 898 node0898 = true := by
  cega

/-- The fields `13` to `24` of the node `898` pass. -/
theorem node0898_second : fieldsCheck 13 12 898 node0898 = true := by
  cega

/-- The stored value of the node `899`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0899 : ℕ :=
  consChunk 288 0x800000000000a0291039b9348000000000021f805c4f858e7ffffffffffd82089765c635 <|
  consChunk 288 0x800000000000679845250c067fffffffffff7cf63c35d8347fffffffffff6ed13bca1866 <|
  consChunk 288 0x7fffffffffffab94ffa1a5328000000000002417fa9844a97fffffffffffcc9a2a8697e5 <|
  consChunk 288 0x8000000000001fa26c4d784f7fffffffffffcccc8a78d2a380000000000012af5403d4b6 <|
  consChunk 288 0x7fffffffffffec2e2d3f3ea37fffffffffffeadca7a2769080000000000008b73f73896b <|
  consChunk 288 0x7ffffffffffff6edef44488d8000000000002061e1c4f8437ffffffffffff7fe087b83c8 <|
  consChunk 288 0x800000000000026e4e4748f37ffffffffffffe2b257529837ffffffffffff2ea37ffc52b <|
  consChunk 288 0x800000000000004222e6a45f80000000000001948bd0d3017fffffffffffe44297f2285c <|
  consChunk 288 0x8000000001be4d66c70cf23480000000025842d2214301638000000000000935965c29d6 <|
  consChunk 288 0x800000000007ba5995d52baa8000000000394c543aba56928000000000adc24684f3731d <|
  consChunk 288 0x80000000003411978d69afb8800000000021e89c4ce92b7d80000000001107d845aef688 <|
  consChunk 288 0x80000000003305709b20444b800000000051cc3d4d444d4980000000005258cd70cb20b6 <|
  consChunk 288 0x800000000000edf3c98cfd1b8000000000162e8dadf3f8e480000000000866068472d218 <|
  consChunk 288 0x8000000000083583af530002800000000005b7b3b5006946800000000002e0c15c361b73 <|
  consChunk 288 0x8000000000143a813e65a70b80000000000489155f2c7c5a800000000002e406151650cb <|
  consChunk 288 0x8000000000020b40a68cb6388000000000114fa8f3adefe780000000000310f8ccc5c0db <|
  consChunk 288 0x800000000000400423cfec3480000000000802b17a8392238000000000107dfff02baa7c <|
  0x800000000000bccee900b33d800000000004c62c62b81d608000000000000007a66563bb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `899` pass. -/
theorem node0899_first : firstCheck 899 node0899 = true := by
  cega

/-- The fields `13` to `24` of the node `899` pass. -/
theorem node0899_second : fieldsCheck 13 12 899 node0899 = true := by
  cega

/-- The stored value of the node `900`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0900 : ℕ :=
  consChunk 288 0x800000000000a35f70d02f448000000000022e419be931bb7ffffffffffd73f8e7a83150 <|
  consChunk 288 0x800000000000696530a182bb7fffffffffff795e1996a9bc7fffffffffff6b0dfe511b74 <|
  consChunk 288 0x7fffffffffffaa391bda0fab80000000000024d5aba171ea7fffffffffffca6972e4e2de <|
  consChunk 288 0x8000000000001fe36fbc278d7fffffffffffcb63804f39d6800000000000139804107bf4 <|
  consChunk 288 0x7fffffffffffeaf33e3316247fffffffffffea6bfaaf435f80000000000008ade0caed7a <|
  consChunk 288 0x7ffffffffffff75f594cb08c80000000000020cff4af5d037ffffffffffff7bf30762197 <|
  consChunk 288 0x80000000000002c530e5e7d17ffffffffffffeae73e806e27ffffffffffff297d0e8c3d2 <|
  consChunk 288 0x800000000000005c66301871800000000000011be0243e447fffffffffffe3bd12a33768 <|
  consChunk 288 0x8000000001b5dc3998241eb480000000024b9b863f0deb28800000000000093b70445836 <|
  consChunk 288 0x800000000007ce98d143dd918000000000399ed16c6213388000000000abae6b7eff1031 <|
  consChunk 288 0x80000000003437ba778d9af680000000001fac6c9f87e00380000000000f896919ccf9ec <|
  consChunk 288 0x800000000034874957043bfa80000000005123327e6783968000000000503449e0a6a4b0 <|
  consChunk 288 0x800000000000e8932ab47e8f80000000001728ee4ff6ffa2800000000007f6751ade2f7c <|
  consChunk 288 0x800000000007b564b9c61ace800000000005e4b35d086e9e800000000002e105a06496d6 <|
  consChunk 288 0x8000000000134c5e4ac574e6800000000004697638ff2f8d800000000002a1557289ea6f <|
  consChunk 288 0x800000000001c32cd9114ec5800000000010fdb1ea208ff980000000000368113fe6d2eb <|
  consChunk 288 0x8000000000004197dbc91c62800000000007e779175f4c65800000000010776d13632d77 <|
  0x800000000000bbba0899ff36800000000004d271b88e277e8000000000000007beae24eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `900` pass. -/
theorem node0900_first : firstCheck 900 node0900 = true := by
  cega

/-- The fields `13` to `24` of the node `900` pass. -/
theorem node0900_second : fieldsCheck 13 12 900 node0900 = true := by
  cega

/-- The stored value of the node `901`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0901 : ℕ :=
  consChunk 288 0x800000000000a694831cd0db8000000000023d16047baa037ffffffffffd65e5cb1ea275 <|
  consChunk 288 0x8000000000006b30e577fce57fffffffffff75c25c2a727a7fffffffffff6745bf5859cc <|
  consChunk 288 0x7fffffffffffa8e106ca87238000000000002592dbe23fe17fffffffffffc8322dbdc525 <|
  consChunk 288 0x800000000000201e3f7c4f1b7fffffffffffc9fb16cc7ed28000000000001486ac5c383a <|
  consChunk 288 0x7fffffffffffe9b3cd033ba27fffffffffffe9fc8264f97f80000000000008a846290aa2 <|
  consChunk 288 0x7ffffffffffff7d45dcc84078000000000002139c98f72f97ffffffffffff783fa41c866 <|
  consChunk 288 0x8000000000000319f0ac59157fffffffffffff3b24769bda7ffffffffffff2469dd82a68 <|
  consChunk 288 0x8000000000000071b5d4a31a800000000000009eab13ca7b7fffffffffffe33dd5537473 <|
  consChunk 288 0x8000000001adabb03fe55d7a80000000023f5ff72a0079fa800000000000093a6d1bbf3a <|
  consChunk 288 0x800000000007ecb07f6af84d800000000039ef63262dc4528000000000a9a7d9ec356860 <|
  consChunk 288 0x80000000003466816780d14e80000000001d8912ba3abf2780000000000e233b86de2a63 <|
  consChunk 288 0x80000000003608187a8e4b5c800000000050709f76f9aabe80000000004e16a85b61f804 <|
  consChunk 288 0x800000000000e3587c7bbc528000000000181c723efeea948000000000079082ae54275e <|
  consChunk 288 0x8000000000073740b66db1478000000000060d4c90f7db94800000000002f6bbfef4353c <|
  consChunk 288 0x80000000001259d6ac827e2c8000000000044ae839d915cf8000000000026e8a56a444b5 <|
  consChunk 288 0x8000000000018405ef995006800000000010a36fc579553e800000000003c0c229afd2b1 <|
  consChunk 288 0x800000000000432ce046485d800000000007c6203797d76b8000000000106b285d30d440 <|
  0x800000000000baac43bf654e800000000004de93feb375fc8000000000000007d6b204d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `901` pass. -/
theorem node0901_first : firstCheck 901 node0901 = true := by
  cega

/-- The fields `13` to `24` of the node `901` pass. -/
theorem node0901_second : fieldsCheck 13 12 901 node0901 = true := by
  cega

/-- The stored value of the node `902`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0902 : ℕ :=
  consChunk 288 0x800000000000a9c6f62eb6048000000000024bf5ffaa7da87ffffffffffd57d5a46dbf45 <|
  consChunk 288 0x8000000000006cfa68b4a1387fffffffffff7224a30dadb27fffffffffff637a9013339c <|
  consChunk 288 0x7fffffffffffa78d5d387613800000000000264f0f4c2edc7fffffffffffc5f565c234c2 <|
  consChunk 288 0x80000000000020529212e1507fffffffffffc893d4b1816d800000000000157abab336c3 <|
  consChunk 288 0x7fffffffffffe87065889d537fffffffffffe98e7edbceb580000000000008a66c9ae373 <|
  consChunk 288 0x7ffffffffffff84cbd211b82800000000000219f1b839c317ffffffffffff74c9d1371c5 <|
  consChunk 288 0x800000000000036c38030db97fffffffffffffd107ca84cf7ffffffffffff1f6d074b00c <|
  consChunk 288 0x8000000000000081da5c1212800000000000001d4737b6dd7fffffffffffe2c53ebd9a2a <|
  consChunk 288 0x8000000001a5be27b697e76780000000023391b6ee48ed4b80000000000009328592c838 <|
  consChunk 288 0x800000000008142ae288974a80000000003a3ed3467c63bf8000000000a7afa7c49d2458 <|
  consChunk 288 0x8000000000349e93f024f7cc80000000001b7e5bc1115a6680000000000cd468d5c725bb <|
  consChunk 288 0x80000000003787f77b19ca2b80000000004fb5ae98a3cb6380000000004c0081943e18bb <|
  consChunk 288 0x800000000000de520cf17ec0800000000019086be41c5ffd800000000007352b2d00a0cc <|
  consChunk 288 0x800000000006bb788978008780000000000631545e2a80e3800000000003218998a27077 <|
  consChunk 288 0x800000000011646aff3a0bc58000000000042d74009e22cd8000000000024b61435c82bc <|
  consChunk 288 0x8000000000014e1644bdaa08800000000010413e611a9bb28000000000041a4d8224feaa <|
  consChunk 288 0x80000000000044c26d8abffe8000000000079f3c2f24419480000000001058e4450d41f6 <|
  0x800000000000b9ac8717d4e7800000000004eaac702b187d8000000000000007ee6ac992

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `902` pass. -/
theorem node0902_first : firstCheck 902 node0902 = true := by
  cega

/-- The fields `13` to `24` of the node `902` pass. -/
theorem node0902_second : fieldsCheck 13 12 902 node0902 = true := by
  cega

/-- The stored value of the node `903`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0903 : ℕ :=
  consChunk 288 0x800000000000acf56c3ec3e78000000000025ad981a8a0437ffffffffffd49cf22431801 <|
  consChunk 288 0x8000000000006ec0acaa8e9d7fffffffffff6e86a0b3b8d97fffffffffff5faea7e1354c <|
  consChunk 288 0x7fffffffffffa63ec405f0978000000000002709c48190627fffffffffffc3b43696da22 <|
  consChunk 288 0x80000000000020801cb59d067fffffffffffc72e43a4d19c80000000000016738dec991f <|
  consChunk 288 0x7fffffffffffe7299976ffac7fffffffffffe922327b66ba80000000000008a84745c77b <|
  consChunk 288 0x7ffffffffffff8c837c478a480000000000021ffa50831ec7ffffffffffff7194ddd116b <|
  consChunk 288 0x80000000000003bbb2110923800000000000006fe421cb0b7ffffffffffff1a89c092543 <|
  consChunk 288 0x800000000000008ca34bae687fffffffffffff9814db2df57fffffffffffe253aa16658d <|
  consChunk 288 0x80000000019e15fa7907394580000000022831f97e0d63ff8000000000000923bbb52376 <|
  consChunk 288 0x800000000008449ae692ada480000000003a8e01debe5fc58000000000a5c6c4226a3630 <|
  consChunk 288 0x800000000034e09bb72f69cb8000000000198c0bb95b4d9980000000000b9c0a49178538 <|
  consChunk 288 0x80000000003907056d10f05380000000004ef381c986aa00800000000049f24f3f088564 <|
  consChunk 288 0x800000000000d98eaa3af083800000000019ec433b36fc6f800000000006e56b9f27b296 <|
  consChunk 288 0x800000000006426810797c8b80000000000650a878b0743d800000000003610b7f84d6e0 <|
  consChunk 288 0x8000000000106d96cfeffd6c80000000000411225dbe8e6780000000000237880fa4d328 <|
  consChunk 288 0x800000000001219315f610d780000000000fd782c1459f9780000000000473fa7f721244 <|
  consChunk 288 0x8000000000004657b587ca01800000000007736fa87d7668800000000010405dde5faf51 <|
  0x800000000000b8ba264a0c49800000000004f69c5f7a8609800000000000000805d216de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `903` pass. -/
theorem node0903_first : firstCheck 903 node0903 = true := by
  cega

/-- The fields `13` to `24` of the node `903` pass. -/
theorem node0903_second : fieldsCheck 13 12 903 node0903 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
