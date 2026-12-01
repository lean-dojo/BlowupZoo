/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0492
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4032` to `4039` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4032` to `4039`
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

* `node4032` to `node4039`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4032_first`, `_second` to `node4039_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4032`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4032 : ℕ :=
  consChunk 288 0x7fffffffffffffe7f31851837fffffffffffffe6315c1a62800000000000001903e1e32f <|
  consChunk 288 0x7ffffffffffffff0d0be81cd8000000000000011564d39e280000000000000141ec74ae6 <|
  consChunk 288 0x800000000000000ab1ea1aba7ffffffffffffffbbe0ad806800000000000000c689aa089 <|
  consChunk 288 0x7ffffffffffffffc189dbe0780000000000000068c42783c7ffffffffffffff74c724645 <|
  consChunk 288 0x8000000000000004817260c280000000000000014e6bc5a57ffffffffffffffad27d1c13 <|
  consChunk 288 0x80000000000000025f6fd7227ffffffffffffffca2e32cbf8000000000000000a031fbeb <|
  consChunk 288 0x7fffffffffffffffd49cde557ffffffffffffffd27ff93f18000000000000001aa6ba25e <|
  consChunk 288 0x8000000000000001deaf7e2b7fffffffffffffffc090daa0800000000000000289883022 <|
  consChunk 288 0x800000001d701f0d5bbe5006800000001ba803c4e942268f800000000000000022bc3f24 <|
  consChunk 288 0x800000000d46d4c7153de4818000000011e1cd39bf4972e680000000198ba8eaccff40f0 <|
  consChunk 288 0x8000000000cd09feaf0261ea8000000006cd1bceb54c4402800000000a2f3139a61762d5 <|
  consChunk 288 0x8000000001e4e34e48fd692680000000035845d15d4aa77480000000050d71c34bf62f17 <|
  consChunk 288 0x8000000000134ce89b1cf02380000000012f4065dccfc8438000000000ac62d49f18a1c5 <|
  consChunk 288 0x80000000007ffbe4326e118080000000000473119fcdd2868000000000e5a4c5ceedcbb0 <|
  consChunk 288 0x80000000005b8830e07ed6c480000000001f5eb00b0ce72d80000000003fbc54b9d8d957 <|
  consChunk 288 0x800000000000ba9bc9e91a60800000000048d8068569f65d8000000000005989486e8843 <|
  consChunk 288 0x8000000000000000005aa29f8000000000003d0dec1bb6c8800000000027925019cdabfa <|
  0x8000000000012b9ceecb9b80800000000000af3d1395976180000000000000000038259d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4032` pass. -/
theorem node4032_first : firstCheck 4032 node4032 = true := by
  cega

/-- The fields `13` to `24` of the node `4032` pass. -/
theorem node4032_second : fieldsCheck 13 12 4032 node4032 = true := by
  cega

/-- The stored value of the node `4033`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4033 : ℕ :=
  consChunk 288 0x7fffffffffffffe4e1d2e22a7fffffffffffffe2e6783dbc800000000000001c35098c4f <|
  consChunk 288 0x7fffffffffffffeee1b79de880000000000000138bd84e4b8000000000000016af719863 <|
  consChunk 288 0x800000000000000c0e017c9c7ffffffffffffffb336292f5800000000000000dfcd50c38 <|
  consChunk 288 0x7ffffffffffffffb99eb300e800000000000000760f7c2ba7ffffffffffffff63186d089 <|
  consChunk 288 0x8000000000000005139c141380000000000000017967ee1d7ffffffffffffffa2a7f8583 <|
  consChunk 288 0x8000000000000002ac0771417ffffffffffffffc358121bd8000000000000000b3ff9564 <|
  consChunk 288 0x7fffffffffffffffcf92e5ef7ffffffffffffffccbe438d08000000000000001e0f5ec3b <|
  consChunk 288 0x80000000000000021b8825c67fffffffffffffffb8e44e9d8000000000000002dbfb27d7 <|
  consChunk 288 0x800000002132a0ea4515225a800000001f308e0df52e6f93800000000000000026ebff38 <|
  consChunk 288 0x800000000ef7e1df866e1bcc800000001429a4c184df0db3800000001cce679163d88b77 <|
  consChunk 288 0x8000000000e714c3ddf303c88000000007aa5f9cd3bcd595800000000b7afe02e52bee1d <|
  consChunk 288 0x8000000002222f5b55d4bde98000000003c4b2e6fc30b7578000000005b189df8b8faa0e <|
  consChunk 288 0x800000000015cd4ff019089680000000015580751272303d8000000000c223f24934d005 <|
  consChunk 288 0x800000000090330cc70e6fd5800000000004fce1c7ee62c88000000001029af45082c759 <|
  consChunk 288 0x8000000000670d7a18c022ce800000000023656cf5be8460800000000047b4cf5acde9e1 <|
  consChunk 288 0x800000000000d2553022ea518000000000521180ac08423e800000000000649f84952605 <|
  consChunk 288 0x800000000000000000663256800000000000461599d43a1180000000002c996927cab93c <|
  0x80000000000134cb24098caf800000000000ba24697084de80000000000000000038312f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4033` pass. -/
theorem node4033_first : firstCheck 4033 node4033 = true := by
  cega

/-- The fields `13` to `24` of the node `4033` pass. -/
theorem node4033_second : fieldsCheck 13 12 4033 node4033 = true := by
  cega

/-- The stored value of the node `4034`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4034 : ℕ :=
  consChunk 288 0x7fffffffffffffe1a30a798e7fffffffffffffdf6aa9c020800000000000001f95a65969 <|
  consChunk 288 0x7fffffffffffffecd6325f138000000000000015e2076b388000000000000019661850f4 <|
  consChunk 288 0x800000000000000d7dfc40197ffffffffffffffaa0c8b282800000000000000fa8400c3d <|
  consChunk 288 0x7ffffffffffffffb1413b868800000000000000841b902927ffffffffffffff50684447e <|
  consChunk 288 0x8000000000000005adfef44b8000000000000001a6f84f817ffffffffffffff9790c8852 <|
  consChunk 288 0x8000000000000002fcd3eb317ffffffffffffffbc1e5dc2b8000000000000000c8c8bef1 <|
  consChunk 288 0x7fffffffffffffffca60840f7ffffffffffffffc6aa4e1c380000000000000021ab42e57 <|
  consChunk 288 0x80000000000000025bd8a2217fffffffffffffffb0e3b1408000000000000003331a560c <|
  consChunk 288 0x80000000252d1ede645c40038000000022edc8c586fb144680000000000000002b4723aa <|
  consChunk 288 0x8000000010c1d96c7512124e8000000016933a6319b4b16080000000204192eb77b013ee <|
  consChunk 288 0x80000000010299934abda8e480000000089437ea49294047800000000cd9c7e50f0609c6 <|
  consChunk 288 0x800000000262e19ef7c7d3c68000000004372fa082c174e380000000065ee36c2ddce626 <|
  consChunk 288 0x80000000001875784c6a101980000000017dd9a72333a5088000000000d91751cccf30b0 <|
  consChunk 288 0x8000000000a152e0a45e1a3a8000000000058caeaad50a148000000001212782d4d59b4d <|
  consChunk 288 0x80000000007332b09ff0b5c3800000000027a991eccb144f800000000050186abac0ce40 <|
  consChunk 288 0x800000000000eb6e38613e4180000000005bcef00f91be178000000000007048b195b06c <|
  consChunk 288 0x800000000000000000726dde80000000000050030bf9d4bf800000000031e98ad395ff17 <|
  0x8000000000013dafcae0e7d1800000000000c504b642471d800000000000000000383eb3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4034` pass. -/
theorem node4034_first : firstCheck 4034 node4034 = true := by
  cega

/-- The fields `13` to `24` of the node `4034` pass. -/
theorem node4034_second : fieldsCheck 13 12 4034 node4034 = true := by
  cega

/-- The stored value of the node `4035`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4035 : ℕ :=
  consChunk 288 0x7fffffffffffffde371c01c87fffffffffffffdbbe517c258000000000000023255bdfae <|
  consChunk 288 0x7fffffffffffffeaae7208d080000000000000185891a59f800000000000001c426a990c <|
  consChunk 288 0x800000000000000f01a475e77ffffffffffffffa0651ba6c80000000000000116aa13c9d <|
  consChunk 288 0x7ffffffffffffffa872f435d80000000000000092e6069f97ffffffffffffff3cb99d75e <|
  consChunk 288 0x8000000000000006507e682b8000000000000001d71b7fbe7ffffffffffffff8be4494cf <|
  consChunk 288 0x800000000000000351c1a0567ffffffffffffffb4823cd5f8000000000000000de83c5ff <|
  consChunk 288 0x7fffffffffffffffc50c6d3c7ffffffffffffffc0455b65e800000000000000257a1abe5 <|
  consChunk 288 0x80000000000000029f9699957fffffffffffffffa895692e80000000000000038ed6c007 <|
  consChunk 288 0x80000000295f3d85dd6665bd8000000026df610679d8f19580000000000000002fc98782 <|
  consChunk 288 0x8000000012a4876c38ee10cd80000000191e4e09f26537638000000023e4d693d59fd8ef <|
  consChunk 288 0x80000000011f946f8756ff8b80000000098a842179f1bc6f800000000e4b62f70ca1563f <|
  consChunk 288 0x8000000002a6edb6db236f578000000004afa7f1f83e160c800000000715634f7aafe380 <|
  consChunk 288 0x80000000001b458cd06dc6bd8000000001a84366574e94f18000000000f1382beb72e891 <|
  consChunk 288 0x8000000000b358719481c728800000000006223168f4b2ee80000000014143e5a47a1ba2 <|
  consChunk 288 0x80000000007ff50e2b8c2cfa80000000002c2af4d2bb90dd800000000058e4c3615ee985 <|
  consChunk 288 0x8000000000010607ac49f75d8000000000660ea2a39178ff8000000000007c9db48ca9cc <|
  consChunk 288 0x8000000000000000007f53f78000000000005b01b76c63b580000000003781f764fc2471 <|
  0x8000000000014656405e36f2800000000000cfe4cbbcf882800000000000000000384c0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4035` pass. -/
theorem node4035_first : firstCheck 4035 node4035 = true := by
  cega

/-- The fields `13` to `24` of the node `4035` pass. -/
theorem node4035_second : fieldsCheck 13 12 4035 node4035 = true := by
  cega

/-- The stored value of the node `4036`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4036 : ℕ :=
  consChunk 288 0x7fffffffffffffda9e6d669f7fffffffffffffd7e1d9aa348000000000000026e3c4bb26 <|
  consChunk 288 0x7fffffffffffffe86ac065ca800000000000001aef26fe49800000000000001f440fbdc4 <|
  consChunk 288 0x800000000000001098bef50a7ffffffffffffff964142bcb800000000000001343b88f95 <|
  consChunk 288 0x7ffffffffffffff9f3580e26800000000000000a26c482697ffffffffffffff280fb502e <|
  consChunk 288 0x8000000000000006fafb0f06800000000000000209cff4ab7ffffffffffffff7fa4b421e <|
  consChunk 288 0x8000000000000003aabaf23a7ffffffffffffffac84f2b9a8000000000000000f525f891 <|
  consChunk 288 0x7fffffffffffffffbf9e26df7ffffffffffffffb990ce5cb800000000000000297b94dc7 <|
  consChunk 288 0x8000000000000002e6b6a7bb7fffffffffffffffa000b9ab8000000000000003ef1ff28c <|
  consChunk 288 0x800000002dc8a04585df67a4800000002b0502cf72678bf98000000000000000346e5496 <|
  consChunk 288 0x80000000149fb6ec7151d7c2800000001bca9e92c65978e68000000027b7dce25fef2c08 <|
  consChunk 288 0x80000000013e014726ce1487800000000a8d23074df91783800000000fcfa27874364de7 <|
  consChunk 288 0x8000000002ee470e0be34a5080000000052e0771078d78368000000007d4ede7a1d0d7a8 <|
  consChunk 288 0x80000000001e3dc0918009fa8000000001d4b5052050d47f80000000010a81a733eae680 <|
  consChunk 288 0x8000000000c640cfa7cfa4b4800000000006bd2aa2d526e9800000000162e9853744fbe0 <|
  consChunk 288 0x80000000008d51d907198b20800000000030e96fecb48a04800000000062177f20409afb <|
  consChunk 288 0x80000000000122527b6f9884800000000070ceee6586dcd280000000000089c4366148cc <|
  consChunk 288 0x8000000000000000008ce353800000000000674ab3c9e53980000000003d61f8bde82f64 <|
  0x8000000000014ec8a0568cb9800000000000dacb9409d438800000000000000000385784

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4036` pass. -/
theorem node4036_first : firstCheck 4036 node4036 = true := by
  cega

/-- The fields `13` to `24` of the node `4036` pass. -/
theorem node4036_second : fieldsCheck 13 12 4036 node4036 = true := by
  cega

/-- The stored value of the node `4037`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4037 : ℕ :=
  consChunk 288 0x7fffffffffffffd6d96eac757fffffffffffffd3d5b6fb49800000000000002ad07186c7 <|
  consChunk 288 0x7fffffffffffffe60b6ea841800000000000001da56f764280000000000000226aa638a6 <|
  consChunk 288 0x8000000000000012430a9cbf7ffffffffffffff8ba28cc398000000000000015333f84ea <|
  consChunk 288 0x7ffffffffffffff958aaffce800000000000000b2ab7a2c47ffffffffffffff126e1b1bd <|
  consChunk 288 0x8000000000000007ad5259b080000000000000023f1413437ffffffffffffff72d47c65c <|
  consChunk 288 0x800000000000000407a7f3867ffffffffffffffa427e26b380000000000000010ca36f5f <|
  consChunk 288 0x7fffffffffffffffba1e3b6b7ffffffffffffffb28e2f20c8000000000000002daf5acfb <|
  consChunk 288 0x8000000000000003312c46e37fffffffffffffff972df806800000000000000453e3d9cc <|
  consChunk 288 0x800000003268e57fb503a8af800000002f5e558caa878a138000000000000000392fd565 <|
  consChunk 288 0x8000000016b33002ac9cbf8d800000001e97e73b836c1682800000002bba4b7a4da10486 <|
  consChunk 288 0x80000000015ddbcf8a52d0ce800000000b9bf1883f4898a28000000011665726f6e79b77 <|
  consChunk 288 0x800000000338e070f35e649e8000000005b238a31fe6a45e80000000089d66138915ea63 <|
  consChunk 288 0x8000000000215e4f7b9b12998000000002032573b83ae6c0800000000124eeaef0b73c03 <|
  consChunk 288 0x8000000000da08f16d7015a08000000000075d5eb61b49c78000000001861185ed34ac07 <|
  consChunk 288 0x80000000009b46494dce89ed800000000035e4e218acdef380000000006bae358338e8c1 <|
  consChunk 288 0x800000000001408d8ba5e9b280000000007c0e22e861f5db80000000000097ed359f537f <|
  consChunk 288 0x8000000000000000009b1a9a8000000000007523552f9bec80000000004388d988975b71 <|
  0x800000000001570f1c0ff9d3800000000000e5bee1c5eae4800000000000000000386001

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4037` pass. -/
theorem node4037_first : firstCheck 4037 node4037 = true := by
  cega

/-- The fields `13` to `24` of the node `4037` pass. -/
theorem node4037_second : fieldsCheck 13 12 4037 node4037 = true := by
  cega

/-- The stored value of the node `4038`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4038 : ℕ :=
  consChunk 288 0x7fffffffffffffd2e89a05f37fffffffffffffcf9a68a881800000000000002eeae8d5ac <|
  consChunk 288 0x7fffffffffffffe390d591f980000000000000207b0aec9a8000000000000025b5c392fc <|
  consChunk 288 0x8000000000000014004027737ffffffffffffff808aab561800000000000001738e9000e <|
  consChunk 288 0x7ffffffffffffff8b747c36a800000000000000c3a07c8d67fffffffffffffefbd8b6734 <|
  consChunk 288 0x8000000000000008675e6cea800000000000000276e6408c7ffffffffffffff657651a60 <|
  consChunk 288 0x8000000000000004686e481a7ffffffffffffff9b6c8efdc800000000000000124eef404 <|
  consChunk 288 0x7fffffffffffffffb49655bb7ffffffffffffffab3f2c67e80000000000000032151230b <|
  consChunk 288 0x80000000000000037ee9d1c47fffffffffffffff8e26a6aa8000000000000004bd0ebd20 <|
  consChunk 288 0x80000000373fa37fd69608158000000033eaf94c1ef50ab180000000000000003e075d2f <|
  consChunk 288 0x8000000018deb62d30a472d0800000002185dd9441a8e095800000002febc082f85ae13d <|
  consChunk 288 0x80000000017f1f6725013d27800000000cb6c9c36529705780000000130f4de9ec963480 <|
  consChunk 288 0x800000000386abb46799291680000000063c246d6b56b12580000000096eac6c990c6023 <|
  consChunk 288 0x800000000024a77ecfa158d08000000002338b00e3d606be80000000014079d11dde11d0 <|
  consChunk 288 0x8000000000eead9d755e2c038000000000080292d4bd94508000000001aab4965dd180c5 <|
  consChunk 288 0x8000000000a9cf6e3648229880000000003b1d2eeab20d73800000000075a65a38d93eeb <|
  consChunk 288 0x80000000000161030ad37ccd800000000087ca79ba13db88800000000000a7539aa23855 <|
  consChunk 288 0x800000000000000000a9f86780000000000084db220cf2fa800000000049f5dd5533627f <|
  0x8000000000015f2f4675aeb4800000000000f0c218c3b715800000000000000000386527

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4038` pass. -/
theorem node4038_first : firstCheck 4038 node4038 = true := by
  cega

/-- The fields `13` to `24` of the node `4038` pass. -/
theorem node4038_second : fieldsCheck 13 12 4038 node4038 = true := by
  cega

/-- The stored value of the node `4039`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4039 : ℕ :=
  consChunk 288 0x7fffffffffffffcecc72c41c7fffffffffffffcb30775315800000000000003332a84e63 <|
  consChunk 288 0x7fffffffffffffe0fb54c45a80000000000000236f91e57c800000000000002924f54a6c <|
  consChunk 288 0x8000000000000015d012aa257ffffffffffffff74fb722d680000000000000195461d99e <|
  consChunk 288 0x7ffffffffffffff80f509693800000000000000d547eea597fffffffffffffee453bda75 <|
  consChunk 288 0x800000000000000928f65c568000000000000002b144f0f97ffffffffffffff578d1b752 <|
  consChunk 288 0x8000000000000004ccf1471b7ffffffffffffff925498d6980000000000000013dfa0bc4 <|
  consChunk 288 0x7fffffffffffffffaf113b737ffffffffffffffa3a598ee180000000000000036ac5de01 <|
  consChunk 288 0x8000000000000003cfe09f4e7fffffffffffffff84f56dc780000000000000052a8b6360 <|
  consChunk 288 0x800000003c4c65d6c45607a18000000038aa845bbecbed51800000000000000042ed4d2e <|
  consChunk 288 0x800000001b2206ecb00dbb1a8000000024942fbaa33fae1c80000000344bd046eb07ba0c <|
  consChunk 288 0x8000000001a1c6faf5e0bc5f800000000ddd823207ac8a738000000014ca4ea9a6867a76 <|
  consChunk 288 0x8000000003d79960b7c4bd668000000006cbb18f48de595b800000000a489e93d6b1d34b <|
  consChunk 288 0x800000000028199c9bf05cbe800000000265db1ac380ca5980000000015d1d1d66605209 <|
  consChunk 288 0x8000000001042b52c455e39c800000000008ac88b2ee037f8000000001d0cabc85cfc9ab <|
  consChunk 288 0x8000000000b8ea1035b9cd59800000000040923dfb02f23980000000007ffd24d96754f2 <|
  consChunk 288 0x8000000000018403854c07e28000000000940204ddbdca38800000000000b838eb0915c6 <|
  consChunk 288 0x800000000000000000b97b4e80000000000096c807cd006e800000000050a83777b30ca5 <|
  0x800000000001672c34dfe050800000000000fbd5e673b29d80000000000000000038674a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4039` pass. -/
theorem node4039_first : firstCheck 4039 node4039 = true := by
  cega

/-- The fields `13` to `24` of the node `4039` pass. -/
theorem node4039_second : fieldsCheck 13 12 4039 node4039 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
