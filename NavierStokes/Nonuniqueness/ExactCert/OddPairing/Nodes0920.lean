/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0908
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7360` to `7367` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7360` to `7367`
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

* `node7360` to `node7367`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7360_first`, `_second` to `node7367_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7360`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7360 : ℕ :=
  consChunk 288 0x7ffffffffffff3f378571f547fffffffffffe6ddd3ba39208000000000001f73a62453c8 <|
  consChunk 288 0x7ffffffffffff8e878a6ac3080000000000006046d99655c800000000000056348866180 <|
  consChunk 288 0x800000000000020ec0c8836b7fffffffffffff022116ce1a8000000000000332df24c570 <|
  consChunk 288 0x7fffffffffffffe4f56d4a4d800000000000024106bf8c057ffffffffffffc758a5f229a <|
  consChunk 288 0x800000000000011d2e6f81a5800000000000011d237a6a7e7fffffffffffff5a0c84326f <|
  consChunk 288 0x80000000000000cb803045e17ffffffffffffe75aa590ce480000000000000ae5ae8fb72 <|
  consChunk 288 0x80000000000000324e7ae90a7fffffffffffffd3f86c3a85800000000000015bdc80a3da <|
  consChunk 288 0x800000000000013f9c2f9b327fffffffffffff892d136c93800000000000000c6642b344 <|
  consChunk 288 0x80000003d07e842f1555c63680000003348e83883f21a99d800000000000000da1d79b51 <|
  consChunk 288 0x80000000821bf3d51d29693a80000000b2567bf81a29e79080000001c71721d05a559616 <|
  consChunk 288 0x800000000563b6e8172f7ede800000002bd7eb574cbf819b80000000607b34da1cdb3e6e <|
  consChunk 288 0x80000000092674a7f22c8e758000000016c74ea242df1a4a800000001e4b16e6a146fd26 <|
  consChunk 288 0x800000000313d2c0d805dcca800000000566871095151df4800000000257272e470fdecd <|
  consChunk 288 0x800000000454402658848bb680000000002770f8e226a25a80000000052bbd22a512fc2c <|
  consChunk 288 0x80000000013a4402f9de3e678000000001b2a29827a307f6800000000098f947d52f3d5c <|
  consChunk 288 0x8000000000199c64f53d65ca80000000020a55b07da940db80000000001c6071454ce95e <|
  consChunk 288 0x800000000000002c0939dd3b8000000000072c0ddaabd2d8800000000151c96141135ef8 <|
  0x80000000000c5f473fab6fb680000000000c73456228c83980000000000000003951a118

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7360` pass. -/
theorem node7360_first : firstCheck 7360 node7360 = true := by
  cega

/-- The fields `13` to `24` of the node `7360` pass. -/
theorem node7360_second : fieldsCheck 13 12 7360 node7360 = true := by
  cega

/-- The stored value of the node `7361`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7361 : ℕ :=
  consChunk 288 0x7ffffffffffff3f68a6e62737fffffffffffe72079a1975d8000000000001f20d89b0d20 <|
  consChunk 288 0x7ffffffffffff8f4a0749e7380000000000005f854fb024e80000000000005693d338cc8 <|
  consChunk 288 0x800000000000020b252e9d357fffffffffffff01ccf1715b800000000000033aab017d0c <|
  consChunk 288 0x7fffffffffffffdd5cd20b968000000000000244d886406c7ffffffffffffc8117d8f1d9 <|
  consChunk 288 0x8000000000000115b8e7db59800000000000011d4c3cdccf7fffffffffffff5a6313b311 <|
  consChunk 288 0x80000000000000cf9c05eef17ffffffffffffe7a1566e65980000000000000a99627d36d <|
  consChunk 288 0x8000000000000035b15961837fffffffffffffcce50c98ee8000000000000159e2892576 <|
  consChunk 288 0x80000000000001397f08dedd7fffffffffffff8ed00909c280000000000000096dde5589 <|
  consChunk 288 0x80000003cb973e7d3bdabe508000000334fa45cb08625c8e800000000000001170c2bac4 <|
  consChunk 288 0x80000000816b9d501d824e6780000000b21586f9bb006db280000001c69d2868e03936bf <|
  consChunk 288 0x80000000055c7b2c177bd3a0800000002bdbd4f2889b77a18000000060629f26a1868c1a <|
  consChunk 288 0x80000000092ff19d351f5c7b8000000016bce7eac5ef6ded800000001e16f3efdf0ab656 <|
  consChunk 288 0x800000000313a4137be014e4800000000559abb6e9e16d8b8000000002565e197d540a74 <|
  consChunk 288 0x800000000455103bd5a0ef7d8000000000272bda69bade99800000000522318393f8bcc7 <|
  consChunk 288 0x800000000138feb30cb586f08000000001b31ea5f59688aa80000000009ba34149ffceb6 <|
  consChunk 288 0x8000000000190ac44a5412b1800000000203df00fb6db6de80000000001d36ab90539383 <|
  consChunk 288 0x800000000000002b1149dfee8000000000072bd9a02a3ca3800000000153a43e6fd8b55b <|
  0x80000000000c49708386e08080000000000c5d42467a4495800000000000000038b5984f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7361` pass. -/
theorem node7361_first : firstCheck 7361 node7361 = true := by
  cega

/-- The fields `13` to `24` of the node `7361` pass. -/
theorem node7361_second : fieldsCheck 13 12 7361 node7361 = true := by
  cega

/-- The stored value of the node `7362`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7362 : ℕ :=
  consChunk 288 0x7ffffffffffff3f917564f837fffffffffffe760bfebfacf8000000000001ecfbd8e851b <|
  consChunk 288 0x7ffffffffffff90066c01af580000000000005ecf3e664d2800000000000056f7caccfcf <|
  consChunk 288 0x8000000000000207fe1383767fffffffffffff014e766ff3800000000000034264db9b3c <|
  consChunk 288 0x7fffffffffffffd5db3e43f5800000000000024878b1cb457ffffffffffffc8c6611901e <|
  consChunk 288 0x800000000000010e8a8fb576800000000000011d7835e3167fffffffffffff5a61fd1b2b <|
  consChunk 288 0x80000000000000d3656758b37ffffffffffffe7e81085bb380000000000000a4cbaf23f3 <|
  consChunk 288 0x8000000000000038d47faab27fffffffffffffc5caf610bd8000000000000157ea316e3e <|
  consChunk 288 0x800000000000013347450ea77fffffffffffff946db601e58000000000000006cc230bd8 <|
  consChunk 288 0x80000003c6cbc7f6c50b6f4c800000033577e5fcbb4f9bb08000000000000014edcb3987 <|
  consChunk 288 0x8000000080be4f68a320576e80000000b1d796cbe10b4f5380000001c628c7edb31aba3a <|
  consChunk 288 0x8000000005557bed51a222fc800000002be0f3a74839bbcb80000000604a3501a8747351 <|
  consChunk 288 0x800000000939c27776c2c1e68000000016b1e4e45f50d626800000001de3e007fc85d872 <|
  consChunk 288 0x80000000031385ef71d18c7e80000000054d3c8e9f8c4631800000000255c5b2fe38b43c <|
  consChunk 288 0x800000000455bc76cc39dc56800000000026e38aa6f4309b80000000051876a896ca3a5b <|
  consChunk 288 0x800000000137f67cb750ec178000000001b39c180c207f0180000000009e5db30b05f3c6 <|
  consChunk 288 0x80000000001876b8904092c98000000001fd6b46371d908d80000000001e159e943dab99 <|
  consChunk 288 0x800000000000002a1f742a4080000000000736b46322543b800000000155562af45097f4 <|
  0x80000000000c33a99a8f034480000000000c474ef51240d98000000000000000381a62e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7362` pass. -/
theorem node7362_first : firstCheck 7362 node7362 = true := by
  cega

/-- The fields `13` to `24` of the node `7362` pass. -/
theorem node7362_second : fieldsCheck 13 12 7362 node7362 = true := by
  cega

/-- The stored value of the node `7363`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7363 : ℕ :=
  consChunk 288 0x7ffffffffffff3fb2d47f6907fffffffffffe79ec74cc25b8000000000001e8041d55261 <|
  consChunk 288 0x7ffffffffffff90bd24fe00e80000000000005e23e2d590c8000000000000575fd1a2fad <|
  consChunk 288 0x800000000000020543d242017fffffffffffff00a963c504800000000000034a08b611b5 <|
  consChunk 288 0x7fffffffffffffce72d70c65800000000000024be640e2497ffffffffffffc97776906e4 <|
  consChunk 288 0x8000000000000107a20584b1800000000000011da673a7107fffffffffffff5a0eecd555 <|
  consChunk 288 0x80000000000000d6ddc6768e7ffffffffffffe82ed2e18c4800000000000009ffd2eebc2 <|
  consChunk 288 0x800000000000003bb9fe543e7fffffffffffffbeaec841528000000000000155f345224e <|
  consChunk 288 0x800000000000012cf7a11b6a7fffffffffffff9a03471a5080000000000000047ee851ba <|
  consChunk 288 0x80000003c21c27fd8a31efd98000000336074f93d4af5a4680000000000000181b5d9be7 <|
  consChunk 288 0x800000008014131ba4f3149a80000000b19cbf1d8b24188080000001c5ba2bc4a9f58f10 <|
  consChunk 288 0x80000000054eb9b0922c1faf800000002be74951740068f4800000006031fdc83092bdd6 <|
  consChunk 288 0x800000000943e46ea451ef978000000016a6487634b14128800000001db1e152b57f7664 <|
  consChunk 288 0x800000000313783ffcf09e428000000005413b39ee9c31b98000000002555e3d3c1a0baa <|
  consChunk 288 0x8000000004564356951e296e80000000002697f6b39ab82280000000050e90dbae4c9fec <|
  consChunk 288 0x8000000001372b915dfe50d88000000001b41ae72408638b8000000000a1270435fb354e <|
  consChunk 288 0x800000000017e0c7f01702ab8000000001f6fdb911e5bf3980000000001efc5ca3ab52d3 <|
  consChunk 288 0x8000000000000029338d9feb8000000000074beb7188252a800000000156dd8b43bfc113 <|
  0x80000000000c1df2ee26b09c80000000000c316bdc3e86de80000000000000003780066a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7363` pass. -/
theorem node7363_first : firstCheck 7363 node7363 = true := by
  cega

/-- The fields `13` to `24` of the node `7363` pass. -/
theorem node7363_second : fieldsCheck 13 12 7363 node7363 = true := by
  cega

/-- The stored value of the node `7364`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7364 : ℕ :=
  consChunk 288 0x7ffffffffffff3fcd8ea78ea7fffffffffffe7daae265c448000000000001e3253f498fe <|
  consChunk 288 0x7ffffffffffff916e8f3159280000000000005d828e5ea50800000000000057cb5e689a4 <|
  consChunk 288 0x8000000000000202efa680377ffffffffffffeffe11509b78000000000000351936e331b <|
  consChunk 288 0x7fffffffffffffc72559cff4800000000000024f20bc99377ffffffffffffca24daff423 <|
  consChunk 288 0x8000000000000100fe2b4ce6800000000000011dd61122bd7fffffffffffff596f07044f <|
  consChunk 288 0x80000000000000da06dff7fa7ffffffffffffe875994d978800000000000009b2c648be2 <|
  consChunk 288 0x800000000000003e63cc0d3a7fffffffffffffb794b44ce88000000000000153fd916c12 <|
  consChunk 288 0x800000000000012692e4c27c7fffffffffffff9f8df93a9280000000000000028411f519 <|
  consChunk 288 0x80000003bd88784df5ec3a3f8000000336a87fbeb5e56a9f800000000000001afc0dd4eb <|
  consChunk 288 0x800000007f6cf632d85065ac80000000b16519643c4e202780000001c5518a2a15a73a63 <|
  consChunk 288 0x800000000548353680b435c8800000002beed9d9fc36b1f580000000601a0508ab3ec939 <|
  consChunk 288 0x80000000094e55525c18d86e80000000169a172fc4c988a5800000001d80ff5b27ce2716 <|
  consChunk 288 0x8000000003137af61d694b95800000000535a99d62ae1c0e8000000002552811c82ee896 <|
  consChunk 288 0x800000000456a3a7c1f30d05800000000026491a2dd4ff6b80000000050484cebf33ef6a <|
  consChunk 288 0x8000000001369e32745b46608000000001b49b13afda9e988000000000a3fda011f1297d <|
  consChunk 288 0x800000000017498558e0e2d38000000001f099973d96cbbe80000000001fe9f15b91d115 <|
  consChunk 288 0x80000000000000284d6c740b8000000000076abff2d3d25d80000000015838f473c9925a <|
  0x80000000000c084ce25a48df80000000000c1b9964c23b82800000000000000036e68837

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7364` pass. -/
theorem node7364_first : firstCheck 7364 node7364 = true := by
  cega

/-- The fields `13` to `24` of the node `7364` pass. -/
theorem node7364_second : fieldsCheck 13 12 7364 node7364 = true := by
  cega

/-- The stored value of the node `7365`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7365 : ℕ :=
  consChunk 288 0x7ffffffffffff3fe2550a09c7fffffffffffe814908dfa268000000000001de5e4207793 <|
  consChunk 288 0x7ffffffffffff921af7bf0f480000000000005ceaa6d3a3280000000000005839fc40943 <|
  consChunk 288 0x8000000000000200fbb0193b7ffffffffffffefef88230a8800000000000035902bfc9d4 <|
  consChunk 288 0x7fffffffffffffbff41ae18e8000000000000252283a3b267ffffffffffffcacea219f53 <|
  consChunk 288 0x80000000000000fa9e2a8bf3800000000000011e06355ca57fffffffffffff5886e402a7 <|
  consChunk 288 0x80000000000000dce2bbe6d67ffffffffffffe8bc5c4c5e480000000000000965b1cbed4 <|
  consChunk 288 0x8000000000000040d3c2e8b47fffffffffffffb0807bb130800000000000015208e4c931 <|
  consChunk 288 0x80000000000001201be1536b7fffffffffffffa50b16ed8d8000000000000000d992d076 <|
  consChunk 288 0x80000003b910e0760f9b94c280000003375b82149a80e19c800000000000001d9295aad6 <|
  consChunk 288 0x800000007ec909c7c9dd935f80000000b130c2998625764880000001c4ef20bee5837ca4 <|
  consChunk 288 0x800000000541ef5d430f32f5800000002bf7aa76aa152062800000006002597e8e74cde0 <|
  consChunk 288 0x800000000959135a53aa377880000000168d56f9d06fae94800000001d5142723dc4f0f6 <|
  consChunk 288 0x8000000003138e0787c1a35980000000052a89b270d97d50800000000255238ff7931455 <|
  consChunk 288 0x800000000456dc7939fd4c08800000000025f7012e444ba08000000004fa577bc86a0c66 <|
  consChunk 288 0x8000000001364ea4bbce65548000000001b51ca464ea63838000000000a6dff5a4012d9f <|
  consChunk 288 0x800000000016b19057ad9d638000000001ea4216df2ff82c800000000020dd638a3acc8b <|
  consChunk 288 0x80000000000000276ce81e3c8000000000079269b27258c1800000000159672bcdf8cf0c <|
  0x80000000000bf2b7d45f1af580000000000c05d7f056ec708000000000000000364ded48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7365` pass. -/
theorem node7365_first : firstCheck 7365 node7365 = true := by
  cega

/-- The fields `13` to `24` of the node `7365` pass. -/
theorem node7365_second : fieldsCheck 13 12 7365 node7365 = true := by
  cega

/-- The stored value of the node `7366`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7366 : ℕ :=
  consChunk 288 0x7ffffffffffff3ff1c2a14fc7fffffffffffe84c8882d5f88000000000001d9ae40a36a8 <|
  consChunk 288 0x7ffffffffffff92c29e3666580000000000005c5ba3f3e61800000000000058ab48242d6 <|
  consChunk 288 0x80000000000001ff62d476c07ffffffffffffefdf24b1c8780000000000003605524e218 <|
  consChunk 288 0x7fffffffffffffb8e013a1ca8000000000000254fd44fd3d7ffffffffffffcb74d7c65d8 <|
  consChunk 288 0x80000000000000f481666ced800000000000011e3613834c7fffffffffffff575aa1eab2 <|
  consChunk 288 0x80000000000000df73a0b4617ffffffffffffe90311a78f780000000000000918b2d362f <|
  consChunk 288 0x80000000000000430ba516357fffffffffffffa9757b52aa8000000000000150150f84dd <|
  consChunk 288 0x8000000000000119956d70ad7fffffffffffffaa77fd44467fffffffffffffff7d68fb9f <|
  consChunk 288 0x80000003b4b58dbf544557f680000003382069ff36446b89800000000000001fe1cd4dba <|
  consChunk 288 0x800000007e285ff578de280e80000000b0ffd8199fb2cbef80000001c4932f2e9e4b0026 <|
  consChunk 288 0x80000000053be8fa41d726cd800000002c01c0995386157b800000005feb0b50af4c3a33 <|
  consChunk 288 0x8000000009641cdbc305f3758000000016800e82dea0a6f3800000001d22b2d563b0f2f6 <|
  consChunk 288 0x800000000313b16c19ab2bb680000000051fdd4f9c58e752800000000255510885e12f00 <|
  consChunk 288 0x800000000456ed070b167b1b800000000025a1c7e554bb8c8000000004f00df6b74bf007 <|
  consChunk 288 0x8000000001363d21e530430c8000000001b59fa35ebbd4618000000000a9cc72cf18ab24 <|
  consChunk 288 0x80000000001619939b820ddd8000000001e3fa57f1f795fb800000000021d5b748d090ea <|
  consChunk 288 0x800000000000002691d9500d800000000007c219decf1e7480000000015a6723070e14ea <|
  0x80000000000bdd341973360180000000000bf027d88dfd28800000000000000035b63a53

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7366` pass. -/
theorem node7366_first : firstCheck 7366 node7366 = true := by
  cega

/-- The fields `13` to `24` of the node `7366` pass. -/
theorem node7366_second : fieldsCheck 13 12 7366 node7366 = true := by
  cega

/-- The stored value of the node `7367`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7367 : ℕ :=
  consChunk 288 0x7ffffffffffff3ffc61d441a7fffffffffffe882ae4e58e38000000000001d514686cd07 <|
  consChunk 288 0x7ffffffffffff9365b8d505d80000000000005bd50ac770c8000000000000591eebf8a9c <|
  consChunk 288 0x80000000000001fe2084f2b27ffffffffffffefcd0cd738480000000000003678998d863 <|
  consChunk 288 0x7fffffffffffffb1e9fcf3b88000000000000257a0b4bcdb7ffffffffffffcc178324360 <|
  consChunk 288 0x80000000000000eea760014c800000000000011e64ebb2257fffffffffffff55ee06d497 <|
  consChunk 288 0x80000000000000e1bbfb91a77ffffffffffffe949ad7a32b800000000000008cbe67a841 <|
  consChunk 288 0x80000000000000450d27786d7fffffffffffffa276c0394c800000000000014e21e4b4c4 <|
  consChunk 288 0x8000000000000113025e626f7fffffffffffffafd22687c57ffffffffffffffe6d94dccb <|
  consChunk 288 0x80000003b076a953181aa91d8000000338f74a4975b7a0238000000000000021ec9f6233 <|
  consChunk 288 0x800000007d8b0939d423203d80000000b0d2745014c27f4180000001c43df114895374da <|
  consChunk 288 0x80000000053622b465ae5789800000002c0d20c8583ce3e4800000005fd429f335a8cc7c <|
  consChunk 288 0x80000000096f6ff36c795b6b800000001672448753637de2800000001cf557cd7c9be41e <|
  consChunk 288 0x800000000313e51a61bec712800000000515a5f2ba558e84800000000255b0aa4887d6c7 <|
  consChunk 288 0x800000000456d49fb4a6cd888000000000254997f94ce4718000000004e5ad3abc5aefdc <|
  consChunk 288 0x80000000013669cb57b46a418000000001b6241a7c04c51f8000000000acc17c070a4221 <|
  consChunk 288 0x80000000001582423eebeded8000000001ddc556614810e5800000000022d1f02660477b <|
  consChunk 288 0x8000000000000025bc19ead2800000000007f8fd686b925e80000000015b37f246827bd5 <|
  0x80000000000bc7c1fe69db6f80000000000bda896e5ea8ff8000000000000000351f73c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7367` pass. -/
theorem node7367_first : firstCheck 7367 node7367 = true := by
  cega

/-- The fields `13` to `24` of the node `7367` pass. -/
theorem node7367_second : fieldsCheck 13 12 7367 node7367 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
