/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0363
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3000` to `3007` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3000` to `3007`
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

* `node3000` to `node3007`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3000_first`, `_second` to `node3007_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3000`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3000 : ℕ :=
  consChunk 288 0x80000000000058d1a1c5e8e6800000000000827a1392fe747fffffffffffa6c788056611 <|
  consChunk 288 0x800000000000258e93038d467fffffffffffcc9327a109bf7fffffffffffccaa681f2569 <|
  consChunk 288 0x7fffffffffffe43538be71558000000000000a345bb259247fffffffffffe5ee7e902b4f <|
  consChunk 288 0x80000000000001169a544c357fffffffffffe9333f99048a8000000000000b0f18ef7583 <|
  consChunk 288 0x7fffffffffffef5200b9b7407ffffffffffffaa9c43d84948000000000000487241d0d7c <|
  consChunk 288 0x80000000000001d857641bc6800000000000050e19fc4a6f80000000000002b08a571322 <|
  consChunk 288 0x7ffffffffffffb2e2cf75cc88000000000000bd2312ea7847ffffffffffffdca33f20443 <|
  consChunk 288 0x7ffffffffffff96d627e44c47fffffffffffff28687768c17ffffffffffffddcca90fcef <|
  consChunk 288 0x80000000e9edc5276dc2bb6a8000000061d13287feeeb97c7ffffffffffffe011b8fe1e0 <|
  consChunk 288 0x8000000021cd52c08ec28f6b8000000022c267bb50fa2b6f8000000059fe0d66b599cff4 <|
  consChunk 288 0x80000000012bd17e4f9b696d800000000b9eab0da95486da800000000ed4409df9ae2201 <|
  consChunk 288 0x80000000031e9870026db4b08000000003d96d538d7e49418000000006686afc62b83fff <|
  consChunk 288 0x800000000074b91f2dc9d2a08000000001987140997017bc800000000020031a1a156416 <|
  consChunk 288 0x8000000000a0d030c8bd536980000000002a40654743a75980000000014eb792c9991fe0 <|
  consChunk 288 0x80000000009de7c4771da53680000000002e262754c7291a80000000002f5d2c70170f94 <|
  consChunk 288 0x80000000000dadedb2dff7fb80000000004e4e90a345e7f1800000000041a958dcf72747 <|
  consChunk 288 0x8000000000000bada69aaed380000000000bde96af0d88af800000000042c3d65a38099d <|
  0x800000000006d037c65f83de80000000000731d140f944988000000000000002a50f6720

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3000` pass. -/
theorem node3000_first : firstCheck 3000 node3000 = true := by
  cega

/-- The fields `13` to `24` of the node `3000` pass. -/
theorem node3000_second : fieldsCheck 13 12 3000 node3000 = true := by
  cega

/-- The stored value of the node `3001`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3001 : ℕ :=
  consChunk 288 0x8000000000005c278e3e23c08000000000008825f1a45b747fffffffffffa3e80a26ad51 <|
  consChunk 288 0x80000000000027660a3fbdd97fffffffffffcacaf1d5dcee7fffffffffffca324c5840af <|
  consChunk 288 0x7fffffffffffe2f04311de178000000000000ae6f572b04f7fffffffffffe52a3e1980e6 <|
  consChunk 288 0x800000000000018436818f907fffffffffffe852eb61b7bc8000000000000b6b29807111 <|
  consChunk 288 0x7fffffffffffee9ec897efce7ffffffffffffa5cd55d4be3800000000000047c794c59dc <|
  consChunk 288 0x8000000000000210103532148000000000000558d68d4a178000000000000291e46221a8 <|
  consChunk 288 0x7ffffffffffffb327d8c957b8000000000000c434f2452e87ffffffffffffda3960be5ef <|
  consChunk 288 0x7ffffffffffff938461ca1bc7ffffffffffffee7bb6762d57ffffffffffffdb6f1104962 <|
  consChunk 288 0x80000000f4b757e09ba5bf1180000000666211063d6cf5af7ffffffffffffdc508b66ddc <|
  consChunk 288 0x800000002350cc2b1d7d82eb800000002447b352f14ea82c800000005deaf40b529f5248 <|
  consChunk 288 0x80000000013ab608f0b64ade800000000c1f6e89de4f2990800000000f7d7f5bd5cc0c4a <|
  consChunk 288 0x8000000003426b3836e50352800000000403b1025d3261578000000006b2f8e9ff02b12b <|
  consChunk 288 0x80000000007a09a87118ef0c8000000001a84adaf94e16558000000000208591ecb8a56c <|
  consChunk 288 0x8000000000a7c88cb40e4ca880000000002b47657bc80c3880000000015f311d94196299 <|
  consChunk 288 0x8000000000a5af501958e8be8000000000300c68941a9665800000000030eae6638432d2 <|
  consChunk 288 0x80000000000dce0ee4d5a1688000000000514bd6df7fb04f80000000004385061d99375c <|
  consChunk 288 0x8000000000000c2d5a6f5c6480000000000c10679ab9e771800000000045dc785d4fad46 <|
  0x800000000006fada96edc62d800000000007654b85cd00fa8000000000000002b69ad781

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3001` pass. -/
theorem node3001_first : firstCheck 3001 node3001 = true := by
  cega

/-- The fields `13` to `24` of the node `3001` pass. -/
theorem node3001_second : fieldsCheck 13 12 3001 node3001 = true := by
  cega

/-- The stored value of the node `3002`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3002 : ℕ :=
  consChunk 288 0x8000000000005f7a1a81a8808000000000008dd403b336be7fffffffffffa12048ea79b9 <|
  consChunk 288 0x8000000000002946f17c9c7c7fffffffffffc90ae2ee03ef7fffffffffffc7b165bb2bf9 <|
  consChunk 288 0x7fffffffffffe1a599d6ab438000000000000ba085fad3487fffffffffffe46f25aa4e49 <|
  consChunk 288 0x80000000000001fb9b497d957fffffffffffe7717b2023d28000000000000bc2a3b4ceb7 <|
  consChunk 288 0x7fffffffffffede9289ab6707ffffffffffffa0ddf89cc628000000000000469ec03dc66 <|
  consChunk 288 0x800000000000024cd06c76ce80000000000005a56f0592c4800000000000026cf4dc3cac <|
  consChunk 288 0x7ffffffffffffb3c836520c38000000000000cb464f03ecb7ffffffffffffd7ba04b0b6d <|
  consChunk 288 0x7ffffffffffff9048b714ded7ffffffffffffea095bbacb87ffffffffffffd8fd66b20e3 <|
  consChunk 288 0x800000010019d4c33a864419800000006b3939813002a9ea7ffffffffffffd83fbcc8044 <|
  consChunk 288 0x8000000024e82a2de04897258000000025e149e906ae29998000000062086f7f2ee61dc4 <|
  consChunk 288 0x80000000014a8f6744266f5b800000000ca6c2db1fcebc1f80000000102f6ca23d551c88 <|
  consChunk 288 0x800000000367dc37d0c04052800000000430310a81a7fd1f800000000701438102916773 <|
  consChunk 288 0x80000000007fa781d39597188000000001b8f0b6f4024cb380000000002122b8ae5f1176 <|
  consChunk 288 0x8000000000af25426963025580000000002c573c14720ecb800000000170727dd9b468d4 <|
  consChunk 288 0x8000000000adcd377ed9d9758000000000320ecc6875919c8000000000328dd72204474b <|
  consChunk 288 0x80000000000df31d2fdde39b80000000005473168e21e98780000000004568809a798981 <|
  consChunk 288 0x8000000000000cb2b5df98f080000000000c48a56571d55380000000004916fe09a5459b <|
  0x8000000000072619b709a7178000000000079a2c65246d288000000000000002c8b3fba4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3002` pass. -/
theorem node3002_first : firstCheck 3002 node3002 = true := by
  cega

/-- The fields `13` to `24` of the node `3002` pass. -/
theorem node3002_second : fieldsCheck 13 12 3002 node3002 = true := by
  cega

/-- The stored value of the node `3003`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3003 : ℕ :=
  consChunk 288 0x80000000000062c282580c3e80000000000093791604b8c47fffffffffff9e7a108c647a <|
  consChunk 288 0x8000000000002b2f4227d48f7fffffffffffc757ba8440317fffffffffffc52b2d7b4682 <|
  consChunk 288 0x7fffffffffffe056b26ec6b08000000000000c60c4fc0cfd7fffffffffffe3c035663abb <|
  consChunk 288 0x800000000000027d66ce2cd97fffffffffffe6904a04556c8000000000000c13fcc09567 <|
  consChunk 288 0x7fffffffffffed31f8b3286f7ffffffffffff9bd2ebdc9e0800000000000044e3d179f8f <|
  consChunk 288 0x800000000000028f05afed4280000000000005f38d228a60800000000000024105753627 <|
  consChunk 288 0x7ffffffffffffb4d0507a19d8000000000000d24b306f45b7ffffffffffffd52734d0f10 <|
  consChunk 288 0x7ffffffffffff8d2c0e340d47ffffffffffffe527b6b6ae17ffffffffffffd67a3c4fc04 <|
  consChunk 288 0x800000010c1ed7ff7749ac1f80000000705bf7b000413a827ffffffffffffd3d9ed0ed56 <|
  consChunk 288 0x8000000026949799fdc489b380000000279047f7b7be3dc9800000006658f38046356d8e <|
  consChunk 288 0x80000000015b6d4ec6e20c76800000000d35104579a69d228000000010ea77ee33620a31 <|
  consChunk 288 0x80000000038efbc7b127506080000000045f12a245b25365800000000753780167ae06e2 <|
  consChunk 288 0x8000000000859754e753c0a08000000001ca71c98b2a2e7e800000000021deeb5c8b80a4 <|
  consChunk 288 0x8000000000b6ecb6f0cfa16c80000000002d71720229875a80000000018283024b4a2bdf <|
  consChunk 288 0x8000000000b6441211d33a1b8000000000342f35d3a8ddcd80000000003447ddc8e6fe53 <|
  consChunk 288 0x80000000000e1ea35e83da44800000000057c73931b09fcc800000000047549dc766bb22 <|
  consChunk 288 0x8000000000000d3de5e91bda80000000000c8885c94eed7380000000004c74bd956ef5b4 <|
  0x80000000000751de5fbe31ba800000000007d072a7e70eab8000000000000002db5e9efa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3003` pass. -/
theorem node3003_first : firstCheck 3003 node3003 = true := by
  cega

/-- The fields `13` to `24` of the node `3003` pass. -/
theorem node3003_second : fieldsCheck 13 12 3003 node3003 = true := by
  cega

/-- The stored value of the node `3004`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3004 : ℕ :=
  consChunk 288 0x80000000000065f8bff1139e8000000000009907c1943f8d7fffffffffff9c00d50f0b8d <|
  consChunk 288 0x8000000000002d1c78af8a1c7fffffffffffc5b70cb068397fffffffffffc2a3e0ddbc8e <|
  consChunk 288 0x7fffffffffffdf055861ab888000000000000d2748d15d7d7fffffffffffe320ea2f93f0 <|
  consChunk 288 0x800000000000030a384561a07fffffffffffe5b0f5f565a78000000000000c5d676f72f3 <|
  consChunk 288 0x7fffffffffffec7a3de2a8437ffffffffffff96b23c846d2800000000000042803178e99 <|
  consChunk 288 0x80000000000002d7272f34c28000000000000642c312fd69800000000000020d4f62f5cf <|
  consChunk 288 0x7ffffffffffffb64dcd061e78000000000000d93584c4a697ffffffffffffd283ad64dd2 <|
  consChunk 288 0x7ffffffffffff8a38a647b6a7ffffffffffffdfceaf1eedf7ffffffffffffd3e900297e1 <|
  consChunk 288 0x8000000118d0d233bb197dab8000000075d02a97d8159ad67ffffffffffffcf19864cb4d <|
  consChunk 288 0x8000000028575a4823614423800000002955de143b640ceb800000006adf20a682da6fcd <|
  consChunk 288 0x80000000016d6069bdb7c401800000000dcac9d8d39a95f08000000011af170efbd67b10 <|
  consChunk 288 0x8000000003b7db32d977f3118000000004907edf939363a98000000007a9c61c912657c7 <|
  consChunk 288 0x80000000008bde13d061350c8000000001dcdef432310382800000000022bf0919100857 <|
  consChunk 288 0x8000000000bf25cdf346b41980000000002e97e458144d578000000001956a385645bf89 <|
  consChunk 288 0x8000000000bf169b9e76be138000000000366fa8ef5290448000000000361b1a1a10c2b9 <|
  consChunk 288 0x80000000000e5264f46429ec80000000005b4b68e4122de28000000000494a84c485dbd2 <|
  consChunk 288 0x8000000000000dcf15574b5680000000000cd160c03b405880000000004ff7323976cb47 <|
  0x8000000000077e0d9aa2e7cb800000000008081b378f08d68000000000000002ee9e756b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3004` pass. -/
theorem node3004_first : firstCheck 3004 node3004 = true := by
  cega

/-- The fields `13` to `24` of the node `3004` pass. -/
theorem node3004_second : fieldsCheck 13 12 3004 node3004 = true := by
  cega

/-- The stored value of the node `3005`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3005 : ℕ :=
  consChunk 288 0x80000000000069135f2d3ca68000000000009e701c8652677fffffffffff99c1e9ba8381 <|
  consChunk 288 0x8000000000002f0b8151004a7fffffffffffc42f5ea3ec497fffffffffffc0209e58477c <|
  consChunk 288 0x7fffffffffffddb3ba54dd9c8000000000000df3806aacac7fffffffffffe2954dc46410 <|
  consChunk 288 0x80000000000003a2aded54797fffffffffffe4d568ab900f8000000000000c9ccb3e4beb <|
  consChunk 288 0x7fffffffffffebc3307778467ffffffffffff91837b6d8da80000000000003f5a572614f <|
  consChunk 288 0x8000000000000325b671bed08000000000000692877bdac880000000000001d0fa698127 <|
  consChunk 288 0x7ffffffffffffb84fa4c0a888000000000000dff4df2fa2b7ffffffffffffcfd2fd2669e <|
  consChunk 288 0x7ffffffffffff877a3dc7a647ffffffffffffd9f5dc1d4097ffffffffffffd14e26196fe <|
  consChunk 288 0x80000001263b2931b5230bbd800000007b9c5c1b01d998b37ffffffffffffc9f8c0e2ded <|
  consChunk 288 0x800000002a31d78636d802a5800000002b3353a669db3049800000006f9dcbdfbc0cd3d2 <|
  consChunk 288 0x8000000001807a6478c242f8800000000e686f36425856df80000000127dc6d4bdbd53ee <|
  consChunk 288 0x8000000003e28ceb94de750f8000000004c4a34654038df9800000000804603c19aa63e1 <|
  consChunk 288 0x8000000000928100eba2bcef8000000001f04b4f9fa74bae800000000023c87653c999b0 <|
  consChunk 288 0x8000000000c7d7f5a57c91c480000000002fccd2e64881c58000000001a92ffc17997534 <|
  consChunk 288 0x8000000000c847c39b7830d0800000000038d24dfad244cb80000000003809f343a7b011 <|
  consChunk 288 0x80000000000e9061e9ece2ae80000000005f03161a53f9fb80000000004b4bc013e49539 <|
  consChunk 288 0x8000000000000e666c2f37ad80000000000d24b22654a0c1800000000053a0069015255b <|
  0x800000000007aa87a7ec91438000000000084120cfcfbf09800000000000000302771397

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3005` pass. -/
theorem node3005_first : firstCheck 3005 node3005 = true := by
  cega

/-- The fields `13` to `24` of the node `3005` pass. -/
theorem node3005_second : fieldsCheck 13 12 3005 node3005 = true := by
  cega

/-- The stored value of the node `3006`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3006 : ℕ :=
  consChunk 288 0x8000000000006c074c99adcc800000000000a39f62adc1e07fffffffffff97ccbd6980f1 <|
  consChunk 288 0x80000000000030f8a2fd52e07fffffffffffc2c845d8d0357fffffffffffbda7859da6e3 <|
  consChunk 288 0x7fffffffffffdc647838ab8d8000000000000ec4ac906fc07fffffffffffe2220833963e <|
  consChunk 288 0x800000000000044762a3d6247fffffffffffe3ffe17fef698000000000000ccfbab57db5 <|
  consChunk 288 0x7fffffffffffeb0e42c5d4777ffffffffffff8c4ffabb21180000000000003b55747e866 <|
  consChunk 288 0x800000000000037b401fc5b680000000000006e2310f2ae5800000000000018b1be065f4 <|
  consChunk 288 0x7ffffffffffffbae63973c818000000000000e676317178a7ffffffffffffcd19a9c6f2a <|
  consChunk 288 0x7ffffffffffff84fe3bf7f037ffffffffffffd3948f10e037ffffffffffffceaf55cd2e8 <|
  consChunk 288 0x80000001346a5f996fd77f2a8000000081c7dd443decb7bd7ffffffffffffc471a8d30e2 <|
  consChunk 288 0x800000002c25996a490cb705800000002d2a0a1f1768772280000000749807d7d5f993ad <|
  consChunk 288 0x800000000194cdfc08fc575a800000000f0e8e9ba45a14888000000013570bdff818177e <|
  consChunk 288 0x80000000040f24cfcc57cd1c8000000004fbb263dbe41fbf8000000008637bd7db479731 <|
  consChunk 288 0x80000000009985b8f53bb901800000000204cc7ca9c4e574800000000025011bd988e34c <|
  consChunk 288 0x8000000000d10b33d4d46e3280000000003112f0b12cde0d8000000001bddc8dd04e3049 <|
  consChunk 288 0x8000000000d1dac0376ed6cc80000000003b597541be61a780000000003a171de4067bd8 <|
  consChunk 288 0x80000000000edada0e40aa0e800000000062f1fdb437228980000000004d5a51e6fef379 <|
  consChunk 288 0x8000000000000f040f12370680000000000d841b31e459fc800000000057712129658c8a <|
  0x800000000007d7279f10988f8000000000087b7b9d98bc1a800000000000000316ebe7c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3006` pass. -/
theorem node3006_first : firstCheck 3006 node3006 = true := by
  cega

/-- The fields `13` to `24` of the node `3006` pass. -/
theorem node3006_second : fieldsCheck 13 12 3006 node3006 = true := by
  cega

/-- The stored value of the node `3007`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3007 : ℕ :=
  consChunk 288 0x8000000000006ec79ffcaae4800000000000a87f95d2bf087fffffffffff96331ba27127 <|
  consChunk 288 0x80000000000032df683a07097fffffffffffc18a89e2e60e7fffffffffffbb3fdac0bcfe <|
  consChunk 288 0x7fffffffffffdb1ab2b5e8f88000000000000f99d878e8b67fffffffffffe1cc72b4a6b7 <|
  consChunk 288 0x80000000000004f8eb12f1d27fffffffffffe332fff2f5508000000000000cf368f9c575 <|
  consChunk 288 0x7fffffffffffea5d28601cce7ffffffffffff8723125e068800000000000036511e8785c <|
  consChunk 288 0x80000000000003d85cc53a528000000000000730f1afaa1a800000000000013ab5ba6aa2 <|
  consChunk 288 0x7ffffffffffffbe236bc771f8000000000000eca3812e3a37ffffffffffffca5d595101b <|
  consChunk 288 0x7ffffffffffff82d3dd35a377ffffffffffffcca1e2602b77ffffffffffffcc139e17f75 <|
  consChunk 288 0x80000001436c4557bdaf3a7e80000000885ae87bbe1710b27ffffffffffffbe7e248c9d3 <|
  consChunk 288 0x800000002e345560215044ec800000002f3b80fcbdd0db888000000079d13114d4ef97ab <|
  consChunk 288 0x8000000001aa6f112a1c5406800000000fbdc7547744674580000000143b73b68740aaac <|
  consChunk 288 0x80000000043db88569207a2c800000000535e48260d609eb8000000008c751ed44e4ed52 <|
  consChunk 288 0x8000000000a0f2406784f15f80000000021a7aff8e4c7a368000000000266f6210094a6d <|
  consChunk 288 0x8000000000dac835c2dcfb218000000000326d764452104e8000000001d378b0978b61ad <|
  consChunk 288 0x8000000000dbd326c855725980000000003e079c1562f72b80000000003c45a1e61d9fe3 <|
  consChunk 288 0x80000000000f344fd4dab3e18000000000671c301287e45680000000004f78cb25c6a617 <|
  consChunk 288 0x8000000000000fa81e98e4bc80000000000df163a00a8e1580000000005b6cb3ef271258 <|
  0x80000000000803c2d6860df8800000000008b720d08c4d9680000000000000032c002faa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3007` pass. -/
theorem node3007_first : firstCheck 3007 node3007 = true := by
  cega

/-- The fields `13` to `24` of the node `3007` pass. -/
theorem node3007_second : fieldsCheck 13 12 3007 node3007 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
