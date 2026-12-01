/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0089
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `808` to `815` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `808` to `815`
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

* `node0808` to `node0815`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0808_first`, `_second` to `node0815_first`, `_second`: the two tests of a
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

/-- The stored value of the node `808`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0808 : ℕ :=
  consChunk 288 0x8000000000000a65b18b175b8000000000003c3f013564317fffffffffffd497b07c5937 <|
  consChunk 288 0x80000000000007628a2e089a7ffffffffffff209c0da50677ffffffffffff2d91f6cb9d6 <|
  consChunk 288 0x7ffffffffffffa338e6aa5c080000000000005ebe318fee87ffffffffffffa648425faf2 <|
  consChunk 288 0x80000000000001cc743eeb547ffffffffffffd2ca957d99c80000000000003ac1f4a56db <|
  consChunk 288 0x7fffffffffffff436aaf26e67ffffffffffffe68b408a655800000000000033bc1dae4dd <|
  consChunk 288 0x7fffffffffffff93dbaf6b238000000000000313e0218ea98000000000000012f800582f <|
  consChunk 288 0x7fffffffffffffede77aace180000000000001605bd2a7847fffffffffffff7630750495 <|
  consChunk 288 0x7ffffffffffffe805ab2c2c07ffffffffffffef76540321e7ffffffffffffed9c48dca42 <|
  consChunk 288 0x80000000029d9d0463388c068000000004fa81f1b4f9c6127fffffffffffff91ee67cfe7 <|
  consChunk 288 0x800000000104e14c475544be800000000055945810710faf800000000038afe17f0235f9 <|
  consChunk 288 0x800000000013fc2cb20beabf8000000000291208988f4bfc8000000000b7e0f18292f940 <|
  consChunk 288 0x80000000001e0912b2ca193680000000003f296a5d8eb89d8000000000109d9fca9691e3 <|
  consChunk 288 0x800000000002ac05eb938b3280000000001e5232f5cfea0b8000000000280b970a0f2780 <|
  consChunk 288 0x8000000000097f6ad7f80c59800000000006c19bce440f5080000000001308af5f8351ce <|
  consChunk 288 0x80000000000f8456cbb81bf080000000000ef9e8accc84e980000000001fc2172eacb721 <|
  consChunk 288 0x80000000001853cace21c5b4800000000001aee7f5f277f980000000000b23ae3544a56c <|
  consChunk 288 0x80000000000005d2c0aa8e5580000000001170e143ceb45e80000000000b8d33f83a0711 <|
  0x8000000000013b20f7f77108800000000001751b9f6cb3518000000000000001fa5912a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `808` pass. -/
theorem node0808_first : firstCheck 808 node0808 = true := by
  cega

/-- The fields `13` to `24` of the node `808` pass. -/
theorem node0808_second : fieldsCheck 13 12 808 node0808 = true := by
  cega

/-- The stored value of the node `809`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0809 : ℕ :=
  consChunk 288 0x8000000000000ab8f0081c838000000000003d75c0aae8287fffffffffffd3001e3803d6 <|
  consChunk 288 0x80000000000007b63f324ed97ffffffffffff1e110eb84257ffffffffffff261db3f85bc <|
  consChunk 288 0x7ffffffffffffa1a8ae5e970800000000000060dd43d2d397ffffffffffffa474dd74078 <|
  consChunk 288 0x80000000000001ca069135877ffffffffffffd24b20cc42f80000000000003d958ba47df <|
  consChunk 288 0x7fffffffffffff33c542d3db7ffffffffffffe61b69575598000000000000356413f20bd <|
  consChunk 288 0x7fffffffffffff9b711a2e8880000000000003249aa3999880000000000000173a149988 <|
  consChunk 288 0x7fffffffffffffef12d8c85b800000000000016e19298dd87fffffffffffff7914633e3d <|
  consChunk 288 0x7ffffffffffffe836baf389c7ffffffffffffeea255842647ffffffffffffeca2faaa623 <|
  consChunk 288 0x8000000002a40cc53ff4a4858000000004ff1e362e0442877fffffffffffff8bc2f22d32 <|
  consChunk 288 0x8000000001034d471e075e72800000000052b4eef52df46e80000000003b38bde960a5af <|
  consChunk 288 0x800000000014a6f9ae0cbf4e80000000002b9debb85d756d8000000000bba3ff2052abb8 <|
  consChunk 288 0x80000000001f991d9cba30e780000000003db02a2625d63580000000000f520567c2c347 <|
  consChunk 288 0x800000000002a4b8a057f6428000000000200fa3560a4918800000000026a955b30fe14e <|
  consChunk 288 0x80000000000a059a25d8c8008000000000070760e72422788000000000124372648baeaf <|
  consChunk 288 0x800000000010c875d3b3372680000000000effd00b2d311c80000000001e9b0db33240f3 <|
  consChunk 288 0x800000000018bde78475884980000000000139e77698edda80000000000ade748eb40eae <|
  consChunk 288 0x80000000000005f8e516b50c800000000011dbe427dbce4080000000000a9da18a93622a <|
  0x80000000000137a9e38220a180000000000179f0177cdc3e800000000000000201c1ad38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `809` pass. -/
theorem node0809_first : firstCheck 809 node0809 = true := by
  cega

/-- The fields `13` to `24` of the node `809` pass. -/
theorem node0809_second : fieldsCheck 13 12 809 node0809 = true := by
  cega

/-- The stored value of the node `810`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0810 : ℕ :=
  consChunk 288 0x8000000000000b0f590a334e8000000000003eb0ddadd0237fffffffffffd15cf5b488ab <|
  consChunk 288 0x800000000000080d47cd9ac47ffffffffffff1b835c2892d7ffffffffffff1e8766d9983 <|
  consChunk 288 0x7ffffffffffff9ffc208cad2800000000000062ff9100e4f7ffffffffffffa2b1a191a45 <|
  consChunk 288 0x80000000000001c7eff978527ffffffffffffd1dac373981800000000000040764ea64bf <|
  consChunk 288 0x7fffffffffffff24698a83207ffffffffffffe5a91f24d5e800000000000037295e1734d <|
  consChunk 288 0x7fffffffffffffa2d42241bd8000000000000334f8abc3b6800000000000001c5c155dd0 <|
  consChunk 288 0x7fffffffffffffefca29c7d4800000000000017d402bd92d7fffffffffffff7bf6e72037 <|
  consChunk 288 0x7ffffffffffffe8613fb85da7ffffffffffffedc2e1a23fd7ffffffffffffebb5019e587 <|
  consChunk 288 0x8000000002aa74ae28471e59800000000503a2dc82b778407fffffffffffff84b754d603 <|
  consChunk 288 0x800000000101952a49d8694980000000004fdcaed542ad9780000000003dd2a4a8f6c369 <|
  consChunk 288 0x80000000001553f130a4664880000000002e484bd3b593148000000000bf51978a9f3ef1 <|
  consChunk 288 0x80000000002122ca237b151180000000003c1c998b2f0a9180000000000e25d4790bfae6 <|
  consChunk 288 0x8000000000029c9969e369a1800000000021d939bcbd9ce58000000000253cb8048edacb <|
  consChunk 288 0x80000000000a8d2ec62358d380000000000754a99c1fac6180000000001180404941609d <|
  consChunk 288 0x8000000000120e46fd790c5980000000000f04c1db7acb3380000000001d6152e50d949e <|
  consChunk 288 0x800000000019195cfb54f6a3800000000000de69e84318fb80000000000a983cfddeadb7 <|
  consChunk 288 0x800000000000061fde00ab3f8000000000124e4e74c7b18e800000000009ae93ea075bd2 <|
  0x800000000001344822f4799e8000000000017ec18ceb357a800000000000000209279b82

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `810` pass. -/
theorem node0810_first : firstCheck 810 node0810 = true := by
  cega

/-- The fields `13` to `24` of the node `810` pass. -/
theorem node0810_second : fieldsCheck 13 12 810 node0810 = true := by
  cega

/-- The stored value of the node `811`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0811 : ℕ :=
  consChunk 288 0x8000000000000b6913a735b38000000000003ff0675edee77fffffffffffcfade60cf798 <|
  consChunk 288 0x8000000000000867be79b1987ffffffffffff18f1e63c72e7ffffffffffff16ceb62d297 <|
  consChunk 288 0x7ffffffffffff9e30d752a43800000000000065251f90da07ffffffffffffa0ff505156a <|
  consChunk 288 0x80000000000001c6482e78347ffffffffffffd179332cdf98000000000000436368cfd08 <|
  consChunk 288 0x7fffffffffffff156d52926b7ffffffffffffe5341fbcacc8000000000000390cfcf43de <|
  consChunk 288 0x7fffffffffffffa9e6a131328000000000000344ffbef76a800000000000002264bcd57c <|
  consChunk 288 0x7fffffffffffffeffc11af08800000000000018dd29860747fffffffffffff7ed4196f8e <|
  consChunk 288 0x7ffffffffffffe88389307777ffffffffffffecd8b305c637ffffffffffffead36f2b02f <|
  consChunk 288 0x8000000002b0d4855fcd5dd48000000005080c2b3814fb297fffffffffffff7cbced3caf <|
  consChunk 288 0x8000000000ffb9a8abee279880000000004d0c040573ef9e8000000000407cff816f0e8a <|
  consChunk 288 0x80000000001602f816aa6d0b800000000031104a5e99b4f58000000000c2e73e3d11dc91 <|
  consChunk 288 0x800000000022a3fd9132624480000000003a702c42b711f980000000000d1afb9e668673 <|
  consChunk 288 0x80000000000293abf14cf9ce800000000023ac8dc969c6f4800000000023c7384ed2f0ea <|
  consChunk 288 0x80000000000b15169b8f62a3800000000007a8f89dcd40e0800000000010c1447b8a630c <|
  consChunk 288 0x800000000013527db4156d0580000000000f08b7becf740080000000001c1722714b92af <|
  consChunk 288 0x80000000001964d6adddf0738000000000009d19d552114480000000000a5201d6b661a8 <|
  consChunk 288 0x8000000000000647af613df2800000000012c807f6a6316d800000000008c2910b186c1b <|
  0x80000000000130fb4cd6b6a9800000000001838f4266bea780000000000000021089f38e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `811` pass. -/
theorem node0811_first : firstCheck 811 node0811 = true := by
  cega

/-- The fields `13` to `24` of the node `811` pass. -/
theorem node0811_second : fieldsCheck 13 12 811 node0811 = true := by
  cega

/-- The stored value of the node `812`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0812 : ℕ :=
  consChunk 288 0x8000000000000bc647ac840980000000000041346e9eea277fffffffffffcdf29cc1320a <|
  consChunk 288 0x80000000000008c5bd606e997ffffffffffff165b8994cbe7ffffffffffff0ef34bdc474 <|
  consChunk 288 0x7ffffffffffff9c445c2a0a88000000000000674df5e589c7ffffffffffff9f5ea7b82b2 <|
  consChunk 288 0x80000000000001c527f81b447ffffffffffffd1260dcd1e98000000000000465bee23238 <|
  consChunk 288 0x7fffffffffffff06e729d42a7ffffffffffffe4bc23b0ec480000000000003b0fde9d556 <|
  consChunk 288 0x7fffffffffffffb088f5579b8000000000000354b6a829d580000000000000295a186cb9 <|
  consChunk 288 0x7fffffffffffffef96b7ee37800000000000019fcfe3eff27fffffffffffff81a7c63406 <|
  consChunk 288 0x7ffffffffffffe89bdf426377ffffffffffffebe4a3b42f47ffffffffffffe9ff45eb1be <|
  consChunk 288 0x8000000002b72bb035dad12880000000050c56bbca6fbc327fffffffffffff73c5f6edb1 <|
  consChunk 288 0x8000000000fdbb5c1d5cb1b680000000004a4379978ca21e800000000043373ab6fb1252 <|
  consChunk 288 0x800000000016b3efb8f53ba4800000000033f4e3cc3ee81f8000000000c662940b675173 <|
  consChunk 288 0x8000000000241a9c1a331e89800000000038ac8eef58f7b380000000000c334a17f7a71f <|
  consChunk 288 0x80000000000289f53505cbf48000000000258716be01a1c48000000000224a5c2df39d23 <|
  consChunk 288 0x80000000000b9c4577d28e0e80000000000803be2252c13480000000001008b1007fd710 <|
  consChunk 288 0x80000000001491c9c99cca6280000000000f0bab6a50b90a80000000001abee05bcd8f1f <|
  consChunk 288 0x8000000000199f1bea12b44b8000000000007660a014ef6080000000000a0cc25098c494 <|
  consChunk 288 0x80000000000006705d61923880000000001348d28c0741c3800000000007dc1a162659bd <|
  0x8000000000012dc2ef6dd933800000000001885886092519800000000000000217e71c09

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `812` pass. -/
theorem node0812_first : firstCheck 812 node0812 = true := by
  cega

/-- The fields `13` to `24` of the node `812` pass. -/
theorem node0812_second : fieldsCheck 13 12 812 node0812 = true := by
  cega

/-- The stored value of the node `813`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0813 : ℕ :=
  consChunk 288 0x8000000000000c271b68996d800000000000427d0455663f7fffffffffffcc2ac7df2c22 <|
  consChunk 288 0x80000000000009275ca67a707ffffffffffff13bf2a928b37ffffffffffff06f4f19136e <|
  consChunk 288 0x7ffffffffffff9a343ec552b8000000000000697a11b07757ffffffffffff9dd077fed0e <|
  consChunk 288 0x80000000000001c4a882ff4d7ffffffffffffd0e0e76ef1d8000000000000495ec831e30 <|
  consChunk 288 0x7ffffffffffffef8ef01b3cb7ffffffffffffe440dde29c080000000000003d32cf5d435 <|
  consChunk 288 0x7fffffffffffffb69a9b3f898000000000000364251fd175800000000000003141cd66f2 <|
  consChunk 288 0x7fffffffffffffee8790e0da80000000000001b3349e415c7fffffffffffff846d66a706 <|
  consChunk 288 0x7ffffffffffffe8a8868a0557ffffffffffffeae7a9148ba7ffffffffffffe9397b2d88c <|
  consChunk 288 0x8000000002bd79001b1135a38000000005107fc832e9aac07fffffffffffff69c5e9b26a <|
  consChunk 288 0x8000000000fb9aaa27a4542180000000004783c3d6ce7f6480000000004600d77fe11f9d <|
  consChunk 288 0x80000000001766b2ad1351a9800000000036f4e67f89b9c38000000000c9c1707206a04f <|
  consChunk 288 0x80000000002584858d151823800000000036d3ad306f440980000000000b706cf0990851 <|
  consChunk 288 0x8000000000027f7b8f300be680000000002766336eb57e76800000000020c7b0f0f12a19 <|
  consChunk 288 0x80000000000c21b60a47959e80000000000864586e7b70e480000000000f58ba919af2ef <|
  consChunk 288 0x800000000015c8e31cd83f8280000000000f0d96cb61e1708000000000195b12706adc67 <|
  consChunk 288 0x800000000019c713def5c7a98000000000006a647152d3c7800000000009c97fb5e5133e <|
  consChunk 288 0x8000000000000699ec604d5c800000000013d0492cfbfd70800000000006fda3c38117bf <|
  0x8000000000012a9e98c2cfae8000000000018d1ca70aa2c980000000000000021f3dd2db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `813` pass. -/
theorem node0813_first : firstCheck 813 node0813 = true := by
  cega

/-- The fields `13` to `24` of the node `813` pass. -/
theorem node0813_second : fieldsCheck 13 12 813 node0813 = true := by
  cega

/-- The stored value of the node `814`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0814 : ℕ :=
  consChunk 288 0x8000000000000c8bb1f45d5780000000000043ca3818a9ab7fffffffffffca5617a2a90d <|
  consChunk 288 0x800000000000098cb1104e5e7ffffffffffff111bca7d2187fffffffffffefed3a764db1 <|
  consChunk 288 0x7ffffffffffff97fe273417b80000000000006ba961c2fcb7ffffffffffff9c55b49b1b9 <|
  consChunk 288 0x80000000000001c4e2d8bcf57ffffffffffffd0a955403d080000000000004c6aa6e2b9e <|
  consChunk 288 0x7ffffffffffffeeb9ea629fb7ffffffffffffe3c1fb1979480000000000003f766d5c258 <|
  consChunk 288 0x7fffffffffffffbbfaac35728000000000000373538a2eb6800000000000003a21496327 <|
  consChunk 288 0x7fffffffffffffecbb38a91080000000000001c7f9f0dc7a7fffffffffffff87201d1ca8 <|
  consChunk 288 0x7ffffffffffffe8a7c4af3497ffffffffffffe9e2d0f9ccd7ffffffffffffe882f76c745 <|
  consChunk 288 0x8000000002c3ba9d16b32a688000000005148552699948177fffffffffffff5eb1d172ee <|
  consChunk 288 0x8000000000f957b808bcdae0800000000044cdc17a6f51fc800000000048d9787439c5b6 <|
  consChunk 288 0x8000000000181b12c8dbfeec80000000003a0eeca2fa42b08000000000cd01ef35a4ff1d <|
  consChunk 288 0x800000000026df94d58f89cf800000000034e7b1b27106f580000000000ad3ef329f4715 <|
  consChunk 288 0x8000000000027446af91bd8c80000000002947310c3ed22580000000001f40c987b549c9 <|
  consChunk 288 0x80000000000ca46b06df9421800000000008ca149b60b95e80000000000eb392f03895f3 <|
  consChunk 288 0x800000000016f49454877a0080000000000f0e74336ee308800000000017ee5b07288154 <|
  consChunk 288 0x800000000019dbc9d29fac8b8000000000007906998f963d800000000009893a2735a634 <|
  consChunk 288 0x80000000000006c460f71afd8000000000145ddf62b4e1be800000000006298f25515763 <|
  0x800000000001278de0342b8780000000000191dae7d05d768000000000000002268ccd92

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `814` pass. -/
theorem node0814_first : firstCheck 814 node0814 = true := by
  cega

/-- The fields `13` to `24` of the node `814` pass. -/
theorem node0814_second : fieldsCheck 13 12 814 node0814 = true := by
  cega

/-- The stored value of the node `815`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0815 : ℕ :=
  consChunk 288 0x8000000000000cf42a5f434d800000000000451c1791dfab7fffffffffffc8743f26d735 <|
  consChunk 288 0x80000000000009f5cb4bccf37ffffffffffff0e70915e22a7fffffffffffef68faf7cfed <|
  consChunk 288 0x7ffffffffffff959fdf6387580000000000006ddbc3ce64d7ffffffffffff9aef7c6c54e <|
  consChunk 288 0x80000000000001c5ef9a191d7ffffffffffffd07ef22d11280000000000004f7df8ac482 <|
  consChunk 288 0x7ffffffffffffedf11ecddf67ffffffffffffe33f21bbcb3800000000000041db213bdd3 <|
  consChunk 288 0x7fffffffffffffc0882a614380000000000003824ade4a9f8000000000000043fdcef906 <|
  consChunk 288 0x7fffffffffffffea1d6d2f8280000000000001de154de4e37fffffffffffff89bab37f70 <|
  consChunk 288 0x7ffffffffffffe897e43312c7ffffffffffffe8d7407f83e7ffffffffffffe7dc94edc63 <|
  consChunk 288 0x8000000002c9ee12a5e1eff6800000000518661d799d0a557fffffffffffff528095fb78 <|
  consChunk 288 0x8000000000f6f2709b4f2f858000000000422273bd7bf5b180000000004bc0e4d7212c06 <|
  consChunk 288 0x800000000018d0d8e704079480000000003d415abd5339798000000000d0226f6817a19b <|
  consChunk 288 0x80000000002829a3627e4f21800000000032eb00141cf4b080000000000a5f3c1773f81d <|
  consChunk 288 0x800000000002685f8a2ff6e280000000002b274fe2a0604080000000001db73deb3eea5f <|
  consChunk 288 0x80000000000d2370cff45c6a800000000009342fae1ae66b80000000000e1b61bbec4e5e <|
  consChunk 288 0x80000000001811c41efc7f6380000000000f0e3e825dcfd28000000000167b751f883bd7 <|
  consChunk 288 0x800000000019dc71898c9d81800000000000a1e2ab25258c8000000000094ced08caf5b6 <|
  consChunk 288 0x80000000000006efc0009372800000000014f0e12779bf5c8000000000056222d8dad06a <|
  0x80000000000124906f2f984f80000000000196926f9aff1280000000000000022dd2bac4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `815` pass. -/
theorem node0815_first : firstCheck 815 node0815 = true := by
  cega

/-- The fields `13` to `24` of the node `815` pass. -/
theorem node0815_second : fieldsCheck 13 12 815 node0815 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
