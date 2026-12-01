/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0501
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4104` to `4111` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4104` to `4111`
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

* `node4104` to `node4111`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4104_first`, `_second` to `node4111_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4104`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4104 : ℕ :=
  consChunk 288 0x7ffffffffffffde58e6c9cdb7ffffffffffffdb7d5c81edc800000000000023980643379 <|
  consChunk 288 0x7ffffffffffffebec8d1bd5380000000000001770b8edacf80000000000001bb7e792d77 <|
  consChunk 288 0x80000000000000d4dacf06a87fffffffffffffa95f2b6d7980000000000000ff5efddb8a <|
  consChunk 288 0x7fffffffffffffba4b9e6b5c8000000000000079398eaa2a7fffffffffffff594a2878e3 <|
  consChunk 288 0x800000000000004f3664a0de80000000000000247717ed207fffffffffffffa4b840a5aa <|
  consChunk 288 0x80000000000000210a4b57407fffffffffffffbecadb3ec37fffffffffffffffa5fa6769 <|
  consChunk 288 0x80000000000000081e0e412e7fffffffffffffd1867d2ec280000000000000293132b6be <|
  consChunk 288 0x800000000000002437711d4580000000000000057a6c00e4800000000000002f8febd7d1 <|
  consChunk 288 0x80000002b7c4c4ecc634f56d80000002940cff20615b0d467ffffffffffffffb0b4fa86f <|
  consChunk 288 0x8000000122eecc704031969a80000001943e64fb699c91508000000250bdce31492d7483 <|
  consChunk 288 0x800000000fe427bc0327570f8000000089670071333e196080000000d71f366b05379e90 <|
  consChunk 288 0x800000002089de96bfb6d4b4800000003c702ebf7084d0638000000060cc8bb748ebfe07 <|
  consChunk 288 0x8000000002aab0200ee1b7f3800000001305c1e7a4e09806800000000afb244e09c1c5be <|
  consChunk 288 0x80000000095a1cf0848d20aa800000000031272620d7ed73800000000e6c132b916338d9 <|
  consChunk 288 0x8000000005688fb68c96dd9d80000000037958ffb368067e800000000317f32712630d69 <|
  consChunk 288 0x8000000000443d1362e0c90180000000053eed64acde69fd800000000048e3e1e9a8c7d6 <|
  consChunk 288 0x800000000000000008d2e042800000000037ff7e7fed9754800000000317582bc100d423 <|
  0x800000000003b4441bdbe94a800000000003b3de212f5e89800000000000000000e0a4c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4104` pass. -/
theorem node4104_first : firstCheck 4104 node4104 = true := by
  cega

/-- The fields `13` to `24` of the node `4104` pass. -/
theorem node4104_second : fieldsCheck 13 12 4104 node4104 = true := by
  cega

/-- The stored value of the node `4105`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4105 : ℕ :=
  consChunk 288 0x7ffffffffffffddd1775cd347ffffffffffffdae7a127b978000000000000242b6b9f626 <|
  consChunk 288 0x7ffffffffffffeba39b63600800000000000017c97b438be80000000000001c247563bb6 <|
  consChunk 288 0x80000000000000d788fb08327fffffffffffffa83b4a84cd8000000000000102cf32f43b <|
  consChunk 288 0x7fffffffffffffb99c1553e7800000000000007a8817425b7fffffffffffff575a62a3ba <|
  consChunk 288 0x800000000000004ffcb792e8800000000000002533a88d5f7fffffffffffffa3d75c001c <|
  consChunk 288 0x8000000000000021261ce1957fffffffffffffbdfa4391727fffffffffffffff55ff2a9e <|
  consChunk 288 0x800000000000000876a122237fffffffffffffd1213620648000000000000029e9e3a9f0 <|
  consChunk 288 0x8000000000000024ae45e2ef8000000000000005c09147a4800000000000003022e6e88a <|
  consChunk 288 0x80000002c3e0746326a699ee800000029fb35babdb22ffeb7ffffffffffffffad741d883 <|
  consChunk 288 0x80000001276f399c4dc342ee800000019ad1af0fcab840f9800000025ac70d2f2e493378 <|
  consChunk 288 0x800000001018ee6a4c908776800000008b3f5c945b0bbd4580000000da403c2d3ac8187d <|
  consChunk 288 0x8000000020d8c1fa9ab44817800000003d156c7f3c8af1d68000000061f8c8b8f7f221f6 <|
  consChunk 288 0x8000000002bbf21b3879257780000000132c052626c18674800000000b122d6dda2707bc <|
  consChunk 288 0x800000000976d33f7611978980000000003231daea73a4d4800000000e89ca3c8254cda7 <|
  consChunk 288 0x8000000005717c75931202a780000000038bf496daa5c15f800000000318e4deae7ebba1 <|
  consChunk 288 0x8000000000465db0aa90e58380000000054e4c065630754380000000004bdf91f03432a8 <|
  consChunk 288 0x800000000000000008fe1d038000000000398af433114a7e8000000003215723418d0375 <|
  0x800000000003be07cfbc84ed800000000003bda11c0b9b1d800000000000000000e35cb3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4105` pass. -/
theorem node4105_first : firstCheck 4105 node4105 = true := by
  cega

/-- The fields `13` to `24` of the node `4105` pass. -/
theorem node4105_second : fieldsCheck 13 12 4105 node4105 = true := by
  cega

/-- The stored value of the node `4106`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4106 : ℕ :=
  consChunk 288 0x7ffffffffffffdd4ac6834b77ffffffffffffda5293d6bed800000000000024be3828c40 <|
  consChunk 288 0x7ffffffffffffeb5b718e537800000000000018217a3941180000000000001c9043f736d <|
  consChunk 288 0x80000000000000da2b99341b7fffffffffffffa71bab3ee68000000000000106339a8d90 <|
  consChunk 288 0x7fffffffffffffb8f1d019ca800000000000007bce584f007fffffffffffff55750853e0 <|
  consChunk 288 0x8000000000000050bd86c53c8000000000000025f0e4d0887fffffffffffffa2fd48cb73 <|
  consChunk 288 0x80000000000000213e571a127fffffffffffffbd2ca481ca7fffffffffffffff03a77884 <|
  consChunk 288 0x8000000000000008d00de52c7fffffffffffffd0bf003f81800000000000002aa207f254 <|
  consChunk 288 0x800000000000002523b7bf16800000000000000607270a908000000000000030b3da6749 <|
  consChunk 288 0x80000002cfff0d11a6aeffc080000002ab5e5d674fd89b5b7ffffffffffffffaa33b37d4 <|
  consChunk 288 0x800000012beac0306226475a80000001a1618a0a2cbb29168000000264cf9baf60b16b3c <|
  consChunk 288 0x80000000104d10c5b8d2a9a5800000008d12b8df2ed2b04480000000dd5ba69af57c39e2 <|
  consChunk 288 0x80000000212583dab065edb8800000003db7289ea1839f858000000063207058abda9ffb <|
  consChunk 288 0x8000000002cd6d3b7f679595800000001350e101ed2bb41f800000000b286864eb0eabe4 <|
  consChunk 288 0x80000000099329dc28b6fb6d8000000000334cfad895154e800000000ea67fe6df44acd1 <|
  consChunk 288 0x80000000057a0248cb7a8b8280000000039eaa22e3c60f6780000000031986e8963d4d92 <|
  consChunk 288 0x80000000004886aca4d26d9980000000055d6f1acb9c3c7780000000004eecc9828b578d <|
  consChunk 288 0x800000000000000009298b3580000000003b19423b3535bf80000000032b333b6c0c1829 <|
  0x800000000003c7c58a3591a6800000000003c75e20508680800000000000000000e6151f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4106` pass. -/
theorem node4106_first : firstCheck 4106 node4106 = true := by
  cega

/-- The fields `13` to `24` of the node `4106` pass. -/
theorem node4106_second : fieldsCheck 13 12 4106 node4106 = true := by
  cega

/-- The stored value of the node `4107`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4107 : ℕ :=
  consChunk 288 0x7ffffffffffffdcc4e2064687ffffffffffffd9be4317d9a800000000000025505def789 <|
  consChunk 288 0x7ffffffffffffeb1418801f480000000000001878ab9b85180000000000001cfb4792495 <|
  consChunk 288 0x80000000000000dcc24e15547fffffffffffffa60073cdef80000000000001098bc36985 <|
  consChunk 288 0x7fffffffffffffb84ce402c5800000000000007d0c27c7747fffffffffffff539a5bec67 <|
  consChunk 288 0x800000000000005178c3c7fe8000000000000026aebb9bc07fffffffffffffa22a1d97c3 <|
  consChunk 288 0x800000000000002153032c4e7fffffffffffffbc620dc0807ffffffffffffffeaf0039b7 <|
  consChunk 288 0x80000000000000092a3d42947fffffffffffffd05fd738e5800000000000002b59881b59 <|
  consChunk 288 0x800000000000002597bed6c180000000000000064e14ea68800000000000003142bf9cb7 <|
  consChunk 288 0x80000002dc1ff7acd4aff8fd80000002b70d7b243f3c951e7ffffffffffffffa6f50bb17 <|
  consChunk 288 0x8000000130611307c4e6c82680000001a7ed9016333defc0800000026ed6ef147e2df4b1 <|
  consChunk 288 0x8000000010808ad161a3b268800000008ee0f1b9e7db1fe180000000e0713bce1c13c7e7 <|
  consChunk 288 0x8000000021702131d6778c8f800000003e555905012f28798000000064436cbd1657b139 <|
  consChunk 288 0x8000000002df2107912f5f998000000013745617b960a0da800000000b3dd4fa3c23f76e <|
  consChunk 288 0x8000000009af2062946e5c6c8000000000347923921ee45f800000000ec235454fe216d7 <|
  consChunk 288 0x80000000058222d7e27eb5b68000000003b1783fb2c407b7800000000319db21ed20f767 <|
  consChunk 288 0x80000000004ab7e1e9b6316080000000056c56b74ffc08568000000000520b4ed360b058 <|
  consChunk 288 0x80000000000000000955292d80000000003caa464c49c9ce800000000334ec11f93b9cd0 <|
  0x800000000003d17ce45ed863800000000003d114c7167e7b800000000000000000e8ce02

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4107` pass. -/
theorem node4107_first : firstCheck 4107 node4107 = true := by
  cega

/-- The fields `13` to `24` of the node `4107` pass. -/
theorem node4107_second : fieldsCheck 13 12 4107 node4107 = true := by
  cega

/-- The stored value of the node `4108`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4108 : ℕ :=
  consChunk 288 0x7ffffffffffffdc3fd5ac1c17ffffffffffffd92abb5a935800000000000025e1d1080f6 <|
  consChunk 288 0x7ffffffffffffeacd97add62800000000000018cf06c6e1f80000000000001d6576377c5 <|
  consChunk 288 0x80000000000000df4cd049577fffffffffffffa4e9c3769d800000000000010cd75003da <|
  consChunk 288 0x7fffffffffffffb7ad5e902e800000000000007e416817eb7fffffffffffff51ca902443 <|
  consChunk 288 0x80000000000000522e69613780000000000000276d1cd9397fffffffffffffa15de66122 <|
  consChunk 288 0x800000000000002164305a427fffffffffffffbb9a88febb7ffffffffffffffe58194ca1 <|
  consChunk 288 0x80000000000000098515e01a7fffffffffffffd003b07619800000000000002c104e2289 <|
  consChunk 288 0x80000000000000260a564387800000000000000695406a7c8000000000000031cf9448e6 <|
  consChunk 288 0x80000002e84255813e1106d680000002c2bfea3d9b9328a27ffffffffffffffa3b98e04a <|
  consChunk 288 0x8000000134d1c006667d509180000001ae752c15c41eb3318000000278dc3c693fd04911 <|
  consChunk 288 0x8000000010b355ffe599bcb38000000090a9ce56fef66e1d80000000e380a3ed151fa3ea <|
  consChunk 288 0x8000000021b88ff7b2871071800000003eefe7c98626bbfa8000000065619745ad2f2c19 <|
  consChunk 288 0x8000000002f10cd55ef545b6800000001396606541fda0a6800000000b52705ccc99d29b <|
  consChunk 288 0x8000000009cab4c9129a9ba0800000000035b6c109d6c2aa800000000edce80a5ef671b6 <|
  consChunk 288 0x800000000589de768573a1168000000003c45d4f07812dce800000000319e24b8ab27de8 <|
  consChunk 288 0x80000000004cf14fc051d60080000000057b0208c4fe82fc8000000000553afb00beae2a <|
  consChunk 288 0x80000000000000000980f53f80000000003e3e096612dd9080000000033e80d1b27acaaf <|
  0x800000000003db2cbfaaba74800000000003dac3f1d03962800000000000000000eb8757

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4108` pass. -/
theorem node4108_first : firstCheck 4108 node4108 = true := by
  cega

/-- The fields `13` to `24` of the node `4108` pass. -/
theorem node4108_second : fieldsCheck 13 12 4108 node4108 = true := by
  cega

/-- The stored value of the node `4109`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4109 : ℕ :=
  consChunk 288 0x7ffffffffffffdbbbab26bca7ffffffffffffd89806e454b80000000000002672879a726 <|
  consChunk 288 0x7ffffffffffffea87f50cb5a8000000000000192484b8f8d80000000000001dcec7b82ca <|
  consChunk 288 0x80000000000000e1cae9836b7fffffffffffffa3d7b231b2800000000000011015f798fd <|
  consChunk 288 0x7fffffffffffffb713450039800000000000007f6e08e4727fffffffffffff5005c71862 <|
  consChunk 288 0x8000000000000052de7c168a80000000000000282bf94c2e7fffffffffffffa098a3e6de <|
  consChunk 288 0x800000000000002171f474a07fffffffffffffbad619b97f7ffffffffffffffdff05e0b5 <|
  consChunk 288 0x8000000000000009e07bfeb97fffffffffffffcfaa7ac5e8800000000000002cc6454fb6 <|
  consChunk 288 0x80000000000000267b7c0ec38000000000000006dc8ca4ea80000000000000325a5aba82 <|
  consChunk 288 0x80000002f4650fecc173f81480000002ce74acbb314cfc6f7ffffffffffffffa082bebca <|
  consChunk 288 0x80000001393c3875c178d2c980000001b4f7a425c5cd26628000000282de867948c753b9 <|
  consChunk 288 0x8000000010e569cef9dce92780000000926d05b103be208180000000e6897011d3082fcc <|
  consChunk 288 0x8000000021fec0e975d44132800000003f86b62004eaab6b80000000667abc960ea59097 <|
  consChunk 288 0x8000000003032fc9c4947b258000000013b6f8846f9985ad800000000b6635d0e5f99701 <|
  consChunk 288 0x8000000009e5e3c6b599cbd4800000000037061df72110fc800000000ef6936e0afd219c <|
  consChunk 288 0x8000000005913490d4e178358000000003d7577a13d1ad038000000003199c6a515d63f5 <|
  consChunk 288 0x80000000004f331ebf6c7b918000000005896f8e5b3275b48000000000587bbe1ad34294 <|
  consChunk 288 0x800000000000000009acedbd80000000003fd4c069273e53800000000347f04c56b1364f <|
  0x800000000003e4d381e06564800000000003e46a064509e8800000000000000000ee411a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4109` pass. -/
theorem node4109_first : firstCheck 4109 node4109 = true := by
  cega

/-- The fields `13` to `24` of the node `4109` pass. -/
theorem node4109_second : fieldsCheck 13 12 4109 node4109 = true := by
  cega

/-- The stored value of the node `4110`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4110 : ℕ :=
  consChunk 288 0x7ffffffffffffdb386a7161e7ffffffffffffd8062e3429f800000000000027027980b03 <|
  consChunk 288 0x7ffffffffffffea43354e3e0800000000000019791fcc47680000000000001e373565dd6 <|
  consChunk 288 0x80000000000000e43c73d9ea7fffffffffffffa2ca51bdc2800000000000011347830e16 <|
  consChunk 288 0x7fffffffffffffb67e9556218000000000000080920552637fffffffffffff4e4c1486d7 <|
  consChunk 288 0x80000000000000538908e9798000000000000028eb42241f7fffffffffffff9fda4d1484 <|
  consChunk 288 0x80000000000000217c6b26117fffffffffffffba14be38917ffffffffffffffda3dc47cf <|
  consChunk 288 0x800000000000000a3c5192467fffffffffffffcf541f44e6800000000000002d7b59bbb5 <|
  consChunk 288 0x8000000000000026eb308a48800000000000000723da74b48000000000000032e318f91a <|
  consChunk 288 0x800000030086f515575c52fd80000002da2aab970891a99f7ffffffffffffff9d523c514 <|
  consChunk 288 0x800000013d9fe045c17eb9b680000001bb742cecab0b2b44800000028cdcb7d9fc54ca07 <|
  consChunk 288 0x800000001116bcde7c67887b80000000942a4784b41fe0fd80000000e98b26cbc57be3eb <|
  consChunk 288 0x800000002242a2a214d3bdbd800000004019a17e9a38def880000000678ea3ca6ccecef9 <|
  consChunk 288 0x80000000031588e0bfc5c1d08000000013d615c00cfb7091800000000b791fd8697427ff <|
  consChunk 288 0x800000000a00a989240119e080000000003867794852c07f800000000f0f31ba6e6f7cce <|
  consChunk 288 0x8000000005982451da611b1a8000000003ea64bdc1038338800000000319095497c1e2e8 <|
  consChunk 288 0x8000000000517d99034ac3738000000005979d7f656eff9680000000005bcd9a86f2929e <|
  consChunk 288 0x800000000000000009d910fa8000000000416ec061c9be45800000000351392abd2b3531 <|
  0x800000000003ee6f74988447800000000003ee054e0da91c800000000000000000f0fb45

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4110` pass. -/
theorem node4110_first : firstCheck 4110 node4110 = true := by
  cega

/-- The fields `13` to `24` of the node `4110` pass. -/
theorem node4110_second : fieldsCheck 13 12 4110 node4110 = true := by
  cega

/-- The stored value of the node `4111`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4111 : ℕ :=
  consChunk 288 0x7ffffffffffffdab61a8b14a7ffffffffffffd77538c7547800000000000027919f88f02 <|
  consChunk 288 0x7ffffffffffffe9ff5c5e114800000000000019ccd32bd9b80000000000001e9eb9731af <|
  consChunk 288 0x80000000000000e6a153e3707fffffffffffffa1c1afebe280000000000001166bc654e1 <|
  consChunk 288 0x7fffffffffffffb5ef48b7778000000000000081ad602baf7fffffffffffff4c9d82c551 <|
  consChunk 288 0x80000000000000542e2282698000000000000029aae866717fffffffffffff9f22d2393e <|
  consChunk 288 0x800000000000002183b430407fffffffffffffb9567190337ffffffffffffffd46b543dd <|
  consChunk 288 0x800000000000000a9876c2b27fffffffffffffcf00835c93800000000000002e2f779f8c <|
  consChunk 288 0x80000000000000275975269580000000000000076b091265800000000000003369d72a88 <|
  consChunk 288 0x800000030ca6dbccab9740e480000002e5e0d798720542947ffffffffffffff9a29b75d2 <|
  consChunk 288 0x8000000141fc20f735e6148e80000001c1ea019dd83ff7c18000000296d5c3633868facf <|
  consChunk 288 0x800000001147464797e358008000000095e1475e9bc1660680000000ec855395bbce2164 <|
  consChunk 288 0x80000000228425566c1b999a8000000040a889e0be24885b80000000689d174af06e63cd <|
  consChunk 288 0x80000000032816fc9637962f8000000013f3b08d2d52bad6800000000b8b299591bde22a <|
  consChunk 288 0x800000000a1b029246d14a79800000000039db1b2f8516ef800000000f26be20093306f6 <|
  consChunk 288 0x80000000059ead5e0b4b77418000000003fd82ff318a006e800000000318294c09153fca <|
  consChunk 288 0x800000000053d1169c5029598000000005a58a459bef331380000000005f3097e72fd932 <|
  consChunk 288 0x80000000000000000a055d488000000000430c684418610d80000000035a5a28805822c1 <|
  0x800000000003f7ff242ec36d800000000003f7945585d6c8800000000000000000f3b5d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4111` pass. -/
theorem node4111_first : firstCheck 4111 node4111 = true := by
  cega

/-- The fields `13` to `24` of the node `4111` pass. -/
theorem node4111_second : fieldsCheck 13 12 4111 node4111 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
