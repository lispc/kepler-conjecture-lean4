# DELIVERY — lane `t11-222-packed-muls-w1` (2026-12-06)

**判词：PASS**（带证明的 `mulS` + 对称 Hessian 落库候选；42/42 叶端到端通过；
新链全树 ≈5.374 h ≈ **2.72× HOL = WITHIN-BAND**；零新增信任）。

- 主仓 tracked 文件零改动；`git status --porcelain` 空。
- `patch.diff`：**3 个新文件**，`git -C 主仓 apply --check` **PASS**，apply 后
  `git status` 无 `D`（纯新增）。
- 工具链 4.32.2；单文件 `nice -n 19 lake env lean`，全程 lean ≤3（本车道 1），
  pressure 1；池 = `cp -Rc` 复制式克隆（pre-existing 4 symlink，未新增）。

## 1. 新模块（`lean/Kepler/Text/TaylorCert/`）

| 文件 | 行数 | 内容 | RC | `#print axioms` |
|---|---|---|---|---|
| `PackedMulS.lean` | 223 | `PQI.mulS`（九符号分支，每支 2 个角点积；`I.hi*J.lo` 真角点）× `mulS_eq`（= 落库 `mul`，9 例 min/max 证明）× `covers_mulS`（与 `PQI.covers_mul` 同签名）× `wfI_mulS` | 0 | 标准三 |
| `PackedJetSym.lean` | 154 | `pMulJetS`（`pMulJet` 的 `mulS` 版 + `e i j = if j≤i then F i j else F j i`）× `wfP_pMulJetS` × `coversJet_pMulJetS`（镜像落库 `coversJet_pMulJet`） | 0 | 标准三 |
| `PackedFuseSym.lean` | 376 | `pRuleSym`（tag 11 = `pAtanNativeJetT`，tag 4 = `pMulJetS`，其余 `pRuleXWith`）× `pRuleSym_sound` × `pFuseNodesSym` × `pCheckFuseSym` × `pFuseNodesSym_sound` × `pFuseNodesSym_length` × `pCheckFuseSym_nliCheck` × `pCheckFuseSym_validA`（= `pCheckFuseTP_validA` 同形） | 0 | 标准三 |

全部证明 `#print axioms` 为标准三（`[propext, Classical.choice, Quot.sound]`，
若干仅为 `[propext]`），**无 `sorryAx`**，无新增 `axiom`/`sorry`/`admit`/
`native_decide`。未改任何落库陈述/定义。

## 2. 42 叶端到端（`PackedFuseSymSamp.lean`，车道内证据文件，不入补丁）

同一 42 片抽样叶（main 16 / c 14 / s 12，`PerfSamp11Data`）：
**42/42 `decide +kernel` = true，rc=0，零 error**，wall 70.45 s，RSS 8.64 GB。

| 组 | 叶数 | s/叶 | 目标 | 结果 |
|---|---|---|---|---|
| main | 16 | mean **3.762**（3.660–3.810） | ≤4.0 | **PASS** |
| c（c135/c126/c234） | 14 | mean **0.358**（0.327–0.401） | ≤0.4 | 13/14 PASS；`samp16` 0.401 s（+1 ms） |
| s（s56/s45） | 12 | **0.076**（12 叶累计 `type checking 916ms`） | — | — |

负对照（同文件 `PackedFuseSymNeg.lean`，内核 `decide`，rc=0）：删 `sol0`
字面量 ⇒ `= false`（2.02 s）；宽度向量加倍 ⇒ `= false`（0.63 s）；正对照同叶
`= true`（3.88 s）；三者 axioms 均 `[propext]` ⇒ 接受非平凡。

## 3. 全树折算（8,530 叶 = main 4,897 / c 2,299 / s 1,334）

4,897×3.7619 + 2,299×0.3583 + 1,334×0.0763 = **19,347 s = 5.374 h**；
HOL batch3 7,113.9 s（0.7423 s/叶）⇒ **2.72× HOL = WITHIN-BAND**（§7.3）。

与计时复刻对照（`t11-222-perfprobe-w1`，18 叶 3.74/0.34、5.3 h/2.69×）：
main +0.6%、c +5%、树 +1%，仍在目标内；证明化未引入可测开销（`mulS` 与
`pMulJetS` 的项结构与复刻逐项同形）。

## 4. PARITY CARD（Evidence.md §5）

六维全部给出：义务数 **0.890×**（PARITY）；证书单位 STRUCTURAL-DIFF（HOL 不落盘
叶盒、DTT 必须携带 DAG，给出可实现下界口径）；源码字节 **0.719× 行 / 0.834× 字节
（PARITY）**；产物字节 STRUCTURAL-DIFF；计算成本 **2.72×（WITHIN-BAND）**；
信任类别不弱于 HOL（叶判决为纯内核，HOL 包装层用 `REAL_ARITH` oracles）。
HOL 原值均带 `file:line`（`m_taylor.hl:1029,1073,1081`、
`informal_search.hl:131,194,201`、`main_verifier.hl:9-14,18,34`、
`arith_float.hl:3605`），batch3 数字只引用 `docs/priority-queue.md:146,360`
与 `docs/t11-campaign.md` §3，未新编。

## 5. 偏离工单（全部写入 Evidence.md §6）

1. **复刻件 `mulS` 的 1b 分支角点错**（`0≤J.lo ∧ I.hi≤0`：复刻取
   `I.lo*J.lo`，真最大值是 `I.hi*J.lo`）。复刻仅计时件，18 叶仍通过（欠估只
   会更难过）；落库候选已用真角点，成本不变。**建议记 ERRATA**。
2. `PackedMulS.lean` 比工单多 import `PackedDom`/`PackedExt`（`wfI_of_covers`、
   `wfI_mul` 所在），无落库文件改动。
3. `PackedFuseSym` 带 `set_option maxHeartbeats 2000000`（镜像落库
   `PackedFuseTight`；只影响 elaboration）。
4. s 型单价改用 12 叶单独 run 的累计 `type checking`/12（`--profile` 默认
   100 ms 阈值不打印更快的声明）。
5. c 目标 0.4 s 有 1 片 0.401 s（+1 ms），不掩盖。

## 6. 产物

`patch.diff`（3 文件）+ `DELIVERY.md` + `Evidence.md` + `logs/`（全部编译日志、
`STATUS.md`）+ `src/`（3 模块 + 2 个抽样驱动，供复现）。
