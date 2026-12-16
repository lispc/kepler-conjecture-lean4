# DELIVERY — lane `t11-prulex-tag10-jet-w1` (pRuleX 续作：紧 tag-10 jet + Box B/5546 重发射)

Date: 2026-12-08. Base: main `9ca2f6f5a`（apply-check 基线）；编译世界 = 上道
`t11-prulex-k2-chain-w1` 池的复制式克隆（015f71cf5 + 5546 patch + 上道 10 模块，
Lean 4.32.2，开池三查全过，见 Evidence §1）。

## Verdict: `PRULEX-T10JET-GO`

上道三个拒件（Box B `2468307358` Leaf0 `10_10_11` / Leaf13 `10_10_10`、5546
`5546286427` Leaf104 `12_10_10`）经紧 tag-10 jet 后**全部端到端 rc=0**
（`leafCheckK2` = `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`），
`11_11_11` Leaf134 回归探针仍绿。Box B 9 债 + 5546 全闸的**覆盖性障碍**
（landed `PackedJetX.pAtanJet` 常数括号把每个 tag-10 节点的根值框扩到 O(1)）
已移除。

范围声明（AGENTS §7.2）：GO 指「本道交付的证明件 + 4 类叶样本端到端全绿 +
D5 投影齐」；**全量 13,203+391 叶逐叶重放未在本道执行**（预算），逐叶
guard-margin 风险（exact `r_ib ∈ [0.99,1)` 类，覆盖矩阵采样最坏余量
0.0054/0.0057）仍留待批量重放实测——单叶不过 = packed 模式不可验，非
soundness 缺口。本道无数学负结果、无反例。

## 交付内容（patch.diff，15 个新模块，5,288 行纯加性，零删除）

### A. 上道 10 模块（byte 原样并入；上道 patch 未落库，本道联合交付）

1. `PackedAtanValueW.lean` 2. `PackedJetSymW.lean`（旧道底料）
3. `PackedAtanValueX.lean` 4. `PackedJetSymX2.lean` 5. `NliUnifiedX2.lean`
6. `PackedAtanMono2.lean` 7. `PackedFuseSymK2.lean`
8. `PackedToNLI6FoldK2.lean` 9. `PackedToNLI6TermK2.lean`
10. `PackedToNLI6LeafKitK2.lean`

### B. 本道 5 新模块（紧 tag-10 jet + K2T 镜像链）

11. **`PackedJetSymT10.lean`**（S1，251 行，5.79 s / 5.36 GB）——
    * `covers_atanValueN`：`packQI (atanValue V.toQI)` covers 窄值括号（经上道
      `covers_atanValue`）；
    * `covers_atanSecondN`：**窄二阶通道**——raw `atanSecondRaw = ±2R/((1+R²)(1+r2))`
      在 `atanR ≤ 1` 下对 containment 单调（`tight_mono`），packQI+roundQI 吸收栅格；
    * `pAtanJetT` + `wfP_pAtanJetT` + `coversJet_pAtanJetT`：**紧 tag-10 jet**，
      窄值括号（子值框自身）+ `atanFirst` 梯度 + `atanSecond` Hessian，
      covers 窄 `NLI6.dAtan`，守卫面与 landed `pAtanJet` **完全相同**
      （`dAtanVOK A.toJet ∧ atanR(pVB wp A) ≤ 1`）——soundness 对 landed 语义零改动。
    * **`atanSecond ⊄ atanSecondWide` 细节已入档**（模块头注）：`R ≤ 1` 时
      wide 二阶括号被 `13/20` 封顶（`atanWideBQR = min(b,13/20)`），窄目标无封顶，
      `b` 可达 `4/5 > 13/20`（`R=1/2, r2=0`）⇒ landed `pCapTight` 通道**不能**
      覆盖窄 `dAtan`，必须从无封顶表达式重算——即上道定位的修复方向。
12. **`PackedFuseSymK2T.lean`**（330 行，3.55 s）——`pRuleSymK2T`（tag 10 =
    `pAtanJetT`，守卫不变；其余 tag 原样 `pRuleSymK2`）+ `pRuleSymK2T_sound`
    （tag-10 直接对 `nliRuleWithX2` 证，其余委托上道 `pRuleSymK2_sound`）+
    class/bandGuard 迁移 + walk/checker/`pCheckFuseSymK2T` + soundness 链。
13. **`PackedToNLI6FoldK2T.lean`**（176 行，3.54 s）——
    `evalStep_fold_of_pFuseNodesSymK2T`（C2 镜像；per-node 转置
    `evalStep_covers_of_rule10W12` 原样复用）。
14. **`PackedToNLI6TermK2T.lean`**（98 行，3.46 s）——`checkNLI_of_packedCheckK2T`（C4）。
15. **`PackedToNLI6LeafKitK2T.lean`**（41 行，3.44 s）——`checkNLI6_of_packedK2T` 批量终端。

信任面：15 模块全部 `rc=0`、`#print axioms` = 标准三、零 `sorryAx`；禁造边
（无新增 axiom/sorry/admit/native_decide）；纯加性（patch 零删除行）；既有
陈述与定义零改动；probe 文件（S2Probe*）为车道本地证据，不入 patch。

## S2 端到端（standalone cert 拷贝 + `decide +kernel` + 终端，与上道同口径）

| 探针 | 来源叶 | 形态 | 节点 | wall | RSS | 上道结果 |
|---|---|---|---|---|---|---|
| S2Probe0T | Box B `2468307358` Leaf0 | 10_10_11 | 190 | 5.30 s | 5.78 GB | **拒**（slack）|
| S2Probe13T | Box B `2468307358` Leaf13 | 10_10_10 | 190 | 5.42 s | 5.77 GB | **拒**（slack）|
| S2Probe104T | 5546 `5546286427` Leaf104 | 12_10_10 | 369 | 6.58 s | 6.00 GB | **拒**（slack）|
| S2Probe134T | Box B `2468307358` Leaf134 | 11_11_11 | 190 | 5.34 s | 5.78 GB | 绿（K2 6.08 s）|

四个探针 `leafCheckK2`（K2T 终端）全部 rc=0、标准三。紧 jet 还把 369 节点叶
的 packed 价从上道 11.56 s（walk 过、slack 拒）降到 **6.58 s（含 slack 通过）**；
packed vs unpacked（上道实测 59.15 s/8.54 GB 同叶）= **9.0× 便宜**。

## S3 D5 重发射投影（packed 价，§7.3 口径）

样本（本道 4 个 × 4 节点类，加上道 2 个不变类）。全量（覆盖矩阵静态扫描，
`COVERAGE-MATRIX.tsv`）：Box B Batch A 9 债 **13,203 叶**
（10,031 taum × 3 atan 位 + 3,172 delta 无 atan）；5546 **391 叶**
（201 10_10_10 + 142 12_10_10 + 48 disj-1 无 atan）。

* Box B：10,031 × 5.35 s（taum 三类均值 5.30/5.34/5.42）+ 3,172 × 4.46 s
  ≈ **67,846 s ≈ 18.85 CPU·h**；
* 5546：201 × 5.42 + 142 × 6.58 + 48 × 4.46 ≈ **2,238 s ≈ 0.62 CPU·h**
  （5546 的 10_10_10 叶价以 Box B 同形态样本为 proxy）；
* 合计 ≈ **19.5 CPU·h**。
* §7.3 带宽判（对照 HOL azure 锚 9,356.1 CPU·s / 13,203 叶，引自上道
  Evidence §3）：Box B 投影 = **7.25× HOL ⇒ OVER-BAND（>3×）**，但比上道
  基准 22.3–42.4 CPU·h（9–16×）**单调改善**；分解：每探针含 ~4.4 s 固定
  开销（55 节点无 atan 叶地板 4.46 s），边际 packed 价 ≈ 0.9–2.2 s/叶 ⇒
  摊销地板的批量重放投影 ≈ 2.49 CPU·h ≈ **0.96× HOL（WITHIN-BAND）**。
  两口径均为**成本判词**；>3× 口径若作为验收线须用户明批（§7.3）。

## 落库须知

* **联合落地**：本 patch 引用 5546-patch 声明（经上道 10 模块：
  `dAtanT`/`atanValueT`/`qPi4HiR`/`atanBoxTOfC`），须与 5546 patch
  （`~/c17_backup/lane_snapshots/t11-5546-atan-bracket-w1/patch.diff`）
  先后（或合并）落地。
* `git apply --check` **PASS** 于 main `9ca2f6f5a`（15 files, 5,288 insertions,
  0 deletions）；apply 后文件与编译池源 byte-identical（15/15 cmp）。
* 上道 patch 基于 015f71cf5；其与 main `9ca2f6f5a` 之间的 B-K compact 落库
  （`6ba370e27`）只动 `T11Pilot755/` 叶文件；本链依赖的 `T11Pilot/Common.lean`
  （`preC`）与 `TaylorCert/PackedToNLI6LeafKit.lean`（`lit7P755`/`wp755`）
  均未被 compact 触碰——闸内三步（模块 build / 岛协议 / 编排者 axioms）
  预期无相互作用；闸由编排者亲跑。

## Reproduce

```
bash /tmp/t11-prulex-tag10-jet-w1/work/compile_lane.sh compile Kepler/Text/TaylorCert/PackedJetSymT10
bash /tmp/t11-prulex-tag10-jet-w1/work/compile_lane.sh compile Kepler/Text/TaylorCert/S2Probe0T
# axioms in /tmp/t11-prulex-tag10-jet-w1/logs/*.out
```
