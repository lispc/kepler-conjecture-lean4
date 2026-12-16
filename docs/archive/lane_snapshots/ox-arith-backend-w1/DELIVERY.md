# DELIVERY — `ox-arith-backend-w1`

> Lane 2026-12-05 (dispatch: parity card D5 "arithmetic backend −30%"). Target:
> cut the `pCheckFuseTPS` per-leaf marginal of `n1_i30` leaves 1261/189 from
> **9.14 s / 8.63 s** (pilot) toward the 3× line **≤8.70 s/leaf** (stretch
> ≤6.83 s), without changing statements/trust. Work dir
> `/tmp/ox-arith-backend-w1/`; snapshot
> `~/c17_backup/lane_snapshots/ox-arith-backend-w1/` (SHA256SUMS, 0 symlink).
> Baseline HEAD **`9630c4d8f`**. Lean **4.32.2** (main pool `.lake`), single
> `lean`, `nice -n 19`; no `lake build` / `auto_gate.sh` / map instruments; no
> agent timeout. **Main-repo tracked files: zero changes** (no patch landed).
> No `Nli.lean` / SORRIED change, no 660 fleet.

## §0 判词：**BACKEND-NO-GO**（钉当前 checker / DAG / 信任）

**对象（钉死）**：当前 packed tight checker
`PackedFuseTight.pCheckFuseTPS`（`pRuleXNT` + `pFuseNodesTS` +
`PackedAtanTightNative.pAtanNativeJetT` + `PackedFusePack.pSlackOk`），
449/429-node emitted `pi4` DAGs（`Leaf1261`/`Leaf189`），2⁻⁹⁶ packed `Int`
算术，Lean 4.32.2 `decide +kernel`，标准三信任。**不是数学 NO-GO**，不判
proposition 真假，也不写"债务闭合"。

**四类候选全部实测 NO-GO**：

| 候选 | 理论降幅 | 实测 | 判定 |
|---|---|---|---|
| (a) CSE / 更小 DAG | 449→448（真 CSE） | **真 CSE 只合并 1 个零字面量**（449→448；189 429→428）；AC（交换）CSE 437/417；全 AC 展平-排序 term 434/414 但重建 binary **600/580**（更差）；全 plain 表示 411 节点 slack **−0.0374**（1261 fail）；189 all-plain 411 节点 slack +0.0974 但 pCheck **9.90 s**（比 429 节点 9.08 更慢） | **NO-GO** |
| (b) 21 Hessian → 一阶+界 | e 通道成本 ~3.17 s | 行和三角界 R 比真值 **5.72×**（0.027545 vs 0.004816），1261 root slack **+0.000757 → −0.010608**（允许仅 1.314×）；189 exact probe 在 atan 节点 R=1.10（tight 分支需 wide 分支复核，见 ERRATA）。混合精确 3 对 + 界：1261 slack 仍 +0.000333（最多 3/21 对，~0.4 s），5 对即 **−0.000177** | **NO-GO**（全界）；混合仅登记 |
| (c) packed 算术微优化 | 索引/共享 | 显式前缀长度 k：**9.13 s**（基线 8.99，无收益）；`forceJet` 通道强制：**9.46**；局部 `forcePQI` inflation：**9.10**；共享 `pPSum` 的 `pInflA`（六路 `match` 强制）：**19.50**（更慢）；memoized `vb/pb` 字段：**30.5 s**（3.4× 更慢）；无 pVB 守卫：**9.23**。列表模型显示 `pre.length` 理论 1.8 s，但真实 kernel 已摊销/无收益 | **NO-GO** |
| (d) 其它后端 | — | 定点/浮点/更窄 scale/位宽路径只登记；`Int.shiftRight` 在 kernel 是 96 次 `/2`（比一次 `Int.ediv` 更慢） | 不在本轮 |

### §0.1 候选排序（理论降幅 / 实现行数 / 信任 / 风险）

| 候选 | 理论降幅 | 估计实现行数 | 信任影响 | 风险 | 入口判定 |
|---|---|---|---|---|---|
| (a) CSE / 更小 DAG | 0–64%（伪影纠正后真值 0.2%；AC 2.7%；全 plain 8.5% 但 slack fail） | 300–500（生成器 + Shape + Leaf + Term，纯新增） | 无（新证书数据，checker/语义不变） | slack 与表示强耦合；189 all-plain 实测更慢；x 空间/形状桥 | **NO-GO**（节点不降或更慢） |
| (b) 21 Hessian → 一阶+界 | e 通道 ~65% 终端（~3.2 s/叶） | >600–1000（mixed invariant × tags 0–11 + terminal） | 需新的 sound 包络证明（标准三，无公理） | 1261 全界 slack 差 1.4e-2；仅 3/21 对 hybrid 可行（~0.4 s）；189 需 wide-atan 复算 | **NO-GO**（全界）/ hybrid 超 450 行预算，只登记 |
| (c) packed 算术微优化 | 列表 10–20%（模型 1.8 s）；inflation 共享 20–40%（理论） | 250–400（新 rule/walk + 等价桥） | 无（defeq 等价） | 实测全部无收益或更慢（kernel 无跨通道 memo） | **NO-GO** |
| (d) 其它后端（更窄 scale / 定点 / 浮点 / 位宽） | 未知 | 大 | **新信任类别**（需 parity card） | 2⁻⁹⁶ 的 soundness 全套重证；shiftRight 在 kernel 更慢 | 只登记，不在本轮 |

**结论**：在"不改陈述、不加公理、不改 landed 定义、`decide +kernel`、≤450 行"
约束下，当前 `pCheckFuseTPS` 的 8.99/9.08 s 边际是**局部最优**：成本 =
21 个 Hessian 通道 × 449/429 节点 × 每通道一次全 DAG 区间算术；kernel 对
`pVB`/`pPSum`/force 包装均无可利用的跨通道 memoization，而削减通道
（Hessian 界）在叶 1261 的 root slack 上失败（差 1.4e-2），削减节点
（CSE/表示）只到 1 个真重复或让算术更慢。要继续，需要**新的证书语义/信任**
（混合 Hessian 界，>450 行且 189 需 wide-atan 复核）或**明批更大的车道预算**，
不是本轮能在 450 行内硬凑的。

## §1 Phase 0 零 Lean 剖析（`prof/profile_leaves.py`，输出 `logs/profile_leaves.out`）

节点/通道/op 直方图（由 leaf 源码解析，2 叶）：

| 叶 | 节点 | tag 直方图 | 语义子引用 | 入度≥2 节点 | 查找位置和（均值/最大） | 静态乘/除/加 |
|---|---:|---|---:|---:|---|---|
| 1261 | 449 | `{0:19,1:6,2:124,3:136,4:122,5:18,6:9,7:2,11:13}` | 804 | 76 (16.9%) | 62,308 (77.5 / 436) | 70,528 / 48,878 / 23,425 |
| 189 | 429 | `{0:19,1:6,2:119,3:131,4:117,5:13,6:9,7:2,11:13}` | 769 | 71 (16.6%) | 57,227 (74.4 / 416) | 67,808 / 46,788 / 22,515 |

（乘/除/加是按 `pMulJet`/`pVB`/`pPB`/`pInvJet`/`pSqrtJet`/`pAtanNativeJetT`/
`packJet` 的静态计数，含每个 tag-4 的 544 mult / 362 div。）

* 前缀扫描/索引：`idxGetG pre i = nthOptG pre (pre.length - 1 - i)`，每 lookup
  一次 `length` + 一次 `nthOptG`；位置 0 占 346/804（1261）——引用高度局部化，
  `length` 是理论主项（1261：290,128 length steps vs 63,470 nth；189：
  264,238 vs 58,333）。列表模型（Nat 值）实测 `length` 版 2.48 s vs `k` 版
  0.67 s（1261），但**真实 checker 无收益**（见 §3）——kernel 对共享 `pre` 的
  `length` 已摊销。
* 共享：**真 CSE 只有 1 个重复**（`mkc ⟨0,0⟩` 在 0 和 57；189 同）。AC 交换
  合并 12（437/417）；全 AC 展平-排序 434/414 个 term，但 n-ary 重建 600/580
  个 binary 节点——节点数不降反升。
* 表示：见 §2 表；1261 的 pilot 表示（449）是**passing 区域近最小**（单移除
  9 个 shift 中只有 `(5,1,6,2,4,3)` 可移除：445 节点 slack +0.000221）。

## §2 候选 (a) 的表示扫描（零 Lean，`logs/representations.out`）

`slack` 是 kit 的 exact root slack（`emit_x.build` 返回）：

| 叶 | 表示 | 节点 | slack | 备注 |
|---|---|---:|---:|---|
| 1261 | all-plain | 411 | **−0.037386** | fail |
| 1261 | all-shift_lo | 464 | −0.011742 | fail |
| 1261 | pilot-uniform | 449 | **+0.000768** | 现行 |
| 1261 | drop `(5,1,6,2,4,3)` | 445 | +0.000221 | 最小 passing（−0.9% 节点） |
| 189 | all-plain | 411 | **+0.097406** | pass，但 Lean pCheck **9.90 s**（更慢） |
| 189 | all-shift_lo | 464 | −0.087313 | fail |
| 189 | pilot-uniform | 449 | −0.007593 | fail |
| 189 | auto（现行） | 429 | +0.019928 | 现行 |

189 all-plain 411 节点被实际编译测量（`Shape189P`/`Leaf189P`，
`logs/Leaf189P.time`）：Leaf 14.07 s，base 4.17 s ⇒ **9.90 s**，比 429 节点
auto 的 9.08 **更慢**——节点数不是成本代理（all-plain 的区间更宽/字面量更
大）。⇒ (a) 在"更小 DAG 更快"上 NO-GO。

## §3 候选 (c) 的 Lean 实测（base 已扣；原始 `logs/*.time`）

基线（本车道复测，`/usr/bin/time -l`，单 lean）：

| bench | 叶 | real | base | marginal | RSS |
|---|---|---:|---:|---:|---:|
| `pCheckFuseTPS`（`probe_check1261`） | 1261 | 13.52 | 4.53 | **8.99** | 7.55 GB |
| `pCheckXNTS` walk-only（`probe_walk1261`） | 1261 | 8.66 | 4.53 | 4.13 | 6.62 GB |
| `pCheckFuseTPS`（`probe_check189`） | 189 | 13.15 | 4.07 | **9.08** | 7.47 GB |
| `pCheckXNTS` walk-only（`probe_walk189`） | 189 | 7.68 | 4.07 | 3.61 | 6.43 GB |
| node list `length = 449` | 1261 | 4.32 | 4.53 | ≈0 | 5.58 GB |

候选变体（1261，同 base 4.53）：

| 变体 | real | marginal | 相对基线 |
|---|---:|---:|---:|
| 显式前缀长度 k（`probe_kcheck1261`） | 13.66 | 9.13 | +0.14 |
| `forceJet` 28 通道强制（`probe_forcej1261`） | 13.99 | 9.46 | +0.47 |
| memoized `vb/pb` 字段（`probe_memo1261`） | 35.01 | 30.48 | +21.5 |
| memo + `forcePQI`（`probe_force1261`） | 34.63 | 30.10 | +21.1 |
| 局部 `forcePQI` inflation（`probe_forcec1261`） | 13.63 | 9.10 | +0.11 |
| 共享 `pPSum` 的 `pInflA`（`probe_infl1261`，无强制） | 13.66 | 9.13 | +0.14 |
| 六路 `match` 强制共享（`probe_share1261`） | 24.03 | 19.50 | +10.51 |
| 去 pVB 守卫（timing only，`probe_noguard1261`） | 13.76 | 9.23 | +0.24 |
| 列表模型 `length`（`probe_model_len1261`） | 7.01 | 2.48 | — |
| 列表模型 `k`（`probe_model_k1261`） | 5.20 | 0.67 | — |
| 列表模型 `length`（`probe_model_len189`） | 6.74 | 2.67 | — |
| 列表模型 `k`（`probe_model_k189`） | 5.04 | 0.97 | — |

结论：所有 pure-implementation 变体在真实 checker 上都**没有正收益**
（memo/force 反而 3.4× 更慢）。kernel 的 whnf/decide 对 `pVB`、`pPSum`、
force 包装没有可用的跨通道/跨父 memoization；`decide +kernel` 的成本是
真实的区间算术重算。

## §4 候选 (b) 的数值探针（`prof/hess_bound_probe.py` / `hybrid_probe.py`）

**全行和界（21 对都换成 m_ij 标量三角界）**，1261 exact 探针：

```
TRUE : slack=+0.000757054  vlo=0.013435  S=0.0102704  R=0.00481587  infl=0.0126783
BOUND: slack=-0.010607521  S=0.0102704  R=0.0275450  infl=0.0240429
R ratio bound/true = 5.7196   allowed/true = 1.3144
```

⇒ 全界差 1.4e-2，**NO-GO**。189 的 exact 探针在 atan 节点 `R=1.10`（`atn_box`
的 tight 分支 assert；真实 `pAtanNativeJetT` 有 `R>1` 的 `pWideB` 分支，
需要 wide 复核；见 ERRATA）。

**混合（保留精确对 + 其余标量界）**，1261，`hybrid_probe.py`：

| 丢弃对 | slack | 判定 |
|---|---:|---|
| `(3,3)` | +0.000651 | pass |
| `+(0,0)` | +0.000514 | pass |
| `+(3,0)` | +0.000333 | pass |
| `+(5,3),(4,3)`（5 对） | −0.000177 | fail |
| 7 对 | −0.000712 | fail |
| 11 对 | −0.002312 | fail |

最多 3/21 对（~14% 的 e 通道，~0.3–0.45 s），**不足以**到 6.83，
且混合 checker 的 soundness 证明远超 450 行（需要 mixed invariant × tags
0–11 的 dominance 与 terminal），189 还需 wide-atan 复算。按 §7 止损：**只登记，
不实现**。

## §5 负控（kernel 内 FAIL）

`probe_neg1261.lean` 重跑 `NegControl1261`：把叶 1261 的第 1 个 tag-11 节点
（node 80）降为 tag-10，

```
theorem bad : pCheckFuseTPS lit7P L1261_wp certBad = false := by decide +kernel
'ProbeNeg1261.bad' depends on axioms: [propext]
13.71 real / 7.55 GB
```

⇒ pass 依赖 13 个 wide-atan 节点，checker 不是忽略它们；负控按预期在 kernel
内为 `false`。

## §6 纪律与交付

* 主仓 tracked 零改动；**无 patch**（`patch.diff` 空文件：本轮 NO-GO，没有
  commit/落库）。工作产物全部在 `/tmp/ox-arith-backend-w1/` 与本快照。
* 只 `nice -n 19 lake env lean <单文件>`；单 lean（全程 `pgrep -x lean` ≤2，
  本车道 1）；无 `lake build` / `auto_gate.sh` / 地图仪器；未设超时。
* 池写入（唯一非 tracked 改动，均为**新**文件，未覆盖）：
  `Kepler/Text/OxN1I30X/Shape189P.olean`（2,426,560 B）、
  `Leaf189P.olean`（2,259,040 B）。测量完成后已删除，池恢复原状（见
  `logs/pool_cleanup.out`）。
* 零新增 `axiom`/`sorry`/`admit`/`native_decide`；所有探针定理
  `#print axioms` = `[propext]`（`probe_share1261` 因调用 `pRuleXWith` 为
  `[propext, Quot.sound]`），零 `sorryAx`（memo 探针修正前一次失败决定曾产生
  `sorryAx`，修正后 `[propext]`；见 ERRATA）。
* 快照：`DELIVERY.md` / `Evidence.md` / `ERRATA.md` / `patch.diff`（空）/
  `prof/` / `bench/` / `logs/` / `SHA256SUMS`，0 symlink。

## §7 后续（交给编排者/用户，不在本轮范围）

1. **混合 Hessian 界**：3/21 对可行（+0.000333），但要 >450 行 proof 与 189
   的 wide-atan 复算；若要 660 叶，需先在 189 上确认可丢对数。
2. **新的证书语义**（非 2⁻⁹⁶ packed / 分段/符号-数值混合）属新信任类别，需
   parity card 更新与用户明批。
3. 表示扫描（零 Lean）可继续：1261 的 445 节点（−0.9%）与 189 的 411 节点
   （all-plain）已测；411 在 kernel 更慢，**不要**按节点数外推。
4. D5 的 3× 线（8.698 s/叶不含生成）在当前 checker 下**未达**；660 叶投影仍
   为 3.56×（不含生成）/4.21×（含生成），需用户明批或更大预算。
