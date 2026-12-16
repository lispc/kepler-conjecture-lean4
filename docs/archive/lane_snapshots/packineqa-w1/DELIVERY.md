# packineqa-w1 车道交付（WAZLDCD 半边闭合；BIEFJHU-a 负结果交班）

- 车道：packineqa-w1；仓库 HEAD 实测 `6d68ed53`（工单写 `dbf5f8a1`，以实测为准）
- 交付性质：**部分交付**。5 条 `pack_ineq_def_a` 中 4 条有机器证据可接线（3 条复用
  Assembly 既有定理 + 1 条本车道新证），第 5 条（BIEFJHU branch 1, `1965189142 a`）
  **UNRESOLVED**，负结果报告见 §4。**Assembly.lean 未改**（5 合取差 1 条，`nliPackIneqDefA`
  保持 `sorry`）。
- 零新增 `axiom` / `sorry` / `native_decide`：全部 `decide` 均为证书机 kernel replay。

## 1. 交付物（patch 内 4 个新文件，均 untracked→patch）

| 文件 | 内容 | 状态 |
|---|---|---|
| `lean/Kepler/Interval/Cases/C8055810915.lean` | WAZLDCD(8055810915) 证书根（35 行） | 编译 std3 |
| `lean/Kepler/Interval/Cases/C8055810915/Base.lean` | 表达式工厂/Box/Goals（29 行，140 sqrt 槽） | 同上 |
| `lean/Kepler/Interval/Cases/C8055810915/Shard1.lean` | 85 叶 BBTreeG 单 shard（193 行） | 同上 |
| `lean/Kepler/Text/PackingAuto22PackIneqA.lean` | glue 模块：pka 工具引理 + `pka_waz_eval`/`pka_waz_mem` + **`packIneqAWAZLDCD : WAZLDCD_bank`** | 编译 RC=0，std3 |

`patch.diff` = 4 文件全量（233,376 B）；`cert_only.diff` = 仅 3 个证书文件
（223,646 B，`git apply --check` = **OK**）。glue 文件在 patch 中的条目
**已 check 过（内容合法）**，但当前主仓该路径被编排者放置的 FIFO 陷阱占用
（`prw-r--r-- ... PackingAuto22PackIneqA.lean`），`git apply --check` 报
“already exists in working directory”——**陷阱清除后可直接 apply**，无需改 patch。

## 2. 验收（原始输出，命令逐字）

```
$ cd lean && nice -n 19 lake env lean /tmp/packineqa-w1/module_packineqa.lean
RC=0   （0 error；文件源在 /tmp，不落主仓、不落 .lake——纪律修正后）
$ grep 'depends on axioms' 输出：
'Kepler.Interval.Cases.C8055810915_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.packIneqAWAZLDCD' depends on axioms: [propext, Classical.choice, Quot.sound]
$ git -C <repo> apply --check /tmp/packineqa-w1/cert_only.diff
（无输出，退出 0）
```

证书本体在此前（纪律修正前）另编过独立模块三连（Base/Shard1/root，RC=0，
`#print axioms C8055810915_pos` 同 = 标准三；日志 `logs/` 内）。

## 3. 五条路线与墙钟

| # | 条目 | 路线 | 状态 |
|---|---|---|---|
| 1 | `6096597438 b`（UKBRPFE 合取1） | 复用 Assembly `nliRest6096597438b`（已在库证书 C6096597438b 78 叶） | 已证（前波） |
| 2 | `6096597438 a`（UKBRPFE 合取2） | 复用 `nliRest6096597438a`（常数算术） | 已证（前波） |
| 3 | `1965189142 34`（BIEFJHU 合取2） | 复用 `nliRest1965189142x34`（lfun≤1 + 线艺） | 已证（前波） |
| 4 | `8055810915`（WAZLDCD） | **本波**：新 bb_arb 证书 85 叶（prec 64 + 手工中点修复 2 叶）+ glue 模块 | **CLOSED，std3** |
| 5 | `1965189142 a`（BIEFJHU 合取1） | slab-envelope 设计（134 链窗口）；bb_arb 求解器假象 | **UNRESOLVED（§4）** |

墙钟：WAZLDCD 证书链（bb_arb 2 次 ~10s+8s；stage-A 每轮 ~3-6 min；repair 2 轮；
stage-B 秒级；Lean 三连编译 ~8 min）；glue 模块调试 ~2.5 h（15 次单文件编译）。
BIEFJHU-a：bb_arb 10+ 次（47k/184/134-slab，单次 5-40 min）+ 修复循环 4 轮 ≈ 3 h。

## 4. BIEFJHU-a（`1965189142 a`）负结果报告（可直接转 w2）

1. **plain-interval 相关墙（确证）**：bb_arb TM 证书 184 叶，Lean stage-A（FillParams）
   142/184 失败，失败集中于 k∈[4,7]（叶 h 宽度已到 0.002–0.03 仍失败）；纯 bb_arb
   （Arb 高精度）47,415 叶全闭——即 h 在 `q(h)`/`lfun(h)` 两处的反相关性只有 TM 能
   跟踪，plain interval 以 |∂arcsin 项|+|∂lfun 项| 双重计错。
2. **h-priority 修复发散**：对 TM 证书做 h 优先二分修复，失败叶/总叶 =
   111/184 → 430/606 → 777/1035 → 1476/1811（`params_r0-r3.txt`），二次爆炸不可行。
3. **slab-envelope 数学（可用资产）**：F(h,k) ≥ E_j(k) := 2π − 2k·arcsin(q(b_j)·sin(π/k))
   − 591/1000 + 331/10000·k − 506/1000·lfun(a_j)（h∈[a_j,b_j]），依据 q 单调
   （q(t)= (t√3+√(4−t²))/4，t²≤3 时纯代数：有理化 √ 差 + x≤√3·√(4−x²) ⟺ 4x²≤12）
   与 lfun 反向。checkcase.py 数值证据：`ALL POSITIVE IN BOX: True`，最小裕量
   **~0.0045 @ (h=1.0,k=5.5)**（1-D 方向裕量可被 Lean 复算）。
4. **bb_arb 求解器假象（钉死根因）**：134-slab 链式单目标，2,000,000 节点后
   **恰 57 个未闭叶、与 400k 节点时完全相同**（`logs/bbarb_slab7.log` vs
   `bbarb_slab8.log`：+1.6M 节点 frontier 冻结）。机制：链式守卫在 slab 边界
   a'_j 处条件区间含精确 0 端点；Arb ball 不能认证精确 0 端点的符号
   （`[0,w]` 可决、`[−w,0]` 不可决），右端点钉死后无限二分（叶宽 2^-67 级、
   早期曾见 2^-2000 级 mantissa）。Lean 侧 DInterval 端点为精确 dyadic，
   同叶可解析（`IExpr.eval` 的 `hi.isNeg/lo.isNN` 判定），即**求解器假象、非数学假**。
5. **恢复建议**：自写 Python 精确 dyadic 二分求解器（镜像 Lean 的
   `hi<0→then / lo≥0→else / 跨0→hull` 语义，边界按 δ-margin 邻窗覆盖），
   或 W6/W7 mono 路线——注意 `MonoCorner` 白名单含 sinK/arctanK **不含 cosK**
   （`CertTM.lean:2463-2464`），故 k∈[3,π] 段（sinGen 在 (1,2.25) 无覆盖）不可走 mono。
   case/证书/求解器源码全部在快照内（见 §6）。

## 5. 勘误（并入台账时请保留）

1. **x1-hi“缺口”系本车道误诊**：上游 case 文件 `213084065/2^25 = 6.3504000008… ≥ 2.52² = 6.3504`
   （Fraction 精确），覆盖无缺；此前判断源于成员引理缺 `Dyadic.toReal_def` 化简。
   证书 box 仍保留 +1 ulp 天花板 `213084066/2^-25`（保险超集，非必需）。
2. **slab-chain 两次 `COUNTEREXAMPLE：主 prog hi≤0` 非数学反例**：系我方 RPN 装配
   三处 bug（q_of 的 `1−(b/2)²` 减序、arcsin 尾缺 `1+` 推入、env 末项符号），
   修复后 checkcase 全箱点为正；“8055810915 无反例（两次 CLOSED）”不受影响。
3. **`83→85 叶`依据**：repair round0 `fails=2 [6, 17]` → `spliced; leaves now 85` →
   round1 `RC=0 fails=0`；emit 头 `cert: 85 leaf/leaves`；std3 输出见 §2。
4. **主仓写入泄漏登记**：本车道在纪律修正前曾写
   `lean/Kepler/Text/PackingAuto22PackIneqA.lean`（15:07/15:12 两次）及
   `lean/Kepler/Interval/Cases/C8055810915*`（14:38）与 `.lake` 下对应 olean
   （已被清理）。修正后所有编译均为 `lake env lean /tmp/...`，不再落主仓/`lake`。
5. **case-box 生成器缺口（管道侧，供编排者裁定）**：`frac_dyadic` 对整数值恒回
   e=0；e=0 的 radicand 经 `Dyadic.sqrtI` 只得绝对 2^0 粒度（`√4 → [2,3]`），
   会把整条下链打成垃圾区间。本波通过把退化维加宽到 ±2^-40（真值不变）修复；
   建议管道对 sqrt-输入的退化维统一深指数化。

## 6. 工件索引（`~/c17_backup/lane_snapshots/packineqa-w1/`）

- `patch.diff`（4 文件）/ `cert_only.diff`（3 证书文件，apply-check OK）
- `module_packineqa.lean`（glue 模块源，即 patch 第 4 文件）
- `C8055810915.lean`、`C8055810915/{Base,Shard1}.lean`（证书源）
- BIEFJHU-a：`1965189142a_hyb.json`（hybrid+2cos(π/6) 案例）、`1965189142a_hyb2.cert.json`
  （184 叶 TM）、`1965189142a_slab.json`/`.cert.json`（134 链）、`slabgen.py`（树编译器）、
  `checkcase.py`（栈校验+数值求值）、`repair_loop.py`、`params_r0-r3.txt`、`logs/`。
- `bb_arb` 二进制为 /tmp 本地编译（homebrew flint），不入快照。

## 7. 给 w2 的 10 行（直接复用）

1. plain 47k 证书已被 stage-A 以 142/184 否决，失败分布 k∈[4,7]、（叶 h 宽 0.002–0.03）。
2. 机理：F 的 arcsin(q(h)·s) 项与 −0.506·lfun(h) 项区间误差同向叠加（各 2k·1.16·|dq/dh|·δh 与 1.946δh）。
3. h-priority 二分修复四轮 fails 111→430→777→1476，`params_r0-r3.txt` 在快照。
4. TM 184 叶与 47k 叶均被 bb_arb 闭合——差异只在 Lean 侧 plain interval。
5. slab-envelope：q 单调 ⟺ h²≤3 纯代数（证明草稿在快照 `draft_glue.lean` 与本模块 pka_q_mono 同型）。
6. envelope 惩罚 1.946·δ（q 端取 b_j、lfun 端取 a_j，不重叠窗 δ=2^-9 时临界余量 ~0.0045）。
7. bb_arb 边界假象：`[−w,0]` 永远不能决（Arb ball），钉端点无限二分；400k vs 2M 节点同 57 叶。
8. mono 路线：sinK/arctanK 在 `MonoCorner` 白名单，cosK 不在（CertTM.lean:2463-2464）。
9. k∈[3,π] 的 sinGen (1,2.25) 缺口只能用 cos(π/2−t) 或 2cos(π/6) 类恒等改写规避。
10. 求解器侧建议：Python 精确 dyadic 二分（镜像 `IExpr.eval` 守卫语义 + δ-margin 邻窗）。
