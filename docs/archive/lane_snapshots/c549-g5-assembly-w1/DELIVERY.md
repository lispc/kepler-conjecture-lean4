# DELIVERY — `c549-g5-assembly-w1`（C549 G5 终装配：`nliLp_5490182221` 接线）

日期：2026-12-01。车道 `/tmp/c549-g5-assembly-w1/`；交付快照
`~/c17_backup/lane_snapshots/c549-g5-assembly-w1/`。基线
`HEAD = 1482c971`（shadow clone 时刻主仓 HEAD；编排者活跃推进中，patch
以此为基）。**验收语言：`#print axioms`（本车道 4.32 舰队池实测 +
编排者亲跑复核用岛 = `pool432`，全部 olean 在池）。**

## 0. 判词总表

| 件 | 判词 | rc | axioms | 证据 |
|---|---|---|---|---|
| A4 三件适配（G4 叶重生成）| **GO** | 0 | 三关键定理标准三 | logs/10–12 |
| AlignGen（括号参数化泛型根对齐）| **GO** | 0 | 四定理标准三 | logs/13_AlignGen_r6/r7 |
| 16 Shard 装配（1,983 叶逐叶桥）| **GO** | 0 | `shard_leaves` ×16 标准三 | logs/30_Shard* |
| Close（`hleaf549` 全盒叶正性）| **GO** | 0 | 五定理标准三 | logs/40_Close_r7 |
| 接线探针（Nli 证明体同款）| **GO** | 0 | 标准三 | logs/50_ProbeWire |
| patched Nli.lean 岛编译 | **GO** | 0 | sorry 警告 **442→441**（`declaration uses \`sorry\``；`nliLp_5490182221` 行 4980 的警告消失——基线日志该行 1 条、patched 0 条）| logs/51b_Nli_base_shadow（442）/ logs/52_Nli_patched（441）|
| 回归（StmtBridge/CoverTree/T11Pilot 抽件，patched 树）| **见 §4** | — | — | logs/6x |

**一句话**：A4-align 的 `hsrc:636 rfl` 失败根因 = G0 试点叶与 G4 舰队叶
`C549NLI1125` 仅 node 82（sqrt 括号）字面量不同——用 A4 原生成器对 G4 叶重跑
即闭；再把整条 93 步 positional fold **按括号参数化一次证成**（AlignGen，
逐叶实例化全 `rfl`），1,983 叶经 16 shard 装配 + cover 树直达
`hleaf549 : ∀ x, xBoxMem x → 0 < F549 x`（标准三），与已落库的
`c549_bank_bridge_089` 串联，`nliLp_5490182221` 陈述行逐字冻结、`:= sorry`
换真证。**装配全程零新增 axiom/sorry/native_decide，零陈述改动。**

## 1. 交付面（patch.diff，22 文件，+41,528 / −1）

| 组 | 文件 | 内容 |
|---|---|---|
| A4 三件（`NLI6/C549W1/`）| AlignKit6.lean（464 行，A4 原件）| 6D positional fold kit（泛型）|
| | C549F549.lean（195 行，A4 原件；G0/G4 输入逐字节同输出）| f0..f92 链 + `F549cert_eq_F549` |
| | C549AlignP.lean（739 行，**G4 叶重生成**，仅 pn82 括号与 G0 版不同）| 叶 1125 具名实例（验收件 1；装配链不消费）|
| G5 泛型（`NLI6/C549G5/`）| AlignGen.lean（1,545 行）| 括号参数化 fold + `sRoot_f_eq_F549cert_gen`（逐叶输入全 rfl）|
| 装配 ×16 | Shard0000..1111.lean（各 971–1,474 行）| 逐叶 `lf<j>` + `shard_leaves` 族（root_covers_full 输入形）|
| 终装配 | Close.lean（108 行）| `q4/qH_toReal`、`F549_agree`（rfl）、`xBoxMem_boxR_mem`、`hleaf549` |
| 接线 | Nli.lean（+9/−1）| import `...C549G5.Close` + `nliLp_5490182221` 证明体（**陈述行逐字冻结**）|

生成器：`work/gen_g5.py`（整文件重发；输入 = G4 舰队叶目录 + v2 叶表 JSON）；
A4 件由 A4 车道原生成器 `gen/gen_c549_align.py` 对 G4 叶重跑（C549F549 输出与
A4 快照逐字节相同，diff 实测）。

## 2. 装配逻辑（链形，全部实测 rc=0）

```
1,983 × C549NLI<i>.leaf_pos（G4 舰队，kernel decide）
  × AlignGen.sRoot_f_eq_F549cert_gen（一次性括号参数化证明；逐叶 hsrc/hpif/
    hdef/hpreCdef 全 rfl）+ C549Align.F549cert_eq_F549（代数桥）
→ 16 × ShardXXXX.shard_leaves : ∀ j : Fin N_s, ∀ x, (leafB j).mem x → 0 < F549cert x
→ CoverTree1983.Root.root_covers_full（16 shard 盒 → 根盒 [4, 3969/625]^6）
→ Close.xBoxMem_boxR_mem（QR 端点算术桥）+ Close.F549_agree（rfl）
→ Close.hleaf549 : ∀ x, xBoxMem x → 0 < F549 x   【标准三】
→ C549StmtBridge.c549_bank_bridge_089（A1+A2+A3 桥，已落库 755c61d7）
→ lpIneqStatement_089 形 → CertifiedIneqHolds "5490182221"（查表 defeq）
→ nliLp_5490182221   【陈述冻结，sorry → 真证】
```

**对位口径**：`root_covers_full` 的 16 叶假设族 Fin 维 = 各 shard 叶数
147/138/171/116/168/113/150/96/119/186/106/101/106/99/92/75；`leafB j` ↔
`C549NLI(start_s + j)` 连续映射（生成器复算 v2 分组 + 与 `gen_cover_tree.py`
同源断言）；**leafB 盒字面 ↔ 舰队叶 c549Lo/c549Hi 1,983 × 12 端点全量字面
交叉核 PASS**（Evidence §3.2）。跨叶证书差异仅 node 82 括号（1,983 叶全量
assert；1,555 个互异括号）——这是 AlignGen 参数化的机器依据。

**机械雷区应用**：147 路 Fin match 的 `set_option maxRecDepth 10000 in`
（单定理作用域；`lpIneqTable_length`/`PackIneqTskXLLIPLSClose` 同款先例）+
catch-all `⟨j + n, hj⟩` 臂（core-Lean 双探针先验证，probe_finmatch{,2}.lean
随附）。`omega` 在 4.32 不吃析取目标（probe_omega 复现）——相关引理改
`n.op ≠ 7 →` 前提形（顺带修正一处真语句错误，见 Evidence §1 失败轮 r4）。

## 3. 接线（Nli.lean，陈述冻结）

```lean
-- 陈述行逐字冻结；仅 := sorry 换真证：
theorem nliLp_5490182221 : CertifiedIneqHolds "5490182221" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "5490182221" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.C549StmtBridge.c549_bank_bridge_089
    Kepler.Text.TaylorSecond.NLI6.C549G5.Close.hleaf549
```

* 证明体先用 CIH 副本探针验证（`logs/50_ProbeWire`，rc=0，标准三——
  探针定义 `def CIH (id : String) : Prop := lpIneqProp id` 与
  TextCapstone 的 `CertifiedIneqHolds` 同体）。
* **岛协议编译实测（两趟，同一池同一环境）**：
  * 基线（patch 前内容，shadow 原样）：rc=0，231 s wall / 10.47 GB RSS，
    `declaration uses \`sorry\`` **442** 条——与 pq 记账 Nli.lean 442 逐字吻合
    （logs/51b_Nli_base_shadow.out）。
  * patched：rc=0，**253 s wall / 11.07 GB RSS**，警告 **441** 条，行 4980
    （`nliLp_5490182221`）的警告 1→0（logs/52_Nli_patched.out）。
  * **SORRIED 锥口径 472→471**（Nli.lean 442→441 + NliKcblrqcSplit 30 不变；
    精确 −1 = 本件闭合的 `nliLp_5490182221` 一条）。
  * 编排者亲跑验收：岛 + `LEAN_PATH=<pool432>:<deps>`，
    `#print axioms Kepler.Nli.Assembly.Nli.nliLp_5490182221`（pool432 即复核岛，
    含 patched Nli.olean 及全部新件 olean）。

## 4. 回归（patched 树 = shadow 树重编，logs/6x）——**10/10 rc=0**

StmtBridge rc=0、CoverTree1983.Root rc=0、C549G5.Shard0000 rc=0（patched 树
无变化件，证 patch 不破坏既有消费面）+ T11Pilot 闭包 7 件
Common→F7881254908→AlignKit→StmtBridge→CoverTree→AlignP→**Leaf56** 全
rc=0（canonical kit 链下重编，NLI6 既有资产无损）。

## 5. 纪律遵守

* 主仓 tracked 零改动（patch 外；主仓工作树仅编排者自改的 pq 一行）。
* 池 = 复制式 APFS clone（0 symlink）；≤1 lean（每车道）；编译前 guard_wait；
  无 lake build / auto_gate.sh / 地图仪器；无 certtm 需求（纯装配）。
* 永不设超时：全部长件后台 + checkpoint（日志即 checkpoint）。
* patch 双侧 `a/lean/... b/lean/...`、`@@` hunk 头齐全；`git apply --check`
  PASS（shadow reset 后 clean 树实测）。
* 验收 root = 编排者亲跑 `#print axioms Kepler.Nli.Assembly.Nli.nliLp_5490182221`
  （岛 + LEAN_PATH 探针：`LEAN_PATH=<pool432>:<deps> lean` 后 `#check`/
  `#print axioms`；pool432 含全部相关 olean）。

## 6. 移交与注记

1. **pq/账本更新（编排者）**：SORRIED 472→471（pq 文件头 + atlas；
   `nli_debt_atlas.py --check` 在落地后需以 471 口径重跑——本车道交付的
   是源事实，账本数字按纪律由账本层唯一出处更新）。
2. **4.36 口径**：本件全部在 4.32 舰队池（NLI 车道现行 4.32 工具链纪律）；
   4.36 迁移 case-by-case，不在本件范围。
3. **C549AlignP.lean（叶 1125 具名 A4 实例）** 是 A4 车道交付的适配版
   （验收件 1），装配链不消费它（消费泛型 AlignGen）；随 patch 落库供
   A4 件完整性与后续叶级审计用。
4. UNRESOLVED：无 BLOCKED 项。
