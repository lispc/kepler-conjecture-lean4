# DELIVERY — pm12-assembly-w1（pm12 总装：根树四槽退役 + 根体接线；残差合取定形）

日期：2026-10-28。基座 = `$S/pm12-stack5/pm12_stack5.lean`（39,705 行文本行；
唯一 bare sorry = 根 `pmPlaneCrowding_p35` 体 :13260 的 `sorry`）。主仓只读零
改动；零 lake；`.lake/` 未触；工作副本 `/tmp/pm12asm/`；交付本目录。

## 0. 一句话结论

**总装手术全部落地并编译通过**：`hG6k6d2` 两消费位一对一换名退役（`pm12k6rCloseD2/D4_p35`）、
`hR3axis` 换供体退役（`pm12w3bR3axis_p35`，17 条镖读逐条接线）、`hG5sub4720` 随
反证收口免费退役（其唯一消费位死于 W3a 反证闭合）、`hFeed` 反证收口（分支只经
`pm12w3aFeedContra_p35` 消费它）；根树块整体下移到 kit 之后（**机械必要**，见 §3.0）；
根体 := 根树调用 + **残差合取**（一个 bare sorry）。

**收官口径（诚实，非根闭）**：本波把根 sorry 从「整条根体」收缩为**一个精确的
二槽合取**，但**不能归零**——

1. **`hG6k5`（k = 5, d ∈ {2,3} 离面 witness 残差）**：全栈无槽形供体。四条
   分支装配树（gap-2 p-wit / gap-3 p-wit / gap-3 q-wit + witness 间 σ 换名
   脚手架）从未建成（W3c 交付的是工具件与再定尺；W4c/b2 交付的是其中**一个
   角落的闭合件** `pm12w4cb2TriChordFull_p35`，其 DELIVERY §3 逐字记
   「被撤的 k5 gap-3 树装配件…需按 W4c §4 的三钉清单重建」）。缺口估算见 §5.1。
2. **`hFeed`（20 项方位喂料）**：**原则上无供体**——W3a 已证 20 项内部矛盾，
   任何诚实车道都不可能正向供给它；树分支只能**反驳式**消费它（本波正是这么
   接线的）。要把该槽从签名删除，唯一路线是**无喂料的 d=3 击杀**（W3a §2 修复
   方向：以 `pm12w3aRevFrame_p35` 补角框读数重推全部 `pm12K6Arc3_p35` /
   双弧挤杀消费件），属新数学车道，不是总装。缺口估算见 §5.2。

按工单条款（「若某槽无法供给，不硬凑：保留该槽为根树参数、根保持 sorry、交
精确缺口」）交付：**根保持恰好一个 bare sorry**（census 1 → 1），sorry 位 =
残差合取 `(FeedType ∧ G6k5Type)` 的 `have hres` 体，其类型 = 精确前沿陈述。

## 1. 槽盘点表（逐槽：供体 / 消费位 / 处置）

基座槽清单（根树签名 :7842–7914，五槽）：`hFeed` / `hR3axis` / `hG5sub4720` /
`hG6k5` / `hG6k6d2`。逐槽：

| 槽 | 消费位（基座行） | 供体件 | 处置 | 结果 |
|---|---|---|---|---|
| `hG6k6d2` | :8227（d=2 负支） | `pm12k6rCloseD2_p35`（:12269；固定前提 `hk6v`+`hgap2` 逐字同形） | 一对一换名（witness 实参逐字） | **槽退役**（签名删除） |
| `hG6k6d2` | :8332（d=4 负支） | `pm12k6rCloseD4_p35`（:12543；固定前提 `hk6v`+`hgap4`） | refine 头换名（`Or.inr` 两行归一化 proof 逐字保留） | **槽退役** |
| `hR3axis` | :8265（d=3 支，`hNe`） | `pm12w3bR3axis_p35`（:10146，结论逐字） | 换供体：`@`-全显式实例化于 `(vv a6, vv (a6+3))` 六环点 + ProjWit 抬升 + 12 项环带 + 6 弦地板 + 2 弦帽 + 4 跳弦地板 + **17 条 `pmCrossGeDart_p35` 镖读**（`hread` 辅助件 + 4 处 `← hx6` 桥） | **槽退役** |
| `hG5sub4720` | :8266（`hdisj` → K6Arc3 :8297） | ——（不需要） | 随 d=3 支反证收口，消费位整段消亡（`pm12K6Arc3_p35` 调用 :8277–8297 删除） | **槽退役**（免费） |
| `hFeed` | :8270（20 项 obtain → K6Arc3） | ——（**无供体且不可能有**，W3a） | 分支收口改为 `exact @pm12w3aFeedContra_p35 ax u w y1' y2' z1' z2' … (hFeed ax y1' y2' z1' z2' hy1o hy2o hz1o hz2o)`（W3a DELIVERY §5 接线行落地；feed 实参 = 槽在该分支轴/四投影上的实例） | **槽保留**（反驳式消费；签名不删，删则分支不可闭） |
| `hG6k5` | :8129（k5 d=2 负支）/ :8165（k5 d=4 负支） | ——（**无槽形供体**） | 原样保留（冻结） | **槽保留 = 残差** |

## 2. 根树签名变更（逐条；根 `pmPlaneCrowding_p35` 陈述逐字未动）

1. **删除参数** `(hR3axis : …)`、`(hG5sub4720 : …)`、`(hG6k6d2 : …)` 三块
   （基座 :7867–7892、:7904–7914）。新签名 = 固定面（hscs…hw 逐字）+
   `hFeed`（逐字）+ `hG6k5`（逐字）+ `: False`。
2. **树块整体下移**：`pm12HrootTree_p35`（docstring 起）从基座 :7825–8339
   移到 kit 末件 `pm12w5rbcBothDeep_p35` 之后、根 docstring 之前（work.lean
   :12645 起）。**原因（机械必要，非可选）**：退役供体 `pm12k6rCloseD2/D4_p35`、
   `pm12w3bR3axis_p35`、`pm12w3aFeedContra_p35` 都定义在树的后面，Lean 线性
   处理下树在原位不可引用它们（round-2 探针实证：unknown identifier ×3）。
   树对原位前置件（`pm12ProjWit_p35` :7695、`pm12K6Arc3_p35` :7717、
   `pmOrthoTriCstabKill_p35` 等）的引用不受下移影响；kit 区（原 :8340–13196）
   无任何件消费树（grep 实证）。树块内部零改动地随迁。
3. **d=3 支尾**（基座 :8265–8297）替换为：`hduw66`/`hdg66`（原样保留）+
   `hread` 辅助件（`pmCrossGeDart_p35` 的两点形打包）+ `hNe := @pm12w3bR3axis_p35 …`
   （56 项前提）+ `exact @pm12w3aFeedContra_p35 …`（W3a §5 接线行逐字落地，
   annulus 取树内 `hann`）。
4. **树 docstring** 更新为总装后口径（槽账 + 反证收口 + 下移说明）。
5. **根体**（基座 :13259–13260 `have hroot : False := by sorry`）替换为：
   总装注记注释 + `have hres : (FeedType ∧ G6k5Type) := by sorry`（**唯一 bare
   sorry**；两个合取支的类型与树签名逐字同形）+ `exact pm12HrootTree_p35 hscs
   hdiag hdist hp hq hBB hE hFF j hu hw hres.1 hres.2`。根的三个 `exact hroot`
   消费位原样。

冻结面核验：根 `pmPlaneCrowding_p35` 的**陈述**（:13197–13206 基座）逐字未动
（只改体）；全部 `_p35` 已证件陈述逐字未动（diff 中零既有件陈述行变更；树块
整体平移由前后逐字 cmp 背书，见 §6）。

## 3. 探针与整文件编译账

- **probe_r1.log**：树原位接线首轮 → RC=1，1 个真实错误（EDIT B2 装配面机械
  错：hG6k5 结尾 `False)` 与新签名尾 `False) : False := by` 双写），余为级联。
- **probe_r2.log**：修复后 → RC=1，**unknown identifier ×3**（`pm12k6rCloseD2_p35`
  /`pm12w3bR3axis_p35`/`pm12k6rCloseD4_p35`——树在原位引用不了后面的 kit 件）
  + 1 级联。判定：树必须下移。
- **probe_r3.log**：树块下移版 → RC=1，仅 2 错（:13003/:13126 Application type
  mismatch——k6 分支头 `rw [hk6v] at hdiag hgap` 已把 `hdiag` 重写成
  `scsDiag 6 p q`，供体要 `scsDiag s.k p q`）。**该轮 d=3 支的 R3axis 供体 56 项
  应用 + 反证收口已零错**（最大风险面一次过）。
- **probe_r4.log**：`have hdiag0 : scsDiag s.k p q := hdiag` 桥（rw 前存、两换名
  位喂 `hdiag0`）→ **RC=0 / 0 error / 唯一 `declaration uses sorry` = 根**。
- **整文件轮 full_stack6.log**：`pm12_stack6.lean`（39,757 行 = work.lean 39,752
  + 文末 5 条新增 `#print axioms`）→ **RC=0 / 0 error / 0 sorry 新增**（唯一
  `declaration uses sorry` = 根 :13191；全部 `#print axioms` 输出见 §4）。

## 4. `#print axioms` 原文（整文件轮，`full_stack6.log`）

```
'Kepler.Text.pm12HrootTree_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.pm12_stack6.0.Kepler.Text.pm12k6rCloseD2_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.pm12_stack6.0.Kepler.Text.pm12k6rCloseD4_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.pm12_stack6.0.Kepler.Text.pm12w3bR3axis_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.pm12_stack6.0.Kepler.Text.pm12w3aFeedContra_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.pm12_stack6.0.Kepler.Text.pmPlaneCrowding_p35' depends on axioms: [propext,
 sorryAx,
 Classical.choice, Quot.sound]
```

**树全净（零 sorryAx）——四槽手术在传递闭包意义下零 sorry**。根仍含 sorryAx =
残差合取的唯一 bare sorry（工单「不硬凑」条款）；根的 axiom 集与基座逐字同形
（基座 = 整体 `have hroot : False := by sorry`，本波 = `have hres : 残差合取 := by
sorry`），故全部下游印出件（F/V/E_PRIME、QKNVMLB1_LE4F、SUM_AZIM_EQ_ANGLE_EQ4
系、TECOXBMv2 等既有 sorryAx 载体）的集合与基座一致、零漂移。

## 5. 精确缺口（若止步于此，交下波的两条欠条）

### 5.1 `hG6k5`（k = 5, d ∈ {2,3} 离面 witness；槽陈述 = 残差合取第二支）

槽陈述（work.lean 树签名 / 根残差合取第二支，逐字）：

```lean
∀ j' : ℕ,
  (∃ c d : ℝ, u - 0 = c • (vv j' - 0) + d • (vv (j' + 1) - 0)) →
  (∃ c d : ℝ, w - 0 = c • (vv j' - 0) + d • (vv (j' + 1) - 0)) →
  (∀ y ∈ Set.range vv, (0:ℝ) ≤
      (crossProduct ((vv j' : V3) : Fin 3 → ℝ)
        ((vv (j' + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ)) →
  (∃ xm : V3, (xm = vv (p % 5 + 1) ∨ xm = vv (q % 5 + 1)) ∧
    ¬((xm : Fin 3 → ℝ) ⬝ᵥ
      (crossProduct ((vv j' : V3) : Fin 3 → ℝ)
        ((vv (j' + 1) : V3) : Fin 3 → ℝ)) = 0)) →
  False
```

缺什么：**四条树装配**（工具全部已编译在栈，零新数值）——

| 分支 | 叶（W3c §2 再定尺记账） | 闭法工具（已在栈） | 估算 |
|---|---|---|---|
| k5 gap-2，witness `vv (a5+1)` 高 | v4 高 / v3 高 / v3·v4 面内 三支 | `pm12w3cSlotKill_p35` / dart(w,v3)@u 方位矛盾（`pm12w3cAzGe_p35`+弦窗）/ `pm12w3cPairRefine_p35` | ~100–150 行 |
| k5 gap-3，q-wit `vv (a5+4)` 高 | v1 高 / v1 面内∧v2 高 / v1·v2 面内 | `pm12w3cSlotKill_p35` / dart(v2,w)@u 反号 / `pm12w3cPairRefine_p35` | ~100–150 行 |
| k5 gap-3，p-wit `vv (a5+1)` 高 | v2 面内两支 / v2·v4 双高 / **v2 高∧v4 面内** | `pm12w3c2CornerY1_p35` 系（NotSameRay）/ dart(v4,u)@w / **`pm12w4cb2TriChordFull_p35`（b2 波无条件角落闭合件，正是为此角落而造）** | ~150–250 行 |
| 打包 | 四 witness 的 σ/τ 换名脚手架 + 槽形收口件（照 `pm12k6rCloseD2` 样式） | 纯接线 | ~60–100 行 |

合计估算 **~400–650 行**（对照：k6d2-rest 同型工作 938 行含五件）。
**风险注记**：W4c DELIVERY §0 曾报 R-w3c-1 的乘积侧分支未闭，后被 b2 波
`pm12w4cb2JointX_p35` 全闭——四叶再无已知数值开放点；但 4° 级窄带支（TriChordFull
的窗口链）前提面宽（23 项方位/弦窗钉），装配面机械错风险与 k6d2-rest 同级
（该波 5 轮探针收敛）。

### 5.2 `hFeed`（20 项喂料；槽陈述 = 残差合取第一支）

槽陈述 = 基座 :7842–7866 逐字（残差合取第一支同文）。

缺什么：**无喂料 d=3 击杀**。W3a §2 判词：20 项中 9 项即内部矛盾（τ/στ 组是
正向组的补角镜像抄写，方向写反），故该槽**永远不可正向供给**；本波之后树的
d=3 支只经反证消费它。删除该槽的唯一路线（W3a §2 修复方向 + §6.1）：
以 `pm12w3aRevFrame_p35`（补角框读数：`azim w u ≤ azim w y1' ≤ azim w y2'` +
三组精确补角恒等式，带两条非塌缩前提）为喂料形，重推 `pm12K6Arc3_p35` 的五个
派发框（或直接以 W2b/W4a/w5rbc 三层深轴杀 + RevFrame 喂料重建 d=3 支收口）。
估算 **~300–600 行** + 新喂料面的可行性证书先行（W2b/W4a/w5rbc/b2 证书脚本
可复用作底）。

**编排者决策点**：若接受「hFeed 槽永久保留为树参数（树内反驳式消费）」的口径，
则 5.1 的 hG6k5 车道做完后，根残差合取收缩为单 FeedType——仍是 1 个 bare
sorry；要真归零必须走 5.2。

## 6. diff 与 round-trip 校验

- `kit-pm12asm.diff`：对 `pm12_stack5.lean` 的 unified diff，双头
  `--- a/pm12_stack5.lean` / `+++ b/pm12_stack5.lean`；沙箱 `patch -p1 --dry-run`
  OK + 实 apply 后 `cmp` 对 work.lean **IDENTICAL**（round-2 前基座版已验；
  终版同法复验，结果见 Evidence.md）。
- 结构校验：树块平移 = 前后三段 cmp（头 :1–7824 IDENT / 树块文本逐字（编辑后
  与 work.lean 树区逐字）/ kit+尾 IDENT）。
- 禁词扫描：本波**新增行**零 `sorry`/`admit`/`native_decide`/`open Classical`/
  `set_option`（唯一 sorry = 根残差合取体，即基座根 sorry 的收编，1→1）。
- 主仓 tracked 零改动（本车道全程只读；**观察注记**：会话期间 main repo 出现
  一条非本车道的工作区改动 `M lean/Kepler/Text/ClosedSyKit.lean`（+337 行，
  "Section W5 (bodyclosed-w5)"，mtime 13:19）——系并行车道（bodyclosed-w5）在
  主仓的写入，非本车道所为，本车道未做任何主仓写操作）；零 lake；`.lake/`
  未触；禁写目录未写。

## 7. 预算自报（2×）

- 工具调用 ≈ **60**（读档/快照/DELIVERY 22、手术脚本写改 8、探针编译 5 轮
  （r1–r4 + 整文件）各 1–2 发、diff/round-trip/结构校验 9、交付落盘 6、杂 8）
  ——120 限内；~52 发处已发中途简报。
- 墙钟 ≈ **185 min**（预算 180 内）：截断探针 4 轮（r4 终态 EXIT=0，每轮
  12–17 min）+ 整文件 1 轮（~19 min）≈ 90 min 编译墙钟；返工 2 轮为装配面
  机械/类型错（r1 双 `False)`、r3 hdiag 重写坑），未超 w3c2/k6d2-rest 先例的
  2–5 轮区间。
- 编译轮次：截断探针 4 + 整文件 1（`pm12_stack6.lean` 文末即含 axcheck 印刷，
  整文件直译与 axcheck 同轮完成，未烧第二配额）。
