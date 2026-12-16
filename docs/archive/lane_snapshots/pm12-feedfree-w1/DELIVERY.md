# DELIVERY — pm12-feedfree-w1（pm12 战役：hFeed 槽删除路线的前半程——对角定向二分 + 四支抬升笔枝的 feed-free 击杀件 + 精确剩余）

日期：2026-10-28（系统时钟 11-02）。基座 = `$S/pm12-stack6/pm12_stack6.lean`
（39,751 行）。主仓只读零改动；零 lake；`/tmp/lfainteg/` 只读（leanpath）；
工作副本 `/tmp/pm12ff/`；交付本目录。

## 0. 一句话结论（先读）

**工单主目标「删除 hFeed 槽」未在本波收官**：feed-free d=3 击杀的**前半程**
已落地——本车道证明并形式化了 d=3 分支几何的一个新结构层（**对角定向二分 +
抬升笔枝杀**）：对角窗把 `azim u w` 分为近/远半圈两支，每支的对角叉号严格
定向（新叶 2），而任一支下 y 弧（或其 σ 镜像 z 弧）的两个**抬升笔子情形**
被镖读展开当场毙命（新叶 3/4）——四个子情形全部 feed-free、全部一行实例化。
**净效果：d=3 分支收缩为「y 弧全平面 ∧ 对角 ∈ 近窗」或其 σ 镜像两个挤压
核心**（§7）。**树与根逐字未动（工单 fallback 条款）**，hFeed 槽保留在树
签名；挤压核心叶（估算 150–250 行 + 证书先行）是下一道的唯一欠条，其后
hFeed 槽即可删。基座逐字未动（§5 记录一次本波自查误报的完整撤回）。

## 1. 背景与工单条款对照

- 工单主目标：(a) 新叶 `pm12ff*` 零 sorry ✓（5 件全 standard-three）；
  (b) d=3 支改为 feed-free 收口 + 从树签名删除 hFeed ✗（挤压核心未闭，
  按 fallback 条款执行）；(c) 根残差收窄 ✗（根未动；k5tree 车道已交付
  hG6k5 退役件，合并后根残差 = 单 FeedType，接线行见 §8）。
- fallback 条款（工单原文）：「若 d=3 feed-free 击杀做不完，交已证叶 +
  精确剩余（每叶：陈述、杀法、估算），树与根保持原样」——本交付即此形态，
  §7 为逐叶精确剩余。

## 2. 数学路线：feed-free d=3 击杀的完整结构（本波证明的部分 + 剩余部分）

**分支面**（k = 6, d = 3，全部已在树分支上下文）：u = vv a6、w = vv (a6+3)
∈ P := 镖平面（⊥ ax）；四投影 y1' y2' z1' z2'（高度 t1 t2 s1 s2 ≥ 0，来自
`pm12ProjWit_p35` = 全局镖半空间读数）；边窗（每条 ∈ [2, cstab]）、跳-2 弦
≥ 2、环带 [2, 2.52]、对角窗 [2, cstab]、全镖半空间 `hread`。

### 2.1 对角定向二分（新叶 5：`pm12ffDiagSplit_p35`，已证）

对角窗（`pmOrthoTriFarSplit_p35`：`azim u w ≤ β₀ ∨ 2π − azim u w ≤ β₀`，
β₀ = arccos(−10601/80000)）+ `pmOrthoTriAzimNe0_p35`（对径弦 ≥2 排除方位 0）
+ `azim_compl`（if_neg 后补角迁移）⟹ **wiring-ready 二分**：
- **Y 侧**：`0 < (u×w)⬝ax ∧ azim u w < π`（对角近半圈支）；
- **Z 侧**：`0 < (w×u)⬝ax ∧ azim w u < π`（σ 镜像支）。

符号桥 = 新叶 2（`pm12ffDiagSignPos_p35`，已证）：`pmCrossGeAll_p35`（近
半圈方位 ∈ [0, π] 的镖半空间形）给 `符号 ≥ 0`；符号 = 0 时以
`pm12w3bOrthoParallel_p35`（轴 m := ax×u；三 ⊥-m 事实 = hmU、hmW(=hs)、
hR(=新叶 1 Lagrange 恒等式)）塌缩 `w = c • u`，`azimPlanePlace_p35` 钉方位
到 {0, π}，与角窗 `arccos(2719/3969) ≤ azim u w ≤ β₀ < π`（GapGe + FarCos +
arccos 单调，`hπ` 供 arccos_cos 的 [0, π] 前提）两支皆矛盾 ⟹ 严格 `0 <`。

### 2.2 抬升笔枝击杀（新叶 3/4：`pm12ffLiftTailKill_p35` / `pm12ffLiftTailKillW_p35`，已证）

W3b 已证件的镖读展开（`pm12w3bReadHighR/L_p35`）：头抬升镖 (u, q = p+t•ax)
在 w 读出 `−t·((u×w)⬝ax)`；尾抬升镖 (q = p+t•ax, w) 在 u 读出
`t·((w×u)⬝ax) = −t·((u×w)⬝ax)`。t > 0 ∧ 符号 > 0 ⟹ 读数 < 0，与全镖半空间
`hread` 矛盾。

**于是 Y 侧两个抬升子情形被杀**（每个一行实例化，全部 feed-free）：
1. t1 > 0：`pm12ffLiftTailKill_p35`，镖 (vv a6, vv (a6+1))，读 `hread a6 (a6+3)`；
2. t2 > 0：`pm12ffLiftTailKillW_p35`，镖 (vv (a6+2), vv (a6+3))，读 `hread (a6+2) a6`。

**Z 侧镜像两个子情形**（σ-纯实例化，无新证明）：
3. s1 > 0：叶 3 以 (u, w, p, q, t) ↦ (w, u, z1', z2', s1)，读 `hread (a6+3) a6`；
4. s2 > 0：叶 4 镜像，读 `hread (a6+5) (a6+3)`。

**净效果**：Y 侧 ⟹ t1 = t2 = 0（y 弧**全平面**）∧ 对角 ∈ 近窗；Z 侧 ⟹
s1 = s2 = 0（z 弧全平面）。d=3 分支收缩为两个挤压核心（§7）。

## 3. 新件清单（5 件 private `_p35`，kit 纯插入 +227 行；全部 standard-three）

| # | 件名 | 内容 |
|---|---|---|
| 1 | `pm12ffLagrange_p35` | 双平面叉点积的 Lagrange 恒等式 `(a×b)⬝(c×d) = (a⬝c)(b⬝d) − (a⬝d)(b⬝c)`（Fin 3 → ℝ 纯分量代数）。 |
| 2 | `pm12ffDiagSignPos_p35` | **对角叉号桥**：⊥×2 + 非零×2 + 环带×2 + 对角窗 [2, cstab] + `hπ : azim u w ≤ π` ⟹ `0 < (u×w)⬝ax`。路线 = §2.1。 |
| 3 | `pm12ffLiftTailKill_p35` | **头抬升镖杀**：符号 > 0 + t > 0 + 抬升表示 q = p + t•ax + 镖读 ≥ 0 ⟹ False（ReadHighR 展开 = −t·符号）。 |
| 4 | `pm12ffLiftTailKillW_p35` | **尾抬升镖杀**（到达变体）：同型，ReadHighL 展开 = t·((w×u)⬝ax)。 |
| 5 | `pm12ffDiagSplit_p35` | **对角定向二分**（wiring-ready）：§2.1 的两支析取，各支携带严格符号 + <π。 |

`#print axioms` 原文（logfull2 整文件轮）：

```
'_private.patched.0.Kepler.Text.pm12ffLagrange_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.patched.0.Kepler.Text.pm12ffDiagSignPos_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.patched.0.Kepler.Text.pm12ffLiftTailKill_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.patched.0.Kepler.Text.pm12ffLiftTailKillW_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.patched.0.Kepler.Text.pm12ffDiagSplit_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 4. 树与根：逐字未动（fallback 条款）；基座逐字未动

- `pm12HrootTree_p35`（签名含 hFeed、树体、docstring）**逐字未动**；
- `pmPlaneCrowding_p35`（含残差合取 `have hres` 体）**逐字未动**；
- 基座其余全部件**逐字未动**（diff = 单 hunk 纯插入，见 §6）；
- sorry census：48 → 48（kit 零 sorry，docstring 亦避开字面 "sorry"）。
- **根残差最终接线行（编排者 3way 合并后）**：本车道树/根 hunk 为空；k5tree
  的树签名编辑删 `hG6k5`、根体编辑收缩 `hres` 为单 FeedType。合并后根体
  保持 `exact pm12HrootTree_p35 hscs hdiag hdist hp hq hBB hE hFF j hu hw
  hres.1`（单槽 FeedType 形）。FeedType 槽的最终退役 = 本车道 §7 的挤压
  核心叶 + 分支级替换（W3a §5 总装行的 feed-free 化，`pm12w3aFeedContra_p35`
  调用换成 §2.2/§7 的新收口），随后从树签名删除 `hFeed`、根残差合取第一支
  同步删除（单 sorry → 零 sorry 收官）。

## 5. 自查误报的完整撤回（诚实记录）

r1/r2 截断探针（`head -12627`）曾在基座 :12591 报 `unsolved goals case
inr.inr.inr`。**根因 = 本波自己的截断伪象**：`pm12w5rbcBothDeep_p35` 的
8 分支 rcases 尾支在基座 :12628–12629，`head -12627` 把第 8 支切掉，探针文件
的 `by` 自然余一未解目标。r3 起改用 `head -12629` 后该错误消失；
**logfull2 整文件轮（对未修改基座）RC=0 / 0 error 实证基座本身无任何缺陷**。
途中产生的「缺支/π 正性」取证（pitest*.lean）作为环境知识保留在 Evidence §3.9
（最小合成上下文中 `linarith` 确实无 π 正性可从假设推得——真实分支上下文由
`g1 + ha + 链式和` 自行供给 `π ≥ 0`，故基座原样即闭；此辨析对后续车道写
w5rbc 邻域探针有参考价值）。

## 6. 编译账

| 轮 | 文件 | 行数 | RC | 错误 | 备注 |
|---|---|---|---|---|---|
| r1 | probe（截断 +12,818 行，kit v1） | 12,818 | 1 | 12 | 截断伪象（:12591）+ kit v1 真实错 11（rw 方向/simp-only 不闭合/arccos iff 用法/set 抽象等） |
| r2 | probe（kit v2） | 12,861 | 1 | 3 | Lagrange/LiftTailKill 转净；余 dotProduct_neg 形状 + azimPlanePlace obtain 形状 |
| r3 | probe（kit v3，截断修为 -12629） | 12,864 | 1 | 1 | **四叶 standard-three**；仅 LiftTailKillW 一 rw 序错 |
| logfull | patched v1（**误装配**：误修复 + 双分支，39,986 行） | 39,986 | 1 | 2 | 已废弃的装配（见 §5 撤回）；仅余同一条 LiftTailKillW 错 + 误装配的 No-goals |
| **logfull2** | **patched.lean 全文（最终）** | **39,984** | **0** | **0** | **五叶全 standard-three；`declaration uses sorry` 唯一根（:13419）；warning 340 条全为既有 unused-variable 类** |

- diff：`kit-pm12ff.diff` 对 `pm12_stack6.lean`，双头 `--- a/…` / `+++ b/…`，
  **单插入 hunk `@@ -12627,6 +12627,234 @@`（+227 行 kit + 1 空行）**；文末另
  5 行 `#print axioms` 探针（第二 hunk `@@ -39749,3 +39977,8 @@`，车道探针
  不入基座，与 assembly-w1 惯例同）；沙箱 `patch -p1 --dry-run` OK + 实
  apply 后 `cmp` 对 patched.lean **IDENTICAL**。
- 禁词扫描：kit 新增行零 `sorry`/`admit`/`native_decide`/`open Classical`/
  `set_option`；sorry 计数 48/48 持平。
- 冻结面：patched 前缀（1–12629）与基座逐字节 IDENTICAL；后缀（:12858 起）
  与基座 :12630 起逐字节 IDENTICAL（cmp 双向，唯一差异 = 文末 5 行探针）。
- 主仓 tracked 零改动（全程只读）；`.lake/` 未触；禁写目录未写（k5tree 的
  `/tmp/pm12k5t/` 未触）；与 k5tree 车道全程并发编译（只读同一 oleans，无写
  冲突）。

## 7. 精确剩余（下一道的唯一欠条：平面挤压叶；完成后 hFeed 槽即可删）

**Y 侧形**（Z 侧 σ 镜像实例化）：

```lean
private theorem pm12ffPlanarSqueeze_p35 {ax u w p q : V3}
    (hax0 : ax ≠ (0:V3)) (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3))
    (hp0 : p ≠ (0:V3)) (hq0 : q ≠ (0:V3))
    (hU hW hP hQ : (· : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)   -- 四点全 ⊥ ax
    (环带×8 : 2 ≤ ‖·‖ ∧ ‖·‖ ≤ 2 * h0)
    (e1 e2 e3 : dist u p ≤ cstab ∧ dist p q ≤ cstab ∧ dist q w ≤ cstab)
    (g1 g2 g3 : 2 ≤ dist u p ∧ 2 ≤ dist p q ∧ 2 ≤ dist q w)
    (hdg : (2:ℝ) ≤ dist u w) (ed : dist u w ≤ cstab)
    (hside : (0:ℝ) < (crossProduct ((u : V3) : Fin 3 → ℝ)
      ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) : False
```

（等价形态：`hside` 换 `hπ : azim 0 ax u w ≤ Real.pi`——本波叶 2 已给出互换。）
**杀法路线**（本波推演全文见 Evidence §2）：
1. 四点全 ⊥ ax + 弦窗 ⟹ 三步与对角方位全部落双边窗
   `[α₀, β₀] ∪ [2π−β₀, 2π−α₀]`（现成件 Gap46/FarCos/GapGe/FarSplit）；
2. 近支链律合法：D = a + δ2 + δ3 ≥ 3α₀ > β₀ ≥ D 矛盾（`pm12w3bBudget_p35`
   现成，零新数值）；
3. 近支链律非法（远步支）：跳-2 弦 (u,q) 两边窗 + (u,p) 帽窗联立——**手算
   最优裕度 ~0.05°**，**证书先行强制**（照 w5rbc §2 cert 脚本形式扫
   ρ ∈ [2, 2.52]³ × 角度自由度）；
4. z 高度读数族（Evidence §2）供链律合法性/回卷排除；z 高度 = 0 时整环
   平面化 ⟹ Σ gaps = 2π 环绕计数（候选栈件：pm10 三点件、`pmCountK6_p35`、
   `pmOrthoOffArcTriCapGen_p35`）。

**估算**：150–250 行（若证书判远步支裕度不足，改走 `pmCountK6_p35` 的
2h0 = 63/25 计数帽窗——需一并新做 63/25 版 FarCos 窗件 +30 行）。**完成后的
总装**（W3a §5 总装行的 feed-free 化）：k6-d3 支尾部换 `rcases
pm12ffDiagSplit_p35 … with hyd | hzd` + 两个抬升支 4 行实例化 + 挤压叶两
实例化 ⟹ 从 `pm12HrootTree_p35` 签名删除 `hFeed`，根残差合取第一支同步
删除。

## 8. 与 k5tree 的接线（编排者 3way 合并参考）

- k5tree 交付已出现（`$S/pm12-k5tree-w1/`，kit +683 行 @:12293 插入 + 树签名
  删 hG6k5 + 根残差收缩单 FeedType）。
- 本车道 kit 插入点（@12628，k6d2-rest 块末 `pm12k6rCloseD4_p35` 尾支之后、
  树 docstring 之前）**在 k5tree 插入点之后**，两 kit 文本零交叠、零名字
  冲突（`pm12ff*` vs `pm12k5t*`）；编排者合并时本车道行号在 k5tree 插入后
  平移 +694。
- 本车道**不改**树/根；合并后树残留槽 = hFeed（单槽）、根残差 = 单
  FeedType——两处同源，退役同路径（§7 总装）。

## 9. 预算自报

- 工具调用 ≈ **66**（读档/取证 26、写改 12、探针 6 + pitest 3、diff/校验
  10、交付 9）——120 限内。
- 墙钟 ≈ **195 min**（探针 r1/r2/r3 + 两轮整文件 ≈ 100 min + pitest 取证
  ≈ 8 min + 读档写档 ≈ 87 min）——超 3h 预算 15 min，超时主因 = 整文件轮
  与 k5tree 车道并发被拉长（单轮 22–28 min）+ §5 误报的取证往返；预算自报
  如实计入。
- 探针轮次：截断 3 + 整文件 2（第一轮为误装配废弃轮）+ 合成取证 3。
