# DELIVERY — lane scsgeneric-w5cF2（W5c-F2：LA23 `IS_SCS_NOT_COLLINEAR_BBs_CASE_3_p23` + 兄弟 `_CASE_LE_3_p23` 真证——w5b3 `h4` 义务供体）

基线 HEAD **49962e93**；主仓 tracked 零改动、零 untracked（收尾实测
`git status --porcelain` = 0 行）；cwd 固定 `/tmp/sgw5cF2/`；无 lake 子命令；
编译仅 standalone（`LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt)
nice -n 19 script -q <log> lean <file>`；探针单进程串行；整文件 wall ~55 s）。

## 0. 一句话结论

**两件均真证闭合（无备料、无条件前提）**：`IS_SCS_NOT_COLLINEAR_BBs_CASE_3_p23`
（LA23:4427，HOL JKQEWGV.hl:2328）与 `IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_3_p23`
（LA23:4463，HOL :2785）——陈述冻结逐字、签名 md5 双侧一致，只替 `sorry` 体；
HOL 的 `collinear_fan22`/`aff`-hull 距离 kit（体 :2334–2758）压成 2 件 private
`w5cF2_*`（原点共线三元组参数化 + 四符号支距离核），三腿（(1,2)/(1,0)/(2,0)）
全部经同一 helper 消去；`#print axioms` 两目标 + 两新件全 **标准三**
`[propext, Classical.choice, Quot.sound]`、零 sorryAx。落 kit = LA23 单文件
**+118/−8**（8 删 = 1 FILE MAP prose 同行补注 + 4 docstring 需求行就地更新 +
2 `sorry` + 1 空行）；`git apply --check` **PASS @49962e93**、scratch 应用往返
`cmp` = **BYTE-IDENTICAL**；整文件 **RC=0、0 error**、**own-sorry 26 → 24**；
warning 谱面逐类零漂移（63 unusedSimpArgs + 2 unreachableTactic +
2 norm_num-does-nothing + sorry 26→24，双侧逐类同数）；无 Kit-draft（两件全修完）。

## 1. HOL 步骤 × 树内落点表（JKQEWGV.hl:2334–2758 CASE_3；:2785+ CASE_LE_3）

| HOL 步骤 | 树内落点 | 状态 |
|---|---|---|
| `REWRITE_TAC[collinear_fan22; aff; AFFINE_HULL_2; …]`（原点共线 ⇔ 标量倍参数化） | `w5cF2_exists_smul`（私有件 1）：`collinear_iff_of_mem (Set.mem_insert 0 {v, w})` + `vadd_eq_add` + `div_mul_cancel₀`，给出 `∃ t : ℝ, w = t • v`（要求两端非零） | 真证 ✓ |
| `MRESA IS_SCS_POINT_IN_BBS_IS_NOT_0_3`（端点非零） | 目标上邻净件 `IS_SCS_POINT_IN_BBS_IS_NOT_0_3_p23` + helper 内 `ballAnnulus_ne_0_p23`（LA23:228） | ✓ 文内净 |
| `MRESAL_TAC th[1;2][…]` / `[0;1]` / `[0;2]`（BBs 距离合取实例化 `2 ≤ s.a ≤ dist ≤ s.b`） | `hBB.2.2.1`（`BBsV39` 第 3 合取，`∀ i j` 无条件）——`LA1:416` 定义 | ✓ 文内净 |
| `ball_annulus` 两界（`&2 ≤ norm ≤ &2*h0`） | `ballAnnulus_norm_bounds`（LA4:402，LA23 闭包内，:1212 已有用例） | ✓ 净 |
| 三腿下界 `&2 ≤ scs_a`：conjunct `∀ i j, i<k ∧ j<k ∧ i≠j → 2 ≤ a i j` | `isScsV39` 第 16 合取（`hage`）；(1,2) 直取，(1,0)/(2,0) 经第 13 合取对称性 `hsym` 反向 | 真证 ✓ |
| 三腿上界 `scs_b < 4`：conjunct `∀ i, k=3 → b i (i+1) < 4` | `hblt4`（第 17 合取）：(1,2)=i:1 直取；(1,0) 经 `s.b 0 1 = s.b 1 0`（`hsym`）；(2,0) 经 HOL `PERIODIC_PROPERTY` 腿 = `Periodic2 s.b`（`hpbb 2 0).2 : s.b 2 (0+s.k) = s.b 2 0`，`rw [hk] at` 后 `s.b 2 3 = s.b 2 0`） | 真证 ✓ |
| 四符号支（`0≤v ∨ 0≤--v` × `0≤1-v ∨ 0≤--(1-v)`）距离核：`&2 ≤ t‖x‖ ∧ &2 ≤ (1-t)‖x‖ ⇒ &4 ≤ …` 型 REAL_ARITH | `w5cF2_not_coll`（私有件 2）：`rcases le_or_gt t 0` × `le_or_gt (1-t) 0` 三支——t≤0 / t≥1 支得 `dist = ‖x‖ - ‖y‖`（< 2 ≤ dist 矛盾）、0<t<1 支得 `‖x‖ = ‖y‖ + dist`（≥ 4 > 2*h0 矛盾）；`norm_smul`/`Real.norm_eq_abs`/`abs_of_nonpos|nonneg` + `ring` + `linarith` | 真证 ✓ |
| `ASM_REWRITE_TAC[h0]` 收尾（`&4 ≤ norm` vs `2*h0 = 2.52`） | `have h24 : (2:ℝ) * h0 < 4 := by show (2:ℝ) * 1.26 < 4; norm_num`（`h0` 打包常量 defeq 展开，Assembly.lean:4356 同款） | 真证 ✓ |
| `IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_3`（HOL :2785+）k≥4 形：`cstab` 上界 + mod 下标 | 同 `w5cF2_not_coll`；`a`-界取 `hage _ _ ⟨Nat.mod_lt, Nat.mod_lt, hmod⟩`（isScsV39 第 16 合取），上界直接用假设 `hd : dist ≤ cstab` + `cstab = 3.01 < 4`（`LA1:200` 打包常量 `show 3.01 < 4; norm_num`） | 真证 ✓ |

覆盖率：CASE_3 体 2334–2758 的三腿 × 四支全部入表，无规避、无挂参；
CASE_LE_3 同 kit 直闭。**HOL 原文stack-manipulation（REPLICATE_TAC 14/POP_ASSUM
23）全部压平为结构化 `have`/`rcases`，零经典逻辑引入**（axioms 实测标准三）。

## 2. 新件清单（2 件，均 private `w5cF2_*`、零 sorry/admit/native_decide）

| # | 件（Work.lean 行） | 陈述一句话 | 角色 |
|---|---|---|---|
| 1 | `w5cF2_exists_smul`（:4362） | `{0,v,w}` 与原点共线 + `v,w ≠ 0` ⇒ `∃ t : ℝ, w = t • v` | HOL `collinear_fan22`+`aff`+`AFFINE_HULL_2` 参数化步（PolyAuto3 `exists_smul_of_collinear_insert` 的 z:=0 特化重制） |
| 2 | `w5cF2_not_coll`（:4387） | `x,y ∈ ballAnnulus ∧ 2 ≤ a ≤ dist x y ≤ b < 4 ∧ Collinear ℝ {0,x,y}` ⇒ `False` | HOL 距离核（四符号支）；三腿 + CASE_LE_3 全部消费它 |

两目标签名逐字未动（机检：签名块 base/Work md5 两两一致）；
`#print axioms` 实测（`logs/axwork2.log` 原文）：两目标 + 两新件 +
抽样被引件 `ballAnnulus_ne_0_p23` / `ballAnnulus_norm_bounds` /
`IS_SCS_POINT_IN_BBS_IS_NOT_0_3_p23` 全 `[propext, Classical.choice, Quot.sound]`。

## 3. kit（`kit-w5cF2.diff`，只触 `lean/Kepler/Text/LocalAuto23.lean`，+118/−8）

- 头形 `diff --git a/lean/Kepler/Text/LocalAuto23.lean b/lean/Kepler/Text/LocalAuto23.lean`
  仓相对双头；2 hunks（FILE MAP 行 :61 / 目标块 :4349）；`git apply --check`
  **PASS @49962e93**（主仓实测）；scratch 单文件 git 仓应用往返 `cmp` =
  **BYTE-IDENTICAL**。
- **零 import 变更**（所需件全在闭包：LA4 `ballAnnulus_norm_bounds` 经既有
  import 链、LA23 文内 `ballAnnulus_ne_0_p23`、Mathlib
  `collinear_iff_of_mem`/`le_or_gt`/`module`）；w5cF2 块插在
  `IS_SCS_POINT_IN_BBS_IS_NOT_0_LE_3_p23` 之后、两目标 docstring 之前
  （声明顺序：只能引用目标之前的件 ✓）。
- FILE MAP :61 prose 同行补注 `(sorry)` → `(proved; `w5cF2_*` kit)`；
  两 docstring 的 `NEEDS:` 句就地改为 `carried by the w5cF2_* block`（行数平移
  由插入块承担，无删声明）。
- 无 `Kit-draft-w5cF2.lean`（kit 只含整文件 RC=0 内容，两件全部修完）。

## 4. W5d-0 接口：`h4 : 4 ≤ s.k` 从本波二件的精确推导形

w5b3 §4 义务 2 的 `h4`（LA26 内）现可净闭。给定 w5b3 `w5sg3b_axjrpnc_p26`
现场已有的 scs 结构与实现（`hs : isScsV39 s`、`hBB : BBsV39 s vv`——`vv` 来自
`w5sg_mms_bbs_p26` 供出的 BBs 实现），以及现场某个与原点共线的三元组
（RRCWNSJ/AXJRPNC 上下文的 fan/lunar 结构强迫，mod-3 bash 归位到 {0,1,2} 某腿）：

```lean
-- LA26（W5d-0）：k = 3 消去，紧跟 w5b3 的挂参位
have hk3 : 3 ≤ s.k := hs' -- isScsV39 第 2 合取（w5sg3b 现场已析出）
rcases Nat.eq_or_lt_of_le hk3 with hk3eq | hk3lt
· -- k = 3：三腿非共线撞现场共线（mod-3 bash：i ≠ j 的余数对落三腿之一）
  exfalso
  -- 现场共线 hcol : Collinear ℝ ({0, vv ?i, vv ?j} : Set V3) 归位后（% 3 三分）：
  exact absurd hcol ((IS_SCS_NOT_COLLINEAR_BBs_CASE_3_p23 s vv hs hk3eq hBB).1)
  -- 腿选择：{1,2}→.1 / {1,0}→.2.1 / {2,0}→.2.2（vv 下标字面 0,1,2 直配）
· -- 3 < s.k
  have h4 : 4 ≤ s.k := by omega
```

两件的精确调用形（全名 + 冻结签名）：

```lean
#check @IS_SCS_NOT_COLLINEAR_BBs_CASE_3_p23
-- Kepler.Text.IS_SCS_NOT_COLLINEAR_BBs_CASE_3_p23 :
--   (s : ScsV39) → (vv : ℕ → V3) → isScsV39 s → s.k = 3 → BBsV39 s vv →
--   ¬Collinear ℝ {0, vv 1, vv 2} ∧ ¬Collinear ℝ {0, vv 1, vv 0} ∧ ¬Collinear ℝ {0, vv 2, vv 0}
#check @IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_3_p23
-- Kepler.Text.IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_3_p23 :
--   (s : ScsV39) → (vv : ℕ → V3) → (i j : ℕ) → isScsV39 s → 3 < s.k → BBsV39 s vv →
--   i % s.k ≠ j % s.k → dist (vv (i % s.k)) (vv (j % s.k)) ≤ cstab →
--   ¬Collinear ℝ {0, vv (i % s.k), vv (j % s.k)}
```

- `h4` 供体 = **`_CASE_3` 件**（k=3 支消去）；`hk3eq : s.k = 3` 直接作 `hk` 实参。
- **`_CASE_LE_3` 件**不进 `h4`（其前提 `3 < s.k` 已排除 k=3）；消费位是
  w5a §4.2 装配表的 `¬Collinear ℝ {0, v (x+2), v (x+k-1)}` 形义务（k∈{4,5,6}）：
  `hmod` 由 `PERIODIC_INJ_MOD_p23` / `range_periodic_image_p23` 轨道注入性给出，
  `hd ≤ cstab` 由 isScsV39 第 19 合取 `∀ i, 3 < s.k → s.b i (i+1) ≤ cstab` +
  `BBsV39.2.2.1` 上界给出。LA23 内可达（LA26 经 `import Kepler.Text.LocalAuto23`
  同 w5b3 判例）。

## 5. 搬债审计（以 `docs/e2e-reachability-map.tsv` 地图行为准）

| 项 | 结果 |
|---|---|
| `grep IS_SCS_NOT_COLLINEAR docs/e2e-reachability-map.tsv` | **0 行**（两目标均非直源，实测；`grep JKQEWGV` 亦 0 行） |
| e2e 直源数 | **123 不变**（本波 kit 零新 sorried 进锥、零出锥；map 末次改动 f1e2844b 不触） |
| LA23 own-sorry | **26 → 24**（基线 26：…4098/4120/4189/4211/**4351/4360**；Work 24：…4211 止，两目标位已净） |
| 本波证明项消费的 sorried 件 | **零**（axioms 机检闭环：两目标无 sorryAx ⇒ 传递闭包内无 sorried） |
| farm 件（CUXVZOZ / P_BBQUESTION / mnt11） | 未消费 |
| 谱面 | warning 逐类零漂移（63 unusedSimpArgs + 2 unreachableTactic + 2 norm_num-does-nothing；sorry 26→24）；新块区域（Work :4349–4470）零 warning |

## 6. 预算自报

- 工具调用 **~33 / 120**；wall **~1.3h / 3h**（无中期简报需求，一次交付）。
- 编译账：base 整文件 ×1（RC=0，26 sorry 谱面留档）；work ×3（work1：3 err
  —— `le_or_lt` 改名 ×2 + `Periodic2 s.b` 位置取到第 12 合取（`s.J`）；
  work2：2 err —— `abs_of_nonpos` 负形（`|t| = -t`）未按负形陈述 + `s.k`
  非 `3` 字面 `rw`；work3：**RC=0**）；axioms 探针 ×2（axwork1：`#print` 用
  短名在 `end Kepler.Text` 后不可解析（教训留档），axwork2 全名 7 条打印）。
- 纪律：主仓 tracked 零改动、零 untracked；无 lake 子命令；未触
  `lean/.lake/` 写路径、`/tmp/lfainteg`、`/tmp/pm12_oleans`、`/tmp/orch_*`、
  `/tmp/lane_*`、其它车道目录；探针单进程串行、nice -n 19、script pty 日志
  （读时 `tr -d '\r'`）；leanpath.txt 只读；kit 只含整文件 RC=0 内容。
- API 陷阱档见 `Evidence.md` §4（接 w5b4 编号 60 起）。
