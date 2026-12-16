# DELIVERY — lane wsewpch-w4 (lunar 支)

- 基线: `fc4afc085a40e632b0ad86ceda7aba5df0cfdca1` (BASE_COMMIT.txt)
- 唯一改动文件: `lean/Kepler/Text/LocalAuto5.lean` (8098 → 8199 行)
- MD5: `13cb248fe7ce97cb84ae068d9015be16`  Kepler/Text/LocalAuto5.lean
- 工作区: /tmp/wsewpch-w4/repo (隔离 clone, 主仓未动, 零 git 操作)

## 1. 逐件闭合清单

### 件 1 — `HALP_CIRCLE_IS_INTERSECTION` (LA5:7670, 原 sorry :7674)
- HOL 对照: local_lemmas.hl:5653 `prove_by_refinement`, 陈述逐字同义 (陈述冻结, 未改)。
- 证明 (~100 行, HOL 5653 路线忠实装配, 全部消费本文件已真 kit):
  - 见证 `i'` 取自 `LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100 h hl`(真证, :7549);
    另取交换 lunar (`LUNAR_COMM`) 的 `i` 作 w-侧弧。
  - ⊆: 半圆弧 `harc'` ⊆ 锥 + `LOCAL_FAN_ORBIT_MAP_VITER`(V 封闭)。
  - ⊇: `LOFA_IMP_LT_CARD_SET_V` 把 x ∈ V 写成 x = ρ^[n] v (n < CARD V), 四分:
    n = 0 → x = v 撞 `LOCAL_FAN_CHARACTER_OF_RHO_NODE2` + `NOT_COLL_IMP_NOT_AFF_SUB`
    (v 在线 {0,v} 上不入开锥); n = i' → x = w 撞 `NOT_COLL_RHONODE_SND_POINT`
    (交换 lunar) + `AFF_GT_SAME_WITH_ENDS`; i' < n → 经 w = ρ^[i'] v 移位:
    子情形 n−i' < i 时 x 同时落两枚不相交锥 (`harc` + `AFF_GT_SAME_WITH_ENDS` vs
    `NOT_INTERSECTION_BWT_AFF_GTS`), 子情形 i ≤ n−i' 时周期 i+i' < CARD V 撞
    `LOFA_IMP_DIS_ELMS23`(ρ^[0] v ≠ ρ^[i+i'] v 而 ρ^[i+i'] v = ρ^[i] w = v);
    最后 0 < n < i' 直接作为弧点收尾。
- axioms (原文):
  'Kepler.Text.HALP_CIRCLE_IS_INTERSECTION' depends on axioms: [propext, Classical.choice, Quot.sound]

### 件 2 — `HKIRPEP` (LA5:8069, 原 sorry :8079 (填前 :7986/:7996))
- HOL 对照: local_lemmas.hl:6027 `prove_by_refinement`, 六合取逐字同义 (陈述冻结)。
- 证明 (~18 行装配, 即 HOL 的 MESON 内容展开):
  1. `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI` 第二分 → ∀u ∈ V\{v,w}, 角 = π;
  2. `INTERIOR_ANGLE1_POS` (localFan) → 0 < 角 v;
  3. `CONVEX_LOFA_IMP_INANGLE_LE_PI` → 角 v ≤ π;
  4. `LUNAR_IMP_INTERIOR_ANGLE_EQQ` → 角 v = 角 w;
  5. 件 1 本尊 → 第五合取;
  6. 件 1 施于交换 lunar (w,v) + `AFF_IVS_RHO_NODE_EQQ`(affGt{0,w}{ρw} =
     affGt{0,v}{ivs v}) → 第六合取。
- axioms (原文):
  'Kepler.Text.HKIRPEP' depends on axioms: [propext, Classical.choice, Quot.sound]

## 2. LA5 sorry 前后计数
- 前: 6 处实桩 (`grep -n sorry` 语句级): :4156 / :4886 / :4900 / :5026 / :7674 / :7996
- 后: 4 处: :4156 (`INTERSECTION_LEMMA`, 定理行 :4149) / :4886 (`EXISTS_INTERSECTION_PROPERPLY`,
  :4878) / :4900 (`LOFA_V_SUBSET_AFF_HULL`, :4895) / :5026 (`KCHMAMG`, :5018)。
- 构建日志佐证: lake build 仅余这 4 条 `declaration uses 'sorry'` 警告
  (警告行号 = 定理声明行, 与 grep 的 `:= sorry` 行相差数行属正常)。

## 3. 行数
- 新增 103 行, 删除 2 行 (恰为两条被替换的 `… := sorry` 行, 陈述前缀逐字重现, 尾缀 sorry→by)。
- 净 +101 (8098 → 8199)。

## 4. 冻结自检
- `diff` (主仓 pristine vs 交付本): 删除行仅 2 条, 均为 sorry 行; 其余全部为新增行;
  无任何既有非 sorry 行被改写。
- 两条定理的陈述文本 (7670-7673 / 8069-8078 等行) 一字未动。
- 新增行含禁词检查: `grep -inE "sorry|admit|native_decide"` 于 diff 新增侧 = 0 命中
  (注释亦无)。

## 5. import 申报
- 零变动。LA5 头部 import 仍为 LocalAuto2 / LocalAuto3 / TopologyFan / Mathlib;
  未 import LA6 / LA9 / AzimBridge / LA7。

## 6. SF 提案
- 无。两件陈述与 HOL 逐字同义, 无需提案。
- (顺带核实, 非本车道交付面: :4886/:4900 两小桩按 TASK 判定"不是件 1 的料"未动 ——
  二者被同文件 :4156 `INTERSECTION_LEMMA` 桩(银行 GIANT)传递阻塞, NEEDS 注记在原位。)

## 7. 给 W6c lunar 支装配的接口说明
- `HKIRPEP` 是 lunar 支主清单: 六合取一次给全 —— ①非端点顶点平角 ②③v 角界
  ④v=w 角相等 ⑤v→w 轨道弧 = affGt{0,v}{ρv}∩V ⑥w→v 轨道弧 = affGt{0,v}{ivs v}∩V。
  W6c 的 lunar 分支 (两片 sum4_azim 望远镜 + COLLINEAR_AZIM_0_OR_PI 收口) 建议直接以
  ⑤⑥ 为弧-锥翻译层: 弧点集已逐字等于仿射锥 ∩ V, 因此 azim 单调/加法引理
  (`RHO_NODE1_MONO_WITH_AZIM` LA5:6163 已真) 可直接作用在锥参数上。
- 消费提示: ⑤/⑥ 的见证 i/j 满足 1 < i,j < CARD V 且 ρ^[i]v = w、ρ^[j]w = v, 二者
  经 `LUNAR_COMM` 对称; 需要 ivs 恒等式时配 `IVS_RHO_IDD`(LA5:7578) 与
  `ITER_CARD_MINUS1_EQ_IVS_RN1`(LA5:~8090 后)。
- 本车道未触碰 circular 支 (:5018 KCHMAMG) 与 :4886/:4900; W6b (KCHMAMG) 接口不变。

## 8. 构建与审计记录
- 探针: /tmp/wsewpch-w4/repo/lean/ProbeLane.lean (不交付);
  `lake env lean ProbeLane.lean` EXIT=0, 输出见 AXIOMS_AUDIT.log。
- 终验: `source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build
  Kepler.Text.LocalAuto5` → "Build completed successfully (8708 jobs)", EXIT=0,
  0 error; LocalAuto5 olean 重建 (`[8708/8708] Built Kepler.Text.LocalAuto5 (35s)`)。
