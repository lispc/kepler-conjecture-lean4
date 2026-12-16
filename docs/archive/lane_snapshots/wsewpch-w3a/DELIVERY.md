# Lane WSEWPCH-W3a 交付单 — LA6 近机械轨道件 7 枚

基线 `cc3cb531`；唯一施工文件 `Kepler/Text/LocalAuto6.lean`；零 git 操作。

## 验收实测
- `source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build Kepler.Text.LocalAuto6`
  → **Build completed successfully (8709 jobs)，EXIT=0，0 error**（仅剩 53 处
  `declaration uses 'sorry'` 警告，即范围外存量桩）。
- 七件 `#print axioms`（lake env lean，LA6 olean 实测）：
  - `Kepler.Text.LOCAL_RHO_NODE_PAIR_E`：[propext, Classical.choice, Quot.sound]
  - `Kepler.Text.LOFA_IMP_ITER_RHO_NODE_ID2`：同上标准三
  - `Kepler.Text.CARD_IS_LEAST_CYCLE`：同上标准三
  - `Kepler.Text.LOCAL_FAN_RHO_NODE_IVS`：同上标准三
  - `Kepler.Text.IVS_RHO_NODE_DIFF_ID`：同上标准三
  - `Kepler.Text.POINT_PRESENTED_IN_RHOND1`：同上标准三
  - `Kepler.Text.LT_CARD_MONO_LOFA`：同上标准三
  全部真证，无 sorryAx，无条件真证（LA5 主料 12 枚逐一探针实测均标准三）。

## 填证清单（按文件内顺序）
1. `LOCAL_RHO_NODE_PAIR_E` (LA6:716)：LA5 `LOCAL_FAN_RHO_NODE_PROS2`.2 取
   `(v, ρ v) ∈ FF`，再 `LOCAL_FAN_IN_FF_IN_ORD_PAIRS`（ordPairs 成员 defeq 展开）。
2. `LOFA_IMP_ITER_RHO_NODE_ID2` (LA6:728)：直引 LA5 `LOFA_IMP_ITER_RHO_NODE_ID`
   （陈述逐字同形；LA6 docstring "external, not ported" 已过时——LA5:6713 现为真证）。
3. `CARD_IS_LEAST_CYCLE` (LA6:831)：by_contra + `LOFA_IMP_DIS_ELMS23 h hv 0 n`
   （0<n、n<CARD V）反证。
4. `LOCAL_FAN_RHO_NODE_IVS` (LA6:860)：`ITER_CARD_MINUS1_EQ_IVS_RN1` 把 ivs 写成
   `ρ^[c]`（c=V.ncard−1），`iterate_succ_apply'` 推一步得 `ρ (ivs v) = ρ^[c+1] v`
   = `ρ^[V.ncard] v` = v（末步 LOFA_IMP_ITER_RHO_NODE_ID）；V.ncard>0 由
   `LOCAL_FAN_FINITE_V` + `Set.ncard_eq_zero`。
5. `IVS_RHO_NODE_DIFF_ID` (LA6:892)：ivs∈V 由 orbit 原件 `LOCAL_FAN_ITER_RHO_NODE_IN_V`
   内联（**绕开同文件仍 sorried 的 LOCAL_FAN_IVS_IN_V**，零背引）+
   `LOCAL_FAN_CHARACTER_OF_RHO_NODE` @ivs 点 + 本文件 `LOCAL_FAN_RHO_NODE_IVS`。
6. `POINT_PRESENTED_IN_RHOND1` (LA6:897)：`LOFA_IMP_LT_CARD_SET_V` 集合等式成员转移
   得存在性，极小性由 `LOFA_IMP_DIS_ELMS23 (m,n)`。
7. `LT_CARD_MONO_LOFA` (LA6:953)：`Nat.lt_or_gt_of_ne` 分支 + `LOFA_IMP_DIS_ELMS23`
   两向各一步。

## 结构改动披露（闸门对账用）
- **新增 1 行 `import Kepler.Text.LocalAuto5`**（纯追加，位置：LocalAuto3 之后）。
  任务书"LA6 已 import 链"实测不成立：LA6 原头部只有 LA2/LA3/Polytope/Fan，LA5 名字
  不可见；LA5 imports LA2/LA3/TopologyFan，加入后无环（LA6 新环境 = LA5 环境超集，
  build 8709 jobs 全绿证明无撞名副作用）。
- 删除 13 行 = 7 枚裸 sorry + 6 行陈述尾 `:=` → `:= by`（陈述文本逐字重现，
  wave1 闸门演化③标准模式；`LOFA_IMP_ITER_RHO_NODE_ID2` 为项模式直引，陈述尾未动）。
- 新增 50 行（含 import 行），新增行禁词 sorry/admit/native_decide 扫描 0 命中。
- 冻结核对（python 多重集 diff）：BAD DELETIONS = []；七件 theorem 陈述首行逐字未动。
- diff 统计：+50 / −13；LA6 裸 sorry：60 → 53。

## 三分类清单
- 机械可填（本轮全填）：7 枚（上表全部）。
- 卡具名桥或外部锚：0。
- 疑似假陈述：0（七枚陈述均与 HOL local_lemmas1.hl 对应件同义）。
