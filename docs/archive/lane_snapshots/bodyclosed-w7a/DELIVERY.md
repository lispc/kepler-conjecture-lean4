# DELIVERY — bodyclosed-w7a（W7a：S-L —— 极限点 L 处 CONDITION2 的 wedge 条款 `(v)`）

- 日期：2026-10-28。发车基线 HEAD = **500c61f7（发车）→ c678f734（w6d 落库，kit 已对新 HEAD 重基线）**。主仓 tracked 零改动（本车道全程只写
  `/tmp/bcw7a/`；交付时主仓工作树 ClosedSyKit.lean 的 M 标记来自**并行 w6d 车道已落库的
  W6dKit +1213 行**（未提交），非本车道改动——见 Evidence 陷阱 48）。
- 交付目录 `$S/bodyclosed-w7a/`（文件在根下，无子目录）。
- **一句话结论**：**S-L wedge 条款在 L 处以「π 分支全闭 + strict 分支显式残差前提」交付**。
  12 件新公开件 `w7acs_*` 全部真证、零 sorry、公理面 ⊆ 标准三；kit = 对 HEAD 的
  **纯插入 352 行 / 0 删除、单 hunk**（`git apply --check` PASS @c678f734（对旧 500c61f7 的 --cached 闸亦曾 PASS））；
  **import 块逐字零改动**；整文件 Work.lean RC=0、0 error、恰 1 sorry（= CLOSED_SY_cs 本体，
  债根未动）；与已落库 W6dKit 的**合并共存编译 RC=0**（5284 行实测）；W7b 拼装式
  （w6d 四件喂入）**实编译验证 RC=0**。
- **诚实口径**：strict 分支（azim 端点 < π）未闭——它需要 HOL :3119-3135 的静态核
  （`Conforming.aff_3_rep_cross_dot`〔ConformingAuto17〕/ Nkezbfc
  `inter_aff_ge_3_1_is_aff_ge_2_2` + `aff_ge_3_1_rep_cross_dot`〔LocalAuto9〕/
  `WEDGE_GE_EQ_AFF_GE` 孪生链〔LA5, 依赖 AZIM_EQ_0_GE_ALT2 67 行 + hMono 单调件〕），
  这些都不在本 import 闭包内且不可 import（LA9 即 w3 车道判明的 sorry 巨人文件；
  LA5 import 实测破坏既有声明，见 §3）。残差以 `hstrict` 显式挂参，形状 = 逐 dart 的
  strict 情形 wedge 成员本身（wedgeGe 形），是 W7b 侧唯一的未闭口。

## 1. 新件清单（12 件公开 `w7acs_*`，全部零 sorry；公理面见 Evidence §2）

| # | 件 | 内容 | HOL 对应 |
|---|---|---|---|
| 1 | `w7acs_ne_next` | 索引引理 `i ≠ finNext i`（2 < k） | 1-based 常识站 |
| 2 | `w7acs_ne_prev` | 索引引理 `i ≠ prev i`（2 < k） | 同上 |
| 3 | `w7acs_adj_fin` | Fin 形邻接 ≤ cstab（w3cs_row_adj_cstab + w6bcs_row_fin 换行；w6c 内联 hadj 的公开化） | :2697-2706 的 `1 ≤ SUC (i MOD dim) ≤ dim` 站 |
| 4 | `w7acs_wedgeInFanGe_eq_prev` | **wedge 条款化约**：FAN + hk1 + hinj + hne 下 `wedgeInFanGe_p4 (l j, l (finNext j)) E = wedgeGe_p4 0 (l j) (l (finNext j)) (l (prev j))`（w6bcs_azimInFan_gen 的 wedge 孪生，EE ncard>1 + AZIM_CYCLE_EQ1） | :2628/:3159 `AZIM_CYCLE_EQ1` 站（无需 localFan） |
| 5 | **`w7acs_cross_dot_ge_of_limit`** | **PHASE 1（本波主件，全闭）**：由 `humem`（u n 处 CONDITION2 的 wedge 条款 + azim 条款）经 :4 化约 → `cross_dot_fully_surrounded_ge_fan`（Planarity）转 cross-dot ≥ 0（共线行经 `dot_self_cross` 塌为零）→ `w5cs_tendsto_cross_dot` + `ge_of_tendsto` 转移到 L：`∀ p r, 0 ≤ cross(L p × L (finNext p)) ⬝ L r`。**无需 hL**（逐点工作全在 u n） | HOL :2687-2830（`&0 ≤ (u cross v) dot w` 態々）+ :2999 `LIM_DROP_LBOUND` |
| 6 | `w7acs_pi_to_two_pi_neg_sin` | LA5 `PI_TO_TWO_PI_NEG_SIN` 孪生 | local_lemmas 辅助 |
| 7 | `w7acs_collinear3_zero_sub` | LA5 `collinear3_zero_sub` 孪生 | 同上 |
| 8 | `w7acs_azim_pi_wedge_ge_sin` | LA5 `AZIM_PI_WEDGE_GE_SIN` 孪生（**_p4 原生表述**） | local_lemmas:3695 |
| 9 | `w7acs_azim_pi_wedge_ge_cross_dot` | LA5 `AZIM_PI_WEDGE_GE_CROSS_DOT` 孪生（**_p4 原生表述**；JBDNJJB/azim_sub_self 从 Planarity 取） | local_lemmas:3702 / HOL :2900-2903 与 :3012-3029 的 `MRESAL AZIM_PI_WEDGE_GE_CROSS_DOT` 站 |
| 10 | `w7acs_wedge_pi_of_cross_dot` | **π 分支全闭**：端点 azim = π ⇒ wedge = cross-dot 半空间 ⇒ phase-1 供给成员 | HOL :3012-3029 |
| 11 | **`w7acs_wedge_of_limit`** | **S-L 波定理**：前提形 = `w5cs_false_of_limit_wall` 参数表逐字 + `hFAN` + `hazim` + `hstrict`（残差）；eq_prev 化约 + eq_or_lt 分派 + 两分支收口 ⇒ `∀ x ∈ F_SY L, V L ⊆ wedgeInFanGe x E` | HOL :2687-3174 的 (v) 条款 |
| 12 | `w7acs_CONDITION2_of_parts` | W7b 加分件：三条款（localFan/azim/wedge）→ `CONDITION2_SY_cs k L` 纯拼装 | convex_local_fan 展开即得 |

私有件：零。Kit-draft：无（所有件都过编译，无移出件）。

## 2. HOL WJSCPRO :2687-3174 步骤 ↔ Lean 件对照

| HOL 站 | 行 | Lean 件 / 路线 |
|---|---|---|
| u n 处 wedge 条款 + azim 条款（THY1/THY31 展开 convex_local_fan） | :2707-2756 | `humem n` 的 `.2`（`CONDITION2_SY_cs` → `convexLocalFan_p4` rcases）|
| DETERMINE_WEDGE_IN_FAN / LOFA_DETERMINE_AZIM_IN_FA @ u n | :2759-2762 | **绕过 LA5 本体**：`w7acs_wedgeInFanGe_eq_prev` + `w6bcs_azimInFan_gen`（FAN-only 路，ncard>1 经 setOfEdge={prev,next}+ncard_pair，与 w6b 同链）|
| row-injectivity @ u n（THYGIANG）| :2771-2830 | `w6bcs_hinj`（2 ≤ sandwich 路，全对）|
| **LIM_DROP_LBOUND（cross-dot ≥ 0 转移到 L）** | :2999-3004 | `w5cs_tendsto_cross_dot` + `ge_of_tendsto`（= phase 1 的收尾）|
| L 处 DETERMINE 两件 @ dart x' | :3005-3008 | 同 u n 路（hFAN + hinj/hne 供给）|
| 分派 `azim ≤ π` 为 = π / < π | :3009 | `eq_or_lt_of_le hpiP` |
| **= π 分支**：AZIM_PI 半空间 + THY31 | :3012-3029 | `w7acs_azim_pi_wedge_ge_cross_dot`（孪生）+ `w7acs_cross_dot_ge_of_limit` + `w7acs_wedge_pi_of_cross_dot`（全闭）|
| **< π 分支**：WEDGE_GE_EQ_AFF_GE + coplanar + fully_surrounded + aff-rep | :3031-3172 | **残差 `hstrict`**（见 §4；闭包内无 Conforming/Nkezbfc/LA5-WEDGE_EQ 链）|
| u n 侧 azim→cross-dot（HOL 的 Conforming 路线） | :2830-2998 | **未走 HOL 原路**：Planarity `cross_dot_fully_surrounded_ge_fan`（azim ∈ [0,π] ⇒ cross-dot ≥ 0）单步替代 HOL 的四分岔（HOL 该段为共享静态核；本波只需 ≤ 方向，一条 Planarity 已证件即够——**压缩点**）|

**极限转移消费的 W3/W5 承重件**：`w3cs_row_adj_cstab`（邻接）、`w5cs_tendsto_cross_dot`
（cross-dot 连续性，经 `w3cs_continuous_vecmatsV3`）、`w6bcs_row_fin / w6bcs_hinj /
w6bcs_hne / w6bcs_two_le_fin / w6bcs_azimInFan_gen / w6bcs_setOfEdge_eq /
w6bcs_ee_eq_setOfEdge / w6bcs_finNext_prev / w4cs_annulus_ne_zero`、
`NONPARALLEL_BALL_ANNULUS`、`cross_dot_fully_surrounded_ge_fan`、`AZIM_CYCLE_EQ1`、
`azim_nonneg`、`azim_lt_two_pi`、`collinear3_iff_smul`、`dot_self_cross`（Mathlib）。

## 3. import 判定（重要发现）

- **LA5 import 图层 PASS 但被实测否决**：BFS（`bfs_la5_import_check.txt`，全输出在档）
  证明 `import Kepler.Text.LocalAuto5` 无环（闭包 54 模块 ∩ 禁闭包 = ∅，
  ∩ ClosedSyKit-importers 闭包 = ∅）。但**实测**（探针轮 p0b–p0c 的 LA5-import 变体
  Work.lean，日志 = `p0c.log` 之后的 `work.log` 首轮）显示加该 import 后既有
  W6bKit/W6cKit 声明 **elaboration 漂移**：15 处 `synthesized type class instance is
  not definitionally equal (dartDecEq3 vs instDecidableEqProd)`（原 :2886-3268 区域）且
  `w6bcs_faceMap_iterate_rev` 公理面翻为含 sorryAx —— **同文件加 import 不是行为保持
  操作**，违反「不改任何既有声明一个字」。故改走 **w3 先例的孪生路线**（π 分支三件
  _p4 孪生，约 120 行），最终 kit **import 块逐字零改动**。

## 4. 残差（唯一）：`hstrict` 的精确陈述 + 失败路线

```lean
-- w7acs_wedge_of_limit 的显式前提（W7b 侧喂入点；statement 为逐 dart 的 strict 情形）：
(hstrict : ∀ i : Fin k, ∀ w ∈ V_SY_p4 (vecmatsV3_p4 L),
  azim 0 (vecmatsV3_p4 L i) (vecmatsV3_p4 L (finNext i))
      (vecmatsV3_p4 L (w6bcs_prev i)) < Real.pi →
  w ∈ wedgeGe_p4 0 (vecmatsV3_p4 L i) (vecmatsV3_p4 L (finNext i))
      (vecmatsV3_p4 L (w6bcs_prev i)))
```
- **失败路线（已探明，勿重试）**：(a) `Conforming.aff_3_rep_cross_dot` 在 ConformingAuto17、
  Nkezbfc 两件在 LocalAuto9——前者不在闭包且引入即撞 LA9 类巨人链；后者 = w3 判明不可
  import 的 sorry 巨人文件。(b) LA5 `WEDGE_GE_EQ_AFF_GE` 孪生链 = 主件 106 行 +
  `AZIM_EQ_0_GE_ALT2` 67 行（再依赖 `azim_eq_zero_iff_alt`）+ azim-affGe 单调件 ——
  传递闭包超单车道预算。(c) 纯 cross-dot 符号推 wedgeGe（两 dart 半空间交 ∩ 平面）：
  数学上即 HOL 的 sector/rep 论证本体，无捷径（W5b 已证 gt×ray 层不能由
  annulus+分离+邻接独立反驳，同族结论）。
- **W7b 可选替代喂法**：若未来波落地 `WEDGE_GE_EQ_AFF_GE` 孪生，可改喂 affGe 形前提
  `w ∈ affGe {0, L i} {L (finNext i), L (prev i)}`（W5b 的 `w5bcs_coeff_of_mem_affGt`
  系 API 已在闭包内可直接消费）。

## 5. W7b 接口：`hC2_W7` 精确拼装式（**已实编译验证**，`w7b.log` RC=0）

w6d 四件（已落库于工作树 W6dKit，签名实读）喂入位如下（`w7bprobe_hC2` 全文见
`W7bCheck.lean` 尾段）：

```lean
have hFAN  := w6ccs_FAN_of_limit      hsys hs hf humem huto hL        -- FAN 0 V E
have hazim := w6bcs_azimInFan_le_pi   hsys hs hf humem huto hL hFAN   -- ∀ x ∈ F_SY, azimInFan ≤ π
have hlf   := w6bcs_localFan_of_FAN   hsys hs hf humem huto hL hFAN   -- localFan_p4 V E (F_SY)
exact w7acs_CONDITION2_of_parts L hlf hazim
  (w7acs_wedge_of_limit hsys hs hf humem huto hL hFAN hazim (hstrict L))
```
随后逐 W3 DELIVERY §2.1：`closedSy_cs_of_limitTransfer hC2_W7` 即出清 `CLOSED_SY_cs`
（其前提已钉 `_hs _hf`，与上式对齐）。**未闭口 = `hstrict`**：出清 CLOSED_SY_cs 还差
strict 分支静态核一波（估 300-600 行，含 WEDGE_GE_EQ_AFF_GE 孪生或 Conforming 移植）。

## 6. 预算自报

工具调用 ≈ 33/120；墙钟 ≈ 2.1h/3h。编译 9 发（探针 p0×6 迭代 + work×2 迭代（含
LA5-import 否决轮）+ axwork 1 + merged 1 + w7b 2，串行 nice 19 script pty）。
主要损耗：`l : FinVec k 3` 参数型误传（5 轮返工，见 Evidence 陷阱 39）、LA5 import
否决返工（孪生改道 2 轮）、set_option/docstring 顺序 1 轮。
