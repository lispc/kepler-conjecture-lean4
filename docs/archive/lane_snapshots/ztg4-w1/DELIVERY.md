# DELIVERY — lane ztg4-w1（ztg4_ALT 四步实装，备料式零新 sorry）

HEAD 基准：`3461f153`（bodyclosed-w2b）。工作副本 `/tmp/ztg4w1/Work.lean`。
目标：`Kepler.Text.ztg4_ALT`（原 PA25:9995，体 `sorry`）——**已完整消费 sorry**，
`#print axioms` = 标准三（`[propext, choice, Quot.sound]`），零 sorryAx。

## 0. 一句话结论

`ztg4_ALT` 四步战术已按"期望战术"全部实装并整文件编译通过（EV32，RC=0，
0 error）；Part A 唯一 sorried 件 `gamma4fgcy_sym23P25` 已按
`gamma4fgcy_sym26` 模板闭证。全文件 sorry 体 57 → 55（本车道恰好净 -2）。
`real_model_ztg4`（下游）同样标准三。

## 1. 交付物

| 文件 | 说明 |
| --- | --- |
| `kit-ztg4-w1.diff` | git 仓相对双头 diff（`a/lean/Kepler/Text/PackingAuto25.lean`），主仓 `git apply --check` PASS、`--stat` = 1 file changed, 886 insertions(+), 34 deletions(-)，只触 PA25 |
| `DELIVERY.md` | 本文件 |
| `Evidence.md` | 探针/编译日志摘要 + 构造要点 + API 陷阱 |
| `full.log` / `full2.log` / `probe12.log` / `probe13.log` | 整文件两轮 + 探针末两轮 pty 日志（读时 `tr -d '\r'`） |

## 2. 四步状态（全部已证，零新 sorry）

| 步 | 内容 | 交付件 | 状态 |
| --- | --- | --- | --- |
| step 1 | WLOG 骨架（sym23/sym26 归序） | `ztg4w1_wlog4`（抽象 Klein 四元群八叶 min-WLOG，:10171）+ `ztg4w1_step1`（具体归约引理，:10278，输出 `gamma4fgcyP25` 形） | ✅ 已证 |
| step 2 | y2 定界 | `ztg4w1_y2bound`（:10327，`bank_MKFKQWU` 实例化 + rad2 对偶否证 ⟹ y2 < 2hminus） | ✅ 已证 |
| step 3 | 超临界排除（y3/y5/y6 ≤ 2hplus） | **不单独需要**（路线注记）：统一 finish 只用 `t = wtcount6Y ≤ w'`（超临界使 wtcount 只减不增）与 `γ ≥ 0`（由 `ztg4w1_gamma_pos`，只需某 y_k ≥ 2hminus），无需 2hplus 上界 | ✅（被吸收） |
| step 4 | GLFVCVK4 quarter 支 + ZTGIJCF4 ×16 二分收口 | `ztg4w1_quarter_norm2hh`（:10030，norm2hh < (hplus−hminus)² 纯实数链）+ `ztg4w1_gamma_pos`（:10123，γ>0 燃料）+ `ztg4w1_finish`（:10149，gamma_wt + bumpA 桥 + `ineq_approxA_ztg4P25` 统一收口）+ `ztg4w1_main`（:10357，16 叶逐叶实例化同键 shard，y4 三支专用 shard 按路线注记不消费） | ✅ 已证 |

Part A 收口：`gamma4fgcy_sym23P25`（:9771，原 Part A 唯一 sorried 件）按
`gamma4fgcy_sym26`（现 :10974 区段，真证）模板重排闭证——volY 经
`deltaX_sym23P25`、solY 四项 12 个 dihY 子项经 `dihY_sym23P25` 逐项回写
（配对表见证内注）、vol4f 六边项四项回写两项同型、末 `ring`。
辅助件：`ztg4w1_bumpA_nonneg`（:10092，乘积形 bumpA 非负强化桥，替代
`beta_bumpA_lb0P25` 的析取形以覆盖超临界叶）、`ztg4w1_ind_le`（:10346）、
def `ztg4w1_P`（WLOG 谓词盒式包装）、`ztg4w1_gamma_sym26P25`（:10225，
**前置副本**——PA25 `gamma4fgcy_sym26` 现位于 `ztg4_ALT` 之后（本副本
:10974；工单注记的 :9650 为旧版面），Lean 不可前向引用；后续车道可把
`ztg4w1_step1` 的 hP26 改重指向原件后删除副本）。

新件行号（Work.lean / diff 后）：Part B3.5 块 :10009–:10844；
`ztg4_ALT` 装配体 :10847–:10887；`real_model_ztg4` 随后原样（陈述冻结，
消费 ztg4_ALT 通路不变，标准三验证通过）。

## 3. Shard 状态表（19 张消费切片 + 4 张同族，逐支）

| # | 证书（bank_*） | 消费位 | 状态 |
| --- | --- | --- | --- |
| 1 | `bank_GLFVCVK4` | `ztg4w1_gamma_pos`（γ>0 支；rad2 支 rfl 否证、norm2hh 支经 quarter_norm2hh 反驳） | ✅ 已证+已消费 |
| 2 | `bank_MKFKQWU` | `ztg4w1_y2bound`（step 2） | ✅ 已证+已消费 |
| 3 | `bank_ZTGIJCF4_1_1_1_1` | `ztg4w1_main` 叶 (1,1,1,1)，w'=5, m=0 | ✅ 已证+已消费 |
| 4 | `bank_ZTGIJCF4_1_1_1_0` | 叶 (1,1,1,0)，w'=4 | ✅ 已证+已消费 |
| 5 | `bank_ZTGIJCF4_1_1_0_1` | 叶 (1,1,0,1)，w'=4 | ✅ 已证+已消费 |
| 6 | `bank_ZTGIJCF4_1_1_0_0` | 叶 (1,1,0,0)，w'=3 | ✅ 已证+已消费 |
| 7 | `bank_ZTGIJCF4_1_0_1_1` | 叶 (1,0,1,1)，w'=4 | ✅ 已证+已消费 |
| 8 | `bank_ZTGIJCF4_1_0_1_0` | 叶 (1,0,1,0)，w'=3 | ✅ 已证+已消费 |
| 9 | `bank_ZTGIJCF4_1_0_0_1` | 叶 (1,0,0,1)，w'=3 | ✅ 已证+已消费 |
| 10 | `bank_ZTGIJCF4_1_0_0_0` | 叶 (1,0,0,0)，w'=2 | ✅ 已证+已消费 |
| 11 | `bank_ZTGIJCF4_0_1_1_1` | 叶 (0,1,1,1)，w'=4 | ✅ 已证+已消费 |
| 12 | `bank_ZTGIJCF4_0_1_1_0` | 叶 (0,1,1,0)，w'=3 | ✅ 已证+已消费 |
| 13 | `bank_ZTGIJCF4_0_1_0_1` | 叶 (0,1,0,1)，w'=3 | ✅ 已证+已消费 |
| 14 | `bank_ZTGIJCF4_0_1_0_0` | 叶 (0,1,0,0)，**w'=2, m=1 唯一支**（`ztg4_shard_finish_m1` 同型，lb ≤ bumpA 无条件桥） | ✅ 已证+已消费 |
| 15 | `bank_ZTGIJCF4_0_0_1_1` | 叶 (0,0,1,1)，w'=3 | ✅ 已证+已消费 |
| 16 | `bank_ZTGIJCF4_0_0_1_0` | 叶 (0,0,1,0)，w'=2 | ✅ 已证+已消费 |
| 17 | `bank_ZTGIJCF4_0_0_0_1` | 叶 (0,0,0,1)，w'=2 | ✅ 已证+已消费 |
| 18 | `bank_ZTGIJCF4_0_0_0_0` | 叶 (0,0,0,0)，w'=1（`ztg4_shard_finish_m0` 同型；t=w'=1 反射 hgw，γ 无需 ≥ 0） | ✅ 已证+已消费 |
| 19 | `bank_MKFKQWUhalfwt` | —（**未消费**） | 在库已证；本装配不需要（step 2 用 MKFKQWU 一发即覆盖 y2 ∈ [2hmin,√8] 全带） |
| 附1 | `bank_GLFVCVK4y4subcrit` | —（未消费） | 在库已证；y4 < 2hminus 由 i4=0 shard 直吃 |
| 附2 | `bank_GLFVCVK4y4supercrit` | —（未消费） | 在库已证；y4 超临界由 i4=1 shard + gamma_wt（t=w'−1 ≤ w'）直吃 |
| 附3 | `bank_GLFVCVK4y4crit` | —（未消费） | 在库已证；其盒前提含 y2 临界（2hmin ≤ y2），与 step 2 的 y2 < 2hminus 不相容，**在本走廊不可用**（HOL ztg4_hyp 19 切片亦不含它） |
| 附4 | `bank_GLFVCVK4a8328676778` | —（未消费） | 在库已证；非 HOL ztg4_hyp 成员 |

结论：19 张工单证书 **18 张已消费、1 张（halfwt）保守超配未用**；零缺口、
零未证支。消费全走 `proj_bank_*`（PA21:3702–3905），`hnl` 为假设非公理。

## 4. `#print axioms` 原文（整文件第二轮，Full2.lean = 交付 Work.lean + 12 行 print）

```
'Kepler.Text.ztg4_ALT' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.real_model_ztg4' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.gamma4fgcy_sym23P25' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.ztg4w1_quarter_norm2hh' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.ztg4w1_bumpA_nonneg' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.ztg4w1_gamma_pos' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.ztg4w1_finish' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.ztg4w1_wlog4' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.ztg4w1_gamma_sym26P25' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.ztg4w1_step1' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.ztg4w1_y2bound' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.ztg4w1_main' depends on axioms: [propext, choice, Quot.sound]
```
（`choice` 即 `Classical.choice`；三件 = 标准三。`hnl` 是假设不是公理，
bank 投影 `proj_bank_*` 吃它，PA21 侧全为 `h.2.2.2…` 具名投影。）

## 5. 整文件编译与 sorry 账

| 项 | 值 |
| --- | --- |
| 整文件 standalone 编译（EV32） | `LEAN_PATH=$LP nice -n 19 script -q full.log lean Work.lean` → **RC=0，0 error**（仅 linter 警告 + 预存 sorry 警告，末尾 `HL_IMP_BARV` :12560 为本车道外预存件） |
| 第二轮（+12 行 `#print axioms`） | `full2.log` → **RC=0，0 error** |
| sorry 体数（`^\s*sorry\s*$`） | HEAD 57 → 交付 **55**（净 −2：`ztg4_ALT` 体、`gamma4fgcy_sym23P25` 体） |
| 文件行数 | 11714 → 12566（+852：新件 836 + 装配体替换） |
| diff | 886 insertions(+), 34 deletions(-)，单文件 |
| 陈述冻结核对 | `ztg4_ALT` / `gamma4fgcy_sym23P25` / `real_model_ztg4` 语句逐字未动（`real_model_ztg4` 仍在 `ztg4_ALT` 之后；其 `#print axioms` 标准三 = 消费通路健康） |
| import | 零新增 |

## 6. ztg4_ALT 是否消费

**是**。体已从 `sorry` 换为装配（:10858 起）：18 张 `proj_bank_*` 具名投影 +
`exact ztg4w1_step1 (ztg4w1_main …) y1..y6 <盒12> hrad`；四步注记注释由实装
注记替换（原文工单内容归档于本文件 §2 与 Evidence.md）。下游
`real_model_ztg4` 无需任何改动即标准三。

## 7. 缺口清单与估算

- **功能性缺口：无。** 装配闭环，下一车道无胶合债。
- 债务卫生（可选，非必需）：
  1. `ztg4w1_gamma_sym26P25` 与 PA25:10974（交付副本行号）`gamma4fgcy_sym26` 语句相同——
     后续车道可把 `ztg4w1_step1.hP26` 改重指向原件并删副本（-42 行）；
     若上游把 `gamma4fgcy_sym26` 移到 `ztg4_ALT` 之前则自动解除。
  2. `ztg4_shard_finish_m1/m0`（PA25 既有真证件）在本装配中不再被引用
     （被更一般的 `ztg4w1_finish`+`ztg4w1_main` 叶覆盖）；保留不动（陈述
     冻结原则，且作为两代表收口的文档锚有引文价值）。若后续想删，需另
     立案核无引用。
  3. 工单注记中 "gamma4fgcy_sym26（:9650）" 行号已漂移（现 :10974），
     属文档陈旧，不影响证明。

## 8. 预算

- 探针/编译调用：约 40 次（≤120 上限）；探针串行、`nice -n 19`、`script`
  pty 日志、单进程；未触 olean 空窗（无重试）。
- 墙钟：约 1.5 h（≤2.5 h 上限）。
- 主仓 tracked 零改动（`git apply --check` 仅验证；工作副本与交付均在
  /tmp 与 $S）。
