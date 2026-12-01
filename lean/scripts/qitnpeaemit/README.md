# qitnpeaemit — QITNPEA HOL2 叶发射器 v2（工具件）

> 来源车道：`qitnpea-emitter-v2-w1`（2026-11-28，快照
> `~/c17_backup/lane_snapshots/qitnpea-emitter-v2-w1/`）。
> 本目录是**工具/规范件**，不在 `Kepler` 构建图内、不被任何 Lean 模块 import、
> 不产生 olean；六维 kit 的 canonical 是仓内模块
> `lean/Kepler/Text/TaylorSecond/QitnpeaKit6.lean`（发射器只读取、不复制）。
> 判词：**emitter v2 完成；case 13031 / N13 的同一 SAFE-CSE 重建首叶重发 0 error、
> `#print axioms` 标准三。restart gate = PASSED for ONE leaf；不宣称 case/bank/债闭合。**

## 1. 文件

| 文件 | 作用 |
|---|---|
| `expr.py` / `f200.py` | 表达式与精确有理数基础层；`jet6_v2.py` 的依赖 |
| `jet6_v2.py` | 六维 HOL2 jet 的**精确有理镜像**，语义按 `Kepler.Text.TaylorSecond.QitnpeaKit6`（`../../Kepler/Text/TaylorSecond/QitnpeaKit6.lean`；每个节点/通道 `roundOut`；atn 分支值；sqrt 精确 `isqrt`；inv 精确有理） |
| `emit_leaf_v2.py` | 叶发射器：`qB z` 字面量 + 逐节点逐通道 `floor_div_eq_of`/`ceil_div_eq_of` + `hw6` 分支界 + `hslack`（`leafJet_slackQ` + `exact_mod_cast`） |
| `soundness_check.py` | 发射结果 vs kit 语义的逐字面量自检（精确有理，无 float 依赖） |
| `gen_probe_hev_v2.py` | `hev` 探针（前 54 节点 v 通道，kit 字面量） |
| `gen_probe_slack_hw6_v2.py` | `slack6` / `hw6` 两个最小探针 |
| `data/first_pass_leaf.json` | SAFE-CSE **重建**首叶（case 13031 / N13；非原 309 认证成员） |
| `data/const_literals.json` / `data/d_ref.json` | 常数链字面量与 D 车道 kit 参考值 |
| `../../Kepler/Text/TaylorSecond/QitnpeaKit6.lean` | 六维 kit **canonical**（仓内 Lean 模块源；1,693 行 wide arctan 版，SHA256 `e0ef47d0…`；`emit_leaf_v2.py` 直接读取，本目录不再保留副本）。**ERRATA**：旧表述「canonical 在快照 `qitnpea-hol2-lean-leaf-w1/`」已过时——快照为 1,311 行旧版（SHA256 `aed63e5f…`），无 wide arctan |

## 2. 用法

```bash
cd lean/scripts/qitnpeaemit
python3 -I emit_leaf_v2.py --smoke      # 12 节点形状冒烟 → out/SmokeV2.lean
python3 -I emit_leaf_v2.py              # 416 节点整叶（单文件）→ out/QITNPEA13031_N13_V2.lean
python3 -I emit_leaf_v2.py --nparts 4 --part 1   # 分片（1..4）→ out/Q6N13V2_P<n>.lean
python3 -I gen_probe_hev_v2.py                  # → out/ProbeHevV2.lean
python3 -I gen_probe_slack_hw6_v2.py slack hw6  # → out/ProbeSlackV2.lean / ProbeHw6V2.lean
python3 -I soundness_check.py                   # 读 out/Q6N13V2_P1..P4 → out/soundness.json
```

`--out FILE`、`--limit N` 可用。输出目录 `out/` 自动创建，**不入库**。

## 3. 逐字节复验（2026-11-28，落库时实测）

在本目录按上节命令重跑，与车道快照逐字节相同：

| 产物 | SHA256 |
|---|---|
| `QITNPEA13031_N13_V2.lean`（416 节点整叶） | `7f00ef05baff0472840537102da98541274649bd98fc3f87f3b1c96cbc73ada9` |
| `Q6N13V2_P1.lean` / `P2` / `P3` / `P4.lean` | `40907f51…` / `23ebaaa6…` / `d23c0cb2…` / `a0817410…`（全 64 位见车道 `SHA256SUMS`） |
| `ProbeHevV2.lean` / `ProbeSlackV2.lean` / `ProbeHw6V2.lean` | `0bca142c…` / `0d5a7654…` / `df704cdf…` |
| `soundness.json` | 与车道 `out/soundness.json` **逐字节相同** |
| `SmokeV2.lean` | `0e5614c8…`（注意：车道快照内的 `lean/SmokeV2.lean` 是中间版本 `87fae13f…`，不是本发射器产物；以本目录重生成者为准） |

`soundness_check.py` 摘要：11,648 条通道字面量 + 44 条 unary box 值 + 2,905 条 VB/PB
字面量 **0 mismatch**；`v54` 与 D 的 `litKit` 逐位相同；sqrt 盒最小余量
+1.73e-12 / +2.01e-13；slack = **+2.0295168891597635e-3**（比 v1 发射值与 D kit
参考均低 2.28e-8，方向安全）。

## 4. 叶发射规范（新叶/量产共用）

1. 所有节点、所有通道的区间端点一律 `qB z` 形状（`z / 2^256` = kit `roundOut` 值）。
2. 每个节点逐通道发字面量引理：`floor_div_eq_of` / `ceil_div_eq_of` + `norm_num`
   （**禁止对 `Rat.floor`/`Rat.mul` 用 `rfl`**）。
3. `hComp6` 的盒包含由子节点字面量引理给出，不 `rfl`。
4. `hw6` 用分支界（`neg_le_neg` / `sub_le_sub_right`），不用 `max` 等式 + `linarith`。
5. 一元盒：sqrt 用取整输入的**精确整数 isqrt**；atn 用 kit 的
   `atnValueLo`/`atnValueHi` 分支 + 紧参数（平凡 `r2/R2/R` 会把 slack 打成负）；
   inv 用精确有理符号。
6. ℝ 侧条件一律先 ℚ 事实再 `exact_mod_cast`；2^-256 尺度上 ℝ `norm_num` 不可靠。
7. 分模块：经验上 **≤ ~110 节点/模块**（416 节点单文件实测 19.5 GB 后被 kill；
   104 节点/模块峰值 8.3–9.6 GB）。整叶 416 节点 = 30,171 lemma / 932 def /
   10.94 MB 源 / 4 模块合计 444 s。

## 5. 负结果 / ERRATA（不要重试）

- **atn 平凡 sound 参数**（`r2=0, R2=R=1`）可证但使 slack 变为 **−5.42e-3**；必须紧参数。
- `Fraction` 打印必须用 `numerator/denominator` 成对；用 `numerator` + 原分母会
  因约分把 sqrt 盒 hi 缩小 10×。
- `(((a:ℚ)/b) : ℝ)` 会把强制转换推进除法内部；需 `((…:ℚ):ℝ)`。
- float `sqrt_outer` 在 2^-256 加宽后不再 outer；用精确 isqrt。
- `data/first_pass_leaf.json` 只是 SAFE-CSE 重建首叶；原 azure 运行未持久化每叶盒，
  309 case 的成员关系未定。全 case 覆盖需另立重建/导出章程。

## 6. 合规

本目录只含 Python 工具、JSON 数据与 kit 副本；无 `axiom`/`sorry`/`admit`/
`native_decide`，不改任何 Lean 陈述/定义，不触碰 585 信任基座与根面 589。
