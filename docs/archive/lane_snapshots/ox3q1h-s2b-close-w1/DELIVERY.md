# DELIVERY — S2b Batch1 收口：4 个 16-角点量产文件全绿（2026-11-18，ox3q1h-s2b-close-w1）

## 一、交付物（全部绿灯，编排者可直接交闸）

`lean/Kepler/Text/Ox3q1hS2bBox5Corners[A-D].lean`（4 个新文件，10.2k–11.0k 行/个，
410/426/426/410 定理）——岛协议 `lake env lean <file>`：

| 文件 | RC | error | axiom 打印 | 恰标准三 | sorryAx |
|---|---|---|---|---|---|
| A | 0 | 0 | 32 | 32/32 | 0 |
| B | 0 | 0 | 32 | 32/32 | 0 |
| C | 0 | 0 | 32 | 32/32 | 0 |
| D | 0 | 0 | 32 | 32/32 | 0 |

（实测 `logs/full_[ABCD]_r1.log` + `.rc`，本车道亲跑；每文件 16 角点 × {g4_bounds,
corner} = 32 条 chain 逐条 `#print axioms` = `[propext, Classical.choice,
Quot.sound]`，零 sorryAx；文件尾自带 audit 打印。）`rg 'sorry|native_decide|^axiom'`
仅头注 2 行命中，正文 0。mm 链 5 定理（sol0/tau0/mm1/mm2/AB_tight）另由
`logs/probe_mm_c41m09_r3.log` 逐条打印确认恰标准三。

编译用时（背景串行，单 lean 护栏）：A 108s / B 101s / C 104s / D 91s。

## 二、前代修错图的勘误（3 处机器证据修正，fresh 棒按此核对）

1. **mm 链**：前代"改 nlinarith 证书式"已被它自己部分写进 emitter 但从未重发射，
   且 mm2 除数仍用 htpos（应为 6*tau0）、AB 仍为 `constructor`+4-bullet 坏结构、
   mm1/mm2 的 `rw [div_le_iff₀/le_div_iff₀]` 方向写反。本棒最终弃裸 nlinarith，
   改**确定性证明**：`mul_nonneg` 乘积 have + `norm_num` 数值桥 + 末端纯
   `linarith`；端点字面量**前馈重算**（SLO_s→T_HI→M1_LO→A_LOT→B_LOT 全链由已发射
   字面量逐级 floor/ceil，数值桥按构造精确，emitter 内 assert 把关）。
2. **AB 结构 bug（前代未定位）**：`constructor` 只劈一层 → 4 bullet 只有 2 目标；
   bullet2 的 `rw [div_le_iff₀ hpi]` 会把目标里**所有** `? ≤ ?/pi` 模式（含 B 项）
   一起重写（A5 log:220 `case right` + :221 `No goals` 的真实成因）。修 =
   `refine ⟨?_,?_,?_,?_⟩` + 显式 norm_num 数值桥（hkeyA1/A2/B1/B2）。
3. **角点 5755/5759"mm 链绿后自解"——错误判断**：真因是 B1 sgn≤0 分支的
   arctan 自变量 x=0.6868 超出 32 项级数证书能力（尾部 x^65/65≈3.8e-13 > 1e-14 窗），
   `by norm_num` 正确拒绝**假证书**（5755:7/5755:35 = h1/h3 槽，非 linarith 级联）。
   emitter 的 B1 else 分支缺 pi/4-shift 路径（sgn>0 与 B3 分支都有）。
   全 64 角点普查（`scripts/census_s2b.py`）：B1-else 恰 3 处需 shift，其余路径
   数值全部健全。修 = else 分支补同款 `cvp_atan_shift` 路径（阈值 0.5，精确分数
   断言 hserp/hpb/hpc 四条胶水不等式）。

## 三、新发现（数值，影响后续批）

**cert_g4 用 landed 松 A/B 常数使最紧角点差 4.1e-10**：C41M02/C41M04
（y1=y4=2.52 + 恰一高槽，即前代数值预检预言的最紧点，真 margin
0.0028895843 = 预检值）的证书链下界 0.0028895342 < b2B41 0.0028895346，
缺口 4.1e-10——landed C.A_LO..C.B_HI 区间算术比紧 A/B 字面量松 ~2.5e-7。
修 = g4 括号改由**紧 A/B 字面量**（A_LOT/A_HIT/B_LOT/B_HIT，即 Lean 侧实际
实例化的对象）计算，顺带消掉 landed↔tight 桥接。修后全部 64 角点 margin
slack ≥ 1e-9（emitter 内逐角点精确断言；实测最紧 C41M02 = +2.03e-8）。
**下一棒注意**：若未来批收得更紧的 b2B41 或更宽 box，先跑 census + margin
tripwire（都在 emitter 内，fail loud）。

## 四、工件清单（快照全同步）

- `patch_s2b_box5corners[A-D].diff`（4 patch，new-file diff，双侧 `a/lean… b/lean…`；
  scratch 镜像 `git apply --check` PASS + 应用后与车道成品逐字节 cmp 一致）
- `lean/Kepler/Text/Ox3q1hS2bBox5Corners[A-D].lean`（4 全绿成品）
- `lean/Kepler/Text/ProbeCloseMmC41M09.lean`（探针：header+mm 链+C41M09 全套+audit）
- `scripts/emit_s2b_box5.py`（**本棒修订版发射器**：mm 链确定性证明 + B1-else
  shift + 紧 g4 括号 + 全链数值断言；W 已指向本车道 /tmp）、`census_s2b.py`
  （64 角点路径普查）、`mk_probe.sh`、`compile_seq.sh`（PPID 孤儿自检）、
  `make_patches.sh`、g4cert/g4core（原样）
- `logs/`：probe_mm_c41m09_r1/r2/r3.log、full_[ABCD]_r1.log + .rc、compile_seq.log
- `b/START.md`（开场理解 + 首轮计划）

## 五、轮次账

R1 交接包消化 + A5 log 逐错定位（13 错 = mm1×4 + mm2×3 + AB×2 + 角点×4；
发现角点错非级联而是假证书）→ R2 emitter 三处修订 + 重发射 A（cert_shift
自断言抓出 lo2/hi2 符号 bug，即修）→ R3 探针 r1：mm1/sol0/tau0/角点 shift 全绿、
mm2 一错（h2hi 缺 sqrt_sq 重写）→ R4 探针 r2：**RC=0，9 chain 恰标准三** →
R5 四文件全重发射 + 背景串行编译：A 两角点 linarith 失败（margin 差 4.1e-10，
松 A/B 常数根因）→ R6 g4 括号改紧 A/B + margin tripwire，四文件重发射，
探针 r3 复绿 → R7 四文件全绿 + audit + patch 验证（本文件）。

## 六、交接点（下一棒）

1. 编排者 apply 4 patch → 跑闸（§5 流程）→ `#print axioms` 亲验。
2. 64 角点 bank 落库后：c46 同构（B5HI(1) 边界角点，emit 参数化已就绪）；
   6250 网格点批量化路线（单调性归约或逐点，编排者裁决）。
3. SF_DRAFT（hslp 槽加 box5 限）仍在等用户裁决，未动。
