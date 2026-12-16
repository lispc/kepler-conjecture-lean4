# DELIVERY — rulep-opt-w1

> 2026-11-15。基线 HEAD `5ecc24ec`（含 Rule P 落库 `058b2c12`）；
> 工作区 `/tmp/rulep-opt-w1`；快照 `~/c17_backup/lane_snapshots/rulep-opt-w1/`。
> **未 commit / 未 push；主仓 tracked 文件零改动。**

## 0. 给编排者的一句话

**优化成立且远超目标**：Rule P 点求值路径三杠杆（`twoPi4D` 精确 π/2、per-node 自适应
rung、π/4 近 1 归约）把单叶内核从 **297–550 s / 21–28 GB** 拉到
**26.3–26.9 s / 10.2–10.3 GB（11.3×–20.6×，RSS 2.0–2.7×）**；
4 叶 RC=0、0 error、`check` axioms `[propext, Quot.sound]`、`pos` axioms **标准三**。
优化后单叶成本 = 主 box 求值成本（点路径已压到噪声），1,400 叶外推
**≈15 CPU·h（原 135–240）**，且 **10.3 GB 合规 20 GB 护栏**。

## 1. 交付物

```
patch.diff         CertTM(+427/−5) + tmexact(+135/−2) + emit_tm_params(+5/−2)
                   `git apply --check` PASS（头 a/lean… b/lean…）
BENCH.md           Phase 0 profile / 优化 / 4 叶内核 wall+RSS+axioms / 25 叶抽样 / 1,400 外推
Evidence.md        全部实测数字 + 日志索引 + 抽样表 + 纪律核对
STATUS.md          相 0–3 状态
b/                 工单输入（CertTM.lean / tmexact.py / emit_tm_params.py 原件、
                   基线叶 4471/4495、guardrule 内核日志与生成日志）
leaves/            4 个优化后叶模块 + params + C 规则测量叶（K0 用）
scripts/           profile_point.py / profile_arctan.py / scan_final.py / scan_margins.py /
                   test_opt.py / tmexact_p.py（原型）/ mkisland.sh / leanpath.txt
logs/              CertTM 直编 11 轮 / K0–K8 内核检查 / 生成 4 轮 / profile / 25 叶抽样
```

## 2. 改动面（严格 Rule P 点路径）

`lean/Kepler/Interval/CertTM.lean`（+427/−5）：
- **新增 22 个声明**（详见 BENCH §2）：`twoPi4D(_mem)`、`withinRung`/`rungOf`/`clampR`、
  `arctanIBaseP`、`arctanIPosAuxP`、`arctanIPosP`、`arctanINegP`（+各自 `_sound`）、
  `oneD`、`arctan_eq_pi4_add`、`arctanINearP`、`arctanINearNegP`（+`_sound`）、
  `arctanIP(_sound)`、`transOnP(_sound)`。
- **仅 5 行删除**：`evalPointTM` 的 `trans` 分支 `transOn → transOnP`、
  `evalPointTM_mem` 对应一步 `IExpr.transOn_sound → transOnP_sound`，以及该段
  3 行 docstring 描述（全部是 `058b2c12` 的 Rule P 自有代码/注释）。
- **旧路径零改动**：`transOn`/`transSem`/`arctanI*`/`halfPiI`/`pi4D`、
  `TMParams`/`evalTMHullD2C`/`checkPosTMHullC`、旧叶证书——`git diff` 中无一行删除。

`pipeline/interval/tmexact.py`（+135/−2）：镜像全套点路径（`TWO_PI4D`/`RUNG_TABLE`/
`rungOf`/`arctanIP*`/`transOnP`），并把 `evalPointFill` 与**位置式 replay oracle**
`_evalPointCq` 的 `trans` 改走 `transOnP`（oracle 与内核消费语义一致；
这是本单修掉的一个保真缺口：初版只改 fill 未改 oracle）。

`pipeline/interval/emit_tm_params.py`（+5/−2）：`--rung` 帮助文字改为「cap + 自适应
rung」，无行为改动。

## 3. 验收（内核，island + 单 lean 锁）

| 叶 | baseline wall / RSS | 优化 wall / RSS | 加速 | axioms |
|---|---|---|---|---|
| 4471 | ≈297 s / ≈21 GB | 26.27 s / 10.24 GB | 11.3× | check `[propext, Quot.sound]`，pos 标准三 |
| 4495 | 540.29 s / 23.99 GB | 26.73 s / 10.31 GB | 20.2× | 同上 |
| 5087 | 535.39 s / 27.75 GB | 26.93 s / 10.32 GB | 19.9× | 同上 |
| 5348 | 549.74 s / 28.19 GB | 26.63 s / 10.30 GB | 20.6× | 同上 |

全部 RC=0、**0 error、0 sorryAx**；`CertTM.lean` 直编 RC=0（12.38 s / 6.44 GB，
warning 7 条均为既有行）。25 叶抽样（stride 58）：25/25 通过、rung 全 {32}、
余量相对 P@8192 参考 **+3.15e-4…+9.44e-4**。

## 4. 关键设计决定与依据

1. **π/2 用 `twoPi4D`（2·pi4D）**：实测 `halfPiI` 本身只占单节点 0.3%（0.0019 s/4.17 s），
   但它是低 rung 的精度瓶颈（halfPiI(512) ⇒ 包络 3.9e-3）。换 `twoPi4D` 后
   N=128 的包络宽 1.3e-18 ⇒ **低 rung 才安全且余量反而变大**（4 叶 lb 全部 +1.5e-3 左右）。
2. **自适应 rung 用「已证区间」而非「未证启发式」**：`rungOf` 的输入就是内核刚算出的
   参数区间；任意 N 都 sound（`arctanPoint_sound` 对 N 全称），表只影响紧致度；
   每行交错余项 ≤1e-13。表与证书格式无关（无新字段）。
3. **π/4 近 1 归约是必需的第三个杠杆**：叶 5348 的点参数 0.998925/1.001076 落在
   1/128 邻域内，只做 π/2+rung 时 rung 回落到 4096（K3 = 281.94 s，仅 1.95×）；
   `arctan y = π/4 + arctan((y-1)/(y+1))`（`Real.arctan_add` x=1）把开方数压到
   ≤1/3 ⇒ N=32（K4 = 26.63 s）。25 叶抽样显示全族都被这一条覆盖（rung 全 {32}）。
4. **跨 ±1/±2 的宽区间**保留旧 `arctanI J R out` 兜底（sound；点区间宽 ~2⁻⁸⁰，不可达）。
5. **不动主 box**：优化后 26–27 s 即主路径下限（同 box 旧 C checker 27.47 s），
   已无点路径可省。

## 5. 编排者下一步（建议）

1. `git apply --check patch.diff` → apply → 直编 CertTM（RC=0 应复现 12 s 级）→ island。
2. 用 `emit_tm_params.py --rule P --rung 4096` 重生成 1–2 个**已落库外**的旧 Rule P 叶
   （若有）确认新点 certs 与旧点 certs 不兼容属预期（旧点 certs 会 sqrtI 失败 = 安全 false）。
3. 1,400 全量：先 `--rule P --rung 4096` 全量预扫（≈1.6 CPU·h，确认 1400/1400 复刻 PASS），
   再进内核批（串行 ≈10.3 CPU·h；**10.3 GB/叶，合规护栏**，仍建议严格单 lean）。
4. 若仍要压：唯一剩余大头是主 box `M.trans`（N=2048、240-bit 参数，2 个叶 ~1.4 s
   Python/个）——属主路径，需另立工单（本单禁改）。
