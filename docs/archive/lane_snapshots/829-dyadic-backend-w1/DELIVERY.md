# DELIVERY — lane `829-dyadic-backend-w1` (2026-12-04)

## 任务与结论（TL;DR）

固定 2⁻²⁵⁶ 网格 / 同一舍入点 / 同一 Phase-2 共享原子环境 DAG / 同一
f2F·盒·树·atan·guard 语义，把 829 M4b 真实闭叶（sub 0，f2-叶 0）的
原子求值标量表示从 QR（偏移分母对，精确通分 + 大除数 `Int.ediv` 外舍）
替换为 **Dyadic**（`m·2^e`：对齐移位加、精确积、定向移位圆整），
隔离表示替换对 Phase-2 45.15 s 真实叶的成本收益。

- **等价性**：`checkLeafF = checkLeafS` **无条件字面等**（经
  `checkLeafS_eq → checkLeafA_eq → checkLeafH_eq → checkLeaf` 链回基线）；
  返回证书逐字相同，**ub 漂移 ≡ 0**；`leaf0F_sound` 陈述与 `leaf0_sound`
  逐字相同。
- **后端**：`Dyad.lean` 最小 Dyadic（mantissa Int + exponent Int、
  toQ/toReal、add/sub/neg/mul、指数对齐、shiftUp/shiftDown、normalize、
  leB/ltB/min/max、gridFloor/gridCeil 定向圆整），全套 toQ soundness，
  全标准三零 sorryAx。表示参考 LeanCert `LeanCert/Core/Dyadic.lean`
  （pin v4.32.2.1，Apache 2.0；仅借鉴，无依赖、无 native 路径，
  kernel-only 成本全部本车道实测）。
- **适配**：`dPow2Q` 守卫（d+1 为 2 的幂）每次调用重查；证书数据
  （盒角 2^49、括号 2^190..2^256、整数系数、中心/半宽 2^99）全部精确
  走 Dyadic 快速路径，仅 c1/π/atan 十分位常量回落基线 op；
  `qaddF/qsubF/qmulF/qinterF` 全部**无条件字面等**于基线 op。
- **性能（3 轮交错，轮内方差 <4%）**：Phase 2 `Leaf0S` 39/39/40 s、
  9 GB → Dyadic `Leaf0F` 27/27/26 s、7 GB——**≈1.47× 墙钟、RSS −22%**
  （对编排者 45.15 s 锚 ≈1.70×）；环境级阶段探针 24.95→16.40 s（1.52×）。
  设计迭代：log2 守卫版（Design A）实测 4.8× 负优化（`Nat.log2` 内核
  未有效加速）；DY 包装版（Design B）0.91×；生尾数版（Design E-B，交付）
  1.47×——**内核 decide 的成本单位是 whnf 归约步数而非 GMP 运算**。
- **负控**：缩 bracket / 丢 guard / 错节点 / 错系数 / 内舍 / 错指数
  六件全部拒绝或钉死（`NegCtlF.lean`）。

## 交付物

`patch.diff`（含 DAG 基线 30 件 + 本车道 6 件，全部位于
`lean/Kepler/Text/TaylorSecond/Hess829/`，**纯新增、零既有文件改动**——
对任意 HEAD 适用；`git apply --check` 已在交付时 HEAD `6ecf7c851b`
（任务书基线 `8e34ce51c` 之后）验证通过）；
`incremental.diff` = 仅本车道 6 件（相对 DAG 快照）。

| 文件 | 内容 |
|---|---|
| `Dyad.lean` | DY 后端：结构 + 精确环运算 + 移位 + normalize + 比较 + 网格定向圆整 + toQ/toReal + 全套 soundness（8 条 `#print axioms` 标准三） |
| `DAdapt.lean` | `dAlignQ` 对齐守卫 + `qalign`/`qconstF` 常量精确预对齐 + `qadd_congr`/`qmul_congr` 值同余 + `qaddF`/`qsubF`/`qmulF`/`qinterF`（生尾数 Dyadic 快速路径）+ 4 条无条件字面等式 |
| `PevF.lean` | `qpowIF`…`pevT1SF` Dyadic 扫描栈 + 逐层字面等式（`pevT1SF_eq` 链回 `pevT1S`，`pevT1SF_eq_pevT1` 链回基线） |
| `CheckF.lean` | `atomEnvOfSF` + `checkLeafF` + `checkLeafF_eq` + `checkLeafF_sound`（陈述零改动） |
| `Leaf0F.lean` | `leaf_checkF`（内核 decide）+ `leaf_checkF_eq`（ub 漂移 ≡ 0）+ `leaf0F_sound` |
| `NegCtlF.lean` | 六件负控：sqrt/guard/wrongnode/coeff/inward/exp |

`probes/` = ProbeShift（内核加速 + 引理名）、ProbeMax（名字）、
ProbeEnvS/F（环境级阶段 A/B）。`scripts/` = 镜像 Python（与基线车道
逐字相同）+ compile/guard/queue/计时/patch 脚本。`logs/` = 全部编译与
探针日志。`out/mirror_scan.json` = 镜像复跑（124/124，ub 逐字一致）。

## 复现

```
cd /tmp/829-dyadic-backend-w1
bash compile.sh Kepler.Text.TaylorSecond.Hess829.<Mod>   # 岛协议单文件
bash run_ab_timing.sh                                    # Leaf0S vs Leaf0F 交错计时
python3 scripts/export_leaf.py scan                      # 镜像 124 叶复核
bash gen_patch.sh                                        # 重新生成 patch.diff / incremental.diff
```

池：DAG 车道池的 `cp -Rc` CoW 克隆（14,024 oleans，0 symlink 实测）。
