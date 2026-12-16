# DELIVERY — `mnt11-rolling` M4（3 条 probe-closed 试点）

- 基线 `b07a1722`；主仓 tracked 零改动；未 commit、未 `lake build`。产物按条在子目录。

## #1 `8405387449` — 闭环

- 证书 `Kepler.Interval.Cases.C8405387449`：40,785 叶 / 497 shard / 92,064 行 / 25 MB 源 / cert 18.2 MB。
- 编译墙钟 **34m10s**（Base 3.85s + 386 shards 27m41s + 111 shards 6m16s + top 9.09s，3 路）；olean **610 MB**。
- `#print axioms C8405387449_pos` = `[propext, Classical.choice, Quot.sound]`；
  `#print axioms Kepler.Text.T11Proofs.t11_8405387449` = 标准三。
- patch：`item1-8405387449/patch.diff`（500 文件 / 92,129 insertions / 25.9 MB；干净 `b07a1722` `git apply --check` RC=0）。
- 详见 `item1-8405387449/COST.md`、`DELIVERY.md`。

## #2 `4680581274 delta issue-cayleytr` — 未闭环（60 min 墙钟停）

- 发射成功：75,965 叶 / 891 shard / 172,698 行源 / cert 35.7 MB；bb_arb 4.32s、emit_lean 4.62s。
- 编译：**528/891 shards / 60m14s**（3 路），投影全量 **~101 min**；已编 olean 526 MB（投影 ~886 MB）。
- 断点续跑（oleans 在 `/tmp/mnt11m4/combined`）：

```bash
cd /tmp/mnt11m4/combined && LP=/tmp/mnt11m4/combined
ls Kepler/Interval/Cases/C4680581274deltacayleytr/Shard*.lean | sort -V | \
  xargs -P3 -I{} sh -c 'f="$1"; b=$(basename "$f" .lean); \
  env LEAN_PATH="$2" nice -n 19 ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean \
  -o "$(dirname "$f")/$b.olean" "$f" || echo "FAIL $b"' sh {} "$LP"
env LEAN_PATH="$LP" nice -n 19 ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean \
  -o Kepler/Interval/Cases/C4680581274deltacayleytr.olean Kepler/Interval/Cases/C4680581274deltacayleytr.lean
```

- glue 草稿在 `/tmp/mnt11m4/item2/glue_probe.lean`，未验证（top 未编）。**不续跑**（按止损令）。

## #3 `4680581274 1x` — 未 emit/编译（止损令）

- 证书已闭环：**133,228 叶 / 266,455 nodes / 2.8s**；cert 59.9 MB。但属 **sqrt+trans 类**（6 sqrt slots + arctan），v1 不能直接发射：
  - `--disj-dummy` 会拒绝含参数节点的 hit 支；必须 `--fill --stage-a` 先填 sqrt/trans 参数，再 `--bbg --disj-gd --params` 发 BBTreeGD。
- **stage-A 实测（关键缺口）**：
  1. 单文件 driver（40 MB Fill.lean）`lake env lean --run` 跑了 **16 min**，100% CPU / 52% 内存，无输出 → 换 data 模式。
  2. `--stage-a-data --stage-a-shards=128`：0.5 min 出 **29 行 driver + 128 chunk txt + boxes.txt（133,228 行）**；
     `lake env lean --run driver.lean boxes.txt` 读入 133,228 boxes、memoize 2 个 closed subterm；
     rung 阶梯 N=12…128（out=-64/-80/-100）均为 **163/133,228 failures**；全程 **14m16s**（`real 856.78`），
     产出 133,065 PASS + 164 FAIL 行（163 叶未填成功），**不是一份可用的全 PASS params**。
  3. 结论：stage-A 不是“顺手回填”，而是**按 rung 扫全 133k 叶的第二遍编译器**（14m16s 仍未消除 163 个硬叶）。
     即使补齐，stage-B + ~1,500 shards 编译按 #2 标尺还需 >100 min，单件 60 min 必超。**因此 #3 不发射。**

## 单件成本模型（实测 2 点拟合）

- 数据：`L=40,785, ops=229, T=2,050s, olean=610MB`；`L=75,965, ops=598, T=6,060s(投影), olean=886MB(投影)`。
- 拟合：**T(s) ≈ L × (0.032 + 8.0×10⁻⁵ × ops)**；**olean(MB) ≈ L × 12–15 KB/叶**（#1 14.96 KB/叶，#2 11.66 KB/叶）。
- #3 代入 `L=133,228, ops=223`：T ≈ **111 min**（未含 stage-A 与 sqrt/trans 加权；实际预计 **150–200 min**）；
  olean ≈ **1.5–1.8 GB**。
- 60 min 单件阈值：`L ≤ 3600/(0.032+8e-5·ops)`。ops≈229 → **≤71,600 叶**；ops≈598 → **≤45,100 叶**。
- 88 条的叶数分布：**只有 3 条有实测 leaf 数**（本条 3 条），另 4 条 `probe=limit`、1 条 timeout、80 条无 probe。
  按已测 3 条：**1 条在 60 min 内（40,785），2 条必须拆多轮（75,965→101 min；133,228→150–200 min）**。
  其余 85 条需先跑 probe 拿叶数，才能按上式分档；现在给不出“88 条中多少条”的确定数字。
