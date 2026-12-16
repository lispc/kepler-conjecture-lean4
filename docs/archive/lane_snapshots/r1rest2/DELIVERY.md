# Phase 4 R1 剩余批（r1rest2）交付报告

日期：2026-10-23
工作树：`/tmp/p4pC`（main HEAD `c63e2f4b` 的 APFS 克隆，`.lake` 暖）
纪律：全程 `nice -n 19`；串行单目标 `lake build`（共享
`/tmp/kepler_build_lock.sh`，每次 build 前删旧
`{olean,ilean,trace,hash}`）；未跑 `auto_gate.sh`；未 git add/commit/push；
未修改任何 tracked 文件（`emit_lean.py` 用 r1rest 快照补丁版副本）；
0 `native_decide`/`admit`/`sorry`/新 axiom。

---

## 0. 结论（先行）

- **10/10 case 全部 plain 求解 CLOSED**（`--prec 64 --max-nodes 4000000`，
  无 `--tm`），叶数与队列探针逐项一致。
- **2 案完整交付**：`C6184614449`（9,424 叶，133 shards）、
  `C2485876245b`（14,266 叶，213 shards）已全部 `lake build` 绿，
  `_pos` 为标准三 `[propext, Classical.choice, Quot.sound]`（独立
  `lake env lean` 复核，见 `logs/check_axioms.log`）。
- `prep-8405387449`（40,785 叶，497 shards）**部分交付**：时间盒内完成
  Shard1..293（全部 rc=0，compile 8,258 s），未到 root；源文件已全量
  发射并快照，续跑命令见 §3.2。剩余 204 shards，按 20 s/shard 估算
  约 70 min（单核 + 共享锁竞争）。
- **cases 1/2/9 标 needs --fill**：plain 证书已闭合，但发射器拒绝
  atan/sqrt；需 FillParams stage A/B（CertG 路线），不在本轮强推。
- **cases 6/7/8/10**：plain 求解 + 发射成功，时间盒内未 build；
  case 6 的模块名与 HEAD 已有 `C4717061266` 冲突，续做请用
  `C4717061266r2`。

---

## 1. 输入 case 与求解

case JSON 从 prep2 快照原样复制（语义零改动），md5：

| # | idv | case 文件 | md5 | leaves | nodes | 求解 s | 结果 |
|---|---|---|---|---|---|---|---|
| 1 | prep-ZTGIJCF0 | prep-ZTGIJCF0.json | 891c70b96c417344a2d8ce7cae56bfb2 | 1 | 1 | 0.03 | CLOSED |
| 2 | prep-6096597438 b | prep-6096597438_b.json | 596b4ea587bd8e6a57e9f50597a04e64 | 77 | 153 | 0.00 | CLOSED |
| 3 | prep-6184614449 | prep-6184614449.json | bb2ad843eb8d6970989d719a3da8d125 | 9424 | 18847 | 0.07 | CLOSED |
| 4 | prep-2485876245b | prep-2485876245b.json | e48bc96393b9523dca019d880e95956b | 14266 | 28531 | 0.12 | CLOSED |
| 5 | prep-8405387449 | prep-8405387449.json | 89ffc0d3d2e39d6dccc4ef0957125f71 | 40785 | 81569 | 0.74 | CLOSED |
| 6 | prep-4717061266 | prep-4717061266.json | d2d649a2204d7499f58c16d613fe3b7c | 49998 | 99995 | 0.50 | CLOSED |
| 7 | prep-3287695934 | prep-3287695934.json | 31e8fa748a1bcc262385fb27821803c7 | 54771 | 109541 | 0.57 | CLOSED |
| 8 | prep-4680581274 delta issue-cayleytr | prep-4680581274_delta_issue-cayleytr.json | 55d2a0519f1088a5804af1e46b7104bc | 75965 | 151929 | 4.44 | CLOSED |
| 9 | prep-4680581274 1x | prep-4680581274_1x.json | d2a2545fca67a58086be238166c4beaf | 133228 | 266455 | 3.25 | CLOSED |
| 10 | prep-BIXPCGW b | prep-BIXPCGW_b.json | 4d67defbbc83a296ac9e43f15c474f99 | 154721 | 309441 | 2.00 | CLOSED |

求解命令（10 条相同，仅文件名不同）：

```sh
nice -n 19 /tmp/p4prep/pipeline/tools/bb_arb \
  pipeline/interval/out/r1rest2/cases/<case>.json \
  --prec 64 --max-nodes 4000000 \
  --cert pipeline/interval/out/r1rest2/certs/<key>_plain.cert.json
```

证书 md5：

| cert | md5 |
|---|---|
| ZTGIJCF0_plain.cert.json | 43eb51cc6008763530230d23e70ce739 |
| 6096597438_b_plain.cert.json | 63ba4c70ababa9e6c56fd9a8cb0735e5 |
| 6184614449_plain.cert.json | 8503d441e1bd65ebb56f28f6ee73686a |
| 2485876245b_plain.cert.json | 11e566096fc2e3d15db18ebb90c56dfa |
| 8405387449_plain.cert.json | ce924b8334029b3c678bb9c83b5d6b99 |
| 4717061266_plain.cert.json | f49b3825f5803001c72454f58432c98f |
| 3287695934_plain.cert.json | b66ad460424941b1f6c5a3b7b6bac963 |
| 4680581274_delta_issue-cayleytr_plain.cert.json | 726986219b17c99632d11104905ea3eb |
| 4680581274_1x_plain.cert.json | 54b32769992d46187a3800480d8221a4 |
| BIXPCGW_b_plain.cert.json | 374ebeb4d18d0c0cbc5d1a99c5f7e62c |

### 证书命中（main / disj:0）

| 案 | main | disj:0 | 树型 |
|---|---|---|---|
| 3 | 9424 | 0 | BBTree |
| 4 | 13517 | 749 | BBTreeD |
| 5 | 40785 | 0 | BBTreeD（case 有 disj 项，未命中） |
| 6 | 49998 | 0 | BBTree |
| 7 | 54771 | 0 | BBTree |
| 8 | 44212 | 31753 | BBTreeD |
| 10 | 41695 | 113026 | BBTreeD |

---

## 2. 发射

```sh
nice -n 19 python3 pipeline/interval/out/r1rest2/emit_lean.py \
  <case.json> <cert.json> lean/Kepler/Interval/Cases/<Mod>.lean --shard-leaves=128
```

发射器是 r1rest 快照的补丁副本（`set_option maxRecDepth 1000000`，
md5 `5652fcd951eecdfefff3175001725f3f`）；主仓 `emit_lean.py` 未改。

| # | 模块 | shards | 发射 s | 源大小 | 状态 |
|---|---|---|---|---|---|
| 1 | — | — | — | — | needs --fill（atan） |
| 2 | — | — | — | — | needs --fill（atan） |
| 3 | C6184614449 | 133 | 0.58 | 6.3 MB | 已 build |
| 4 | C2485876245b | 213 | 0.74 | 9.5 MB | 已 build |
| 5 | C8405387449 | 497 | 2.34 | 25 MB | 部分 build（293/497 rc=0） |
| 6 | （建议 C4717061266r2） | 542 | 2.74 | 32 MB | 已发射未 build |
| 7 | C3287695934 | 730 | 5.05 | 38 MB | 已发射未 build |
| 8 | C4680581274deltacayleytr | 891 | 4.87 | 49 MB | 已发射未 build |
| 9 | — | — | 2.45 | — | needs --fill（sqrt） |
| 10 | CBIXPCGWb | 1853 | 8.90 | 100 MB | 已发射未 build |

- 禁词扫描（已完成模块 + case5 全部源 + 全部 shard）：0 `native_decide` /
  `sorry` / `admit` / 新 `axiom` / `import ...CertG`；原文见
  `logs/forbidden_scan.log`。
- 所有 shard + root 均含 `set_option maxHeartbeats 0` 与
  `set_option maxRecDepth 1000000`。

---

## 3. 构建

驱动：`pipeline/interval/out/r1rest2/build_case.sh <Mod> <nshards> <first>`；
逐 shard 删旧产物 → `lock_build nice -n 19 lake build <target>` → 日志；
全部 shard 后 build root。`build_case_retry.sh` 在内存闸门/锁竞争下自动
从最后一个 rc=0 shard 续跑。

### 3.1 已完成

| # | 模块 | shards | compile 合计 s | root s | wall | axioms |
|---|---|---|---|---|---|---|
| 3 | C6184614449 | 133/133 | 1432 | 8 | ~26 min | 标准三 |
| 4 | C2485876245b | 213/213 | 2320 | 10 | ~39 min | 标准三 |

root log 原文：

```
info: .../C6184614449.lean:165:0: 'Kepler.Interval.Cases.C6184614449_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
info: .../C2485876245b.lean:245:0: 'Kepler.Interval.Cases.C2485876245b_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.2 case 5（时间盒内部分交付）

- 进度：Shard1..293 全部 rc=0（compile 合计 8,258 s），**未 build root**；
  剩余 204 shards。
- 期间两次 `MEM FREE < 50%` 内存闸门 abort（Shard64/65，已记入 TSV，
  重跑成功）；后台 wrapper 两次被外部终止（19:24 让锁、22:1x），均已
  按最后 rc=0 shard 幂等续跑。
- 续跑命令（从 Shard294 开始；也可直接跑 wrapper，它会自动定位）：
  ```sh
  cd /tmp/p4pC
  nice -n 19 pipeline/interval/out/r1rest2/build_case_retry.sh C8405387449 497
  # 或：build_case.sh C8405387449 497 294
  ```
- 全部 497 个 shard 源 + Base + root 已在快照
  `lean/Kepler/Interval/Cases/C8405387449/`；root 天然含
  `#print axioms C8405387449_pos`，build 后即可核对标准三。

### 3.3 未 build 的已发射案

```sh
cd /tmp/p4pC
nice -n 19 pipeline/interval/out/r1rest2/build_case_retry.sh <Mod> <nshards>
```

- case6：先用新模块名重发射（`C4717061266` 在 HEAD 已被占用，
  旧证书陈述与本 case 不同）：
  ```sh
  nice -n 19 python3 pipeline/interval/out/r1rest2/emit_lean.py \
    pipeline/interval/out/r1rest2/cases/prep-4717061266.json \
    pipeline/interval/out/r1rest2/certs/4717061266_plain.cert.json \
    lean/Kepler/Interval/Cases/C4717061266r2.lean --shard-leaves=128
  ```
- case7/8/10：模块名已就绪（C3287695934 / C4680581274deltacayleytr /
  CBIXPCGWb），直接 build。按 case 3/4 的 ~10-12 s/shard 估算，
  case7 约 2.2 h、case8 约 2.8 h、case10 约 5.5 h 单核。

---

## 4. needs --fill（cases 1/2/9）

- 求解均 plain CLOSED；证书叶全部 `main`。但表达式含 `atan`（1/2）
  或 `sqrt`（9），plain 发射器按设计拒绝：
  `emit_lean: op atan|sqrt: not supported without --fill`。
- 正确路线：FillParams stage A（生成 driver，`lake env lean --run`
  走 `(N,out)` 阶梯）→ stage B `--bbg --params=FILE`（BBTreeG/CertG）。
- 当前 blocker：`Kepler.Interval.CertG` 不在默认构建闭包且
  `.olean` 缺失；prep2 DELIVERY §4.1 记录其在 SF-42 sqrtRel 变更后
  pilot `by decide` 失烤、HEAD 无法重编。本轮按任务书“不强行改路线”
  未修 CertG。
- 复现/续做：
  ```sh
  # stage A（三个 case 分别）
  nice -n 19 python3 pipeline/interval/out/r1rest2/emit_lean.py \
    <case>.json <cert>.json /tmp/<mod>StageA.lean --fill --stage-a
  # 运行 stage A（在 lean/ 下，需修好 CertG 构建闭包后）
  # stage B
  nice -n 19 python3 pipeline/interval/out/r1rest2/emit_lean.py \
    <case>.json <cert>.json lean/Kepler/Interval/Cases/<Mod>.lean \
    --bbg --params=<stageA_out>
  ```

---

## 5. 事件与雷区

- **模块名碰撞（已恢复）**：case6 初发误用 `C4717061266`，该名在 HEAD
  有 555 个 tracked 文件（旧证书，陈述不同）。已从主仓只读副本原样恢复
  544 个被覆盖文件，`git status` 对该模块为 0；续做用 `C4717061266r2`。
  `C6096597438b` 在 HEAD 也已有（hybrid disj 旧证书），本 case 续做用
  `C6096597438br2`。
- **共享锁让路**：19:24–19:54 按编排者协调让锁 30 min 给 A/B；
  case5 记录到 Shard63。之后每 shard `sleep 3`、每 50 个 `sleep 60`。
- **内存闸门**：20:03 首次续跑 Shard64 因 `MEM FREE < 50%` abort
  （另一 lane 的 6 GB 级 LP 构建）；Shard64 重跑成功（204 s，受竞争
  影响）。新增 `build_case_retry.sh` 自动等待内存并重试。
- **v1 发射器 maxRecDepth**：沿用 r1rest 的补丁副本，未改主仓。

---

## 6. 快照内容

`~/c17_backup/lane_snapshots/r1rest2/`：

- `DELIVERY.md`、`PROGRESS.md`、`MD5SUMS`、`APPLY.md`
- `cases/`：10 个 case JSON；`certs/`：10 个 plain 证书
- `lean/Kepler/Interval/Cases/`：2 个已闭合模块（C6184614449、
  C2485876245b）的根文件 + Base/Shard 源，以及 case5
  C8405387449 的全量源（root + Base + 497 shards，未 build 完）
- `logs/`：solve/emit/逐 shard build/root、times TSV、失败日志、
  `check_axioms.lean` 与 `check_axioms.log`
- `pipeline/`：`emit_lean.py`（补丁副本）、`build_case.sh`、
  `build_case_retry.sh`、`cases/`、`certs/`

## 7. 独立公理复核原文

`logs/check_axioms.log`（`lake env lean`，已过共享锁）：

```
'Kepler.Interval.Cases.C6184614449_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Interval.Cases.C2485876245b_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
