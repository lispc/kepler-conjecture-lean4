# DELIVERY — capstone-probe-w1 (Probe A)

日期：2026-11-27
状态：**PASS**（条件 capstone 公理面验证完成，无 `sorryAx`）

## 判词

`lean/_probe_capstone/Probe.lean`（本目录 `Probe.lean`，sha256
`53ea9200350383022d1b8c877d90516033700d5e0f9d3a9a370a201bbcbebe92`）在 4.32.2
主仓 `.lake` 上编译，RC=0，输出：

| 声明 | 公理数 | native | 标准三 | `sorryAx` |
|---|---:|---:|---|---|
| `Kepler.Assembly.kepler_of_computational_half` | **588** | 585 | propext / choice / Quot.sound | **无** |
| `Kepler.Assembly.assembly` | **588** | 585 | 同上 | **无** |
| `Kepler.Assembly.textCapstone` | **3** | 0 | 同上 | **无** |

结论：

1. 条件 capstone `ComputationalHalf → TheKeplerConjecture` 的设计成立；
   `ComputationalHalf` 保持 **2 字段**（`hNL` / `hLP`），不需要加 `hTC`。
2. 48 条义务数不变 = 47 `nli*` + 1 `hLP`；`wrapup-plan.md` §2 第 1 层的
   “若 `textCapstone` 带 sorryAx 则加 `hTC`”分支**不触发**。
3. 与根面 `the_kepler_conjecture_e2e` 的 589 之差恰为 `sorryAx`：
   589 = 588 + `sorryAx`，即条件化把 48 条债从公理面移除、585 信任基座原样保留。

## 环境与修复

主仓 4.32 `.lake` 不是完整验收池，Probe 前补了三类缺失 olean：

- `Kepler/Graphs/ArchiveData/Pent.olean`：重编 **1,756 s / 20.86 GB 峰值**，
  344,802,152 B（必须单槽，与 D/580 并发会顶破 24 GB 护栏）。
- `C1965189142aHullT5..T15.olean`：串行重编，T5 1,032 s / T6 1,298 s /
  T7 850 s / T8 620 s / T9 222 s / T10 318 s / T11 436 s / T12 404 s /
  T13 407 s / T14 308 s / T15 131 s；峰值 8.8–11.8 GB。
- fresh `Assembly.olean`：**49.19 s / 9.50 GB 峰值 / 12,766,368 B**。

`Probe.lean` 不在 `/tmp` 岛直接 import：`LEAN_PATH=/tmp/capstone_probe:...` 会因
“首个含 `Kepler/` 的 entry 独占解析”（§7.1-19）报 `Kepler/Statement.olean` 缺失。
改为把**从当前源新编的** `Assembly.olean` 装回 `.lake/build/lib/lean/Kepler/`，
旧 olean 备份在 `/tmp/capstone_probe/backup/Assembly.olean.orig`
（2026-11-26 08:11，12,764,936 B）。因新 olean 由当前源编译，不引入 stale 缓存风险。

## 复现

```bash
# 1) fresh Assembly（49 s / 9.5 GB）
cd lean && lake env lean -M 24576 -o /tmp/capstone_probe/Kepler/Assembly.olean Kepler/Assembly.lean
# 2) 装入 .lake（pitfall 19 绕行；先备份旧 olean）
cp /tmp/capstone_probe/Kepler/Assembly.olean .lake/build/lib/lean/Kepler/Assembly.olean
# 3) Probe
lake env lean -M 8192 -o /tmp/capstone_probe/Probe.olean _probe_capstone/Probe.lean
```

证据：`evidence/assembly-build.log`（49.19 s / 9,502,146,560 B）、
`evidence/probe.log`（63,075 B，sha256
`27edbb0324e05c1ae9a3fdc0a9fec1670e336877f8eca63cca21d31df3d96413`）。
