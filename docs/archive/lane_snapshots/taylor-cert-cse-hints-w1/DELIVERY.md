# DELIVERY — `taylor-cert-cse-hints-w1`

**车道**：TaylorCert Ox full-736 的 **CSE + 常数折叠 DAG**、**coarse packed hints**、
**tag-7 任意区间常数字面表**。**Date**: 2026-12-02.
**开工 HEAD** `b515432f2d7f497b6fffc4234141b92ae9cbbe3c`；**收线时 HEAD**
`fa23521e62d5ec7289b3c9512688569e1eb3fb30`（期间其他车道落库若干 commit；
本车道只读，主仓 tracked **零改动**，`git status --porcelain` 为空）。
**零 Lean**：未跑 `lake` / `lean` / `auto_gate.sh` / 地图仪器；Python 全部 `-I`。

## Verdict

- **CSE + 常数折叠：DELIVERED。736 → 432 节点**（CSE 736→460，−276；常数折叠
  460→432，−28；整体 −41.3%）。折叠事件 142 次、去重后 12 个常数节点
  （10 个精确有理 `rat` + **2 个 tag-7 字面**）。折叠后无漏折常数对，
  恒等式（`mul 1`/`add 0`/`sub 0`/`inv 1`）出现 0 次 ⇒ 在「CSE+折叠+恒等式」
  这一族下是**不动点**。**432 > 400，未达任务线**（不硬凑，见 Gaps-1）。
- **coarse packed hints：DELIVERED，sound，per-leaf 必需**。每节点 56 个通道
  （v 2 + g 12 + e 下三角 42）。字节/叶：S=2^-32 **145,152 B**、2^-40
  **169,344 B**、2^-48 **193,536 B**、exact-grid 2^-256 **822,528 B**
  （coarse 是 exact 的 1/4.9–1/5.7）。转换包含 `coversJet Z_p (rule Z_child)`
  在 S=32/40/48/256 × 8 叶上 **0 违反**；`widen` = lo 向下 / hi 向上 / ±1 ulp。
  **共享 hull 栈（跨叶）实测不可用**：2 叶 slack −0.1375、8 叶 −0.6530
  （checker 仍 0 违反，但 root `v.lo < 0`，语义包络作废）⇒ hint 必须 per-leaf。
- **tag-7 字面表：DELIVERED**。full 736 的任意区间常数只有两个：
  `A2 = 8·MM2/π`（宽 1.32e-9，相对 2.05e-8）与 `TWO_A1 = 4·MM1/π`
  （宽 7.93e-9，相对 6.16e-9）。两者都含 80 dps 独立复算的真值，接口与
  `nliRuleWith lit7` 对齐（selector → `Jet 6`，`g = e = 0`；**不固定 π**）。
  `π` 本身已被折进这两个字面，DAG 里没有 π 节点。
- **checker 成本（PROJECTION，线性节点数）**：736 → 181.8 s/叶；**432 → 106.7 s/叶**
  （8,608 叶/族 = 255.1 CPU·h，原 434.6）。仍 3× HOL 线（10.8 s）的 **9.9×**。
  coarse hint 的 Python 代理加速 1.48–1.52×（S=256→40 的每节点重算），**kernel 倍率未测**。
- **验证：全绿**。语义抽样 1,280 点（8 叶 × 160）× {S=32, S=40}：
  原 AST vs 折叠 DAG 值区间**0 不重叠**、per-node `v ∈ dVB` **0 违反**
  （552,960 次/配置）、24 点全 56 通道 `g/e` **0 违反**；wire round-trip 精确、
  解包后 checker 全节点覆盖、8 叶 root slack 全 > 0。
- **信任**：纯数据 + 规范；无 `axiom`/`sorry`/`admit`/`native_decide`，无 Lean 编译。
  快照 0 symlink。

## Files（快照 `~/c17_backup/lane_snapshots/taylor-cert-cse-hints-w1/`）

| 文件 | 大小 | 内容 |
|---|---:|---|
| `CSE_HINTS_SPEC.md` | 19,844 B | 完整规范：DAG 序列化 / hint 编码 / tag-7 表 / scale+舍入 / 与 packed checker 接口 / 成本 / 缺口 |
| `results.tsv` | 4,984 B | 84 行全部实测指标（节点数、S 扫描、字节、slack、采样、proxy、投影） |
| `gen/oxdag.py` | 9 KB | AST → CSE+折叠 DAG（规则 R1/R2/R3，折叠统计） |
| `gen/hints.py` | 11 KB | 宽化链重算、per-leaf/共享栈、打包/解包、slack、位宽 |
| `gen/validate.py` | 9 KB | 语义抽样（AST vs DAG、per-node v/g/e 包络） |
| `gen/proxy_bench.py` | 5 KB | exact-grid vs coarse 的 Python 代理基准（3 次中位） |
| `gen/emit_sample.py` | 11 KB | 8 叶样本 DAG / LIT7 / LEAVES / packed hints 发射器 |
| `gen/verify_wire.py` | 7 KB | DAG well-formed、round-trip、checker 覆盖、tag-7 真值 |
| `gen/run_all.py` | 6 KB | 驱动：写 `results.tsv` |
| `sample/DAG432.lean` | 33,205 B | 432 节点 `List (NNode 6)`（Lean 可读字面量） |
| `sample/LIT7.lean` | 4,949 B | tag-7 表（selector 1/2）+ `lit7Of` 适配器形状 |
| `sample/LEAVES.lean` | 6,679 B | 8 个叶盒的 `lo/hi/cq/wq` |
| `sample/HINTS_S40_leaf{0..7}.bin` | 169,344 B each | 每叶打包 hint（56 数 × 432 节点，51 bit，小端二补码） |
| `sample/HINTS_S40_leaf{0..7}.lean` | 241,350 B each | 同上，Lean `List (List Int)` 字面量 |
| `sample/manifest.json` | 3,654 B | 每文件 sha256 / bytes / bits / max_abs / root_slack |
| `Evidence.md` | 9,660 B | 证据日志（命令 + 原始输出 + 论证） |

## 关键数字（全部实测本快照，2026-12-02）

```
AST 736  -> CSE 460 -> CSE+fold 432
op hist (432): rat 10, coord 6, add 185, sub 57, mul 169, inv 3, lit 2
fold: 142 次事件, 12 个常数节点, 2 个 tag-7 (A2, TWO_A1)
per-leaf hints (432 节点 x 56 数):
  S=32  43 bit -> 336 B/节点 -> 145,152 B/叶   (位紧排 130,032)
  S=40  51 bit -> 392 B/节点 -> 169,344 B/叶   (位紧排 154,224)
  S=48  59 bit -> 448 B/节点 -> 193,536 B/叶   (位紧排 178,416)
  S=256 267 bit -> 1904 B/节点 -> 822,528 B/叶 (位紧排 807,408)
max |endpoint| = 768.48 (< 2^10); ulps margin = 1 ulp
root slack (8 叶) = 1.1896e-3 ... 4.0427e-3 (S=40), 全 > 0
采样: 1280 点 x 2 个 S; A/B/C/root 全 0 违反; B min margin 1.14e-12 (S=40) / 2.93e-10 (S=32)
wire: 8/8 round-trip exact, 8/8 解包后 checker covers, 8/8 slack > 0
tag-7: A2 真值 0.06471751133099606 ∈ bracket; TWO_A1 1.2886213841430825 ∈ bracket
投影: 432/736 x 181.8 = 106.7 s/叶 (PROJECTION); 255.1 CPU·h/族
```

## 负控 / 反例

1. **共享 hull 栈（跨叶）不可用**：`shared_n2_slack = −0.1375`、`shared_n8_slack =
   −0.6530`（S=40，8 叶同一控制族）。checker 义务仍满足（viol 0），但 root `v.lo`
   为负 ⇒ 不能沿用 `OxSlice` 的 8 叶共享栈。
2. **exact-grid 不是成本解**：S=256 每节点 1904 B（是 S=40 的 4.86×），Python 代理
   每叶重算 0.568 s vs 0.373 s（1.52×）；与 `C549` 的 15.61 s vs 8.66 s 同向。
3. **恒等式消去无效**：折叠后 `mul1/mul0/add0/sub0/div1 = 0`，432 不是「没做干净」。
4. **tag-7 selector 0 冲突**：`stdLit7` 把 `a = 0` 定义为 π；Ox 表用 1/2，
   避开了「固定 π」的误用（若沿用 stdLit7，A1/A2 会被当成 π，语义直接错）。

## Gaps / UNRESOLVED（限当前表示/预算）

1. **432 > 400**：CSE+折叠+恒等式已到不动点。再降只能代数重写：
   落库 `ox-chainidx2-fleet-w1` 的 700 节点代数形（Gram 合并 + O(1) 因子化，
   无 Python AST，**未测**其 CSE 后大小）、分配律/公因子提取、或两级 checker。
   都要新的语义桥，不是纯数据压缩。
2. **169 KB/叶 > 2 KB/叶**：结构量 = 432 节点 × 56 通道 × 7 B。2 KB 只够 5.2 个
   节点（56×7 B/节点）的 hint。可行路线只有「hint 不进证书」（`trust=generator_valid` +
   manifest replay，582 B/叶口径）或按子盒分簇共享（未实测、簇宽要求未定）。
3. **checker 成本 106.7 s/叶（投影）仍 9.9× 超 3× 线**；coarse hint 的 kernel
   加速未测（零 Lean），代理 1.5× 若成立 → ~72 s/叶 [EST]，仍 6.7×。
4. **tag-7 语义证明未落库**：`stepCstN` 的两个 `mem` 证明（A2 / TWO_A1 的真实
   常数 ∈ bracket）是下游 Lean 车道义务；本车道只给区间 + 定义 + 真值核对。
5. **样本 8 叶**：全 8,608 叶的 per-leaf 栈生成未跑（每叶 ~0.39 s Python，8 叶 3.1 s ⇒ 全量
   ~0.93 CPU·h，未跑）。
6. **未编译**：所有 `.lean` 样本按落库 `NNode/Jet/QR` 字面形状发射，**未过 Lean
   解析器**（零 Lean 车道；`OxSlice.lean` 的形状是模板）。

## Reproduce

```
cd /tmp/taylor-cert-cse-hints-w1      # 或快照 gen/（路径常量指向只读快照）
python3 -I gen/oxdag.py               # 736 -> 460 -> 432, 折叠统计
python3 -I gen/run_all.py             # results.tsv
python3 -I gen/validate.py -n 8 --pts 160 --jet-pts 3 --S 40
python3 -I gen/validate.py -n 8 --pts 160 --jet-pts 3 --S 32
python3 -I gen/proxy_bench.py         # PROXY（3 次中位）
python3 -I gen/emit_sample.py -n 8 --S 40
python3 -I gen/verify_wire.py         # well-formed + round-trip + tag-7 真值
```
