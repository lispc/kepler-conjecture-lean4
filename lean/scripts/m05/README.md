# M-05 LP bound certificate pins + 记录钉定（lane `lp-m05-pin-fleet-w1`）

> 2026-12-04。把 `Kepler.Text.LP.LPLeaf*` 的 42,889 条 bound 记录从
> `LpTerminalCertified "<id>" := by sorry` 骨架推进到
> `LpTerminalCertifiedPinned "<id>" := ⟨Kepler.LP.M05.T<id>.pin⟩`。
> 信任面 = 每条记录模块里的内核 `decide`（`checkDualCMTF`），零新增
> axiom/sorry/native_decide。范围：42,889 bound；189 infeasible
> (`LPLeafInfeas00`) 不在本波（另支）。

## 数据形态（为什么不是「每记录一模块的 Data.lean」）

`socert.py --col-major` 字面形（`PilotCM204880136538/Data.lean`）每条
293 KB 源 / **27 MB olean**（literal 全存）；42,889 条 ⇒ ≈12 GB 源 /
1.16 TB olean，不可行。本波改用 **单 Nat packed 载荷**（`LpPackedCheck`
比特布局）+ `Kepler.LP.M05.PinKit` 的三段直接解码器：

- 每条记录 ≈ 36 KB 源 / ≈ 90 KB olean；
- 全量 ≈ 1.5 GB 源 / ≈ 3.9 GB olean（2 天 build 量级）；
- 载荷 sha256 与 `lp-dat-fleet-w1` 的 42,889 个 done JSON 的
  `packed_sha256` **逐条一致**（生成器 `verify` 模式，见 Evidence）。

## 文件

| 文件 | 角色 |
|---|---|
| `Kepler/LP/M05/PinKit.lean` | 新增：`decCsObj`（列 → `(objective, ColI)`，objective=ln 指示）、`decMultsI`（乘子 → `List Int`）；`decRhss` 复用 `LpPackedCheck` |
| `Kepler/LP/M05/T<hid>t<ti>.lean` | 生成物（42,889）：`Wc/Wr/Wm`、三段 packed Nat、`lp`/`Y`/`D`/`G`/`d`、`dual_check := by decide`、`gamma_lt`、`pin`、`pinned` |
| `Kepler/Text/LP/LPLeaf*.lean` | 173 个 bound 片：叶目标升级 + `⟨M05.pin⟩`、`lpAll<Chunk>Pinned`、冻结桥 `lpAll<Chunk>` |
| `scripts/m05/m05gen.py` | 生成器：`.dat` → 行系统（`parse_lpcert`+`gen_farkas`）→ packed → 记录模块；`one --mode verify` 对账 fleet sha |
| `scripts/m05/enumerate.py` | 全量枚举：39 个 `.dat` → 42,889 bound 清单（root/easy/hard + 精度） |
| `scripts/m05/gen_leaves.py` | 由旧骨架 + `LPIds` 重发 173 个 pinned 叶片（E1 末条 `rcases … | hnil`） |
| `scripts/m05/m05fleet.py` | 生成/编译驱动（`gen`/`run --workers 2`/`status`），done 标记幂等 resume |
| `scripts/m05/compile_leaf.py` | 单片叶编译 + `#print axioms` 证据 |
| `scripts/m05/manifest.tsv` | 42,889 行：id/module/精度/宽度/packed sha/fleet sha/源 sha/olean sha/axioms/耗时 |

## 数学口径（每记录模块）

记录 LP = `.dat` 终端的整数行系统（`G.instantiate` 行，10^(2p) 缩放；
不含 C1d 的 glpsol 自由变量 split）。`Y` = `.dat` 乘子（Nat≥0），
`AᵀY = 10^(3p)·c`（c = ln 指示，生成器逐列核验），`D = 10^(3p)`，
`G = Σ b·m < 12·D`。所以 `checkDualCMTF lp d (ITree.ofList Y d) Y D G`
在内核 `decide` 通过，`G < 12D` 即 Flyspeck 终端条件。**语义桥**
（整数行 ↔ `LpIneqs`/`lp_main_estimate`）是 M-04 的事，本波不声称。

## 落库协议（分批；patch ≈ 31 MB，pin 数据 1.5 GB 为生成物）

1. `git apply patch.diff`（PinKit + scripts + manifest；对既有树不破）。
2. 生成 42,889 个 pin 模块（≈2.4 h，纯 Python）：
   ```sh
   # hard_7.dat 需先从 reference/.../binary/hard_7.tar.gz 解出
   M05_HARD7=/path/hard_7.dat python3 lean/scripts/m05/m05fleet.py gen \
       --srcdir lean/Kepler/LP/M05
   ```
   （或用快照 `batches/m05_pin_src_{root,easy,hard}.tar.gz` 解到
   `lean/Kepler/LP/M05/`，sha 见 manifest。）
3. 编译 42,889 个 pin 模块（本机实测 ≈48 h / 2 lean）：
   ```sh
   python3 lean/scripts/m05/m05fleet.py run --workers 1
   ```
4. `git apply patch-leaves.diff`（173 个叶片；需上一步 olean 就位）。
5. 验收：逐片 `#print axioms Kepler.Text.LP.lpAll<Chunk>` =
   `[propext, Classical.choice, Quot.sound]`（`lpAll<Chunk>Pinned` 同），
   零 `sorryAx`；`LpTerminalCertified` 的 42,889 叶不再有 `sorry`。

## 纪律

- 2 lean 上限（用户 2026-12-04 明批），`nice -n 19`，总 RSS 实测
  ≈12.6 GB（2×6.3 GB）；LPIds 单跑 108 s / 19.3 GB。
- 不触 certtm/D 层/585 基座/已落库 checker；pin 只钉 id↔(graphId,ti)
  （E4），payload 归属 = 生成器诚实性 + manifest sha；`LPCert` NEEDS ②
  仍另案。
