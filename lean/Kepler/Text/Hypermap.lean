/-
Port of the HOL Light Flyspeck hypermap theory (core definition layer).

Source: `reference/flyspeck/text_formalization/hypermap/hypermap.hl`
(Flyspeck book formalization, Tran Nam Trung, 2010).

Coverage (block 1, core definitions):
- `hypermap.hl` lines 25–205, all definitions: `res`, `orbit_map`, the
  `hypermap` type with accessors (`dart`/`edge_map`/`node_map`/`face_map`),
  `edge`/`node`/`face`, `go_one_step`/`is_path`/`is_in_component`/
  `comb_component`, `set_part_components`/`set_of_components`,
  `set_of_orbits`/`number_of_orbits`, `edge_set`/`node_set`/`face_set`,
  `number_of_edges`/`number_of_nodes`/`number_of_faces`/
  `number_of_components`, and the degeneracy predicates
  (`plain_hypermap`, `planar_hypermap`, `simple_hypermap`,
  `dart_(non)degenerate`, `is_(edge|node|face)_nondegenerate`).
- The basic permutation/orbit lemmas of lines 222–306: `iterate_orbit`,
  `orbit_subset`, `in_orbit_lemma`, `lemma_in_orbit`, `orbit_one_point`,
  `lemma_orbit_finite`, plus the inverse-equation corollaries of
  `edge_map o node_map o face_map = I` (cf. lines 211–220).

Coverage (block 2, orbit iteration / components / orbit counting):
- Orbit iteration and equivalence: `orbit_cyclic` (308), `power_permutation`
  (321), `inverse_power_function` (366), `edge/node/face_map_inverse_
  representation` (374–386), `node/face_map_injective` (388–395),
  `lemma_dart_invariant` and variants (412–431), `finite_order` (753),
  `inverse_element_lemma` (770), `inverse_relation` (805),
  `power_power_relation` (812), `orbit_sym` (835), `orbit_trans` (849),
  `partition_orbit` (861), `card_orbit_le` (876),
  `lemma_orbit_convolution_map` (1203), `lemma_nondegenerate_convolution`
  (1213), plus `lemma_orbit_identity` (2123, pulled forward as
  `orbitMap_eq_of_mem`).
- Cyclic and inverse map relations: `cyclic_maps` (887, as
  `perm_mul_eq_one_rotate`), `hypermap_cyclic` (913),
  `inverse_hypermap_maps` (923), `inverse2_hypermap_maps` (937).
- Connected hypermaps: `connected_hypermap` (1000).
- Components: `lemma_subpath` (1258, as `isPath_mono` in block 1),
  `lemma_path_subset` (1263), `lemma_component_subset` (1272),
  `lemma_edge/node/face_subset` (1277–1284, as `*_subset_darts` in block 1),
  `lemma_component_reflect` (1286, as `mem_combComponent_self`),
  `lemma_def_path` (1292), `edge/node/face_path` (1300–1307) with
  `lemma_edge/node/face_path` (1309–1325), `glue` (637, as `gluePaths`)
  with `first/second_glue_evaluation` (642–651), `lemma_glue_paths` (1329),
  `concatenate_two_paths`/`concatenate_paths` (1351–1363),
  `lemma_component_trans` (1365, as `isInComponent_trans` in block 1),
  `lemma_reverse_path` (1372), `lemma_component_symmetry` (1417),
  `partition_components` (1423), `lemma_partition_by_components` (1439);
  plus `isInComponent_equivalence` (the equivalence-relation closure).
- Orbit counting: `finite_orbits_lemma` (1053, as `setOfOrbits_finite` in
  block 1), `lemma_partition` (1060), `card_partition_formula` (1146),
  `lemma_card_lower_bound` (1167), `lemma_card_eq` (1185), and the
  Euler-type bound `lemmaTGJISOK` (1228, as `darts_card_le`).

Explicitly skipped (with reason; nothing is silently omitted):
- 397–407 `label_*_TAC`: HOL tactic plumbing, no Lean counterpart needed.
- 435–466 `IMAGE_SEG`/`FINITE_SERIES`/`CARD_FINITE_SERIES_(LE|EQ)`/`LEMMA_INJ`:
  subsumed by `Set.ncard_image_le` over `Finset.range` (used in
  `card_orbit_le`); the injective-cardinality variant has no downstream
  consumer in the ported range.
- 468–536 arithmetic scratch lemmas: subsumed by `omega`/Mathlib.
- 540–634 `is_inj_list`/`support_of_sequence` machinery: only consumed by
  the join/walkup counting theory later in the file (out of scope here);
  path concatenation is proved directly via `gluePaths`.
- 690–732 `join`/`lemma_join_inj_lists`: same reason (disjoint-join version
  of glueing, unused in the ported range).
- 736–749 `inj_iterate_lemma`: `finite_order` is proved via the induced
  permutation on the subtype `↥s` and `pow_card_eq_one` instead.
- 948–996 `lemmaZHQCZLX`: standalone side fact (simple+plain hypermaps have
  no node-fixed darts); not needed by the counting/component chain.
- 1003–1042 singleton/pair cardinality helpers: subsumed by
  `Set.ncard_singleton`/`Set.ncard_pair`.
- 1067–1144 `lemma_card_of_disjoint_covering`: replaced by Mathlib's
  `Set.Finite.ncard_biUnion`.

Coverage (block 3, contour paths and walkup basics):
- Contour paths (1453–1628, complete): `one_step_contour` (1455),
  `is_contour` (1457), `lemma_subcontour` (1460, as `isContour_mono`),
  `lemma_def_contour` (1468, as `isContour_iff`), `lemma_glue_contours`
  (1473, as `isContour_gluePaths`), `concatenate_contours` (1495),
  `node_contour` (1508), `face_contour` (1512), `lemma_node_contour`
  (1514), `lemma_face_contour` (1522), `existence_contour` (1530, proved
  directly by induction + `PermutesOn.exists_pow_eq_inv`/
  `exists_pow_apply_eq` instead of HOL's detour),
  `is_inj_contour` (1597), `lemma_sub_inj_contour` (1601, as
  `isInjContour_mono`), `lemma_def_inj_contour` (1608, as
  `isInjContour_iff`).
- Walkup basics (1632–1978): `isolated_dart`/`is_(edge|node|face)_degenerate`
  (1632–1641), `degenerate_lemma` (1644, as `dartDegenerate_iff`),
  `lemma_category_darts` (1670), `shift`/`shift_lemma`/
  `double_shift_lemma` (1706–1717), `edge_walkup`/`node_walkup`/
  `face_walkup`/double walkups (1721–1731), `walkup_permutes` (1733, as
  `PermutesOn.swap_mul_erase`), `PERMUTES_COMPOSITION` (1748, as
  `PermutesOn.mul`), `lemma_edge_walkup` (1751, `rfl` under the structure
  encoding), `node_map_walkup` (1781), `face_map_walkup` (1798),
  `lemma_(edge|node|face)_degenerate` (1815–1852),
  `fixed_point_lemma` (1854), `non_fixed_point_lemma` (1864),
  `lemma_inverse_maps_at_nondegenerate_dart` (1868),
  `aux_permutes_conversion` (1872, as `Perm_inv_apply_inv_apply_iff`),
  `edge_map_walkup` (1880, as `edgeMap_walkup`; the proof goes through the
  `aux_permutes_conversion` normal form instead of HOL's label-tactic chain).

Explicitly skipped in this range:
- 1681–1696 `lemma_pair_*`/`lemma_hypermap_eq`: artifacts of HOL's
  4-tuple encoding of hypermaps; Lean's `structure Hypermap` has
  `ext`/proof irrelevance built in.
- 1698 `lemma_hypermap_rep`: under the structure encoding the projections
  of `⟨D, e, n, f, _⟩` hold by `rfl` (cf. `lemma_edge_walkup`).

Coverage (block 4, fine orbit structure / planar index / walkup orbits):
- Fine orbit structure (1982–2097): `power_sequence` (1982, as
  `powerSeq`), `inj_orbit` (1984, defined directly without the
  `is_inj_list` detour), `lemma_def_inj_orbit` (1995, as `injOrbit_iff`),
  `lemma_inj_orbit` (2000, as `injOrbit_iff_pairwise`),
  `elim_power_function` (820, as `Perm.pow_apply_eq_pow_apply_cancel`),
  `inj_orbit_step` (2003, as `PermutesOn.injOrbit_step`; the `permutes`
  hypothesis is kept for fidelity although the `Equiv.Perm` proof only
  needs injectivity), `lemma_subset_orbit` (2022), `lemma_segment_orbit`
  (2027, as `PermutesOn.injOrbit_of_lt_ncard`), `lemma_cycle_orbit` (2039,
  as `PermutesOn.pow_ncard_orbitMap_apply_self`), `lemma_index_on_orbit`
  (2064), `lemma_congruence_on_orbit` (2076).
- Merge/split classification (2103–2113, definitions only).
- Orbit identities (2115–2164): `INVERSE_EVALUATION` (2115),
  `lemma_orbit_identity` (2123, already ported as `orbitMap_eq_of_mem`),
  `lemma_edge/node/face_identity` (2138–2144), `lemma_orbit_power` (2152),
  `lemma_inverse_in_orbit` (2159).
- Planarity (2168–2260): `planar_index` (2170, over `ℤ` instead of HOL's
  `&`/ℝ — equivalent for the counting arguments and omega-friendly),
  `lemma_planar_hypermap` (2175), `lemma_null_hypermap_planar_index`
  (2179), `lemma_shift_component_invariant` (2190),
  `lemma_planar_invariant_shift` (2251), `in_orbit_map1` (2258).
- `lemma_orbit_eq` (2263), `lemma_not_in_orbit_powers` (2275).
- Walkup orbit equalities (2286–2507): `lemma_walkup_nodes` (2286) and
  `lemma_walkup_faces` (2397), both as instances of a single generic
  lemma `walkup_orbits_delete` (the two HOL proofs are verbatim copies
  with `node_map`/`face_map` exchanged).

Explicitly skipped in this range:
- 1988 `lemma_inj_orbit_via_list`: goes through the `is_inj_list`
  machinery skipped in block 2; `injOrbit` is given equivalent
  characterizations (`injOrbit_iff`, `injOrbit_iff_pairwise`) instead.
- 2147 `lemma_in_disjoint`: set-theoretic triviality (Mathlib).
- 2508–2706 `lemma_walkup_first/second_edge_eq`, `lemma_walkup_edges`:
  left for the next block (walkup edge-set equalities).
- 2708 onwards (`in_set_of_orbits`, representation lemmas, component
  walkups, planar-index computations): left for the next block.

Coverage (block 5, walkup edge/component equalities):
- Walkup edge equalities (2508–2706): `lemma_walkup_first_edge_eq` (2508),
  `lemma_walkup_second_edge_eq` (2559), `lemma_walkup_edges` (2612, as
  `edgeSet_walkup`). The two HOL proofs share the same
  "powerwise-equal outside the seam" induction; the seam avoidance comes
  from `edgeMap_walkup`'s fourth component.
- Orbit membership (2708–2741): `in_set_of_orbits` (2708, as
  `PermutesOn.mem_iff_orbitMap_mem_setOfOrbits`),
  `lemma_in_hypermap_orbits` (2721, as `mem_darts_iff`),
  `lemma_in_(edge|node|face)_set` (2725–2727),
  `lemma_(edge|node|face)_representation` (2729–2737).
- Component walkups (3027–3508): `lemma_powers_in_component` (3029),
  `lemma_inverses_in_component` (3044), `lemma_(node|face)_subset_
  component` (3060/3068, plus the symmetric edge version),
  `lemma_component_identity` (3076, as `combComponent_eq_of_mem`),
  `lemma_walkup_first_component_eq` (3089),
  `lemma_walkup_second_component_eq` (3272), `lemma_walkup_components`
  (3436, as `setOfComponents_walkup`). The HOL mutual-induction path
  conversions are factored through `goOneStep_edgeWalkup_iff`/
  `isPath_edgeWalkup_iff` (steps coincide away from the seam points)
  plus `isInComponent_trans_step`.

Explicitly skipped in this range:
- 2741 `lemma_in_subset`: set-theoretic triviality (Mathlib).
- 2744–3025 (`lemma_complement_two_edges`, walkup-in-dart facts,
  `lemma_walkup_support_edges`, `lemma_edge_split`/`lemma_edge_merge`):
  edge split/merge characterizations, left for the next block together
  with the planar-index counting chain.
- 3509 onwards (degenerate walkups, component counts,
  `lemma_planar_index_on_*`, `lemmaFOAGLPA`): the planar-index counting
  chain proper, left for the next block.

Coverage (block 6, planar-index counting chain, complete):
- Edge split/merge infrastructure (2744–3025): `lemma_complement_two_edges`
  (2744), `lemma_(edge|node|face)_map_walkup_in_dart` (2791–2817),
  `lemma_walkup_support_edges` (2819), `lemma_in_edge`/`lemma_in_edge2`
  (2850–2853), `lemma_edge_cycle` (2855), `lemma_edge_split` (2860),
  `lemma_edge_merge` (2966). The two HOL proofs' shared power-chain
  (`(e'^i)(e x) = (e^i)(e x)` outside the seam) is factored through
  `injOrbit` avoidance conditions.
- Degenerate walkups (3509–3880): `edge/node/face_degenerate_walkup_*`
  map evaluations (3511–3649), `edge_degenerate_walkup_(first|second|
  third)_eq` (3654–3804), `lemma_shift_cycle` (3806, as `shift_cycle`),
  `lemma_eq_iff_shift_eq` (3811), `lemma_degenerate_walkup_(first|
  second)_eq` (3818–3878). `lemma_hypermap_eq` (1689) is realized as
  `Hypermap.ext'`; map equalities use the `comp_eq_one` cancellation
  `nodeMap_eq_of_edgeMap_faceMap_eq`.
- Planar-index counting (3883–4790, complete): `component_at_isolated_
  dart` (3883), CARD helpers as `ncard_diff_singleton_mem`/
  `ncard_diff_pair_mem` (3913–3935), `NODE/FACE_NOT_EMPTY` (3951–3968),
  `FINITE_HYPERMAP_ORBITS`/`FINITE_HYPERMAP_COMPONENTS` (3970–3989,
  already in block 1), `WALKUP_EXCEPTION_COMPONENT` (3989),
  `lemma_in_components` (4003), `lemma_different_(edges|nodes|faces)`
  (4019–4047), `lemma_planar_index_on_walkup_at_(isolated|edge_degenerate|
  degenerate)_dart` (4053–4426), `lemma_card_walkup_dart` (4432),
  `lemma_splitting_case_count_edges` (4440), `lemma_merge_case_count_edges`
  (4491), `lemma_walkup_count_(nodes|faces)` (4540–4584),
  `lemma_walkup_count_(splitting|not_splitting)_components` (4589–4636),
  `is_splitting_component` (4639, as `IsSplittingComponent`),
  `lemma_planar_index_on_nondegenerate` (4641), `lemma_desc_planar_index`
  (4705, as `planarIndex_le_edgeWalkup`), `lemmaBISHKQW` (4721, as
  `planarIndex_le_walkups`), **`lemmaFOAGLPA`** (4741, as
  `planarIndex_le_zero`, by induction on the dart count), and
  **`lemmaSGCOSXK`** (4771, as `planar_walkup`).

Explicitly skipped in this range:
- 4017 `lemma_card_eq_reflect`: triviality.
- 4790 onwards (double walkups, convolutions, `iso`, ...): next block.

Coverage (block 7, convolution / Moebius contour basics):
- Convolution (4793–4935, complete): `convolution_rep` (4793, as
  `mul_self_eq_one_iff_eq_inv`), `convolution_inv` (4801),
  `convolution_belong` (4816, as `PermutesOn.mul_self_eq_one_iff`),
  `edge_convolution` (4834), `edge_map_convolution` (4843),
  `lemma_convolution_evaluation` (4850), `lemma_orbit_of_size_2` (4869),
  `NODE_OF_SIZE_2` (4895), `power_permutation_outside_domain` (4905),
  `lemma_(node|face)_exception` (4915–4925), `lemma_simple_hypermap`
  (4927, as `Simple.apply`).
- Moebius contour basics (4939–5058): `is_Moebius_contour` (4941),
  `lemma_contour_in_dart` (4943), `lemma_darts_in_contour` (4964, with
  the point set written as the image of `Finset.range`), `lemma_first_
  dart_on_inj_contour` (4975), `lemma_darts_on_Moebius_contour` (5006),
  `lemma_Moebius_contour_points_subset_darts` (5029),
  `lemma_darts_is_Moebius_contour` (5045),
  `lemma_point_(not_)in_support_of_sequence` (5053–5058).
- Path shifting/joining (5174–5276): `shift_path` (5174),
  `lemma_shift_contour` (5178), `lemma_shift_inj_contour` (5191),
  `join` (690, as `joinPaths`) with its evaluations, `lemma_join_contours`
  (5204), `lemma_join_inj_contours` (5237), `is_glueing` (653, as
  `IsGlueing`), `lemma_glue_inj_contours` (5249),
  `concatenate_two_contours` (5257),
  `concatenate_two_disjoint_contours` (5266). The join/glue injective
  lemmas are re-proved directly via `isInjContour_iff`'s pairwise
  characterization, bypassing the skipped `is_inj_list` machinery.
- `lemma_one_step_contour` (5353, as `oneStepContour_iff`),
  `lemma_only_one_orbit` (5360), `lemma_only_one_component` (5383).

Explicitly skipped in this range:
- 5061–5173 `lemma_eliminate_dart_ouside_Moebius_contour`: walkup
  preservation of Moebius contours (~110 lines); left for the Jordan
  chain block.
- 5279–5352 `lemmaQZTPGJV` (contour-to-injective-contour extraction):
  needed only by the Jordan curve theorem; left for that block.
- 5406–5626 `lemma_minimum_Moebius_hypermap` (order-3 Moebius
  hypermap): large standalone construction; left for the Jordan chain.
- 5627 onwards (`dart_face_walkup`, node/face walkup map lemmas,
  `lemmaLIPYTUI`): the combinatorial Jordan curve theorem chain; next
  block(s).
- 9614+ `iso` (hypermap isomorphism): far ahead in the file; will be
  reached in file order.

Coverage (block 8, walkup contour preservation and elimination):
- `lemma_eliminate_dart_ouside_Moebius_contour` (5061, as
  `isMoebiusContour_edgeWalkup_of_not_mem_support`; the HOL label-tactic
  case analysis is factored through three key lemmas converting
  node/face map relations across the walkup seam).
- `lemmaQZTPGJV` (5279, as `exists_injContour_of_isContour`: every
  contour refines to an injective contour with the same endpoints).
- Face/node walkup facts (5627–5689): `dart_(face|node)_walkup`
  (5629/5662, `rfl` under the structure encoding),
  `lemma_card_(face|node)_walkup_dart` (5636/5669),
  `face_map_face_walkup` (5641), `node_map_face_walkup` (5652),
  `node_map_node_walkup` (5675), `face_map_node_walkup` (5683) — these
  are literally `edgeMap_walkup`/`nodeMap_walkup`/`faceMap_walkup`
  instantiated at `shift H`/`shift (shift H)`, one line each.
- `lemma_face_walkup_second_segment_contour` (5691, as
  `isInjContour_faceWalkup_shift`), `lemma_face_walkup_eliminate_dart_
  on_Moebius_contour` (5774, as `isInjContour_faceWalkup_eliminate`),
  `lemma_node_walkup_second_segment_contour` (5888, as
  `isInjContour_nodeWalkup_shift`), `lemma_node_walkup_eliminate_dart_
  on_Moebius_contour` (5969, as `isInjContour_nodeWalkup_eliminate`).
  Seam avoidance is driven by the new `ne_of_pairwise` helper on the
  injective path.

Explicitly skipped in this range:
- 5406–5626 `lemma_minimum_Moebius_hypermap`: still open (belongs with
  the Jordan applications).
- 6080–6696 `lemmaLIPYTUI` (the combinatorial Jordan curve theorem):
  the ~615-line multi-case induction; all its prerequisites up to this
  line are now ported, the theorem itself is the next block's target.

Coverage (block 9, the combinatorial Jordan curve theorem):
- `lemma_minimum_Moebius_hypermap` (5406, as
  `not_planar_of_Moebius_contour_card_three`: a hypermap with 3 darts
  carrying a Moebius contour is non-planar — the three-step analysis
  forces `f (p 2) = p 0`, all three orbits and the component fill the
  dart set, giving `1+1+1 = 3+2·1`).
- **`lemmaLIPYTUI`** (6080, as `Hypermap.not_exists_isMoebiusContour_of_planar`:
  planar hypermaps carry no Moebius contour). Ported completely, with
  the four case branches factored out as standalone theorems:
  - `isMoebiusContour_nodeWalkup_branch` / `isMoebiusContour_faceWalkup_branch`
    (the `m < t` cases; the shorter Moebius contour on the walkup is
    `concatenate_two_disjoint_contours` of the two eliminate segments,
    indices `m, t-1`),
  - `isMoebiusContour_nodeWalkup_branch_eq_f` /
    `isMoebiusContour_faceWalkup_branch_eq_n` (the `m = t > 1` cases,
    single shifted segment, indices `m-1, m-1`),
  - `isMoebiusContour_nodeWalkup_branch_one_f` /
    `isMoebiusContour_faceWalkup_branch_one_n` (the `m = t = 1, 2 < k`
    cases, concatenate with the length-0 tail segment, indices `1, 1`),
  - the `k = 2` case closes via `not_planar_of_Moebius_contour_card_three`;
  - the `support ≠ darts` case closes via
    `isMoebiusContour_edgeWalkup_of_not_mem_support` + the induction.

Coverage (block 10, loop theory and `iso` prerequisites, 6699–7757):
- `loop` type (6699, as `structure Loop`: dart `Finset` + cyclic permutation
  filling it) and its API: `invMap`/`card`/`preCard` (6715–6723),
  `is_loop` (6726, as `Loop.IsLoopOf`), `path_of_loop` (6730, as
  `Loop.pathOf`), `lemma_transitive_permutation` (6775, as
  `Loop.eq_orbitMap_of_mem`), `lemma_card_dart_of_loop` (6785, as
  `Loop.card_pos`), `lemma_order_loop_map` (6802, as `Loop.pow_card_eq_one`),
  `lemma_congruence_on_loop` (6816, as `Loop.congruence`), inverse/fix
  lemmas (6824–6864), `lemma_loop_map_power_representation` (6871, as
  `Loop.exists_pow_apply`), `loop_index` (6889, as `Loop.index` via
  `Classical.choose`) + `determine_loop_index` (6917), membership lemmas
  (6892–6913), `support_loop_sub_dart` (6931, as
  `Loop.darts_subset_of_isLoopOf`), `lemma_loop_contour` (6953, as
  `Loop.isContour_pathOf`), `lemma_inj_path_of_loop` (6964, as
  `Loop.injOrbit_iff_le_preCard`), `let_order_for_loop` (6984, as
  `Loop.isInjContour_pathOf`).
- samsara (7003–7232): `lemma_list_loop_map`/`samsara` (7003/7019) are
  implemented directly as `Loop.samsara` (with `samsaraInv`/`samsaraPerm`),
  bypassing HOL's SKOLEM `new_specification`; `samsara_formula` (7021, as
  `Loop.samsara_apply`), `evaluation_samsara` (7033, as
  `Loop.samsara_apply_last`/`samsara_apply_of_lt`), `lemma_suc_mod` (7124)
  inlined into `lemma_from_index` (7133, as `Loop.from_index` + mirrored
  `Loop.from_index'`), `lemma_permutes_via_surjetive` (7048) bypassed by the
  direct two-sided inverse construction, `lemma_samsara_permute` (7141, as
  `Loop.samsaraPerm_permutes`), `lemma_samsara_power` (7163, as
  `Loop.samsaraPerm_pow_apply`), `lemma_generate_loop` (7181, as
  `Loop.ofPath`), `lemma_make_contour_loop` (7197, as
  `Loop.isLoopOf_ofPath`), `lemma_dart_loop_via_path` (7217, as
  `Loop.darts_eq_pathSupport_pathOf`), `lemma_in_dart_of_loop` (7227, as
  `Loop.mem_darts_iff_mem_pathSupport`).
- `lemmaILTXRQD` (7235, as `Hypermap.first_last_step_exclusive`: for a loop
  `L` and an injective contour of length `k ≥ 2` touching `L` only at its
  endpoints, with no Moebius contours, a node-first step forbids a
  face-last step and vice versa; both branches build a Moebius contour via
  `concatenate_two_contours`).
- face/node loop facts (7465–7555): `inj_orbit_imp_inj_face_contour`
  (as `isInjContour_faceContour_of_injOrbit`), `lemma_inj_face_contour`,
  `lemma_face_cycle` (`pow_card_face_apply_self`),
  `lemma_orbit_inverse_map_eq` (7483, as `PermutesOn.orbitMap_symm`),
  `inj_orbit_imp_inj_node_contour`, `lemma_inj_node_contour`,
  `lemma_node_cycle` (`pow_card_node_apply_self`), `lemma_node_inverse_cycle`
  (`pow_card_node_symm_apply_self`), `lemma_node_contour_connection`
  (`nodeContour_connection`), `lemma_via_inverse_node_map`
  (`exists_pow_nodeMap_symm_apply_of_mem_node`).
- `lemmaICJHAOQ` (7557, as
  `Hypermap.not_exists_face_step_contour_meeting_node`): no contour of
  length ≥ 1 leaves a loop with a face step, ends on a different node, and
  meets the loop again on that node (Moebius-free hypermaps). Both `num_WOP`
  minimal-index choices are `Nat.find`; the final step applies
  `first_last_step_exclusive` directly instead of re-deriving a Moebius
  contour.

Coverage (block 11, atoms and normal loop families, 7758–8543):
- atom theory (7758–8118): `is_node_going` (7760, as `Hypermap.IsNodeGoing`),
  `atom` (7767, as `Hypermap.atom`), `atom_reflect`/`atom_sym`,
  `lemma_transitive_going`/`lemma_on_way_going`/`lemma_second_on_way_going`
  (as `IsNodeGoing.trans`/`on_way`/`second_on_way`), `atom_trans`,
  `lemma_atom_sub_loop` (`atom_subset_darts`), `lemma_atom_out_side_loop`
  (`atom_eq_singleton_of_not_mem`), `lemma_atom_sub_node`
  (`atom_subset_node`), `lemma_atom_finite` (`atom_finite`),
  `lemma_identity_atom` (`atom_eq_of_mem`), `lemma_atom_absorb_quark`/
  `lemma_second_absorb_quark` (`map_mem_atom_of_eq_node_symm`/
  `invMap_mem_atom_of_eq`), `lemma_border_of_atom` (8047, as
  `exists_border_of_atom`). `loop_map_and_loop_darts`/
  `inv_loop_map_and_loop_darts` (8043/8045) are subsumed by
  `Loop.map_permutes`; HOL's `power_inverse_element_lemma` is ported as
  `PermutesOn.exists_pow_apply_eq_inv_pow`.
- normal families (8120–8383): `is_normal` (8122, as
  `Hypermap.IsNormalFamily` on `Set (Loop α)` — `Finset` impossible, no
  `DecidableEq (Loop α)`), `lemm_nornal_loop_sub_dart`
  (`darts_subset_darts_of_isNormalFamily`), `atoms_of_family`/`darts_of_family`
  (`atomsOfFamily`/`dartsOfFamily`, the latter defined directly by the
  existential characterization), `lemma_in_loop`/`lemma_in_dart`,
  `lemma_support_and_atoms` (`dartsOfFamily_eq_sUnion_atomsOfFamily`; HOL's
  `is_normal` hypothesis is unused and dropped), `lemma_finite_support`
  (`dartsOfFamily_subset_darts` + `dartsOfFamily_finite`),
  `lemma_in_support(2)` (`mem_dartsOfFamily(_iff)`), `lemma_node_in_support2`
  (`nodeMap_pow_mem_dartsOfFamily`), `lemma_loop_outside_node`
  (`not_darts_subset_node_of_isNormalFamily`), `disjoint_loops`
  (`IsNormalFamily.eq_of_mem_of_mem`), `atom_choice` (8287, as
  `Hypermap.atomChoice` via `Classical.choose`) + `first_unique_atom_choice`/
  `unique_atom_choice` (`atomChoice_of_not_mem`/`atomChoice_eq_atom`),
  `lemma_in_quotient` (`atom_mem_atomsOfFamily`), `lemma_finite_atoms_of_family`
  (`atomsOfFamily_finite`), `lemma_finite_normal_loops`
  (`isNormalFamily_finite_and_card_le`, via a choice function on the
  `dartsOfFamily` subtype and `Nat.card` accounting).
- head/tail of atom (8385–8543): `lemma_border_of_atom2` (as
  `exists_head_tail` + `headTailOfAtom_of_not_mem`), `head_of_atom`/
  `tail_of_atom` (8414, as `headOfAtom`/`tailOfAtom` via
  `headTailOfAtom` with `Classical.choose`), `lemma_unique_head_of_atom`/
  `lemma_unique_tail_of_atom` (`headOfAtom_eq`/`tailOfAtom_eq`),
  `head_of_atom_on_loop`/`tail_of_atom_on_loop`
  (`headOfAtom_mem_atom`/`tailOfAtom_mem_atom`).

Coverage (block 12, quotient maps and hypermap isomorphism, 8544–9684):
- margin lemmas (8544–8759): `change_to_margin` (`atom_eq_atom_margin`),
  `change_parameters` (`headTailOfAtom_congr`), `margin_in_loop`
  (`headTailOfAtom_mem_darts`), `lemma_map_loop_map` (8585/8983, duplicated
  in HOL, ported once as `map_eq_nodeMap_symm_of_map_mem_atom`),
  `value_loop_map_of_head_of_atom` (`map_headOfAtom_eq_faceMap`),
  `face_map_on_margin` (`faceMap_on_margin`), `node_map_on_margin`
  (`nodeMap_tail_eq_headOfAtom`/`nodeMap_symm_head_eq_tailOfAtom`),
  `node_map_free_loop` (`nodeMap_free_loop`).
- index arithmetic (8761–8981): `from_tail_of_atom`, `add_steps`
  (`index_add_index`), `add_steps_in_atom` (`index_add_index_in_atom`),
  `lemma_in_atom` (`pow_map_mem_atom_of_agree`; HOL's `is_loop` hypothesis
  unused, dropped), `atomic_particles` (the atom is the tail-to-head
  segment; HOL's `num_WOP` minimality was discarded by its own proof and
  likewise dropped), `atom_one_point`.
- quotient maps (9031–9326): `f_quotient`/`n_quotient` (9080/9082, as
  `fQuotient`/`nQuotient` defined via `atomChoice`, bypassing the SKOLEM
  `lemma_f_quotient`/`lemma_n_quotient`), `unique_f_quotient`/
  `unique_n_quotient` (`fQuotient_atom`/`nQuotient_atom`),
  `f_quotient_permute`/`n_quotient_permute` (`fQuotient_permutes`/
  `nQuotient_permutes`, stated as off-atoms identity + `∃!` preimage —
  HOL's `permutes` expanded).
- quotient hypermap (9330–9456): `Equiv.permOfUniquePreimage` (unique
  preimage ⟹ `Equiv.Perm`), `fQuotientPerm`/`nQuotientPerm`,
  `quotientPerm_inv_apply` (`e_quotient_permute` content; `e_quotient`
  (9330) is `faceMap⁻¹ * nodeMap⁻¹`, the `edgeMap` field),
  `quotientHypermap` (9342; darts = `atomsOfFamily` via
  `Set.Finite.toFinset`, needs `Classical.decEq (Set α)`),
  `quotientHypermap_spec` (9344), `atomChoice_self_mem` (9363),
  `atomChoice_mem_atomsOfFamily_iff` (9375), `atom_iff_eq_atomChoice`
  (9394), `atomChoice_eq_of_mem` (9408), `atomChoice_at_margin` (9430),
  `headTail_mem_atomChoice` (9447).
- isomorphism (9516–9684): `Iso` (9614; via `Set.BijOn`), `Iso.refl`
  (`I_BIJ`), `Iso.symm` (9617, needs `Nonempty α` — HOL types are always
  inhabited; inverse via `bijOnInvFun`), `Iso.trans` (9660, via
  `Set.BijOn.comp`). `COMPOSE_INJ`/`COMPOSE_SURJ`/`COMPOSE_BIJ`/`BIJ_INVERSE`
  (9518–9563) are subsumed by Mathlib's `Set.BijOn` API and `bijOnInvFun`.

Coverage (block 13, quotient faces/nodes, 9459–9514 + 9685–10000):
- `f_quotient_via_atom_choice`/`n_quotient_via_atom_choice` (9459/9474, as
  `fQuotient_via_atomChoice`/`nQuotient_via_atomChoice`),
  `e_quotient_via_atom_choice` (9489, as `eQuotientPerm_via_atomChoice`;
  stated for the quotient `edgeMap = fP⁻¹ * nP⁻¹` since `e_quotient` is not
  separately defined).
- quotient faces (9688–9825): `atoms_of_loop` (9688, as `atomsOfLoop`),
  `lemma_in_atoms_of_loop2` (`atom_mem_atomsOfLoop`), `lemma_atoms_of_loop_eq`
  (`atomsOfLoop_inj`), `lemma_atoms_of_loop_is_face` (9715, as
  `atomsOfLoop_eq_orbitMap_fQuotientPerm`), `lemma_atoms_of_loop_finite`
  (`atomsOfLoop_finite`), **`lemmaQuotientFace`** (9792, as
  `faceSet_quotient`: the quotient's faces are exactly the per-loop atom
  families), `lemmaQF` (9816, as `face_quotient_atom`). `lemma_sub_support`
  (9825) is Mathlib's `Set.subset_sUnion_of_mem`.
- quotient nodes (9829–10000): `support_node` (9829, as `supportNode`;
  carries the `IsNormalFamily` hypothesis since our `quotientHypermap`
  requires it), `lemma_node_sub_darts_of_family` (`node_subset_dartsOfFamily`),
  `lemma_in_node`/`lemma_in_node2` (`mem_node_iff`/`pow_nodeMap_mem_node`),
  `lemma_atom_choice_sub_node` (`atomChoice_subset_node`),
  **`lemma_QuotientNode`** (9944, as `node_quotient_atomChoice`: the
  quotient's node over `atomChoice x` is the `atomChoice`-image of
  `node H x`; core induction is `supportNode_atomChoice`, 9860),
  `lemma_in_QN` (`atomChoice_mem_node_quotient_iff`), `lemma_in_node3`
  (`mem_node_of_atomChoice_mem_node_quotient`).

Coverage (block 14, face collections, 10003–10641):
- infrastructure (10005–10276): `resPerm` (the restriction `res p s` as an
  `Equiv.Perm` when `p` is closed on `s`; `face_map_restrict` (10007)),
  `faceFinset` (faces as Finsets via `Set.Finite.toFinset`), `loopOfFace`
  (10053), `loopOfFace_darts` (`loop_of_face_rep`, 10057),
  `loopOfFace_invMap_apply` (`lemma_inverse_res`, 10065),
  `loopOfFace_map_pow_apply` (`power_res_face_map`, 10043),
  `loopOfFace_isLoop` (`loop_of_face_lemma`, 10096), `loopOfFace_congr`,
  `Loop.ext` (extensionality for loops; proof fields closed by
  `Subsingleton`), `edgeNondegenerate_iff` (`lemma_edge_nondegenerate`,
  10103), `isNormalFamily_faceCollection` (`normal_face_collection`,
  10106), `dartsOfFamily_faceCollection` (`lemma_support_face_collection`,
  10160), `faceCollection_finite_card` (`lemma_card_face_collection`, 10179;
  via a choice function on the `faceSet` subtype, as in block 11),
  the six inverse-in-face/node lemmas (10233–10273) via the shared
  `symm_pow_mem_orbitMap'`, `pow_faceMap_mem_face` (`lemma_in_face`, 10005).
  `SING_EQ` (10276) is Mathlib's `Set.singleton_eq_singleton_iff`.
- **`face_quotient_lemma`/`XWCNBMA`** (10278, as
  `iso_quotientHypermap_faceCollection`): for edge-nondegenerate `H` whose
  faces are node-split, `atomChoice` over the face collection is everywhere
  singleton and `H` is isomorphic to its face quotient
  (`Iso` with `fun x => {x}`).
- `final_quotient_faces` (10412, as `finalQuotientFaces`), `set_one_point`
  (10414, as `eq_singleton_of_ncard_eq_one`; the `FINITE` hypothesis is
  implied by `ncard = 1` via `Set.ncard_eq_one`, dropped),
  `lemma_canonical_function` (10427, as `finalQuotientFaces_iff`),
  **`lemmaSTKBEPH`** (10498, as `faceCollection_eq_and_iso_of_card_le`:
  card comparison ⟹ `NF = faceCollection H` ∧ `H Iso quotient`; the
  `S = faceCollection` step is the card chain, `S = NF` is direct subset
  antisymmetry via `disjoint_loops`).

Coverage (block 15, complement contours, 10643–11173):
- definitions: `is_no_double_joins` (10647, as `IsNoDoubleJoins`; consumed
  by the restricted-hypermap theory of block 16), `complement_index`
  (10652, as `complementIndex`), `complement0` (10656, as
  `complementAux`, a level-indexed path) and `complement` (10662, as
  `complementPt`, the diagonal point `complementAux x n n`; the contour is
  `fun i => complementPt x i`). HOL's `join` (690) was already ported in
  block 8 as `joinPaths`.
- node nondegeneracy arithmetic: `lemma_node_nondegenerate` (10664, as
  `nodeNondegenerate_two_le`), `lemma_in_node1` (10680, as
  `nodeMap_mem_node_of_mem_node`).
- complement-index monotonicity: `lemma_increasing_index_one` (10685, as
  `complementIndex_lt_succ`), `lemma_increasing_index` (10705, as
  `complementIndex_lt_of_lt`, plus the ≤ variant), `lemma_lower_bound_index`
  (10718, as `le_complementIndex`).
- prefix stability of `complement0`: `lemma_segment_complement` (10725, as
  `complementAux_segment` — proved by joining at the pivot with
  `joinPaths_apply_le`, simpler than HOL's well-founded recursion),
  `lemma_indepentdent_complement`/`lemma_evaluation_complement`
  (10756/10769, unified as `complementPath_eq_aux_of_le_ci`).
- pure strictly-increasing-sequence theory: `lemma_inc_monotone`,
  `lemma_inc_injective`, `lemma_inc_not_decreasing` (10782–10814, as
  `strictInc_lt_iff`/`strictInc_eq_iff`/`strictInc_le_iff`),
  `lemma_num_partition` (10817, as `strictInc_partition` — via
  `Nat.find` minimality instead of HOL's `num_MAX`/`num_WOP`),
  `index_representation` (10880, as `exists_add_between`),
  `lemma_num_partition2` (10890, as `strictInc_partition₂`).
- **`lemma_complement_path`** (10920): split into
  `complementPath_compIndex_eval` → `complementPt_compIndex_eval` (pivot
  evaluation), `complementPt_compIndex_succ_eval` (post-pivot evaluation),
  `faceMap_complementPt_pivot` (`faceMap` steps across a pivot; uses the
  Plain identity `nodeMap = edgeMap * faceMap.symm`),
  `complementPt_add_eval` (intra-segment evaluation along
  `nodeMap.symm`) and `isContour_complementPt`. The contour proof needs
  only the two disjuncts of `one_step_contour`: pivots are `faceMap` steps,
  intra-segment points are trivially `nodeMap.symm` steps.
- generic helpers (root level): `strictInc_*` strictly-increasing sequence
  theory, `Perm.symm_pow_pred_apply` (the `p ^ n x = x` ⟹
  `p⁻¹^(n-1) x = p x` pattern behind `LT_SUC_PRE`-style arguments),
  power-cancellation forms and `orbitMap_pow_inj` (window injectivity on
  an orbit, used to kill coincidences against `CARD` bounds).
- **`lemma_inj_complement`** (11014, as `isInjContour_complementPt`):
  injectivity of the complement path up to
  `PRE (complementIndex x (CARD (face x)))`. Coincidences are trapped by
  `simple_hypermap` (`node ∩ face = {dart}`) after showing the candidate
  point lies in both orbits, then killed by orbit-window injectivity on
  the face or node orbit.

Coverage (block 16, restricted hypermaps / final loops / split condition,
11174–11858):
- definitions: `is_restricted` (11174, as `IsRestricted`, with the HOL
  `GET_*` destructuring macros as dot-accessors), `final_loops` (11177, as
  `finalLoops`), `darts_in_final_loops` (11180, as `dartsInFinalLoops`),
  `is_split_condition` (11410, as `IsSplitCondition`), `hyp'S` (11472, as
  `hypS`, an image of `Set.Icc`), `hyp'y`/`hyp'z` (11505/11779, as
  `hypY`/`hypZ`), `empty_flagged`/`s_flagged` (11488/11496, as
  `EmptyFlagged`/`SFlagged`), `is_marked` (11747, as `IsMarked`, with the
  normal-family proof hoisted to a parameter because `quotientHypermap`
  consumes it).
- final-loop membership: `is_in_darts_in_final_loops`,
  `lemma_in_darts_in_final_loops`, `lemma_not_in_darts_in_final_loops`
  (11184–11199); `lemma_power_final_loops_loop_map` (11215),
  `lemma_true_loop1`/`lemma_true_loop` (11225/11266, as
  `mem_finalLoops_iff_pow_eq`/`mem_finalLoops_iff_darts_eq`).
- loop-map dichotomy: `lemma_loop_map_on_normal_loop`,
  `lemma_loop_map_exclusive`, `lemma_head_of_atom_via_restricted`,
  `lemma_tail_of_atom_via_restricted`, `lemma_tail_of_atom`,
  `lemma_singleton_atom` (11306–11381, as
  `loopMap_eq_faceMap_or_nodeMap_symm`, `loopMap_eq_faceMap_iff`,
  `headOfAtom_eq_self_iff`, `tailOfAtom_eq_self_iff`,
  `tailOfAtom_eq_iff_of_mem_atom`, `atom_eq_singleton_iff`).
- Skolem functions: `hyp'm` (11442, as `hypM` via `Classical.choose` on
  `exists_hyp_m`, mirroring HOL's `new_specification`; the strengthened
  induction replaces HOL's `num_WF` contrapositive), `hyp'p` (11745, as
  `hypP` via `Nat.findX` on the least face-return of `hyp'y`).
- bounds: `lemma_bound_hyp_m` (11444, as `hypM_lt_face`, division-modulo
  reduction along `pow_card_face_apply_self`), `lemma_congruence_on_face`
  (11467), `lemma_loop_eq_face` (11507, as `darts_eq_face_of_period`),
  `lemma_hyp_m_and_length_atoms_of_loop` (11664, as
  `hypM_lt_atomsOfLoop`; the two cases follow HOL but are reorganized as:
  singleton-atom collapse violating the loop-map dichotomy, and orbit
  periodicity `atom L x = atom L hyp'y` contradicting `on_hypY`).
- quotient-face contour: `lemma_face_contour_on_loop` (11562, as
  `faceContour_on_loop`, on `fQuotientPerm` rather than the quotient
  hypermap to keep rewriting syntactic), `lemma_atom_on_inside_dart`
  (11654), `lemma_on_hyp_y`/`lemma_on_hyp_z` (11522/11785, as `on_hypY`/
  `on_hypZ`), `lemma_yz_in_face` (11782), `lemma_marked_dart` (11755, as
  `marked_dart`), `lemma_split_marked_loop` (11772, as
  `split_marked_loop`).
- HOL's `CONJ3`/`CONJ4` tactic abbreviations (11558–11560) have no Lean
  counterpart.

Coverage (block 17, loop separation / hyp'q, 11854–12307; block 18, the
transform machine, 12308–13575 — **the whole book, 100%**):
- `lemmaLoopSeparation` (11854, as `loopSeparation`), `lemmaHQYMRTX`
  (11865, as `hqymrtx`, the 270-line planarity argument), `lemma_hyp_q`
  (12127, as `exists_hyp_q` + `hypQ`/`hypQ_spec`), `lemmaParameters`
  (12217, as `parameters`).
- transform machine: `path1/card1/path2/card2_transform` (12308–12316,
  as `path1Transform`/`card1Transform`/`path2Transform`/`card2Transform`),
  `lemma_path1/2_transform_loop` (12326/12452, as
  `path1Transform_loop`/`path2Transform_loop`), `lemma_complement_index`
  (12375, as `exists_complementIndex_decomp`), `reduce_exponent` (12395,
  as `pow_symm_pow_cancel`), `lemma_on_adding_darts` (12404, as
  `on_adding_darts`), `loop1/loop2/family_transform` (12318–12546, as
  `loop1Transform`/`loop2Transform`/`familyTransform`, with
  `Loop.ofPath` consuming the injectivity proof), `lemma_on_loop1/2_
  transform` (12550/12598, as `on_loop1Transform`/`on_loop2Transform`),
  `lemma_in_couple` (12548, inlined via `Set.mem_insert_iff`),
  `lemma_node_outside_darts_of_family` (12659, as
  `node_outside_dartsOfFamily`), `lemma_in_loop1/2_transform(_2)`
  (12677–12865, as `mem_loop1Transform_iff`/`mem_loop2Transform_iff` +
  the two `_of_pow_*` corollaries), `lemma_disjoint_new_loops` (12869, as
  `transform_index_sum` + `disjoint_new_loops`; the four collision cases
  use window injectivity on the loop orbit, node transport with
  `hyp'p`, and the `simple` singleton with nodeContour injectivity),
  `lemma_normal_family_transform` (13152, as `normal_family_transform` —
  **AQIUNPP1**, the chapter's main theorem).
- `square_edge_convolution` (13486) had already been ported as
  `plain_iff_node_face_mul_apply` (4843).  Lines 13496–13575 are aliases
  (`AQIUNPP1`, `lemma_card_inverse_map_eq` = `lemma_orbit_inverse_map_eq`,
  already ported as `PermutesOn.orbitMap_symm`) and renaming comments.

Type correspondences (HOL Light ↦ Lean 4):
- `(A)hypermap` (a 4-tuple carrying `FINITE`/`permutes` side conditions,
  `hypermap.hl`:83–93) ↦ `structure Hypermap` with a `Finset` of darts and
  `Equiv.Perm` maps.  Bijectivity is built into `Equiv.Perm`, so HOL's
  `f permutes s` (identity outside `s` + unique preimage) reduces to
  `PermutesOn f s`, the pointwise-identity-outside-`s` condition.
- composition `f o g` and identity `I` on `A → A` ↦ multiplication `f * g`
  and `1` in `Equiv.Perm α` (`Equiv.Perm.mul_apply : (f * g) x = f (g x)`);
  hence `edge_map H o node_map H o face_map H = I` ↦
  `edgeMap * nodeMap * faceMap = 1` (a global equality of permutations,
  which implies the dartwise version used in later Flyspeck files).
- `f POWER n` (`hypermap.hl`:36) ↦ `(f ^ n : Equiv.Perm α)`;
  `addition_exponents`/`multiplication_exponents` are then `pow_add`/`pow_mul`.
- `orbit_map f x` (a HOL set of iterates) ↦ `orbitMap f x : Set α`;
  finiteness is recovered from `PermutesOn` (`orbitMap_finite`).
- `CARD` of a set of sets ↦ `Set.ncard` (all sets involved are finite here).
- `dart H` (the dart *set*) ↦ `H.darts`.

Design choices (deviating from the task sketch where noted):
- `Hypermap` carries `[DecidableEq α]` as suggested; the instance is not
  used by the fields themselves but by `res` and by later computational
  lemmas (decidable `Finset` membership).
- Orbits and component sets are `Set`-valued (not `Finset`-valued) to keep
  the definitions noncomputable-free and order-agnostic; finiteness is
  provided as separate lemmas (`orbitMap_finite`, `edgeSet_finite`, ...).
-/
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card.Arithmetic

import Kepler.Text.Hypermap.Part01
import Kepler.Text.Hypermap.Part02
