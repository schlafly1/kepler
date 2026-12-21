# How the packing chapter was proved, stage by stage

This is the working log of the port of the first half of Flyspeck's main statement (the Kepler
conjecture holds if there is no contravening packing), kept for reference. It was written as
the work went on: where it says that a statement is not proved, a later stage proves it, and
stage 52 proves the last one, `OXLZLEZ_concl`. File names are those of `formal/KeplerSample`.

2. The first half of Flyspeck's main statement: the Kepler conjecture holds if there is no
   contravening packing (the packing chapter of the proof). It has two steps.
   `kepler_conjecture_of_parts` (`KeplerSample/FirstHalf.lean`) proves the Kepler conjecture
   from the nonlinear inequalities, the classification, and the two statements
   `PackingChapterMainConclusion` and `FCDJDOT_concl`. The second is proved (`fcdjdot`,
   `KeplerSample/CellProof.lean`): `KeplerSample/Fcdjdot.lean` reduces it to six smaller
   statements, proved in `ScriptLMax.lean`, `Perturb.lean`, `Fnjlbxs.lean`, and, for the last
   two (counting spheres), in `CountSum.lean` and the files `Cell*.lean`. The first,
   `PackingChapterMainConclusion` (the packing chapter itself), is reduced in
   `KeplerSample/PackOuter.lean` to `MarchalConclusion`: a saturated packing in which the
   inequality of `lmfun` holds at every point has a negligible FCC-compatible function.
   `KeplerSample/Upfzbzm.lean` (with the definitions of Marchal's cells in
   `KeplerSample/PackDefs.lean`) reduces that to seven statements of the packing chapter.
   Five are proved: `FiniteMcellSet_concl` (`KeplerSample/CellFinite.lean`), `KIZHLTL1_concl`
   (`KeplerSample/Kizhltl1.lean`), `KIZHLTL2_concl` (`KeplerSample/Kizhltl2.lean`),
   `KIZHLTL4_concl` (`KeplerSample/Kizhltl4.lean`) and `SumGammaX_concl`
   (`KeplerSample/SumGamma.lean`). Two are not: `OXLZLEZ_concl`
   (the cell cluster inequality) and `TSKAJXY_concl`; both are from the nonlinear
   inequalities. `kepler_conjecture_of_two` has them as
   its only hypotheses beside the nonlinear inequalities and the classification.
   Towards them, the Rogers simplices are shown to cover each Voronoi cell (`GLTVHUM`,
   `KeplerSample/Gltvhum.lean`) and to overlap in null sets (`DUUNHOR`, `rogers_inter_null`,
   `KeplerSample/Duunhor.lean`). The Marchal cells of a list cover its Rogers simplex
   (`SLTSTLO1`, `KeplerSample/Sltstlo.lean`), and off a null set
   each point of the simplex is in exactly one of them (`SLTSTLO2`, `KeplerSample/Sltstlo2.lean`).
   The lemmas on the rearrangements of a list with `hl ul < √2` are proved (`YIFVQDV`,
   `WQPRRDY`, `KSOQKWL`; `KeplerSample/Yifvqdv.lean`, `KeplerSample/Wqprrdy.lean`).
   Stage 15: a cell does not change when the first `i` points of its list are rearranged
   (Flyspeck's `RVFXZBU`), and two cells `mcell i V ul`, `mcell j V vl`, `i, j ≤ 4`, that meet in a
   set that is not null are the same cell, with `i = j` (Flyspeck's `AJRIPQN`;
   `KeplerSample/Rvfxzbu.lean`, `KeplerSample/Ajripqn1.lean`, `KeplerSample/Ajripqn.lean`). The
   statements `RVFXZBU1`, `RVFXZBU2` of Flyspeck's `pack_concl.hl` are not proved in that form,
   here or in Flyspeck.
   Stage 16: `KIZHLTL1`, the volumes of the cells in a ball against the volumes of the Voronoi
   cells of the points in the ball (`KeplerSample/Kizhltl1.lean`).
   Stage 17: `KIZHLTL2`, the number of points of the packing in a ball against the solid angles
   of the cells in the ball. The vertices `VX V X` of a cell that is not null are the points of
   the packing in the cell (`VX_eq`), a cell is a cone near each of them (`mcell_radial`), and
   the solid angles at a point add up to at least `4 π` (`sol_sum_ge`).
   Stage 18: `KIZHLTL4`, the angles of the cells at their edges against the sums of `lmfun` at
   the points of the packing. A cell is a wedge near the middle of an edge, so that its angle
   `dihX` is a volume (`dihX_vol`); this gives that `dihX` is symmetric and does not depend on
   the choice in `cell_params_d`, and that the angles at an edge add up to at most `2 π`
   (`dihX_sum_le`).
   Stage 19: `SUM_GAMMAX_LMFUN_ESTIMATE`, the sum of `gammaX` over the cells in a ball from
   the cell cluster inequality and `TSKAJXY`. The `gammaX` of a cell is the sum of its terms
   in the clusters of its critical edges (the terms `beta_bump_v1` cancel in each cell); the
   clusters that are not in the ball have an edge near the sphere, and their terms are
   bounded below by a constant times `r ^ 2`.
   Stage 20: `TSKAJXY` for the null cells, the 0-cells and the 1-cells
   (`KeplerSample/Tskajxy1.lean`). `TSKAJXY_of_234` gives `TSKAJXY_statement` from the same
   statement for the cells `mcell k V ul` with `2 ≤ k ≤ 4` that are not null (`TSKAJXY_234`,
   not proved; it is there that the nonlinear inequalities are used).
   Stage 21: the volume, the solid angles and the dihedral angles of a tetrahedron from its
   six edges (`vol_tetra_y`, `sol_tetra_y`, `dihV_dih_y`), and with them `gammaX` of a 4-cell
   as the function `gamma4fgcy` of the nonlinear inequalities (`gammaX_four_cell`).
   Stage 22: the inequality for the 4-cells (`gammaX_four_nonneg`), from the nonlinear
   inequalities `TSKAJXY-*`: a 4-cell that is not null and has no critical edge has
   `gammaX ≥ 0`. So `TSKAJXY_concl` now follows from the statement for the 2-cells and the
   3-cells alone (`TSKAJXY_23`, not proved; `TSKAJXY_of_23`).
   Stage 23: the 3-cells. `gammaX` of a 3-cell is the function `gamma3f` of the three edges
   of its triangle (`gammaX_three_cell`), that function is `√Δ` times the function of the
   nonlinear inequalities `QZECFIC` (`gamma3f_factor`), and so a 3-cell that is not null has
   `gammaX ≥ 0` (`gammaX_three_nonneg`). `TSKAJXY_concl` now follows from the statement for
   the 2-cells alone (`TSKAJXY_2`, not proved; `TSKAJXY_of_2`).
   Stage 24: measure theory for the 2-cells, which are wedges of two opposite circular cones.
   A wedge cuts from a solid of revolution about its axis the part `θ / (2π)` of the volume
   (`vol_wedge_rev`); the volume of a solid of revolution by slices (`vol_rev`), and with it
   the volumes of the two cones and of a spherical sector (`vol_dcone_std`, `vol_sector_std`).
   Stage 25: the 2-cells. A 2-cell is a wedge of two opposite circular cones (`dcw_facts`),
   so `gammaX` of it is its angle times the function of the inequalities `GRKIBMP`
   (`gammaX_two_cell`), which is not negative when the edge is not critical. With the stages
   20 to 23 this proves `TSKAJXY` (`TSKAJXY : TSKAJXY_concl`) from the nonlinear inequalities.
   Stage 26: the cell cluster inequality `OXLZLEZ`, the last statement of the first half
   that is not proved, begins.  Its combinatorial part is done: for periodic data with the
   properties `BoolModel`, `BoolPrep`, `RealModel` the sum of `gg` over a period is not
   negative (`Oxl.GRHIDFA`).  Not proved yet: that the cells around a critical edge give
   such data (`packing/OXLZLEZ3.hl`, with `leaf_cell.hl`, `REUHADY.hl`, `GRUTOTI.hl`).
   Stage 27: the first two geometric facts for `OXLZLEZ`.  The cell cluster inequality
   follows from an estimate for the cells at each critical edge (`cluster_reduce`), and the
   angles of the cells at an edge with `hl [u, v] < √2` add up to `2π` (`dihX_sum_eq`).
   Not proved yet: the leaves at a critical edge, their cyclic order, and that the cells
   between them have the properties `BoolModel`, `BoolPrep`, `RealModel`.
   Stage 28: the form of the cells at an edge.  A cell with the edge `{u, v}` is a 2-, 3-
   or 4-cell of a list that begins with `u`, `v` (`edge_cell_form`), its angle is the
   angle of that list (`dihX_form`), a 3-cell has a leaf and a 4-cell has two
   (`leaf_of_three`, `leaf_of_four`), and the 2-cells at a critical edge have terms that
   are not negative (`two_cell_term`, from the inequality `GRKIBMP A V2`).  Not proved
   yet: the cyclic order of the leaves and the estimates for the 3-cells and 4-cells.
   Stage 29: the cells at an edge as wedges.  Near the middle of the edge a cell is a
   wedge between two half planes at the edge (`cell_localWedge`); the open wedges of two
   different cells do not meet (`edge_cells_disjoint`), and every direction from the edge
   is in the closed wedge of a cell (`edge_wedge_cover`).  Not proved yet: that a leaf has
   a 3-cell or a 4-cell on each side, the cyclic order of the leaves, and the estimates
   for the 3-cells and 4-cells.
   Stage 30: the cells at a leaf.  A leaf `[u, v, w]` has on each side of its plane a
   3-cell or a 4-cell of positive volume with the points `u`, `v`, `w` (`leaf_side`).
   The proof follows the Voronoi cell of the list `[u, v, w]`, a segment across the plane
   of the leaf, to its end on the given side.  Not proved yet: the cyclic order of the
   leaves, and the estimates for the 3-cells and 4-cells.
   Stage 31: the cells at an edge in the order of the azimuth angle.  Each cell has an
   oriented wedge from a first to a second half plane (`edge_cell_oriented`); the first
   half plane is determined by the cell (`owedge_start`); a cell whose first half plane is
   in the wedge of another cell, at its beginning or inside, is that cell
   (`owedge_eq_of_start`); and the half plane of a leaf is not inside the wedge of a cell
   (`leaf_not_inside`).  Not proved yet: the sorted list of the leaves with the blocks of
   cells between them, and the estimates for the 3-cells and 4-cells.
   Stage 32: the cells at an edge as intervals.  With the azimuth angle measured from a
   leaf, each cell at the edge is an interval of `[0, 2π]` of length `dihX`
   (`arc_bounds`); the intervals of different cells do not overlap (`arc_unique`); the
   angle of a leaf is not inside an interval (`arc_leaf`) and is the beginning of one and
   the end of another (`arc_leaf_pos`, `arc_leaf_neg`); different leaves have different
   angles (`az_leaf_inj`).  Not proved yet: the sorted list of the leaves with the blocks
   of cells between them, and the estimates for the 3-cells and 4-cells.
   Stage 33: the leaves of the 4-cells at an edge in cyclic order.  They are a finite
   set, listed by a function of period `n` in the order of the azimuth angle
   (`exists_leafEnum`); a 4-cell at the edge has positive volume (`four_cell_ok`), and the
   4-cell that begins at one leaf of the list ends at the next (`LeafEnum.four_next`).
   Not proved yet: the blocks of cells between consecutive leaves with their sums, and the
   estimates for the 3-cells and 4-cells.
   Stage 34: the blocks of cells between consecutive leaves.  The cells at the edge are
   divided into `n` blocks (`LeafEnum.block_cover`, `LeafEnum.block_idx`), so a sum over
   the cells is the sum over the blocks (`LeafEnum.block_sum_all`); the angles of the
   cells of a block add up to the angle between its two leaves (`LeafEnum.block_sum`); and
   a block with a 4-cell has no other cell (`LeafEnum.four_block`).  Not proved yet: the
   3-cells at the two ends of a block without a 4-cell, the data of the model
   (`Oxl.CC`) with its `BoolModel`, `BoolPrep` and `RealModel` clauses, and the estimates
   for the 3-cells and 4-cells.
   Stage 35: the data of the model.  Each block has a first cell at the leaf `f i` and a
   last cell at the leaf `f (i + 1)` (`cellA_form`, `cellB_form`), which in a block
   without a 4-cell are two different 3-cells; of two consecutive blocks, one has a
   4-cell (`four_or`).  `LeafEnum.cc` is the data `Oxl.CC`; `BoolPrep` holds for it
   (`cc_boolPrep`), `BoolModel` holds but for the clause `eta_small`, which is a
   hypothesis of `cc_boolModel`; the angles add up to `2π` (`cc_sum_azim`) and the sum of
   the model is the sum over the cells at the edge (`cc_sum_gg`).  Not proved yet: the
   clause `eta_small`, the clauses of `RealModel` other than the sum of the angles (the
   estimates for the 3-cells and 4-cells), and the case of an edge with no 4-cell.
   Stage 36: the assembly.  At a critical edge with no 4-cell every term is not negative
   (`no_leaf_nonneg`); otherwise `Oxl.GRHIDFA` applies to the data `LeafEnum.cc`.  So the
   cell cluster inequality follows from the estimates of the model
   (`OXLZLEZ_of_edgeModel : EdgeModel_concl → OXLZLEZ_concl`).  Not proved yet:
   `EdgeModel_concl`, that is the clauses of `Oxl.RealModel` for `LeafEnum.cc` (the
   estimates for the 3-cells and 4-cells from the nonlinear inequalities) and the clause
   `eta_small`.
   Stage 37: the circumradius of a leaf.  `hl [u, v, w]` of a leaf is the function
   `eta_y` of the three distances (`leaf_eta`), which is the form the nonlinear
   inequalities use; with the record `JSPEVYT` this gives the clause `eta_small`
   (`LeafEnum.cc_eta_small`).  The four clauses of periodicity of `Oxl.RealModel` are
   `cc_per_azim`, `cc_per_gg`, `cc_per_gg3a`, `cc_per_gg3b`.  Not proved yet: the other
   clauses of `Oxl.RealModel` for `LeafEnum.cc` but the sum of the angles, so
   `EdgeModel_concl` is still open.
   Stage 38: the blocks without a 4-cell.  Their cells are 2-cells and 3-cells with
   terms that are not negative (`LeafEnum.block_term_nonneg`), which gives the clauses
   `g3a_nonneg`, `g3b_nonneg` and `cell23` (`cc_g3a_nonneg`, `cc_g3b_nonneg`,
   `cc_cell23`).  Of the 33 clauses of `Oxl.RealModel`, 8 are proved for `LeafEnum.cc`
   (the four of periodicity, `sum_azim`, and these three); the other 25 are not, so
   `EdgeModel_concl` is still open.
   Stage 39: the critical weight of a cell.  A 2-cell at a critical edge has weight `1`
   (`two_cell_weight`); a 3-cell has weight `1 / wt3` of its three distances
   (`three_cell_weight`) and a 4-cell `1 / wt6` of its six distances
   (`four_cell_weight`), where `wt3` and `wt6` count the critical distances.  This is the
   form of the weight in the nonlinear inequalities.  No new clause of `Oxl.RealModel`
   is proved in this stage; 25 of the 33 are still open.
   Stage 40: the clause `cell3_008`.  For a 3-cell at a critical edge,
   `0.008 * dihX ≤` its term (`three_cell_008`), from the inequality of three real
   variables `cell3_008` (records `QZECFIC wt1`, `QZECFIC wt2 A`, `CIHTIUM`) and the form
   of `gammaX`, `dihX` and the weight of a 3-cell (`three_cell_data`,
   `three_cell_weight`); with the 2-cells this gives the clause for a block without a
   4-cell (`LeafEnum.cc_cell3_008`).  Of the 33 clauses of `Oxl.RealModel`, 9 are proved
   for `LeafEnum.cc`; the other 24 are not, so `EdgeModel_concl` is still open.
   Stage 41: the two end cells of a block without a 4-cell, in the form that the
   inequalities `PEMKWKU`, `TEWNSCJ`, `TXQTPVC`, `IXPOTPA` use: the term and the angle of
   each end cell as functions of the distances (`cellA_explicit`, `cellB_explicit`), and
   the lower bound `block_23_008` of the sum of the block.  No new clause of
   `Oxl.RealModel` is proved in this stage; 24 of the 33 are still open.  For the
   clauses `pema`, `pemb`, `tew`, `txq` there are two more facts to prove: the angle of
   the block is `dih_y` of the six distances of `u, v, f i, f (i + 1)`, and the
   circumradius of these four points is at least `√2` when the block has no 4-cell.
   Stage 42: these two facts (`block_dih`, `block_rad`).  No new clause of
   `Oxl.RealModel` is proved in this stage; 24 of the 33 are still open.
   Stage 43: the clauses `pema`, `pemb`, `tew` (`cc_pema`, `cc_pemb`, `cc_tew`), with
   the fourth length of a block (`block_y4`).  12 of the 33 clauses of `Oxl.RealModel`
   are proved for `LeafEnum.cc`; the other 21 are not, so `EdgeModel_concl` is still
   open.
   Stage 44: the clause `txq` (`cc_txq`).  This ends the clauses for blocks without a
   4-cell: 13 of the 33 clauses of `Oxl.RealModel` are proved for `LeafEnum.cc`; the
   other 20, all for blocks with a 4-cell, are not, so `EdgeModel_concl` is still open.
   Stage 45: a block with a 4-cell as functions of the six distances of
   `u, v, f i, f (i + 1)` (`four_sum`, `four_angle`, `four_cell_domain`), and the
   clauses `gckb` and `azim_c4`.  15 of the 33 clauses of `Oxl.RealModel` are proved for
   `LeafEnum.cc`; the other 18 are not, so `EdgeModel_concl` is still open.
   Stage 46: the clauses for quarters `gamma_qu`, `azim1`, `gaz4`, `gaz6`, `fhbv2`,
   `fhbv2'`.  21 of the 33 clauses of `Oxl.RealModel` are proved for `LeafEnum.cc`; the
   other 12 are not, so `EdgeModel_concl` is still open.
   Stage 47: the clauses `gamma_qx` and `g_qxd` for a 4-cell that is not a quarter.
   23 of the 33 clauses of `Oxl.RealModel` are proved for `LeafEnum.cc`; the other 10
   are not, so `EdgeModel_concl` is still open.
   Stage 48: the clauses `gaz9` and `azim2`.  25 of the 33 clauses of `Oxl.RealModel`
   are proved for `LeafEnum.cc`; the other 8 (`ox3q1h`, `quqy`, `quqy'`, `ztg4`,
   `gamma10`, `gamma11`, `gamma8`, `gamma8b`) are not, so `EdgeModel_concl` is still open.
   Stage 49: the clauses `gamma8` and `gamma8b`.  27 of the 33 clauses of `Oxl.RealModel`
   are proved for `LeafEnum.cc`; the other 6 (`ox3q1h`, `quqy`, `quqy'`, `ztg4`,
   `gamma10`, `gamma11`) are not, so `EdgeModel_concl` is still open.
   Stage 50: the clauses `quqy`, `quqy'`, `gamma10` and `gamma11`, for a 4-cell next
   to a 3-cell.  31 of the 33 clauses of `Oxl.RealModel` are proved for `LeafEnum.cc`;
   the other 2 (`ztg4`, `ox3q1h`) are not, so `EdgeModel_concl` is still open.
   Stage 51: the clause `ztg4`.  32 of the 33 clauses of `Oxl.RealModel` are proved
   for `LeafEnum.cc`; `ox3q1h` is not, so `EdgeModel_concl` is still open.
   Stage 52: the clause `ox3q1h`, from the merged inequality `ox3q1h_merge`.  All 33
   clauses of `Oxl.RealModel` are proved for `LeafEnum.cc`, so `EdgeModel_concl` and
   `OXLZLEZ_concl` are proved (`edgeModel`, `OXLZLEZ` in `EdgeModelProof.lean`), and with
   them every statement of the packing chapter: `kepler_conjecture_of_nonlinear` proves
   `KeplerConjecture` from `Flyspeck.TheNonlinearInequalities` and
   `Tame.TameClassification`.
   Stage 53: `Kepler/Skeleton.lean` uses it for `kepler_of_tame_and_nonlinear`, which
   was `sorry`.

