# Module Inventory and Theorem Map

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md)

This repository contains **212 Lean 4.36.0 `module` files** (21,089 physical lines total): [`Challenge.lean`](../Challenge.lean) (independent Mathlib-only specification), [`Solution.lean`](../Solution.lean) and its 209 imported proof modules under [`Cycles/`](../Cycles/), and [`Axioms.lean`](../Axioms.lean) (public type and axiom audit).

## Top-level entry points

| File | Lines | Role |
| --- | ---: | --- |
| [`Challenge.lean`](../Challenge.lean) | 999 | Standalone Mathlib-only specification of all definitions and 43 comparison targets |
| [`Solution.lean`](../Solution.lean) | 51 | Public proof entry point exporting all 43 targets (proves `uniform_windows`, `spin_vacuum`, `spin_thermal` directly) |
| [`Axioms.lean`](../Axioms.lean) | 338 | Executes `#check` on all 43 targets and `#print axioms` on 290 declarations |

## Proof modules under `Cycles/` (209 files)

### Core definitions and linear-algebra foundations (20 modules)

| Module | Lines | Key declarations |
| --- | ---: | --- |
| [`Cycles/Statement.lean`](../Cycles/Statement.lean) | 370 | `Coord`, `Site`, `Edge`, `Bit`, `Word` (+116 more) |
| [`Cycles/Probe.lean`](../Cycles/Probe.lean) | 46 | `Basis`, `Valid`, `chosen`, `gibbs`, `Jentry` (+6 more) |
| [`Cycles/Outcome.lean`](../Cycles/Outcome.lean) | 41 | `Layer`, `History`, `chance`, `law`, `observe` (+1 more) |
| [`Cycles/Kernel.lean`](../Cycles/Kernel.lean) | 73 | `matrix_series`, `matrix_series_entry`, `pow_intertwine`, `exp_intertwine`, `entries_pow_nonneg` (+3 more) |
| [`Cycles/Compression.lean`](../Cycles/Compression.lean) | 99 | `reindex_le`, `restricted_pow`, `offdiag_exp`, `compress` |
| [`Cycles/RealForm.lean`](../Cycles/RealForm.lean) | 81 | `sq_nn`, `sq_pos`, `move`, `twice`, `Projector` (+8 more) |
| [`Cycles/Least.lean`](../Cycles/Least.lean) | 48 | `residual` |
| [`Cycles/Modes.lean`](../Cycles/Modes.lean) | 117 | `sandwich_entry`, `trace_spectral`, `reframe`, `exp_spectral`, `exp_trace` (+12 more) |
| [`Cycles/Diagonal.lean`](../Cycles/Diagonal.lean) | 61 | `swap_double`, `symm_bound`, `diagonal_form` |
| [`Cycles/RankOne.lean`](../Cycles/RankOne.lean) | 51 | `frob`, `frob_zero`, `rank_one`, `outer`, `outer_form` (+2 more) |
| [`Cycles/Gap.lean`](../Cycles/Gap.lean) | 81 | `Gap`, `traceZ`, `Frame.boltzmann`, `Frame.energy`, `Frame.ortho` (+4 more) |
| [`Cycles/Band.lean`](../Cycles/Band.lean) | 51 | `overlap_one`, `extend_gap`, `frame_gap` |
| [`Cycles/Order.lean`](../Cycles/Order.lean) | 82 | `heat_symm`, `heat_form_nn`, `heat_mean`, `exp_tangent`, `heat_lower` (+4 more) |
| [`Cycles/TraceGap.lean`](../Cycles/TraceGap.lean) | 67 | `Frame.sub_ground`, `gap_by_trace`, `gap_term` |
| [`Cycles/Tensor.lean`](../Cycles/Tensor.lean) | 89 | `factor`, `tensor`, `tensors`, `multi`, `tensor_dot` (+7 more) |
| [`Cycles/Phase.lean`](../Cycles/Phase.lean) | 82 | `unit`, `unit_zero`, `unit_re`, `unit_abs`, `unit_plus` (+9 more) |
| [`Cycles/CFrame.lean`](../Cycles/CFrame.lean) | 101 | `n2`, `energy`, `n2_dot`, `n2_eq`, `n2_nn` (+11 more) |
| [`Cycles/CHeat.lean`](../Cycles/CHeat.lean) | 83 | `kernel`, `Frame.exp`, `overlap`, `unchanged`, `overlap_le` (+4 more) |
| [`Cycles/Rapid.lean`](../Cycles/Rapid.lean) | 86 | `Rapid`, `tendsto`, `add`, `const_mul`, `neg` (+9 more) |
| [`Cycles/Perron.lean`](../Cycles/Perron.lean) | 130 | `Symmetric`, `AtZero`, `Connects`, `represent`, `min_eigen_abs` (+1 more) |

### Microscopic hops, density selection, and thermodynamics (13 modules)

| Module | Lines | Key declarations |
| --- | ---: | --- |
| [`Cycles/Move.lean`](../Cycles/Move.lean) | 71 | `diff_flip`, `div_flip`, `number_charge`, `one_move` |
| [`Cycles/Box.lean`](../Cycles/Box.lean) | 145 | `diff`, `avg`, `half`, `smooth`, `Small` (+20 more) |
| [`Cycles/Variation.lean`](../Cycles/Variation.lean) | 132 | `tv`, `translate`, `tv_nn`, `tv_add`, `tv_step` (+13 more) |
| [`Cycles/Compensate.lean`](../Cycles/Compensate.lean) | 89 | `charge_step`, `terminal`, `global_terminal`, `compensate` |
| [`Cycles/Lower.lean`](../Cycles/Lower.lean) | 116 | `period_pos`, `vol_pos`, `beta_pos`, `penal_nn`, `penalty_nn` (+9 more) |
| [`Cycles/Tile.lean`](../Cycles/Tile.lean) | 130 | `reprZ`, `repr_bounds`, `curve`, `f`, `U` (+13 more) |
| [`Cycles/Saturation.lean`](../Cycles/Saturation.lean) | 121 | `Matches`, `per_ne`, `Matches.regular`, `sum_row`, `Matches.moments` (+3 more) |
| [`Cycles/Sector.lean`](../Cycles/Sector.lean) | 137 | `g_cases`, `div_formula`, `div_bounds`, `charge_bounds`, `full_bounds` (+17 more) |
| [`Cycles/Heat.lean`](../Cycles/Heat.lean) | 114 | `sector`, `self_sector`, `in_sector`, `spin_inj`, `lift_inj` (+12 more) |
| [`Cycles/Weight.lean`](../Cycles/Weight.lean) | 101 | `card_Labels`, `card_Bit`, `card_Word`, `card_State`, `cell_pos` (+5 more) |
| [`Cycles/Pressure.lean`](../Cycles/Pressure.lean) | 125 | `period_top`, `vol_top`, `beta_top`, `eventual_tail`, `bad_rare` (+8 more) |
| [`Cycles/Absolute.lean`](../Cycles/Absolute.lean) | 75 | `spin_density`, `spin_absolute`, `absolute_pressure`, `differential`, `curvature` (+1 more) |
| [`Cycles/Filling.lean`](../Cycles/Filling.lean) | 147 | `size`, `x`, `weight`, `large`, `weight_pos` (+9 more) |

### Static gauge invariance, charge selection, and bare q-body bounds (6 modules)

| Module | Lines | Key declarations |
| --- | ---: | --- |
| [`Cycles/Gauge.lean`](../Cycles/Gauge.lean) | 129 | `flux_step`, `phase`, `phase_prod`, `k_peierls`, `power_phase` (+6 more) |
| [`Cycles/Selection.lean`](../Cycles/Selection.lean) | 132 | `heat_block`, `heat_support`, `LocalCharge.outside`, `local_selection`, `oneBody_off` (+4 more) |
| [`Cycles/Fock.lean`](../Cycles/Fock.lean) | 40 | `lower_rule`, `lower_unique`, `lower_sq` |
| [`Cycles/Lowering.lean`](../Cycles/Lowering.lean) | 50 | `aligned`, `matrix_support`, `matrix_bd` |
| [`Cycles/Reduced.lean`](../Cycles/Reduced.lean) | 82 | `other`, `entry_bd`, `block_size`, `weight`, `row_sum` (+3 more) |
| [`Cycles/Bare.lean`](../Cycles/Bare.lean) | 44 | `bare_blocks`, `bare_modes`, `no_condensate`, `compressibility` |

### Critical Ising chains, spectral gap, and ground-state parity (18 modules)

| Module | Lines | Key declarations |
| --- | ---: | --- |
| [`Cycles/Pauli.lean`](../Cycles/Pauli.lean) | 99 | `Space`, `Vec`, `Mat`, `sign`, `rev` (+14 more) |
| [`Cycles/Ising.lean`](../Cycles/Ising.lean) | 101 | `links`, `ising`, `ising_sym`, `ising_vec`, `parity_comm` (+2 more) |
| [`Cycles/Angle.lean`](../Cycles/Angle.lean) | 115 | `mesh`, `theta`, `cosec`, `slope`, `count_pos` (+18 more) |
| [`Cycles/Jordan.lean`](../Cycles/Jordan.lean) | 117 | `stringOp`, `string_mul_of_not`, `string_mul_of_mem`, `string_anti`, `majA` (+15 more) |
| [`Cycles/Clifford.lean`](../Cycles/Clifford.lean) | 98 | `rotated`, `rot_t`, `rot_car`, `rot_sq`, `rot_anti` (+8 more) |
| [`Cycles/Orthogonal.lean`](../Cycles/Orthogonal.lean) | 95 | `anti`, `periodic`, `slope_col`, `periodic_row`, `periodic_col` (+6 more) |
| [`Cycles/Block.lean`](../Cycles/Block.lean) | 104 | `block`, `block_anti`, `block_per`, `even_step`, `anti_symm` (+7 more) |
| [`Cycles/Dominance.lean`](../Cycles/Dominance.lean) | 104 | `variation`, `first`, `last`, `variation_last`, `cosec_ge` (+4 more) |
| [`Cycles/Vacuum.lean`](../Cycles/Vacuum.lean) | 87 | `conditions`, `half_comm`, `project_joint`, `project_vacuum`, `annihilation` |
| [`Cycles/Square.lean`](../Cycles/Square.lean) | 92 | `lowerOp`, `bond`, `bond_t`, `lower_pair`, `lower_self` (+5 more) |
| [`Cycles/FreeGap.lean`](../Cycles/FreeGap.lean) | 90 | `square_form`, `free_vacuum`, `vacuum_gap`, `base`, `vacuum_anti` (+2 more) |
| [`Cycles/Walsh.lean`](../Cycles/Walsh.lean) | 88 | `entry`, `had`, `entry_t`, `entry_turn`, `had_t` (+9 more) |
| [`Cycles/Dual.lean`](../Cycles/Dual.lean) | 101 | `both`, `cutSign`, `cut_abs`, `free_term`, `dual_free` (+3 more) |
| [`Cycles/Ratio.lean`](../Cycles/Ratio.lean) | 105 | `links_change`, `ratio`, `ratio_sum`, `one_ratio`, `ratio_bounds` (+2 more) |
| [`Cycles/RingGap.lean`](../Cycles/RingGap.lean) | 91 | `even_free`, `odd_free`, `paired`, `Ground`, `gap_parities` (+1 more) |
| [`Cycles/Chain.lean`](../Cycles/Chain.lean) | 109 | `Line`, `lines_card`, `atBit`, `linearize`, `rows` (+11 more) |
| [`Cycles/SpinLow.lean`](../Cycles/SpinLow.lean) | 89 | `ground_gap`, `floor_eq`, `spin_ground`, `ratio_product`, `spin_lb` (+4 more) |
| [`Cycles/SpinGap.lean`](../Cycles/SpinGap.lean) | 61 | `tensor_gap`, `good_spin`, `spin_gap` |

### Uniform permutation statistics and PD(1) limit (5 modules)

| Module | Lines | Key declarations |
| --- | ---: | --- |
| [`Cycles/Classes.lean`](../Cycles/Classes.lean) | 422 | `order`, `order_pos`, `order_eq`, `positive`, `classes` (+64 more) |
| [`Cycles/Sticks.lean`](../Cycles/Sticks.lean) | 841 | `Valid`, `Valid.cons`, `valid_zero`, `ranked_sum`, `Valid.ranked_nn` (+67 more) |
| [`Cycles/Uniform.lean`](../Cycles/Uniform.lean) | 105 | `asProb`, `mixture`, `mixture_eq`, `mixture_integral`, `mean` (+6 more) |
| [`Cycles/Census.lean`](../Cycles/Census.lean) | 176 | `orbit_mem`, `of_mem`, `cyclic`, `preimage`, `split_sum` (+15 more) |
| [`Cycles/Window.lean`](../Cycles/Window.lean) | 86 | `cut_lo`, `cut_hi`, `cut_le`, `cut_limit`, `mean_fraction_limit` (+1 more) |

### Uniformized positive named paths, history measure, and pathwise winding (13 modules)

| Module | Lines | Key declarations |
| --- | ---: | --- |
| [`Cycles/Seats.lean`](../Cycles/Seats.lean) | 95 | `counting`, `count_total`, `size`, `seats_nonempty`, `ways_pos` (+8 more) |
| [`Cycles/Route.lean`](../Cycles/Route.lean) | 109 | `axis_ne`, `tip_ne`, `distinct`, `returned`, `counts` (+10 more) |
| [`Cycles/Ticket.lean`](../Cycles/Ticket.lean) | 107 | `driver`, `lifted`, `shift_card`, `zz_bound`, `waiting` (+8 more) |
| [`Cycles/Bose.lean`](../Cycles/Bose.lean) | 117 | `root`, `bose`, `root_pos`, `root_sq`, `amplitude` (+9 more) |
| [`Cycles/Walk.lean`](../Cycles/Walk.lean) | 67 | `trail_split`, `twisted`, `path_power`, `closed_power`, `start_mass` (+1 more) |
| [`Cycles/Series.lean`](../Cycles/Series.lean) | 88 | `row_support`, `driver_row`, `driver_powers`, `heat_sum`, `slice_sum` (+5 more) |
| [`Cycles/Travel.lean`](../Cycles/Travel.lean) | 137 | `coord`, `coord_tip`, `step_coord`, `step_flux`, `step_cost` (+7 more) |
| [`Cycles/Winding.lean`](../Cycles/Winding.lean) | 90 | `all_long`, `abs_winds`, `single_bound`, `cross_bound`, `cancel` (+5 more) |
| [`Cycles/Moment.lean`](../Cycles/Moment.lean) | 112 | `row_bound`, `power_le`, `factorial_tail`, `boundTime`, `budget` (+8 more) |
| [`Cycles/Average.lean`](../Cycles/Average.lean) | 117 | `Growth`, `term`, `value`, `regular`, `slice_abs` (+9 more) |
| [`Cycles/Paths.lean`](../Cycles/Paths.lean) | 50 | `names`, `positive_paths`, `winding_path`, `winding_trace` |
| [`Cycles/Sampling.lean`](../Cycles/Sampling.lean) | 90 | `chance_nn`, `unfold_layer`, `law_summable`, `law_abs`, `law_total` (+2 more) |
| [`Cycles/SampleLaw.lean`](../Cycles/SampleLaw.lean) | 68 | `history_measure`, `pd_convergence`, `winding_event` |

### Regular-representation mixing and superpolynomial seam uniformization (32 modules)

| Module | Lines | Key declarations |
| --- | ---: | --- |
| [`Cycles/Swap.lean`](../Cycles/Swap.lean) | 101 | `Fn`, `Names`, `tr`, `tr_mul`, `tr_add` (+20 more) |
| [`Cycles/Lowest.lean`](../Cycles/Lowest.lean) | 95 | `unit_compact`, `energy_smul`, `energy_add`, `normalize`, `Lower` (+3 more) |
| [`Cycles/Coset.lean`](../Cycles/Coset.lean) | 114 | `Fixed.mono`, `fix_image`, `Fixed.support`, `Fixed.coset`, `extend` (+7 more) |
| [`Cycles/Restrict.lean`](../Cycles/Restrict.lean) | 108 | `energy_erase`, `restriction`, `crossing`, `large`, `threshold` (+2 more) |
| [`Cycles/Meter.lean`](../Cycles/Meter.lean) | 87 | `ListPair`, `fiber`, `meter`, `ker_iff`, `ker_stable` (+3 more) |
| [`Cycles/Complete.lean`](../Cycles/Complete.lean) | 49 | `shift`, `shift_apply`, `shift_swap`, `Q`, `Q_symm` (+2 more) |
| [`Cycles/Count.lean`](../Cycles/Count.lean) | 70 | `zeroPad`, `zeroPad_inj`, `low`, `low_form`, `low_injective` (+1 more) |
| [`Cycles/Shell.lean`](../Cycles/Shell.lean) | 78 | `chunk`, `size`, `cover`, `ratio`, `geom` (+1 more) |
| [`Cycles/Action.lean`](../Cycles/Action.lean) | 115 | `Action`, `equ`, `matrix`, `link`, `graph` (+12 more) |
| [`Cycles/Transfer.lean`](../Cycles/Transfer.lean) | 72 | `uniform_entry`, `exchange_trace`, `graph_commutes`, `projected`, `compare` |
| [`Cycles/Distance.lean`](../Cycles/Distance.lean) | 97 | `cost`, `cost_nn`, `cost_reindex`, `young3`, `triangle` (+3 more) |
| [`Cycles/Reversal.lean`](../Cycles/Reversal.lean) | 81 | `swap_positions`, `around_flip`, `around_const`, `around_one`, `reverse` (+3 more) |
| [`Cycles/TwoHop.lean`](../Cycles/TwoHop.lean) | 93 | `pair_move`, `point`, `step`, `point_nn`, `step_nn` (+4 more) |
| [`Cycles/Grid.lean`](../Cycles/Grid.lean) | 122 | `shiftSum`, `shiftSum_nn`, `shiftSum_add`, `shiftSum_line`, `coordinates` (+8 more) |
| [`Cycles/Placement.lean`](../Cycles/Placement.lean) | 111 | `atSite`, `exchange`, `exchange_symm`, `exchange_exchange`, `switch` (+12 more) |
| [`Cycles/Flow.lean`](../Cycles/Flow.lean) | 108 | `mass`, `chargeMean`, `current`, `flow`, `flow_nn` (+6 more) |
| [`Cycles/Room.lean`](../Cycles/Room.lean) | 120 | `Room`, `Hall`, `pop`, `Fits`, `size_full` (+17 more) |
| [`Cycles/Parts.lean`](../Cycles/Parts.lean) | 72 | `all_flip`, `all_part`, `tagged_part`, `part_upper` |
| [`Cycles/Basis.lean`](../Cycles/Basis.lean) | 106 | `psi`, `psi_pos`, `psi_unit`, `psi_eigen`, `ratio` (+20 more) |
| [`Cycles/Scatter.lean`](../Cycles/Scatter.lean) | 91 | `scatter`, `inflate`, `mul_scatter`, `scatter_mul`, `driver_lift` (+6 more) |
| [`Cycles/Conduct.lean`](../Cycles/Conduct.lean) | 103 | `cond`, `cond_nn`, `cond_symm`, `cond_zero`, `cond_total` (+13 more) |
| [`Cycles/Dirichlet.lean`](../Cycles/Dirichlet.lean) | 84 | `ticket_sum`, `varied_row`, `split_form`, `varied_lower`, `varied_upper` (+1 more) |
| [`Cycles/Orbit.lean`](../Cycles/Orbit.lean) | 68 | `seam`, `seam_pos`, `seam_tr`, `seam_one`, `seam_bound` (+3 more) |
| [`Cycles/Dominates.lean`](../Cycles/Dominates.lean) | 78 | `graph_sq`, `graph_bound`, `G_nn`, `gamma`, `gamma_pos` (+3 more) |
| [`Cycles/MixGap.lean`](../Cycles/MixGap.lean) | 65 | `gap`, `gap_pos`, `gap_le`, `spin_le`, `q_bound` (+2 more) |
| [`Cycles/Mixing.lean`](../Cycles/Mixing.lean) | 96 | `mat_vac`, `mat_unit`, `seam_close`, `tailQ`, `error` (+7 more) |
| [`Cycles/Wave.lean`](../Cycles/Wave.lean) | 89 | `wave`, `gauge`, `wave_entry`, `wave_pow`, `closed_wave` (+5 more) |
| [`Cycles/BlockMean.lean`](../Cycles/BlockMean.lean) | 90 | `Test`, `Moderate`, `block`, `obs`, `factor_eq` (+5 more) |
| [`Cycles/Pool.lean`](../Cycles/Pool.lean) | 92 | `eligible`, `fugacity`, `share`, `pool`, `contribution` (+7 more) |
| [`Cycles/Totals.lean`](../Cycles/Totals.lean) | 97 | `total`, `total_nn`, `pool_const`, `total_norm`, `bad_nn` (+7 more) |
| [`Cycles/SeamLaw.lean`](../Cycles/SeamLaw.lean) | 101 | `mean_sub`, `mean_const`, `mean_mono`, `mean_abs`, `mean_error` (+10 more) |
| [`Cycles/Thermal.lean`](../Cycles/Thermal.lean) | 50 | `thermal_fraction`, `quarter`, `thermal_ranks`, `seam_mixing` |

### Tagged mobility, real-phase characteristic bounds, and canceling windings (23 modules)

| Module | Lines | Key declarations |
| --- | ---: | --- |
| [`Cycles/Minimum.lean`](../Cycles/Minimum.lean) | 79 | `StepIndex`, `Field`, `sourceLine`, `gradient`, `least_form` (+7 more) |
| [`Cycles/Relabel.lean`](../Cycles/Relabel.lean) | 90 | `ticket`, `change_phase`, `change_bose`, `change_cond`, `change_varied` (+2 more) |
| [`Cycles/Cov.lean`](../Cycles/Cov.lean) | 122 | `cov`, `polar`, `change_cov`, `m`, `diffusivity` (+8 more) |
| [`Cycles/Mark.lean`](../Cycles/Mark.lean) | 75 | `mark`, `mark_mem`, `mark_bd`, `mark_orbit`, `split_orbits` (+5 more) |
| [`Cycles/MagForm.lean`](../Cycles/MagForm.lean) | 97 | `StateVec`, `dress`, `divide`, `dress_divide`, `norm_dress` (+9 more) |
| [`Cycles/Component.lean`](../Cycles/Component.lean) | 98 | `component`, `offset`, `re_component`, `im_component`, `norm_parts` (+7 more) |
| [`Cycles/Magnetic.lean`](../Cycles/Magnetic.lean) | 115 | `tested`, `character`, `character_zero`, `character_mul`, `H` (+9 more) |
| [`Cycles/Positive.lean`](../Cycles/Positive.lean) | 96 | `obs_mono`, `obs_add`, `obs_sub`, `obs_mul`, `obs_div` (+4 more) |
| [`Cycles/Linear.lean`](../Cycles/Linear.lean) | 96 | `sq_phase`, `plain_bound`, `noise`, `scale_phase`, `linear` (+3 more) |
| [`Cycles/Trial.lean`](../Cycles/Trial.lean) | 102 | `trial`, `trial_unit`, `trial_bound`, `min_upper`, `half` (+3 more) |
| [`Cycles/Expand.lean`](../Cycles/Expand.lean) | 114 | `expansion`, `Late`, `eventually_late`, `Late.first`, `Late.near` (+5 more) |
| [`Cycles/Tilt.lean`](../Cycles/Tilt.lean) | 118 | `longer`, `longer_diff`, `longer_le`, `longer_seam`, `ticket_bound` (+7 more) |
| [`Cycles/Taylor.lean`](../Cycles/Taylor.lean) | 113 | `Integral`, `add`, `sub`, `scale`, `le` (+11 more) |
| [`Cycles/Thin.lean`](../Cycles/Thin.lean) | 80 | `blur`, `blur_rapid`, `loss_approx`, `moment_bound`, `thin` (+2 more) |
| [`Cycles/Scale.lean`](../Cycles/Scale.lean) | 90 | `width`, `width_ge`, `width_pos`, `width_sq`, `phase_scale` (+5 more) |
| [`Cycles/Product.lean`](../Cycles/Product.lean) | 90 | `Integral.sum`, `disp_mark`, `disp_union`, `product`, `product_integral` (+4 more) |
| [`Cycles/Cross.lean`](../Cycles/Cross.lean) | 88 | `sum_cap`, `law`, `cross_close`, `mean_close`, `mobility` (+3 more) |
| [`Cycles/Law.lean`](../Cycles/Law.lean) | 83 | `shape`, `cross_limit`, `row_cancel`, `single_limit` |
| [`Cycles/RatioLaw.lean`](../Cycles/RatioLaw.lean) | 72 | `shape_pos`, `single_bounds`, `winding_liminf`, `denominator`, `wind_ratio` |
| [`Cycles/Opposite.lean`](../Cycles/Opposite.lean) | 116 | `short_side`, `small_opposite`, `large_side`, `truncation`, `event_growth` (+4 more) |
| [`Cycles/Macro.lean`](../Cycles/Macro.lean) | 75 | `Prepared`, `prepared`, `Prepared.loss_small`, `macro_product`, `Prepared.pair_lower` |
| [`Cycles/Probability.lean`](../Cycles/Probability.lean) | 93 | `mass_cap`, `obs_nonnegative`, `Prepared.each`, `Prepared.uniform`, `all_events` |
| [`Cycles/WindingLaw.lean`](../Cycles/WindingLaw.lean) | 63 | `Mark.probability`, `winding_scale`, `winding_growth`, `winding_ratio`, `opposite_winding` |

### Four-chain spacetime correlations, optical kernel, and Matsubara response (79 modules)

| Module | Lines | Key declarations |
| --- | ---: | --- |
| [`Cycles/Car.lean`](../Cycles/Car.lean) | 72 | `bb_car`, `rot_a`, `lower_a`, `lower_b`, `lower_lower` (+3 more) |
| [`Cycles/Wick.lean`](../Cycles/Wick.lean) | 71 | `strand`, `strand_zero`, `strand_succ`, `untouched`, `strand_delete` (+2 more) |
| [`Cycles/Endpoint.lean`](../Cycles/Endpoint.lean) | 76 | `strand_comm`, `strand_trans`, `telescope`, `skew`, `skew_t` (+2 more) |
| [`Cycles/Equal.lean`](../Cycles/Equal.lean) | 85 | `kernelZ`, `entryZ`, `table`, `spatial`, `temporal` (+7 more) |
| [`Cycles/Schur.lean`](../Cycles/Schur.lean) | 50 | `schur_first`, `schur_product` |
| [`Cycles/Cauchy.lean`](../Cycles/Cauchy.lean) | 72 | `sine_pivot`, `kernel_pivot`, `jumpZ`, `stepZ`, `entry_pivot` (+1 more) |
| [`Cycles/Temporal.lean`](../Cycles/Temporal.lean) | 96 | `arc`, `arc_ne`, `arc_pos`, `arc_succ`, `arc_first` (+7 more) |
| [`Cycles/Notch.lean`](../Cycles/Notch.lean) | 100 | `abs_multiple`, `sin_error`, `inv_sin_sq`, `notch`, `arc_unit` (+3 more) |
| [`Cycles/Shift.lean`](../Cycles/Shift.lean) | 101 | `shift`, `shift_vec`, `shift_add`, `shift_zero`, `shift_t` (+9 more) |
| [`Cycles/Jump.lean`](../Cycles/Jump.lean) | 96 | `jump_pos`, `step_pos`, `spatial_pos`, `jump_inv`, `jump_log_low` (+2 more) |
| [`Cycles/Middle.lean`](../Cycles/Middle.lean) | 77 | `dropLog`, `drop_step`, `center`, `diff_inv`, `drop_low` (+1 more) |
| [`Cycles/Power.lean`](../Cycles/Power.lean) | 102 | `log_change`, `log_spatial`, `step_start`, `power_low`, `power_high` (+2 more) |
| [`Cycles/Curvature.lean`](../Cycles/Curvature.lean) | 68 | `arc_ge`, `arc_ge`, `arc_small`, `temporal_bound` |
| [`Cycles/Duo.lean`](../Cycles/Duo.lean) | 97 | `duo`, `duo_one`, `duo_mul`, `duo_trace`, `duo_t` (+11 more) |
| [`Cycles/Halves.lean`](../Cycles/Halves.lean) | 98 | `west`, `east`, `west_inj`, `east_inj`, `separated` (+14 more) |
| [`Cycles/Cuts.lean`](../Cycles/Cuts.lean) | 74 | `segment`, `segment_pair`, `generator`, `cone_prop`, `Ground.gap` (+2 more) |
| [`Cycles/Propagate.lean`](../Cycles/Propagate.lean) | 85 | `propagate`, `prop_zero`, `prop_commute`, `Frame.prop`, `prop_symm` (+4 more) |
| [`Cycles/Time.lean`](../Cycles/Time.lean) | 67 | `shifted`, `prop_swap`, `prop_deriv`, `from_rest`, `prop_bend` |
| [`Cycles/Generator.lean`](../Cycles/Generator.lean) | 77 | `pair`, `Generator`, `pair_add`, `local_term`, `crossing` (+4 more) |
| [`Cycles/Reflection.lean`](../Cycles/Reflection.lean) | 66 | `test`, `test_lower`, `outer_trace`, `reflect`, `sandwich` |
| [`Cycles/Fields.lean`](../Cycles/Fields.lean) | 76 | `deriv_z`, `Ground.velocity`, `fields_orthogonal`, `correlation`, `G` (+5 more) |
| [`Cycles/SpaceTime.lean`](../Cycles/SpaceTime.lean) | 104 | `between`, `Ground.rp`, `Ground.bend`, `distance_four`, `Ground.space_time` |
| [`Cycles/Boundary.lean`](../Cycles/Boundary.lean) | 107 | `repair`, `fShift`, `shift_parity`, `repair_odd`, `f_odd` (+9 more) |
| [`Cycles/Rotate.lean`](../Cycles/Rotate.lean) | 81 | `a_step`, `a_cut`, `f_a`, `f_x`, `f_b` (+2 more) |
| [`Cycles/VectorFrame.lean`](../Cycles/VectorFrame.lean) | 61 | `by_component`, `mix`, `mix_at`, `Frame.vector_form`, `Frame.vector_norm` (+2 more) |
| [`Cycles/Kinetic.lean`](../Cycles/Kinetic.lean) | 93 | `fEnergy`, `channel`, `channel_vec`, `f_symm`, `f_comm` (+5 more) |
| [`Cycles/Ladder.lean`](../Cycles/Ladder.lean) | 73 | `charge_comm`, `lower_comm`, `channel_comm`, `f_lower_energy` |
| [`Cycles/Null.lean`](../Cycles/Null.lean) | 118 | `empty_line`, `double_orthogonal`, `f_double`, `affine_zero`, `null_energy` |
| [`Cycles/ShiftCost.lean`](../Cycles/ShiftCost.lean) | 71 | `vec_add_sq`, `shift_cost`, `w_energy` |
| [`Cycles/Descent.lean`](../Cycles/Descent.lean) | 83 | `split_cost`, `energy_eq_zero`, `ShiftBound`, `cost_per_mode`, `energy_step` |
| [`Cycles/Fibers.lean`](../Cycles/Fibers.lean) | 72 | `Frame.found`, `Frame.expand`, `eig_ortho`, `eig_pythagoras`, `extend_bound` |
| [`Cycles/Dispersion.lean`](../Cycles/Dispersion.lean) | 84 | `dispersion`, `shift_vs_energy`, `translate_odd`, `odd_bound` |
| [`Cycles/Relax.lean`](../Cycles/Relax.lean) | 72 | `Gap.lower`, `prop_product`, `prop_square`, `prop_nonneg`, `Gap.contract` (+2 more) |
| [`Cycles/Evolve.lean`](../Cycles/Evolve.lean) | 81 | `finite_cs`, `finite_vec_cs`, `evolve`, `Ground.evolve_shift`, `Ground.evolve_odd` (+6 more) |
| [`Cycles/Transport.lean`](../Cycles/Transport.lean) | 62 | `evenPoint`, `Ground.many_step`, `Ground.even_pair`, `Ground.even_loss` |
| [`Cycles/SpatialMean.lean`](../Cycles/SpatialMean.lean) | 82 | `sqrt_telescopic`, `space_sum`, `evCorr`, `evSum`, `Ground.sum_tri` |
| [`Cycles/TimeMean.lean`](../Cycles/TimeMean.lean) | 60 | `Ground.mean_static`, `Ground.mean_contract`, `Ground.mean_relax` |
| [`Cycles/Decay.lean`](../Cycles/Decay.lean) | 80 | `fourth_plus`, `decayConstant`, `decay_one`, `Ground.recur`, `Ground.decay` (+1 more) |
| [`Cycles/Quad.lean`](../Cycles/Quad.lean) | 76 | `Quad`, `transition`, `amplitude`, `strength`, `weight` (+6 more) |
| [`Cycles/Stagger.lean`](../Cycles/Stagger.lean) | 78 | `distance_sum`, `quad_laplace`, `defect`, `growth`, `growth_eq` (+2 more) |
| [`Cycles/Fold.lean`](../Cycles/Fold.lean) | 94 | `even_odd_sum`, `pairs_sign`, `reverse_corr`, `alt_initial`, `fold_defect` (+2 more) |
| [`Cycles/Annulus.lean`](../Cycles/Annulus.lean) | 64 | `inverse_cube`, `tail_cube`, `lead`, `errBound`, `short_sum` |
| [`Cycles/Growth.lean`](../Cycles/Growth.lean) | 75 | `long_sum`, `approximation`, `lead_step` |
| [`Cycles/Increments.lean`](../Cycles/Increments.lean) | 73 | `lead_many`, `threshold`, `incBound`, `inc_pos`, `growth_upper` (+2 more) |
| [`Cycles/Peak.lean`](../Cycles/Peak.lean) | 75 | `peak`, `kernel`, `peak_pos`, `peak_abs`, `peak_lower` (+4 more) |
| [`Cycles/KernelBounds.lean`](../Cycles/KernelBounds.lean) | 81 | `growth_small`, `kernel_low`, `kernel_step`, `upper`, `kernel_upper` (+1 more) |
| [`Cycles/Infinity.lean`](../Cycles/Infinity.lean) | 76 | `vacuum`, `ground`, `modes`, `values`, `frame` (+10 more) |
| [`Cycles/Letter.lean`](../Cycles/Letter.lean) | 87 | `Letter`, `fieldOp`, `drain`, `delta`, `pairOp` (+5 more) |
| [`Cycles/LocalWord.lean`](../Cycles/LocalWord.lean) | 82 | `string`, `string_append`, `expect`, `Family`, `converges` (+2 more) |
| [`Cycles/FiniteWord.lean`](../Cycles/FiniteWord.lean) | 78 | `commutator_comm`, `negative_sum`, `support_step`, `nested_support`, `built_term` (+2 more) |
| [`Cycles/Cost.lean`](../Cycles/Cost.lean) | 87 | `Cost`, `Cost.sub`, `Cost.add`, `Cost.unit`, `Cost.pre` (+4 more) |
| [`Cycles/Polynomial.lean`](../Cycles/Polynomial.lean) | 104 | `limit`, `congr`, `sub`, `word_mul`, `mul` (+5 more) |
| [`Cycles/Support.lean`](../Cycles/Support.lean) | 69 | `term`, `bracket`, `nested`, `Outside`, `Supported` (+4 more) |
| [`Cycles/OneMom.lean`](../Cycles/OneMom.lean) | 90 | `oneMom`, `nested_coeff`, `oneMom_eq`, `nested_transpose`, `oneMom_zero` (+4 more) |
| [`Cycles/Convolution.lean`](../Cycles/Convolution.lean) | 81 | `Multi`, `moment`, `moment_zero`, `moment_succ`, `moment_shift` (+2 more) |
| [`Cycles/RowMom.lean`](../Cycles/RowMom.lean) | 89 | `conv_cost`, `moment_bound`, `quad_moment`, `row_moment`, `near_moment` |
| [`Cycles/PowerSum.lean`](../Cycles/PowerSum.lean) | 58 | `sample`, `powerSum`, `power_sum_limit`, `power_sum_nonneg`, `power_sum_bound` (+1 more) |
| [`Cycles/Factorial.lean`](../Cycles/Factorial.lean) | 55 | `short_fact`, `tame`, `power_bound`, `mass_bound` |
| [`Cycles/Jet.lean`](../Cycles/Jet.lean) | 60 | `jet`, `jet_deriv`, `jet_zero`, `jet_bound`, `jet_uniform` |
| [`Cycles/Integrate.lean`](../Cycles/Integrate.lean) | 60 | `compare_deriv`, `mon`, `mon_succ`, `integrate_error` |
| [`Cycles/Continuation.lean`](../Cycles/Continuation.lean) | 95 | `Ready`, `bound`, `error_order`, `mon_bound`, `advance` (+1 more) |
| [`Cycles/Laplace.lean`](../Cycles/Laplace.lean) | 85 | `exponential_cos`, `peak_laplace`, `kernel_laplace`, `limitingJet`, `fixed_kernel` |
| [`Cycles/Reference.lean`](../Cycles/Reference.lean) | 45 | `reference`, `response`, `reference_limit`, `window` |
| [`Cycles/Velocity.lean`](../Cycles/Velocity.lean) | 72 | `dipole`, `velocity`, `Valid.frame`, `valid`, `dipole_t` (+8 more) |
| [`Cycles/Contact.lean`](../Cycles/Contact.lean) | 75 | `contact_pair`, `value`, `profile`, `profile_scale`, `contact_sub` (+2 more) |
| [`Cycles/Lehmann.lean`](../Cycles/Lehmann.lean) | 51 | `profile_neg`, `pair_reorder`, `value_eq`, `positive` |
| [`Cycles/Injectivity.lean`](../Cycles/Injectivity.lean) | 80 | `independent_exp`, `group_sum`, `finite_laplace` |
| [`Cycles/AnyBasis.lean`](../Cycles/AnyBasis.lean) | 71 | `Frame.spectral`, `Frame.alternate`, `swap_axes`, `value_independent`, `independent` |
| [`Cycles/Matsubara.lean`](../Cycles/Matsubara.lean) | 117 | `fourier_scalar`, `velocity_im`, `transition_sq`, `transition_sum`, `current_correlation` (+4 more) |
| [`Cycles/Embed.lean`](../Cycles/Embed.lean) | 77 | `insertSpin`, `insert_at`, `insert_sum`, `insert_dot`, `insert_orthogonal` (+1 more) |
| [`Cycles/Lifted.lean`](../Cycles/Lifted.lean) | 51 | `lift_propagate`, `productGround`, `lifted`, `resting`, `product_gap` (+2 more) |
| [`Cycles/Edged.lean`](../Cycles/Edged.lean) | 85 | `atSite`, `site_sum`, `axis_pol`, `pol_bound`, `g_sign` (+4 more) |
| [`Cycles/Link.lean`](../Cycles/Link.lean) | 67 | `spin_propagate`, `parity_zero`, `strand_corr`, `strand_other`, `totalField` (+1 more) |
| [`Cycles/Whole.lean`](../Cycles/Whole.lean) | 76 | `single_total`, `total_corr`, `total_polarization`, `inelastic`, `line_value` |
| [`Cycles/Bessel.lean`](../Cycles/Bessel.lean) | 57 | `bessel`, `Frame.weighted_bessel` |
| [`Cycles/Excess.lean`](../Cycles/Excess.lean) | 103 | `excess`, `excess_nn`, `gibbs_pos`, `excess_abs`, `unitAt` (+6 more) |
| [`Cycles/SpectralTransfer.lean`](../Cycles/SpectralTransfer.lean) | 68 | `projected`, `transfer`, `residual`, `at_frequency`, `F_eq` (+1 more) |
| [`Cycles/Dynamic.lean`](../Cycles/Dynamic.lean) | 64 | `probe_entries`, `kubo_formula`, `optical_limit`, `bm34` |
| [`Cycles/Coexistence.lean`](../Cycles/Coexistence.lean) | 70 | `coexistence` |

## All 43 comparison targets (exact locations)

| # | Target | Specification | Proof definition |
| ---: | --- | --- | --- |
| 1 | `Cycles.one_move` | [`Challenge.lean#L450`](../Challenge.lean#L450) | [`Cycles/Move.lean#L58`](../Cycles/Move.lean#L58) |
| 2 | `Cycles.uniform_ranks` | [`Challenge.lean#L460`](../Challenge.lean#L460) | [`Cycles/Uniform.lean#L95`](../Cycles/Uniform.lean#L95) |
| 3 | `Cycles.uniform_windows` | [`Challenge.lean#L471`](../Challenge.lean#L471) | [`Solution.lean#L28`](../Solution.lean#L28) |
| 4 | `Cycles.k_lower` | [`Challenge.lean#L481`](../Challenge.lean#L481) | [`Cycles/Lower.lean#L106`](../Cycles/Lower.lean#L106) |
| 5 | `Cycles.bad_bound` | [`Challenge.lean#L490`](../Challenge.lean#L490) | [`Cycles/Weight.lean#L71`](../Cycles/Weight.lean#L71) |
| 6 | `Cycles.bad_rare` | [`Challenge.lean#L499`](../Challenge.lean#L499) | [`Cycles/Pressure.lean#L36`](../Cycles/Pressure.lean#L36) |
| 7 | `Cycles.pressure_differences` | [`Challenge.lean#L507`](../Challenge.lean#L507) | [`Cycles/Pressure.lean#L70`](../Cycles/Pressure.lean#L70) |
| 8 | `Cycles.bm1_response` | [`Challenge.lean#L517`](../Challenge.lean#L517) | [`Cycles/Pressure.lean#L118`](../Cycles/Pressure.lean#L118) |
| 9 | `Cycles.gauge_trace` | [`Challenge.lean#L527`](../Challenge.lean#L527) | [`Cycles/Gauge.lean#L70`](../Cycles/Gauge.lean#L70) |
| 10 | `Cycles.static_zero` | [`Challenge.lean#L534`](../Challenge.lean#L534) | [`Cycles/Gauge.lean#L84`](../Cycles/Gauge.lean#L84) |
| 11 | `Cycles.sources` | [`Challenge.lean#L542`](../Challenge.lean#L542) | [`Cycles/Gauge.lean#L110`](../Cycles/Gauge.lean#L110) |
| 12 | `Cycles.local_selection` | [`Challenge.lean#L552`](../Challenge.lean#L552) | [`Cycles/Selection.lean#L49`](../Cycles/Selection.lean#L49) |
| 13 | `Cycles.mode_bound` | [`Challenge.lean#L561`](../Challenge.lean#L561) | [`Cycles/Selection.lean#L117`](../Cycles/Selection.lean#L117) |
| 14 | `Cycles.names` | [`Challenge.lean#L574`](../Challenge.lean#L574) | [`Cycles/Paths.lean#L15`](../Cycles/Paths.lean#L15) |
| 15 | `Cycles.positive_paths` | [`Challenge.lean#L593`](../Challenge.lean#L593) | [`Cycles/Paths.lean#L25`](../Cycles/Paths.lean#L25) |
| 16 | `Cycles.winding_path` | [`Challenge.lean#L609`](../Challenge.lean#L609) | [`Cycles/Paths.lean#L37`](../Cycles/Paths.lean#L37) |
| 17 | `Cycles.winding_trace` | [`Challenge.lean#L621`](../Challenge.lean#L621) | [`Cycles/Paths.lean#L43`](../Cycles/Paths.lean#L43) |
| 18 | `Cycles.spin_vacuum` | [`Challenge.lean#L635`](../Challenge.lean#L635) | [`Solution.lean#L35`](../Solution.lean#L35) |
| 19 | `Cycles.spin_thermal` | [`Challenge.lean#L647`](../Challenge.lean#L647) | [`Solution.lean#L47`](../Solution.lean#L47) |
| 20 | `Cycles.absolute_pressure` | [`Challenge.lean#L655`](../Challenge.lean#L655) | [`Cycles/Absolute.lean#L50`](../Cycles/Absolute.lean#L50) |
| 21 | `Cycles.pressure_at_mu` | [`Challenge.lean#L663`](../Challenge.lean#L663) | [`Cycles/Absolute.lean#L70`](../Cycles/Absolute.lean#L70) |
| 22 | `Cycles.thermal_fraction` | [`Challenge.lean#L673`](../Challenge.lean#L673) | [`Cycles/Thermal.lean#L14`](../Cycles/Thermal.lean#L14) |
| 23 | `Cycles.quarter` | [`Challenge.lean#L683`](../Challenge.lean#L683) | [`Cycles/Thermal.lean#L21`](../Cycles/Thermal.lean#L21) |
| 24 | `Cycles.thermal_ranks` | [`Challenge.lean#L693`](../Challenge.lean#L693) | [`Cycles/Thermal.lean#L26`](../Cycles/Thermal.lean#L26) |
| 25 | `Cycles.seam_mixing` | [`Challenge.lean#L707`](../Challenge.lean#L707) | [`Cycles/Thermal.lean#L35`](../Cycles/Thermal.lean#L35) |
| 26 | `Cycles.winding_scale` | [`Challenge.lean#L724`](../Challenge.lean#L724) | [`Cycles/WindingLaw.lean#L29`](../Cycles/WindingLaw.lean#L29) |
| 27 | `Cycles.winding_growth` | [`Challenge.lean#L737`](../Challenge.lean#L737) | [`Cycles/WindingLaw.lean#L40`](../Cycles/WindingLaw.lean#L40) |
| 28 | `Cycles.winding_ratio` | [`Challenge.lean#L746`](../Challenge.lean#L746) | [`Cycles/WindingLaw.lean#L44`](../Cycles/WindingLaw.lean#L44) |
| 29 | `Cycles.opposite_winding` | [`Challenge.lean#L756`](../Challenge.lean#L756) | [`Cycles/WindingLaw.lean#L49`](../Cycles/WindingLaw.lean#L49) |
| 30 | `Cycles.probe_entries` | [`Challenge.lean#L768`](../Challenge.lean#L768) | [`Cycles/Dynamic.lean#L14`](../Cycles/Dynamic.lean#L14) |
| 31 | `Cycles.kubo_formula` | [`Challenge.lean#L782`](../Challenge.lean#L782) | [`Cycles/Dynamic.lean#L21`](../Cycles/Dynamic.lean#L21) |
| 32 | `Cycles.optical_limit` | [`Challenge.lean#L794`](../Challenge.lean#L794) | [`Cycles/Dynamic.lean#L33`](../Cycles/Dynamic.lean#L33) |
| 33 | `Cycles.bm34` | [`Challenge.lean#L809`](../Challenge.lean#L809) | [`Cycles/Dynamic.lean#L39`](../Cycles/Dynamic.lean#L39) |
| 34 | `Cycles.coexistence` | [`Challenge.lean#L854`](../Challenge.lean#L854) | [`Cycles/Coexistence.lean#L19`](../Cycles/Coexistence.lean#L19) |
| 35 | `Cycles.history_measure` | [`Challenge.lean#L897`](../Challenge.lean#L897) | [`Cycles/SampleLaw.lean#L16`](../Cycles/SampleLaw.lean#L16) |
| 36 | `Cycles.pd_convergence` | [`Challenge.lean#L913`](../Challenge.lean#L913) | [`Cycles/SampleLaw.lean#L25`](../Cycles/SampleLaw.lean#L25) |
| 37 | `Cycles.winding_event` | [`Challenge.lean#L926`](../Challenge.lean#L926) | [`Cycles/SampleLaw.lean#L52`](../Cycles/SampleLaw.lean#L52) |
| 38 | `Cycles.matsubara` | [`Challenge.lean#L940`](../Challenge.lean#L940) | [`Cycles/Matsubara.lean#L105`](../Cycles/Matsubara.lean#L105) |
| 39 | `Cycles.bare_blocks` | [`Challenge.lean#L953`](../Challenge.lean#L953) | [`Cycles/Bare.lean#L13`](../Cycles/Bare.lean#L13) |
| 40 | `Cycles.bare_modes` | [`Challenge.lean#L961`](../Challenge.lean#L961) | [`Cycles/Bare.lean#L17`](../Cycles/Bare.lean#L17) |
| 41 | `Cycles.no_condensate` | [`Challenge.lean#L970`](../Challenge.lean#L970) | [`Cycles/Bare.lean#L27`](../Cycles/Bare.lean#L27) |
| 42 | `Cycles.compressibility` | [`Challenge.lean#L982`](../Challenge.lean#L982) | [`Cycles/Bare.lean#L34`](../Cycles/Bare.lean#L34) |
| 43 | `Cycles.number_law` | [`Challenge.lean#L994`](../Challenge.lean#L994) | [`Cycles/Filling.lean#L137`](../Cycles/Filling.lean#L137) |
