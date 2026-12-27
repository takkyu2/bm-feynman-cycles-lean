module

import Solution

#check Cycles.one_move
#check Cycles.uniform_ranks
#check Cycles.uniform_windows
#check Cycles.k_lower
#check Cycles.bad_bound
#check Cycles.bad_rare
#check Cycles.pressure_differences
#check Cycles.bm1_response
#check Cycles.gauge_trace
#check Cycles.static_zero
#check Cycles.sources
#check Cycles.local_selection
#check Cycles.mode_bound
#check Cycles.names
#check Cycles.positive_paths
#check Cycles.winding_path
#check Cycles.winding_trace
#check Cycles.spin_vacuum
#check Cycles.spin_thermal
#check Cycles.absolute_pressure
#check Cycles.pressure_at_mu
#check Cycles.thermal_fraction
#check Cycles.quarter
#check Cycles.thermal_ranks
#check Cycles.seam_mixing
#check Cycles.winding_scale
#check Cycles.winding_growth
#check Cycles.winding_ratio
#check Cycles.opposite_winding
#check Cycles.probe_entries
#check Cycles.kubo_formula
#check Cycles.optical_limit
#check Cycles.bm34
#check Cycles.coexistence
#check Cycles.history_measure
#check Cycles.pd_convergence
#check Cycles.winding_event
#check Cycles.matsubara
#check Cycles.bare_blocks
#check Cycles.bare_modes
#check Cycles.no_condensate
#check Cycles.compressibility
#check Cycles.number_law

#print axioms Cycles.one_move
#print axioms Cycles.uniform_ranks
#print axioms Cycles.uniform_windows
#print axioms Cycles.k_lower
#print axioms Cycles.bad_bound
#print axioms Cycles.bad_rare
#print axioms Cycles.pressure_differences
#print axioms Cycles.bm1_response
#print axioms Cycles.gauge_trace
#print axioms Cycles.static_zero
#print axioms Cycles.sources
#print axioms Cycles.local_selection
#print axioms Cycles.mode_bound
#print axioms Cycles.names
#print axioms Cycles.positive_paths
#print axioms Cycles.winding_path
#print axioms Cycles.winding_trace
#print axioms Cycles.spin_vacuum
#print axioms Cycles.spin_thermal
#print axioms Cycles.absolute_pressure
#print axioms Cycles.pressure_at_mu
#print axioms Cycles.thermal_fraction
#print axioms Cycles.quarter
#print axioms Cycles.thermal_ranks
#print axioms Cycles.seam_mixing
#print axioms Cycles.winding_scale
#print axioms Cycles.winding_growth
#print axioms Cycles.winding_ratio
#print axioms Cycles.opposite_winding
#print axioms Cycles.probe_entries
#print axioms Cycles.kubo_formula
#print axioms Cycles.optical_limit
#print axioms Cycles.bm34
#print axioms Cycles.coexistence
#print axioms Cycles.history_measure
#print axioms Cycles.pd_convergence
#print axioms Cycles.winding_event
#print axioms Cycles.matsubara
#print axioms Cycles.bare_blocks
#print axioms Cycles.bare_modes
#print axioms Cycles.no_condensate
#print axioms Cycles.compressibility
#print axioms Cycles.number_law
#print axioms Cycles.Rank.marked_insert
#print axioms Cycles.Rank.cycleCensus_perm
#print axioms Cycles.Rank.gem_limit
#print axioms Cycles.Rank.pd_measurable
#print axioms Cycles.Rank.pd_order
#print axioms Cycles.Rank.pd_normalized
#print axioms Cycles.Rank.mean_pair
#print axioms Cycles.Rank.mean_fraction
#print axioms Cycles.Box.compensate
#print axioms Cycles.Tile.realize
#print axioms Cycles.Tile.Matches.regular
#print axioms Cycles.Tile.Matches.moments
#print axioms Cycles.Tile.approx
#print axioms Cycles.optimal_labels
#print axioms Cycles.K_symm
#print axioms Cycles.lifted_heat
#print axioms Cycles.upper_heat
#print axioms Cycles.Z_pos
#print axioms Cycles.partition_lb
#print axioms Cycles.partition_ub
#print axioms Cycles.relative_pressure
#print axioms Cycles.derivative_near
#print axioms Cycles.both_sides
#print axioms Cycles.k_peierls
#print axioms Cycles.oneBody_off
#print axioms Cycles.Path.ways_mul
#print axioms Cycles.Path.amplitude
#print axioms Cycles.Path.balanced
#print axioms Cycles.Path.relabel_unchanged
#print axioms Cycles.Path.closed_bose
#print axioms Cycles.Path.path_power
#print axioms Cycles.Path.projection
#print axioms Cycles.Path.transported
#print axioms Cycles.Path.moment
#print axioms Cycles.Path.bad_error
#print axioms Cycles.Path.good_enough
#print axioms Cycles.Path.single_growth
#print axioms Cycles.Path.cross_growth
#print axioms Cycles.Spin.positive_ground
#print axioms Cycles.Spin.one_ratio
#print axioms Cycles.Spin.free_on
#print axioms Cycles.Polar.anti_orthogonal
#print axioms Cycles.Polar.periodic_orthogonal
#print axioms Cycles.Polar.cosec_sum
#print axioms Cycles.Polar.slope_sum_bound
#print axioms Cycles.Spin.project_vacuum
#print axioms Cycles.Spin.square
#print axioms Cycles.Spin.vacuum_anti
#print axioms Cycles.Spin.vacuum_periodic
#print axioms Cycles.Spin.cut_comparison
#print axioms Cycles.Spin.physical_ground
#print axioms Cycles.Spin.spin_partition
#print axioms Cycles.Spin.good_spin
#print axioms Cycles.Spin.spin_lb
#print axioms Cycles.spin_absolute
#print axioms Cycles.differential
#print axioms Cycles.curvature
#print axioms Cycles.Swap.Fixed.support
#print axioms Cycles.Swap.energy_invariant
#print axioms Cycles.Swap.spectrum
#print axioms Cycles.Swap.ker_energy
#print axioms Cycles.Swap.low_card
#print axioms Cycles.Swap.decay
#print axioms Cycles.Swap.Action.convolution
#print axioms Cycles.Swap.uniform_entry
#print axioms Cycles.Swap.Action.compare
#print axioms Cycles.RForm.trace_heat_mono
#print axioms Cycles.RForm.gap_by_trace
#print axioms Cycles.SpaceMix.comparison
#print axioms Cycles.SpaceMix.pair_move
#print axioms Cycles.SpaceMix.two_step
#print axioms Cycles.SpaceMix.current_sum
#print axioms Cycles.SpaceMix.tag_bound
#print axioms Cycles.Mark.tagged_part
#print axioms Cycles.Mark.G_vac
#print axioms Cycles.Mark.heat_scatter
#print axioms Cycles.Mark.seam_mean
#print axioms Cycles.Mark.form
#print axioms Cycles.Mark.tag_lower
#print axioms Cycles.Mark.varied_upper
#print axioms Cycles.Mark.dominates
#print axioms Cycles.Mark.return_bound
#print axioms Cycles.Mark.gap_result
#print axioms Cycles.Mark.seam_close
#print axioms Cycles.Mark.error_rapid
#print axioms Cycles.Mark.trace_close
#print axioms Cycles.Mark.amplitude_sum
#print axioms Cycles.Mark.obs_sum
#print axioms Cycles.Mark.regular_eq
#print axioms Cycles.Mark.total_norm
#print axioms Cycles.Mark.probe_rapid
#print axioms Cycles.Mark.minimum
#print axioms Cycles.Mark.quad_tag
#print axioms Cycles.Mark.cov_off
#print axioms Cycles.Mark.diffusivity_bounds
#print axioms Cycles.Mark.mark_pair
#print axioms Cycles.CForm.Frame.remainder
#print axioms Cycles.Mark.characteristic
#print axioms Cycles.Mark.diamagnetic
#print axioms Cycles.Mark.mag_form
#print axioms Cycles.Mark.noise
#print axioms Cycles.Mark.reverse_bound
#print axioms Cycles.Mark.above
#print axioms Cycles.Mark.invariant
#print axioms Cycles.Mark.expansion
#print axioms Cycles.Mark.cosine_close
#print axioms Cycles.Mark.tilt
#print axioms Cycles.Mark.fourth
#print axioms Cycles.Mark.loss_bound
#print axioms Cycles.Mark.second_small
#print axioms Cycles.Mark.product_integral
#print axioms Cycles.Mark.Accurate.product_close
#print axioms Cycles.Mark.cross_obs
#print axioms Cycles.Mark.mean_close
#print axioms Cycles.Mark.mobility_near
#print axioms Cycles.Mark.cross_limit
#print axioms Cycles.Mark.row_cancel
#print axioms Cycles.Mark.single_bounds
#print axioms Cycles.Mark.denominator
#print axioms Cycles.Mark.truncation
#print axioms Cycles.Mark.truncated
#print axioms Cycles.Mark.Prepared.loss_small
#print axioms Cycles.Mark.Prepared.pair_lower
#print axioms Cycles.Mark.Prepared.uniform
#print axioms Cycles.Mark.all_events
#print axioms Cycles.Mark.probability
#print axioms Cycles.Spin.lower_lower
#print axioms Cycles.Spin.lower_adj
#print axioms Cycles.Spin.wick
#print axioms Cycles.Spin.wick_pair
#print axioms Cycles.Spin.spatial_eq
#print axioms Cycles.Spin.temporal_eq
#print axioms Cycles.Spin.table_step
#print axioms Cycles.Spin.temporal_ratio
#print axioms Cycles.Spin.spatial_reflect
#print axioms Cycles.Spin.spatial_four
#print axioms Cycles.Spin.spatial_mono
#print axioms Cycles.Spin.temporal_bound
#print axioms Cycles.Reflect.Generator.exp
#print axioms Cycles.Reflect.sandwich
#print axioms Cycles.RForm.Gap.vacuum_limit
#print axioms Cycles.Spin.generator
#print axioms Cycles.Spin.Ground.sandwich
#print axioms Cycles.RForm.prop_bend
#print axioms Cycles.Spin.Ground.velocity
#print axioms Cycles.Spin.Ground.rp
#print axioms Cycles.Spin.Ground.space_time
#print axioms Cycles.Spin.f_orthogonal
#print axioms Cycles.Spin.f_lower
#print axioms Cycles.Spin.f_free
#print axioms Cycles.Spin.f_partition
#print axioms Cycles.Spin.f_gradient
#print axioms Cycles.Spin.f_lower_energy
#print axioms Cycles.Spin.null_energy
#print axioms Cycles.Spin.shift_cost
#print axioms Cycles.Spin.energy_step
#print axioms Cycles.Spin.dispersion
#print axioms Cycles.Spin.odd_bound
#print axioms Cycles.RForm.Gap.relax
#print axioms Cycles.Spin.Ground.many_step
#print axioms Cycles.Spin.Ground.mean_static
#print axioms Cycles.Spin.Ground.mean_relax
#print axioms Cycles.Spin.Ground.decay
#print axioms Cycles.Spin.Ground.time_four
#print axioms Cycles.Optic.transition_nonneg
#print axioms Cycles.Optic.quad_corr
#print axioms Cycles.Optic.quad_monotone
#print axioms Cycles.Optic.quad_laplace
#print axioms Cycles.Optic.growth_eq
#print axioms Cycles.Optic.alternating_bounds
#print axioms Cycles.Optic.alt_initial
#print axioms Cycles.Optic.alternate_remainder
#print axioms Cycles.Optic.approximation
#print axioms Cycles.Optic.growth_upper
#print axioms Cycles.Optic.growth_lower
#print axioms Cycles.Optic.factor_exists
#print axioms Cycles.Optic.peak_upper
#print axioms Cycles.Optic.peak_lower
#print axioms Cycles.Optic.kernel_step
#print axioms Cycles.Optic.positive_window
#print axioms Cycles.Optic.anti_limit
#print axioms Cycles.Optic.drain_cross
#print axioms Cycles.Optic.string_limit
#print axioms Cycles.Optic.nested_support
#print axioms Cycles.Optic.built_expect
#print axioms Cycles.Optic.nested_cost
#print axioms Cycles.Optic.oneMom_zero
#print axioms Cycles.Optic.moment_outside
#print axioms Cycles.Optic.moment_limit
#print axioms Cycles.Optic.moment_bound
#print axioms Cycles.Optic.near_moment
#print axioms Cycles.Optic.power_sum_limit
#print axioms Cycles.Optic.power_bound
#print axioms Cycles.Optic.jet_zero
#print axioms Cycles.Optic.jet_uniform
#print axioms Cycles.Optic.error_order
#print axioms Cycles.Optic.all_times
#print axioms Cycles.Optic.fixed_kernel
#print axioms Cycles.Optic.reference_limit
#print axioms Cycles.Optic.window
#print axioms Cycles.Probe.valid
#print axioms Cycles.Probe.current_pair
#print axioms Cycles.Probe.contact_pair
#print axioms Cycles.Probe.kubo_eq
#print axioms Cycles.Probe.value_eq
#print axioms Cycles.Probe.positive
#print axioms Cycles.RForm.finite_laplace
#print axioms Cycles.Probe.independent
#print axioms Cycles.Probe.row_lift
#print axioms Cycles.Probe.lifted_eigen
#print axioms Cycles.Probe.lifted_dot
#print axioms Cycles.Probe.strand_corr
#print axioms Cycles.Probe.strand_other
#print axioms Cycles.Probe.total_corr
#print axioms Cycles.Probe.total_polarization
#print axioms Cycles.Probe.line_value
#print axioms Cycles.RForm.Frame.weighted_bessel
#print axioms Cycles.Probe.excess_trace
#print axioms Cycles.Probe.excess_bound
#print axioms Cycles.Probe.transfer
#print axioms Cycles.Probe.residual
#print axioms Cycles.Probe.at_frequency
#print axioms Cycles.Probe.F_eq
#print axioms Cycles.Probe.optical_bounds
#print axioms Cycles.Path.chance_nn
#print axioms Cycles.Path.normalized_law
#print axioms Cycles.Path.law_integral
#print axioms Cycles.Path.law_total
#print axioms Cycles.Probe.fourier_scalar
#print axioms Cycles.Probe.velocity_im
#print axioms Cycles.Probe.current_correlation
#print axioms Cycles.Probe.scalar_term
#print axioms Cycles.Probe.integrated
#print axioms Cycles.Probe.heat_contact
#print axioms Cycles.Bare.lower_rule
#print axioms Cycles.Bare.lower_unique
#print axioms Cycles.Bare.lower_sq
#print axioms Cycles.Bare.aligned
#print axioms Cycles.Bare.matrix_support
#print axioms Cycles.Bare.entry_bd
#print axioms Cycles.Bare.block_size
#print axioms Cycles.Bare.mode_row
#print axioms Cycles.Bare.mode_term
#print axioms Cycles.Filling.as_average
#print axioms Cycles.Filling.weight_tilt
#print axioms Cycles.Filling.slopes
#print axioms Cycles.Filling.deviation
