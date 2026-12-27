import Contracts
import FixedGraph
import FreeEdges

/-! Read back all project declarations and their transitive axioms. -/

-- P71Basic
#print P71.Edge
#print axioms P71.Edge
#print P71.Edges
#print axioms P71.Edges
#print P71.vertices
#print axioms P71.vertices
#print P71.levels
#print axioms P71.levels
#print P71.space
#print axioms P71.space
#print P71.span
#print axioms P71.span
#print P71.weight
#print axioms P71.weight
#print P71.Linked
#print axioms P71.Linked
#print P71.Feasible
#print axioms P71.Feasible
#print P71.level
#print axioms P71.level
#print P71.layer
#print axioms P71.layer
#print P71.ends
#print axioms P71.ends
#print P71.long
#print axioms P71.long
#print P71.tri
#print axioms P71.tri
#print P71.rankAt
#print axioms P71.rankAt
#print P71.need
#print axioms P71.need
#print P71.cap
#print axioms P71.cap
#print P71.quota
#print axioms P71.quota
#print P71.value
#print axioms P71.value
#print P71.Rule
#print axioms P71.Rule
#print P71.Pattern
#print axioms P71.Pattern
#print P71.Winner
#print axioms P71.Winner
#check P71.mem_vertices
#print axioms P71.mem_vertices
#check P71.mem_levels
#print axioms P71.mem_levels
#check P71.mem_space
#print axioms P71.mem_space
#check P71.level_mem
#print axioms P71.level_mem
#check P71.mem_layer
#print axioms P71.mem_layer
#check P71.layer_card
#print axioms P71.layer_card
#check P71.ends_sub
#print axioms P71.ends_sub
#check P71.ends_card
#print axioms P71.ends_card
#check P71.tri_succ
#print axioms P71.tri_succ
#check P71.tri_zero
#print axioms P71.tri_zero
#check P71.rank_step
#print axioms P71.rank_step
#check P71.rank_tri
#print axioms P71.rank_tri
#check P71.cap_form
#print axioms P71.cap_form
#check P71.cap_zero
#print axioms P71.cap_zero
#check P71.cap_add
#print axioms P71.cap_add
#check P71.quota_bounds
#print axioms P71.quota_bounds
#check P71.cap_last
#print axioms P71.cap_last
#check P71.long_zero
#print axioms P71.long_zero
#check P71.long_last
#print axioms P71.long_last
#check P71.long_step
#print axioms P71.long_step
#check P71.long_space
#print axioms P71.long_space
#check P71.weight_long
#print axioms P71.weight_long

-- P71Rank
#check P71.color_bound
#print axioms P71.color_bound
#check P71.missed_bound
#print axioms P71.missed_bound
#print P71.middle
#print axioms P71.middle
#check P71.middle_card
#print axioms P71.middle_card
#check P71.middle_sub
#print axioms P71.middle_sub
#check P71.misses_middle
#print axioms P71.misses_middle
#check P71.long_subset
#print axioms P71.long_subset
#check P71.long_bound
#print axioms P71.long_bound
#check P71.tight_touches
#print axioms P71.tight_touches

-- P71Ends
#check P71.need_outer
#print axioms P71.need_outer
#check P71.need_middle
#print axioms P71.need_middle
#check P71.tight_left
#print axioms P71.tight_left
#check P71.tight_right
#print axioms P71.tight_right
#check P71.tight_ends
#print axioms P71.tight_ends
#check P71.pattern_ends
#print axioms P71.pattern_ends
#check P71.pattern_linked
#print axioms P71.pattern_linked

-- P71Optimal
#check P71.weight_le
#print axioms P71.weight_le
#check P71.equality_iff
#print axioms P71.equality_iff
#check P71.winner_pattern
#print axioms P71.winner_pattern
#check P71.pattern_saturates
#print axioms P71.pattern_saturates
#check P71.pattern_winner
#print axioms P71.pattern_winner
#check P71.winner_iff
#print axioms P71.winner_iff
#print P71.choices
#print axioms P71.choices
#check P71.mem_choices
#print axioms P71.mem_choices
#check P71.choices_nonempty
#print axioms P71.choices_nonempty
#print P71.Profile
#print axioms P71.Profile
#print P71.join
#print axioms P71.join
#check P71.join_space
#print axioms P71.join_space
#check P71.joined_slice
#print axioms P71.joined_slice
#check P71.join_pattern
#print axioms P71.join_pattern
#print P71.readProfile
#print axioms P71.readProfile
#check P71.join_read
#print axioms P71.join_read
#print P71.profileEquiv
#print axioms P71.profileEquiv
#check P71.exists_winner
#print axioms P71.exists_winner
#check P71.optimum
#print axioms P71.optimum
#check P71.maximizer_iff
#print axioms P71.maximizer_iff

-- P71Count
#check P71.split_union
#print axioms P71.split_union
#check P71.fixed_end_count
#print axioms P71.fixed_end_count
#print P71.factor
#print axioms P71.factor
#print P71.count
#print axioms P71.count
#check P71.choices_card
#print axioms P71.choices_card
#print P71.maximizers
#print axioms P71.maximizers
#check P71.mem_maximizers
#print axioms P71.mem_maximizers
#print P71.maxProfileEquiv
#print axioms P71.maxProfileEquiv
#check P71.count_maximizers
#print axioms P71.count_maximizers

-- P71Prefix
#print P71.Room
#print axioms P71.Room
#check P71.room_iff
#print axioms P71.room_iff
#check P71.extend_iff
#print axioms P71.extend_iff
#check P71.prefix_iff
#print axioms P71.prefix_iff

-- P71Labels
#print P71.Labeling
#print axioms P71.Labeling
#print P71.pos
#print axioms P71.pos
#check P71.pos_inj
#print axioms P71.pos_inj
#check P71.pos_mem
#print axioms P71.pos_mem
#check P71.pos_surj
#print axioms P71.pos_surj
#print P71.code
#print axioms P71.code
#check P71.code_pair
#print axioms P71.code_pair
#check P71.code_injective
#print axioms P71.code_injective
#print P71.distance
#print axioms P71.distance
#check P71.code_span
#print axioms P71.code_span
#print P71.recover
#print axioms P71.recover
#check P71.recover_adj
#print axioms P71.recover_adj
#check P71.code_color
#print axioms P71.code_color
#check P71.constant_along_walk
#print axioms P71.constant_along_walk
#print P71.edgeList
#print axioms P71.edgeList
#check P71.edgeList_mem
#print axioms P71.edgeList_mem
#print P71.place
#print axioms P71.place
#print P71.arrangement
#print axioms P71.arrangement
#check P71.place_edge
#print axioms P71.place_edge
#check P71.place_cases
#print axioms P71.place_cases
#check P71.place_space
#print axioms P71.place_space
#check P71.place_card
#print axioms P71.place_card
#check P71.place_weight
#print axioms P71.place_weight
#check P71.recover_place
#print axioms P71.recover_place
#check P71.place_recover
#print axioms P71.place_recover
#check P71.linked_iff
#print axioms P71.linked_iff
#check P71.place_feasible
#print axioms P71.place_feasible
#check P71.labeled_optimum
#print axioms P71.labeled_optimum
#check P71.labeled_equality
#print axioms P71.labeled_equality

-- P71Domain
#check P71.space_card
#print axioms P71.space_card
#check P71.domain_iff
#print axioms P71.domain_iff
#check P71.tri_eq
#print axioms P71.tri_eq
#check P71.value_formula
#print axioms P71.value_formula
#check P71.tree_cap
#print axioms P71.tree_cap
#check P71.tree_quota
#print axioms P71.tree_quota
#check P71.tree_factor
#print axioms P71.tree_factor
#check P71.tree_count
#print axioms P71.tree_count
#check P71.full_structure
#print axioms P71.full_structure
#check P71.icc_step
#print axioms P71.icc_step
#check P71.sum_tri
#print axioms P71.sum_tri
#check P71.complete_value
#print axioms P71.complete_value
#check P71.complete_count
#print axioms P71.complete_count

-- P71Calibration
#check P71.sum_odd
#print axioms P71.sum_odd
#check P71.tree_split
#print axioms P71.tree_split
#check P71.tree_value
#print axioms P71.tree_value
#check P71.tri_ge_twice
#print axioms P71.tri_ge_twice
#check P71.one_more_cap
#print axioms P71.one_more_cap
#check P71.one_more_value
#print axioms P71.one_more_value
#check P71.one_more_quota
#print axioms P71.one_more_quota
#check P71.one_more_count
#print axioms P71.one_more_count
#check P71.two_positions
#print axioms P71.two_positions
#check P71.five_positions
#print axioms P71.five_positions

-- P71
#check P71.quota_extra
#print axioms P71.quota_extra
#check P71.room_open
#print axioms P71.room_open
#check P71.solution
#print axioms P71.solution
#print P71.MainStatement
#print axioms P71.MainStatement
#print P71.ExtensionStatement
#print axioms P71.ExtensionStatement
#print P71.LabelStatement
#print axioms P71.LabelStatement
#print P71.main_checked
#print axioms P71.main_checked
#print P71.extension_checked
#print axioms P71.extension_checked
#print P71.labels_checked
#print axioms P71.labels_checked
#check P71.fixed_graph
#print axioms P71.fixed_graph
#check P71.free_layer
#print axioms P71.free_layer
#check P71.free_edges
#print axioms P71.free_edges
