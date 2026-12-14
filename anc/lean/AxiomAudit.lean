import InfiniteSupport
import EquivalencesAndConsequences
import EpsilonZeroCounterexamples
import SUnitCertificates
import QualityCertificates

-- Part 1: Equivalences and conditional consequences (9 theorems)
#print axioms ABC.exceptionalSet_eq_qualitySet
#print axioms ABC.abc_iff_lt_constant_mul
#print axioms ABC.abc_iff_quality
#print axioms ABC.lt_constant_mul_iff_quality
#print axioms ABC.asymptotic_flt_of_abc_one_third
#print axioms ABC.asymptotic_flt_of_abc
#print axioms Erdos977.murty_wong_chebyshev_of_abc
#print axioms Erdos977.erdos_977_factorial_of_abc
#print axioms Erdos977.murty_wong_sharp_of_abc

-- Part 2: Sharpness at epsilon <= 0 (7 theorems)
#print axioms ABC.two_pow_add_two_dvd_three_pow_two_pow_sub_one
#print axioms ABC.three_pow_two_pow_radical_bound
#print axioms ABC.infinite_counterexamples_at_zero
#print axioms ABC.infinite_counterexamples_of_nonpos
#print axioms ABC.not_abc_at_zero
#print axioms ABC.not_quality_at_zero
#print axioms ABC.not_lt_constant_mul_at_zero

-- Part 3: Unbounded-c S-unit search engine and classifications (13 theorems)
#print axioms ABC.SUnit.powMod_eq
#print axioms ABC.SUnit.check_sound
#print axioms ABC.SUnit.decomp
#print axioms ABC.SUnit.complete_le_of_check
#print axioms ABC.SUnit.S23_le_iff
#print axioms ABC.SUnit.S23_iff
#print axioms ABC.SUnit.S235_le_iff
#print axioms ABC.SUnit.S235_iff
#print axioms ABC.SUnit.S2357_le_iff
#print axioms ABC.SUnit.S2357_iff
#print axioms ABC.SUnit.abc_hits_23
#print axioms ABC.SUnit.abc_hits_235
#print axioms ABC.SUnit.abc_hits_2357

-- Part 4: Radical-pigeonhole high-quality search engine and classifications (13 theorems)
#print axioms ABC.Quality.radical_triple_of_coprime
#print axioms ABC.Quality.pairwise_coprime_iff_coprime
#print axioms ABC.Quality.quality_gt_div_iff
#print axioms ABC.Quality.pigeonhole_pair
#print axioms ABC.Quality.radGeAux_sound
#print axioms ABC.Quality.runVerifyShardsOn_complete
#print axioms ABC.Quality.checkHitCert_sound
#print axioms ABC.Quality.abc_quality_gt_7_5_le_100000_le_iff
#print axioms ABC.Quality.abc_quality_gt_7_5_le_100000_iff
#print axioms ABC.Quality.abc_quality_gt_3_2_le_1000000_le_iff
#print axioms ABC.Quality.abc_quality_gt_3_2_le_1000000_iff
#print axioms ABC.Quality.abc_quality_gt_8_5_le_10000000_le_iff
#print axioms ABC.Quality.abc_quality_gt_8_5_le_10000000_iff

-- Part 5: all-height congruence detection and transfer
#print axioms ABC.SUnit.detect_sound
#print axioms ABC.SUnit.validated
#print axioms ABC.SUnit.detects2357
#print axioms ABC.SUnit.stripOutside
#print axioms ABC.SUnit.transfer
#print axioms ABC.SUnit.extended2357_iff
#print axioms ABC.SUnit.infinite_chain
#print axioms ABC.SUnit.exists_infinite2357
