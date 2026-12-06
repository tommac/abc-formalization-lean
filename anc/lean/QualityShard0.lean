import QualityData

namespace ABC.Quality

theorem q14_sh0 :
    runVerifyShardOn 240 100000 7 5 317 20 8 0 Primes317 Buckets240 Hits14_100k = true := by
  decide +kernel

theorem q15_sh0 :
    runVerifyShardOn 464 1000000 3 2 1009 22 8 0 Primes1009 Buckets464 Hits15_1M = true := by
  decide +kernel

theorem q16_sh0 :
    runVerifyShardOn 825 10000000 8 5 3163 25 8 0 Primes3163 Buckets825 Hits16_10M = true := by
  decide +kernel

end ABC.Quality
