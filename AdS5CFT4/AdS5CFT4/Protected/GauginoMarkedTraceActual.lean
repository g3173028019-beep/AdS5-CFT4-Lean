import AdS5CFT4.Protected.GauginoMarkedWordBridge
/-! The mixed physical trace pair is an explicit sum over both colour
assignments of the original scalar Gaussian and two exterior fermion
contractions. Its vacuum component is exactly the previously measured
three-species trace Gram. Therefore the true fixed-charge large-N
limit of the sum of marked placements is n+1 before restoring
spacetime propagators. This construction is full U(N) free colour;
SU(N) removal at n>0 and the interacting descendant are distinct. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino.ThreeSpecies
open AdS5CFT4.Protected AdS5CFT4.Protected.Gaugino
open AdS4CFT3.M2AllRankTraceGram
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (wordExponent EdgeColor)
open Finset MeasureTheory Complex Filter
open scoped Classical BigOperators ComplexConjugate Topology
variable {n:ℕ}
def actualTracePair(N:ℕ)(r s:Fin (n+1)):F (N*N):=
 ∑u:Coloring N (n+2),∑v:Coloring N (n+2),
  let w:=edgeWord (finRotate (n+2)) u
  let z:=edgeWord (finRotate (n+2)) v
  Marked.mixedPair (scalarInv r w) (scalarInv s z) (markerA w) (markerB r w) (markerA z) (markerB s z)
theorem actual_trace_pair(N:ℕ)(r s:Fin (n+1)):
 actualTracePair N r s=pairMetric N r s • (1:F (N*N)):=by
 unfold actualTracePair
 simp_rw [word_actual_pair,←Finset.sum_smul]
 congr 1
 unfold pairMetric Gaussian.inner
 simp_rw [eval_operator,map_sum,Finset.sum_mul,Finset.mul_sum]
 rw [integral_finsetSum _ (fun u _=>integrable_finsetSum _ (fun v _=>Gaussian.integrable_wave
  (wordExponent (tagged (marked r) (finRotate (n+2)) u)) (wordExponent (tagged (marked s) (finRotate (n+2)) v))))]
 simp_rw [integral_finsetSum _ (fun v _=>Gaussian.integrable_wave _ (wordExponent (tagged (marked s) (finRotate (n+2)) v)))]
 rfl
def actualTracePacket(N n:ℕ):F (N*N):=∑r:Fin (n+1),∑s:Fin (n+1),actualTracePair N r s
theorem actual_packet(N n:ℕ):actualTracePacket N n=packetMetric N n • (1:F (N*N)):=by
 unfold actualTracePacket packetMetric
 simp_rw [actual_trace_pair,Finset.sum_smul]
def actualCoefficient(N n:ℕ):ℂ:=ExteriorAlgebra.algebraMapInv (actualTracePacket N n)
lemma coefficient_read(N n:ℕ):actualCoefficient N n=packetMetric N n:=by
 unfold actualCoefficient;rw [actual_packet,map_smul,map_one,smul_eq_mul,mul_one]
theorem true_mixed_planar(n:ℕ):
 Tendsto (fun N:ℕ=>actualCoefficient N n/(N:ℂ)^(n+2)) atTop (𝓝 ((n:ℂ)+1)):=by
 simpa [coefficient_read] using measured_packet_limit n
/-- The spin-antisymmetric bilinear has twice the ordered two-marker
trace. Restore the two canonical Weyl propagators on a separated time
axis and the n canonical complex boson propagators. A stated scalar
word convention normalizes each adjoint insertion by 2π/√N; after
removing the universal separation r^(−2(n+3)), the residual coefficient
is actualCoefficient/(π⁴ N^n), not an assumed planar normalization. -/
def normalizedScaled(N n:ℕ):ℂ:=actualCoefficient N n/((Real.pi:ℂ)^4*(N:ℂ)^(n+2))
theorem matching_scaled_coefficient(n:ℕ):
 Tendsto (fun N:ℕ=>normalizedScaled N n) atTop (𝓝 (((n:ℂ)+1)/(Real.pi:ℂ)^4)):=by
 have H:=(true_mixed_planar n).div_const ((Real.pi:ℂ)^4)
 unfold normalizedScaled
 simpa [div_div,mul_comm] using H
end AdS5CFT4.Protected.Gaugino.ThreeSpecies
#print axioms AdS5CFT4.Protected.Gaugino.ThreeSpecies.actual_trace_pair
#print axioms AdS5CFT4.Protected.Gaugino.ThreeSpecies.true_mixed_planar
#print axioms AdS5CFT4.Protected.Gaugino.ThreeSpecies.matching_scaled_coefficient
