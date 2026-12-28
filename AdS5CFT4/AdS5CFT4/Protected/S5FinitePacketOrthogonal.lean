import AdS5CFT4.Protected.S5FlavorActualIsometry

/-! Different protected charges are genuinely orthogonal in the original
colored Gaussian, not merely independent Hilbert labels. The weighted
flavor relation preserves this degree orthogonality after arbitrary
finite null source sums and the previous measured SPO projection. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet
open MvPolynomial Finset RoundFive KK.Polarization MixedExchange
open AdS5CFT4.Protected.SingleParticle (projectedSingle projected_homogeneous)
open scoped Classical ComplexConjugate
variable {E:Type*}[Fintype E]

lemma color_degree_orthogonal(F G:Poly E){i j:ℕ}(HF:F.IsHomogeneous i)(HG:G.IsHomogeneous j)(h:i≠j):Gaussian.inner F G=0:=by
 rw [Gaussian.inner_coeff]
 apply sum_eq_zero;intro d hd
 have D:d.degree=i:=by by_contra H;exact (mem_support_iff.mp hd) (HF.coeff_eq_zero H)
 rw [HG.coeff_eq_zero (by rw [D];exact h),mul_zero,zero_mul]

theorem distinct_packet_charges(F G:Poly E){i j:ℕ}(HF:F.IsHomogeneous i)(HG:G.IsHomogeneous j)(h:i≠j)(c d:Null→₀ℂ):
 Gaussian.inner (colorSum F c) (colorSum G d)=0:=by
 unfold colorSum
 simp_rw [Perturbative.BargmannTransport.inner_sum_left,Perturbative.BargmannTransport.inner_sum_right,WickReal.Frame.inner_scalarL,WickReal.Frame.inner_scalarR,
 actual_weighted_Gram _ _ _ _ j HG,color_degree_orthogonal F G HF HG h,mul_zero,Finset.sum_const_zero]

theorem distinct_actualSPO(N i j:ℕ)(h:i≠j)(A:S5Spectral.Harmonic i)(B:S5Spectral.Harmonic j):
 Gaussian.inner (actualSPO N i A) (actualSPO N j B)=0:=by
 unfold actualSPO normalizedLift
 simp only [LinearMap.smul_apply,smul_eq_C_mul,WickReal.Frame.inner_scalarL,WickReal.Frame.inner_scalarR]
 have E:Gaussian.inner (harmonicLift (projectedSingle N (i+2)) i (projected_homogeneous _ _) A) (harmonicLift (projectedSingle N (j+2)) j (projected_homogeneous _ _) B)=0:=distinct_packet_charges _ _ (projected_homogeneous _ _) (projected_homogeneous _ _) (by omega) _ _
 rw [E];ring

#print axioms distinct_packet_charges
#print axioms distinct_actualSPO
end AdS5CFT4.Protected.S5Packet
