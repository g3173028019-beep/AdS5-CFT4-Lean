import AdS5CFT4.Moduli.CoulombThresholdWeightedLaplacian
/-! The trace of the physical transverse quadratic form is 5 times
the total weight. Its complement yields the entire weighted sum of
rank-one longitudinal tensors, even with degenerate masses. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce Finset
open scoped BigOperators
def normalQuadratic{ι:Type*}[Fintype ι](D:ι→RealSix)(w:ι→ℝ)(u:RealSix):ℝ:=
 ∑r:ι,w r*(dot (unitD (D r)) u)^2
def normalTensor{ι:Type*}[Fintype ι](D:ι→RealSix)(w:ι→ℝ)(i j:Fin 6):ℝ:=
 ∑r:ι,w r*unitD (D r) i*unitD (D r) j
lemma basis_mass(i:Fin 6):massSq (basisProbe i)=1:=by
 unfold massSq basisProbe
 simp [ite_pow]
theorem actual_projector_trace{d:RealSix}(hd:d≠0):
 (∑i:Fin 6,massSq (orthPart d (basisProbe i)))=5:=by
 simp_rw [orthPart_sq hd,basis_mass,probe_dot]
 rw [sum_sub_distrib]
 have E:(∑i:Fin 6,unitD d i^2)=1:=by rw [←massSq,←dot_self_mass,unitD_sq hd]
 rw [E]
 norm_num
theorem actual_weight_trace{ι:Type*}[Fintype ι](D:ι→RealSix)(sd:∀r,D r≠0)(w:ι→ℝ):
 (∑i:Fin 6,weightedQuadratic D w (basisProbe i))=5*(∑r:ι,w r):=by
 unfold weightedQuadratic
 rw [sum_comm]
 have E(r:ι):(∑i:Fin 6,massSq (orthPart (D r) (basisProbe i)))=5:=actual_projector_trace (sd r)
 simp_rw [←mul_sum,E]
 rw [mul_sum]
 apply sum_congr rfl;intro r _
 ring
theorem actual_complementary_quadratic{ι:Type*}[Fintype ι](D:ι→RealSix)(sd:∀r,D r≠0)
 (w:ι→ℝ)(u:RealSix):
 weightedQuadratic D w u+normalQuadratic D w u=(∑r:ι,w r)*massSq u:=by
 unfold weightedQuadratic normalQuadratic
 have E(r:ι):massSq (orthPart (D r) u)=massSq u-(dot (unitD (D r)) u)^2:=orthPart_sq (sd r) u
 simp_rw [E]
 rw [←sum_add_distrib,sum_mul]
 apply sum_congr rfl;intro r _
 ring
theorem actual_normal_from_transverse{ι κ:Type*}[Fintype ι][Fintype κ]
 (D:ι→RealSix)(E:κ→RealSix)(sd:∀r,D r≠0)(se:∀r,E r≠0)(w:ι→ℝ)(z:κ→ℝ)
 (H:∀u:RealSix,weightedQuadratic D w u=weightedQuadratic E z u)(u:RealSix):
 normalQuadratic D w u=normalQuadratic E z u:=by
 have J:(∑i:Fin 6,weightedQuadratic D w (basisProbe i))=
     ∑i:Fin 6,weightedQuadratic E z (basisProbe i):=sum_congr rfl (fun i _=>H _)
 rw [actual_weight_trace D sd,actual_weight_trace E se] at J
 have W:(∑r:ι,w r)=∑r:κ,z r:=by linarith only [J]
 have A:=actual_complementary_quadratic D sd w u
 have B:=actual_complementary_quadratic E se z u
 rw [H,W] at A
 linarith only [A,B]
lemma normal_diag{ι:Type*}[Fintype ι](D:ι→RealSix)(w:ι→ℝ)(i:Fin 6):
 normalQuadratic D w (basisProbe i)=normalTensor D w i i:=by
 unfold normalQuadratic normalTensor
 simp_rw [probe_dot]
 apply sum_congr rfl;intro r _
 ring
lemma normal_pair{ι:Type*}[Fintype ι](D:ι→RealSix)(w:ι→ℝ)(i j:Fin 6):
 normalQuadratic D w (probePair i j)=normalTensor D w i i+2*normalTensor D w i j+normalTensor D w j j:=by
 unfold normalQuadratic normalTensor
 rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
 apply sum_congr rfl;intro r _
 rw [probe_pair_dot]
 ring
theorem actual_tensor_from_quartic{ι κ:Type*}[Fintype ι][Fintype κ]
 (D:ι→RealSix)(E:κ→RealSix)(sd:∀r,D r≠0)(se:∀r,E r≠0)(w:ι→ℝ)(z:κ→ℝ)
 (H:∀u:RealSix,weightedQuartic D w u=weightedQuartic E z u)(i j:Fin 6):
 normalTensor D w i j=normalTensor E z i j:=by
 have W(u:RealSix):normalQuadratic D w u=normalQuadratic E z u:=
  actual_normal_from_transverse D E sd se w z
   (actual_quadratic_from_quartic D E sd se w z H) u
 have A:=W (basisProbe i)
 have B:=W (basisProbe j)
 have C:=W (probePair i j)
 rw [normal_diag,normal_diag] at A B
 rw [normal_pair,normal_pair] at C
 linarith only [A,B,C]
#print axioms actual_weight_trace
#print axioms actual_tensor_from_quartic
end AdS5CFT4.Moduli.CoulombThreshold
