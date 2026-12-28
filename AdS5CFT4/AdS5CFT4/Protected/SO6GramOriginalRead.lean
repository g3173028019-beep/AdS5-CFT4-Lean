import AdS5CFT4.Protected.SO6SingletGramSpectrum
/-! Bind the complete measured singlet Gram to the very same
original polynomial trace sources used for the independently
computed one-loop rows. The frame evaluation is trace-free,
so the exact original derivative equations apply to these fields. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset MvPolynomial
open AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical ComplexConjugate
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

set_option maxHeartbeats 800000 in
theorem frame_A_full(B:TraceBasis N ι):
 polynomialFrame B (SixSinglet.A:SixSinglet.P (Fin N))=singletState B 0:=by
 change polynomialFrame B SixSinglet.A=∑s:Fin 6,∑t:Fin 6,pktA B s t
 simp only [SixSinglet.A,map_sum]
 apply sum_congr rfl;intro s _
 apply sum_congr rfl;intro t _
 change polynomialFrame B (SixSinglet.blocked s t)=pktA B s t
 rw [literal_A]
 unfold SixSinglet.blocked tr word
 simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 rw [AddMonoidHom.map_trace]
 change ((polynomialFrame B).toRingHom.mapMatrix (_ * (_ * (_ * _)))).trace=_
 simp only [map_mul,frame_field,Matrix.mul_assoc]
set_option maxHeartbeats 800000 in
theorem frame_B_full(B:TraceBasis N ι):
 polynomialFrame B (SixSinglet.B:SixSinglet.P (Fin N))=singletState B 1:=by
 change polynomialFrame B SixSinglet.B=∑s:Fin 6,∑t:Fin 6,pktB B s t
 simp only [SixSinglet.B,map_sum]
 apply sum_congr rfl;intro s _
 apply sum_congr rfl;intro t _
 change polynomialFrame B (SixSinglet.alternating s t)=pktB B s t
 rw [literal_B]
 unfold SixSinglet.alternating tr word
 simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 rw [AddMonoidHom.map_trace]
 change ((polynomialFrame B).toRingHom.mapMatrix (_ * (_ * (_ * _)))).trace=_
 simp only [map_mul,frame_field,Matrix.mul_assoc]

theorem frame_C_full(B:TraceBasis N ι):
 polynomialFrame B (SixSinglet.C2:SixSinglet.P (Fin N))=singletState B 2:=by
 rw [frame_C]
 unfold C4 K singletState totalPacket
 rw [Finset.sum_mul]
 simp_rw [Finset.mul_sum]
 apply sum_congr rfl;intro s _
 apply sum_congr rfl;intro t _
 change T s s*T t t=pktC B s t
 rw [literal_C,original_phi_pair,original_phi_pair]
theorem frame_E_full(B:TraceBasis N ι):
 polynomialFrame B (SixSinglet.E2:SixSinglet.P (Fin N))=singletState B 3:=by
 rw [frame_E]
 unfold E4 singletState totalPacket
 apply sum_congr rfl;intro s _
 apply sum_congr rfl;intro t _
 change T s t*T s t=pktE B s t
 rw [literal_E,original_phi_pair]

theorem frame_traceless(B:TraceBasis N ι)(s:Fin 6):
 (phi B s).trace=0:=by
 unfold phi
 rw [Matrix.trace_sum]
 apply sum_eq_zero;intro a _
 rw [Matrix.trace_smul]
 unfold gmat
 change _ • (((((Real.sqrt 2:ℝ):ℂ) • B.T a)).map MvPolynomial.C).trace=_
 rw [←AddMonoidHom.map_trace,Matrix.trace_smul,B.traceless,smul_zero,map_zero,smul_zero]

/-- Actual Radial Gaussian null packets at exceptional finite
ranks are operator identities, by measured positive definiteness.
No independent trace-coordinate assumption is imposed. -/
def linearState(B:TraceBasis N ι)(v:Fin 4→ℂ):R ι:=
 ∑i:Fin 4,C (v i)*singletState B i
lemma linear_state_gram(B:TraceBasis N ι)(v w:Fin 4→ℂ):
 Gaussian.inner (linearState B v) (linearState B w)=
 ∑j:Fin 4,∑i:Fin 4,conj (v i)*w j*measuredG B i j:=by
 unfold linearState measuredG
 simp only [AdS5CFT4.Perturbative.BargmannTransport.inner_sum_left,
   AdS5CFT4.Perturbative.BargmannTransport.inner_sum_right,
   AdS5CFT4.Protected.WickReal.Frame.inner_scalarL,AdS5CFT4.Protected.WickReal.Frame.inner_scalarR]
 apply sum_congr rfl;intro j _
 rw [Finset.mul_sum]
 apply sum_congr rfl;intro i _;ring

theorem rank2_relations(B:TraceBasis 2 ι)(H:HermitianColor B):
 linearState B ![-2,0,1,0]=0 ∧ linearState B ![-1,-1,0,1]=0:=by
 constructor
 · apply (Gaussian.inner_self_zero_iff _).mp
   rw [linear_state_gram,actual_closedGram B H (by decide)]
   norm_num [closedGram,Fin.sum_univ_four,map_neg,map_ofNat,map_zero,map_one]
 · apply (Gaussian.inner_self_zero_iff _).mp
   rw [linear_state_gram,actual_closedGram B H (by decide)]
   norm_num [closedGram,Fin.sum_univ_four,map_neg,map_ofNat,map_zero,map_one]

theorem rank3_relation(B:TraceBasis 3 ι)(H:HermitianColor B):
 linearState B ![-4,-2,1,2]=0:=by
 apply (Gaussian.inner_self_zero_iff _).mp
 rw [linear_state_gram,actual_closedGram B H (by decide)]
 norm_num [closedGram,Fin.sum_univ_four,map_neg,map_ofNat,map_zero,map_one]

#print axioms frame_A_full
#print axioms frame_B_full
#print axioms frame_traceless
#print axioms rank2_relations
#print axioms rank3_relation
end AdS5CFT4.Protected.RectangularGram
