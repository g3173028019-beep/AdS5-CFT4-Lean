import AdS5CFT4.Protected.HeavyLightQuadraticTraceGram
import AdS5CFT4.Protected.BPSProductRayleigh
noncomputable section
namespace AdS5CFT4.Protected.HeavyLightGram
open Matrix Finset MeasureTheory MvPolynomial Gaussian
open AdS5CFT4.Protected.BPSProductGradient (Chart jointChart jointMP state law grad comm mark thePair pair_unique original_lower joint_zero joint_one center_read)
open AdS5CFT4.Perturbative.HolomorphicFterm (gen low H)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate
variable {N:ℕ}
def center(A:M N):M N:=A-(Matrix.trace A/(N:ℂ))•1
lemma center_trace(hN:0<N)(A:M N):Matrix.trace (center A)=0:=by
 unfold center;rw [Matrix.trace_sub,Matrix.trace_smul];simp [Matrix.trace,smul_eq_mul]
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring
lemma left_center(A X:M N):center A*X-X*center A=A*X-X*A:=by
 unfold center;simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one];abel
lemma right_center(A X:M N):A*center X-center X*A=A*X-X*A:=by
 unfold center;simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one];abel
def heavyA(F:P N)(z:E N→ℂ):M N:=(grad F z).transpose
lemma A_trace(F:P N)(h:∑i:Fin N,pderiv (i,i) F=0)(z:E N→ℂ):Matrix.trace (heavyA F z)=0:=by
 unfold heavyA;rw [Matrix.trace_transpose]
 exact center_read F h z
lemma gen_eval(z:Chart N)(i j:Fin N):eval (jointChart N z) (gen (mark i j))=(light z.1*light z.2-light z.2*light z.1) i j:=by
 simp [gen,mark,thePair,map_sum,map_sub,map_mul,joint_zero,joint_one,light,Matrix.mul_apply,Finset.sum_sub_distrib]
lemma original_H_point(F G:P N)(z:Chart N):
 eval (jointChart N z) (H (state F G))=Matrix.trace ((light z.1*light z.2-light z.2*light z.1)*(comm F G z).transpose):=by
 unfold H;rw [map_sum,Fintype.sum_prod_type,sum_eq_single thePair]
 · rw [Fintype.sum_prod_type]
   change (∑i:Fin N,∑j:Fin N,eval (jointChart N z) (gen (mark i j)*low (mark i j) (state F G)))=_
   simp only [map_mul,gen_eval,original_lower,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply]
 · intro a _ ha;exact False.elim (ha (pair_unique a))
 · simp
lemma cyclic_commutator_trace(Z A X:M N)(hZA:Z*A=A*Z):
 (-2:ℂ)*Matrix.trace ((Z*X-X*Z)*(A*X-X*A))=4*(Matrix.trace (X*(1*(X*(Z*A))))-Matrix.trace (X*(A*(X*Z)))):=by
 have T1:Matrix.trace ((Z*X)*(A*X))=Matrix.trace (X*(A*(X*Z))):=by rw [show (Z*X)*(A*X)=Z*(X*(A*X)) by noncomm_ring,Matrix.trace_mul_comm];simp only [Matrix.mul_assoc]
 have T2:Matrix.trace ((Z*X)*(X*A))=Matrix.trace (X*(1*(X*(Z*A)))):=by
  calc
   _=Matrix.trace (Z*(X*(X*A))):=by congr 1;noncomm_ring
   _=Matrix.trace ((X*(X*A))*Z):=Matrix.trace_mul_comm _ _
   _=Matrix.trace (X*(X*(A*Z))):=by congr 1;noncomm_ring
   _=_:=by rw [←hZA,one_mul]
 have T3:Matrix.trace ((X*Z)*(A*X))=Matrix.trace (X*(1*(X*(Z*A)))):=by
  calc
   _=Matrix.trace (((X*Z)*A)*X):=by congr 1;noncomm_ring
   _=Matrix.trace (X*((X*Z)*A)):=Matrix.trace_mul_comm _ _
   _=_:=by simp only [one_mul,Matrix.mul_assoc]
 have T4:Matrix.trace ((X*Z)*(X*A))=Matrix.trace (X*(A*(X*Z))):=by rw [Matrix.trace_mul_comm];simp only [Matrix.mul_assoc]
 simp only [sub_mul,mul_sub,Matrix.trace_sub,T1,T2,T3,T4];ring
/-- Original one-loop source. hG measured centered quadratic derivative,
hZA heavy conjugation-invariant derivative from historical measured input. -/
theorem actual_H_action(F G:P N)(z:Chart N)
 (hG:grad G z.2=(2:ℂ)•(center (light z.2)).transpose)
 (hZA:center (light z.1)*heavyA F z.1=heavyA F z.1*center (light z.1)):
 eval (jointChart N z) (H (state F G))=4*eval z.2 (crossedPacket (center (light z.1)*heavyA F z.1) (center (light z.1)) (heavyA F z.1)):=by
 have T:(comm F G z).transpose=(-2:ℂ)•(heavyA F z.1*light z.2-light z.2*heavyA F z.1):=by
  unfold BPSProductGradient.comm heavyA;rw [hG,Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul]
  simp only [Matrix.transpose_smul,Matrix.transpose_transpose,Matrix.smul_mul,Matrix.mul_smul,←smul_sub]
  rw [←neg_sub,neg_smul,right_center];exact smul_neg _ _
 rw [original_H_point,T,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,←left_center,cyclic_commutator_trace _ _ _ hZA]
 simp only [crossedPacket,map_sub,actual_trace_eval]
lemma point_packet_norm(P0 U V:M N)(hU:Matrix.trace U=0)(hV:Matrix.trace V=0):
 inner (C (4:ℂ)*crossedPacket P0 U V) (C (4:ℂ)*crossedPacket P0 U V)=16*((N:ℂ)*dot P0 P0+conj (Matrix.trace P0)*Matrix.trace P0+dot U U*dot V V+dot U V*dot V U):=by
 rw [inner_scalarL,inner_scalarR,centered_crossed_gram P0 U V hU hV];norm_num [map_ofNat] <;>ring
def H2local(F:P N)(z:E N→ℂ):ℂ:=
 let Z:=center (light z);let A:=heavyA F z;let W:=Z*A
 16*((N:ℂ)*dot W W+conj (Matrix.trace W)*Matrix.trace W+dot Z Z*dot A A+dot Z A*dot A Z)
/-- Full measured finite-color H² on independent heavy-light state. -/
theorem actual_H2(F G:P N)(hN:0<N)(hf:∑i:Fin N,pderiv (i,i) F=0)
 (hG:∀x:E N→ℂ,grad G x=(2:ℂ)•(center (light x)).transpose)
 (hZA:∀z:E N→ℂ,center (light z)*heavyA F z=heavyA F z*center (light z)):
 inner (H (state F G)) (H (state F G))=∫z,H2local F z ∂ensemble (E N):=by
 let Q:=H (state F G)
 have I:Integrable (fun z:Chart N=>conj (eval (jointChart N z) Q)*eval (jointChart N z) Q) (law N):=by
  simpa only [Function.comp_def] using (jointMP N).integrable_comp_of_integrable (integrable_pair Q Q)
 calc
  _=∫z:Chart N,conj (eval (jointChart N z) Q)*eval (jointChart N z) Q ∂law N:=by unfold Gaussian.inner;rw [←(jointMP N).integral_comp'] <;>rfl
  _=∫z,∫x,conj (eval (jointChart N (z,x)) Q)*eval (jointChart N (z,x)) Q ∂ensemble (E N) ∂ensemble (E N):=by rw [law,integral_prod _ I] <;>rfl
  _=_:=by
   apply integral_congr_ae;filter_upwards with z
   let P0:=center (light z)*heavyA F z
   let U:=center (light z)
   let V:=heavyA F z
   have K(x:E N→ℂ):eval (jointChart N (z,x)) Q=eval x (C (4:ℂ)*crossedPacket P0 U V):=by
    simp only [Q,map_mul,eval_C];exact actual_H_action F G (z,x) (hG x) (hZA z)
   simp_rw [K]
   change Gaussian.inner (C (4:ℂ)*crossedPacket P0 U V) (C (4:ℂ)*crossedPacket P0 U V)=H2local F z
   exact point_packet_norm P0 U V (center_trace hN _) (A_trace F hf z)
#print axioms original_H_point
#print axioms actual_H_action
#print axioms actual_H2
end AdS5CFT4.Protected.HeavyLightGram
