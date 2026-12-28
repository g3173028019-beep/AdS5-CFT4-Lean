import AdS5CFT4.Protected.TwoLoopBPSMeasuredMark
import AdS5CFT4.Protected.TwoLoopBPSProjectedRow
import AdS5CFT4.Protected.TwoLoopBPSProjectedColor
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (joinEight)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_right)
open scoped Classical BigOperators
variable {K N:ℕ}
lemma map_trace_ring{R T:Type*}[CommRing R][CommRing T](f:R→+*T)(A:Mat N R):f (trace A)=trace (f.mapMatrix A):=AddMonoidHom.map_trace f A
lemma map_joinEight{R T:Type*}[CommRing R][CommRing T](f:R→+*T)(A B C U V:Mat N R):
 f (joinEight A B C U V)=joinEight (f.mapMatrix A) (f.mapMatrix B) (f.mapMatrix C) (f.mapMatrix U) (f.mapMatrix V):=by
 simp only [joinEight,map_add,map_sub,map_mul,map_trace_ring]
lemma map_color_E{R T:Type*}[CommRing R][CommRing T](f:R→+*T)(p:Ix N):f.mapMatrix (E p)=E p:=by
 ext i j;simp [E,Matrix.single_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
lemma map_color_br{R T:Type*}[CommRing R][CommRing T](f:R→+*T)(A B:Mat N R):f.mapMatrix (br A B)=br (f.mapMatrix A) (f.mapMatrix B):=by simp only [br,map_sub,map_mul]
def constMat(K:ℕ)(A:Mat N ℂ):Mat N (Poly K N):=(C:ℂ→+*Poly K N).mapMatrix A
lemma const_join_read(B U V:Mat N ℂ)(e f:Ix N):
 joinEight (E (d f)) (constMat K B) (br (constMat K B) (E e)) (constMat K U) (constMat K V)=C (joinEight (E (d f)) B (br B (E e)) U V):=by
 rw [map_joinEight,map_color_E,map_color_br,map_color_E];rfl
theorem actual_measured_cubic_gap(hN:2≤N)(a:Fin K)(q:ℕ)(B U V:Mat N ℂ):
 Gaussian.inner (pureTrace N a (q+1)) (joinEight ((S a)^q) (constMat K B) (br (constMat K B) (S a)) (constMat K U) (constMat K V))=
 (Gaussian.inner (pureTrace N a (q+1)) (pureTrace N a (q+1))/((N:ℂ)^2-1))*(∑e:Ix N,joinEight (E (d e)) B (br B (E e)) U V):=by
 rw [actual_cubic_gap_expand]
 simp only [inner_sum_right]
 let F:=pureTrace N a (q+1)
 let w:=Gaussian.inner F F/((N:ℂ)^2-1)
 have M(e f:Ix N):Gaussian.inner F (X (a,e)*firstMark a f q*joinEight (E (d f)) (constMat K B) (br (constMat K B) (E e)) (constMat K U) (constMat K V))=
 w*(literalColorProj e.1 e.2 f.1 f.2*joinEight (E (d f)) B (br B (E e)) U V):=by
   rw [const_join_read,mul_comm (X (a,e)*firstMark a f q),inner_const_mul_actual_right]
   unfold F at *
   rw [actual_mark_product_pair hN a q e.1 e.2 f.1 f.2]
   unfold w;ring
 change (∑e:Ix N,∑f:Ix N,Gaussian.inner F (X (a,e)*firstMark a f q*joinEight (E (d f)) (constMat K B) (br (constMat K B) (E e)) (constMat K U) (constMat K V)))=w*(∑e:Ix N,joinEight (E (d e)) B (br B (E e)) U V)
 simp_rw [M,←mul_sum,actual_projector_row]
theorem actual_measured_power_gap(hN:2≤N)(a:Fin K)(q:ℕ)(B:Mat N ℂ)(hB:trace B=0)(j k:ℕ):
 Gaussian.inner (pureTrace N a (q+1)) (joinEight ((S a)^q) (constMat K B) (br (constMat K B) (S a)) (constMat K (B^j)) (constMat K (B^k)))=
 (2*Gaussian.inner (pureTrace N a (q+1)) (pureTrace N a (q+1))/((N:ℂ)^2-1))*(trace (B*B)*trace (B^j)*trace (B^k)+(N:ℂ)*trace (B*B^j)*trace (B^k*B)):=by
 rw [actual_measured_cubic_gap hN,actual_projected_join B hB j k];ring
#print axioms actual_measured_cubic_gap
#print axioms actual_measured_power_gap
end AdS5CFT4.Protected.TwoLoopBPS
