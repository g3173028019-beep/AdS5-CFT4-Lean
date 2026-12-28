import AdS5CFT4.SUSY.SU2TwoLoopTraceVertex
/-! Reading the actual three cyclic cuts with one spectator.
Only the first cyclic gap vanishes, whereas the other two
deliver two distinct oriented length-four traces. The N²
factor comes from two independent closed color index loops. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
variable {R:Type*}[CommRing R]
set_option backward.isDefEq.respectTransparency false
lemma spectatorX{N:ℕ}(C B A:Mat N R)(hA:trace A=0):
 singleRead C B A 1 1=0:=by
 rw [single_sewing]
 simp only [paired_routes,Matrix.one_mul,Matrix.mul_one,hA,mul_zero,zero_mul]
 ring
lemma spectatorY{N:ℕ}(C B A:Mat N R)(hA:trace A=0)(hB:trace B=0)(hC:trace C=0):
 singleRead C B 1 A 1= -(N:R)^2*trace (A*C*B):=by
 rw [single_sewing]
 simp only [paired_routes,Matrix.one_mul,Matrix.mul_one,hA,hB,hC,mul_zero,zero_mul,
  Matrix.trace_one,Fintype.card_fin,nsmul_eq_mul,mul_one]
 have E:trace (B*C*A)=trace (C*A*B):=by
   rw [show B*C*A=B*(C*A) by simp [mul_assoc],Matrix.trace_mul_comm]
 have F:trace (B*A*C)=trace (A*C*B):=by
   rw [show B*A*C=B*(A*C) by simp [mul_assoc],Matrix.trace_mul_comm]
 simp only [mul_assoc] at E F ⊢
 rw [E,F];ring
lemma spectatorZ{N:ℕ}(C B A:Mat N R)(hA:trace A=0)(hB:trace B=0)(hC:trace C=0):
 singleRead C B 1 1 A= -(N:R)^2*trace (B*C*A):=by
 rw [single_sewing]
 simp only [paired_routes,Matrix.one_mul,Matrix.mul_one,hA,hB,hC,mul_zero,zero_mul,
   Matrix.trace_one,Fintype.card_fin,nsmul_eq_mul,mul_one]
 have E:trace (C*A*B)=trace (B*C*A):=by
   simpa only [mul_assoc] using Matrix.trace_mul_comm (C*A) B
 have F:trace (B*A*C)=trace (A*C*B):=by
   rw [show B*A*C=B*(A*C) by simp [mul_assoc],Matrix.trace_mul_comm]
 simp only [mul_assoc] at E F ⊢
 rw [E,F]
 ring
open MvPolynomial
abbrev P{N:ℕ}:Mat N (Poly 2 N):=S 0
abbrev Z{N:ℕ}:Mat N (Poly 2 N):=S 1
def A4(N:ℕ):Poly 2 N:=T4 N 0 1 0 1
def B4(N:ℕ):Poly 2 N:=T4 N 0 0 1 1
def dif(N:ℕ):Poly 2 N:=A4 N-B4 N
lemma cReadPZ(N:ℕ):
 trace (P*br (P (N:=N)) Z*Z)= -(dif N):=by
 unfold br dif A4 B4 T4
 rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub]
 simp only [P,Z,mul_assoc];ring
lemma cReadZP(N:ℕ):
 trace (Z*br (P (N:=N)) Z*P)=dif N:=by
 unfold br dif A4 B4
 rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub]
 have E:trace (Z (N:=N)*(P*Z)*P)=T4 N 0 1 0 1:=by
   unfold T4
   show trace (S 1*(S 0*S 1)*S 0)=trace (S 0*S 1*S 0*S 1)
   rw [mul_assoc (S 1) (S 0*S 1) (S 0),Matrix.trace_mul_comm]
 have F:trace (Z (N:=N)*(Z*P)*P)=T4 N 0 0 1 1:=by
   unfold T4
   show trace (S 1*(S 1*S 0)*S 0)=trace (S 0*S 0*S 1*S 1)
   rw [←mul_assoc (S 1) (S 1) (S 0),mul_assoc (S 1*S 1) (S 0) (S 0),Matrix.trace_mul_comm]
   simp only [mul_assoc]
 rw [E,F]
lemma singleX{N:ℕ}(hN:0<N)(B a:Fin 2):readF 0 1 B (S (N:=N) a) 1 1=0:=
 spectatorX _ _ _ (S_trace hN _)
lemma singleY{N:ℕ}(hN:0<N)(B a:Fin 2):
 readF 0 1 B 1 (S (N:=N) a) 1= -(N:Poly 2 N)^2*trace (S a*br P Z*S B):=
 spectatorY _ _ _ (S_trace hN _) (S_trace hN _) (trace_br_zero _ _)
lemma singleZ{N:ℕ}(hN:0<N)(B a:Fin 2):
 readF 0 1 B 1 1 (S (N:=N) a)= -(N:Poly 2 N)^2*trace (S B*br P Z*S a):=
 spectatorZ _ _ _ (S_trace hN _) (S_trace hN _) (trace_br_zero _ _)
lemma U3_alternating_z{N:ℕ}(hN:0<N):U3 0 1 1 (A4 N)=4*(N:Poly 2 N)^2*dif N:=by
 rw [A4,actual_U3_T4]
 norm_num [δ,readCut]
 simp only [singleY hN,singleZ hN]
 simp only [cReadPZ,cReadZP,add_zero,zero_add,neg_zero]
 ring
lemma U3_alternating_p{N:ℕ}(hN:0<N):U3 0 1 0 (A4 N)=4*(N:Poly 2 N)^2*dif N:=by
 rw [A4,actual_U3_T4]
 norm_num [δ,readCut]
 simp only [singleY hN,singleZ hN]
 simp only [cReadPZ,cReadZP,add_zero,zero_add,neg_zero]
 ring
lemma U3_adjacent_z{N:ℕ}(hN:0<N):U3 0 1 1 (B4 N)= -2*(N:Poly 2 N)^2*dif N:=by
 rw [B4,actual_U3_T4]
 norm_num [δ,readCut]
 simp only [singleX hN,singleY hN,singleZ hN]
 simp only [cReadPZ,cReadZP,add_zero,zero_add,neg_zero]
 ring
lemma U3_adjacent_p{N:ℕ}(hN:0<N):U3 0 1 0 (B4 N)= -2*(N:Poly 2 N)^2*dif N:=by
 rw [B4,actual_U3_T4]
 norm_num [δ,readCut]
 simp only [singleX hN,singleY hN,singleZ hN]
 simp only [cReadPZ,cReadZP,add_zero,zero_add,neg_zero]
 ring
#print axioms spectatorX
#print axioms spectatorY
#print axioms spectatorZ
#print axioms U3_alternating_z
#print axioms U3_alternating_p
#print axioms U3_adjacent_z
#print axioms U3_adjacent_p
end AdS5CFT4.SUSY.SU2TwoLoop
