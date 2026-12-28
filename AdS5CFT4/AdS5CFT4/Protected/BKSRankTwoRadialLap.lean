import AdS5CFT4.Protected.BKSInvariantLowRead
import AdS5CFT4.Protected.L5BKSMeasuredLapSource
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
def invRawLap(c:Fin 2)(F:Poly 2 2):Poly 2 2:=∑i:Fin 2,∑j:Fin 2,pderiv (c,(j,i)) (pderiv (c,(i,j)) F)
def invRadLapX(F:InvPoly):InvPoly:=6*pderiv 0 F+4*X 0*pderiv 0 (pderiv 0 F)+4*X 1*pderiv 0 (pderiv 1 F)+X 2*pderiv 1 (pderiv 1 F)
def invRadLapY(F:InvPoly):InvPoly:=6*pderiv 2 F+4*X 2*pderiv 2 (pderiv 2 F)+4*X 1*pderiv 1 (pderiv 2 F)+X 0*pderiv 1 (pderiv 1 F)
lemma rank2_PE_sum:(∑i:Fin 2,∑j:Fin 2,(PE (ic 2 2) (j,i)) j i)=3:=by
 simp_rw [PE_own_entry (N:=2)]
 simp only [Fin.sum_univ_two,if_true,if_pos rfl,if_neg (by decide:(0:Fin 2)≠1),if_neg (by decide:(1:Fin 2)≠0),sub_zero]
 have E:2*ic 2 2=(1:Poly 2 2):=by unfold ic;rw [←map_ofNat (C:ℂ→+*Poly 2 2),←map_mul];norm_num
 linear_combination -E
lemma rank2_invTraceSum(a b:Fin 2):(∑i:Fin 2,∑j:Fin 2,S (N:=2) a j i*S b i j)=trace (S (N:=2) a*S b):=by
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply];rw [sum_comm]
lemma rank2_lapX_term(F:InvPoly)(i j:Fin 2):
 pderiv (0,(j,i)) (pderiv (0,(i,j)) (invPull 2 F))=
 (2*invPull 2 (pderiv 0 F))*PE (ic 2 2) (j,i) j i+(4*invPull 2 (pderiv 0 (pderiv 0 F)))*(S (N:=2) (0:Fin 2) j i*S 0 i j)+
 (2*invPull 2 (pderiv 0 (pderiv 1 F)))*(S (N:=2) (0:Fin 2) j i*S 1 i j+S 1 j i*S 0 i j)+invPull 2 (pderiv 1 (pderiv 1 F))*(S (N:=2) (1:Fin 2) j i*S 1 i j):=by
 rw [actual_inv_dX (by decide:0<2)]
 have Z(e:Coord 2 2):pderiv e (2:Poly 2 2)=0:=(pderiv e).map_natCast 2
 simp only [map_add,pderiv_mul,Z,inv_dS_same,inv_dS_off 0 1 (by decide),zero_mul,mul_zero,zero_add,add_zero]
 simp only [actual_inv_dX (by decide:0<2),pderiv_comm (1:Fin 3) 0 F]
 ring
lemma rank2_lapY_term(F:InvPoly)(i j:Fin 2):
 pderiv (1,(j,i)) (pderiv (1,(i,j)) (invPull 2 F))=
 (2*invPull 2 (pderiv 2 F))*PE (ic 2 2) (j,i) j i+(4*invPull 2 (pderiv 2 (pderiv 2 F)))*(S (N:=2) (1:Fin 2) j i*S 1 i j)+
 (2*invPull 2 (pderiv 1 (pderiv 2 F)))*(S (N:=2) (1:Fin 2) j i*S 0 i j+S 0 j i*S 1 i j)+invPull 2 (pderiv 1 (pderiv 1 F))*(S (N:=2) (0:Fin 2) j i*S 0 i j):=by
 rw [actual_inv_dY (by decide:0<2)]
 have Z(e:Coord 2 2):pderiv e (2:Poly 2 2)=0:=(pderiv e).map_natCast 2
 simp only [map_add,pderiv_mul,Z,inv_dS_same,inv_dS_off 1 0 (by decide),zero_mul,mul_zero,zero_add,add_zero]
 simp only [actual_inv_dY (by decide:0<2),pderiv_comm (2:Fin 3) 1 F]
 ring
theorem actual_rank2_radLapX(F:InvPoly):invRawLap 0 (invPull 2 F)=invPull 2 (invRadLapX F):=by
 unfold invRawLap
 simp only [rank2_lapX_term,sum_add_distrib,←mul_sum,rank2_PE_sum,rank2_invTraceSum]
 rw [Matrix.trace_mul_comm (S (N:=2) (1:Fin 2)) (S 0)]
 simp only [invRadLapX,map_add,map_mul,map_ofNat,invPull_X,invCoord,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
 ring
theorem actual_rank2_radLapY(F:InvPoly):invRawLap 1 (invPull 2 F)=invPull 2 (invRadLapY F):=by
 unfold invRawLap
 simp only [rank2_lapY_term,sum_add_distrib,←mul_sum,rank2_PE_sum,rank2_invTraceSum]
 rw [Matrix.trace_mul_comm (S (N:=2) (1:Fin 2)) (S 0)]
 simp only [invRadLapY,map_add,map_mul,map_ofNat,invPull_X,invCoord,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
 ring
#print axioms rank2_PE_sum
#print axioms actual_rank2_radLapX
#print axioms actual_rank2_radLapY
end AdS5CFT4.Protected.TwoLoopBPS
