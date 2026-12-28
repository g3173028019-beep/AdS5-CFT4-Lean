import AdS5CFT4.Protected.BKSDirichletMeasuredSign
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
abbrev InvPoly:=MvPolynomial (Fin 3) ℂ
variable {N:ℕ}
def invCoord (N:ℕ):Fin 3→Poly 2 N:=![trace (S (N:=N) (0:Fin 2)*S 0),trace (S 0*S 1),trace (S 1*S 1)]
def invPull (N:ℕ):InvPoly→ₐ[ℂ]Poly 2 N:=MvPolynomial.aeval (invCoord N)
lemma invPull_X (r:Fin 3):invPull N (X r)=invCoord N r:=by simp [invPull]
lemma invPull_C (z:ℂ):invPull N (C z)=C z:=by simp [invPull]
theorem actual_inv_chain (e:Fin 2×Ix N)(F:InvPoly):pderiv e (invPull N F)=∑r:Fin 3,pderiv e (invCoord N r)*invPull N (pderiv r F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [invPull_C,pderiv_C]
 | add f g hf hg=>simp only [map_add,hf,hg,mul_add,sum_add_distrib]
 | mul_X f k hf=>
   rw [map_mul,pderiv_mul,hf,invPull_X]
   simp only [pderiv_mul,map_add,map_mul,invPull_X,mul_add,sum_add_distrib]
   have A:(∑r:Fin 3,pderiv e (invCoord N r)*invPull N (pderiv r f))*invCoord N k=∑r:Fin 3,pderiv e (invCoord N r)*(invPull N (pderiv r f)*invCoord N k):=by rw [sum_mul];apply sum_congr rfl;intro r _;ring
   have B:(∑r:Fin 3,pderiv e (invCoord N r)*(invPull N f*invPull N (pderiv r (X k))))=invPull N f*pderiv e (invCoord N k):=by
     rw [sum_eq_single k]
     · simp [pderiv_X_self,mul_comm]
     · intro r _ h;simp [pderiv_X,Pi.single_apply,Ne.symm h]
     · simp
   rw [A,B]
lemma trace_PE_S (hN:0<N)(a:Fin 2)(i j:Fin N):trace (PE (ic 2 N) (i,j)*S a)=S (N:=N) a j i:=by
 unfold PE
 rw [sub_mul,Matrix.trace_sub,smul_mul_assoc,Matrix.one_mul,Matrix.trace_smul,S_trace hN,smul_zero,sub_zero,Matrix.trace_mul_comm,traceE]
lemma actual_inv_coord_cut (hN:0<N)(a b c:Fin 2)(i j:Fin N):pderiv (c,(i,j)) (trace (S (N:=N) a*S b))=δ c a • S (N:=N) b j i+δ c b • S (N:=N) a j i:=by
 rw [dm_trace,dm_mul,dm_S,dm_S,smul_mul_assoc,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,trace_PE_S hN,Matrix.trace_mul_comm (S a) _,trace_PE_S hN]
theorem actual_inv_dX (hN:0<N)(F:InvPoly)(i j:Fin N):pderiv (0,(i,j)) (invPull N F)=2*S (N:=N) (0:Fin 2) j i*invPull N (pderiv 0 F)+S (N:=N) (1:Fin 2) j i*invPull N (pderiv 1 F):=by
 rw [actual_inv_chain,Fin.sum_univ_three]
 simp only [invCoord,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,actual_inv_coord_cut hN]
 norm_num [δ] <;> ring <;> simp
theorem actual_inv_dY (hN:0<N)(F:InvPoly)(i j:Fin N):pderiv (1,(i,j)) (invPull N F)=S (N:=N) (0:Fin 2) j i*invPull N (pderiv 1 F)+2*S (N:=N) (1:Fin 2) j i*invPull N (pderiv 2 F):=by
 rw [actual_inv_chain,Fin.sum_univ_three]
 simp only [invCoord,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,actual_inv_coord_cut hN]
 norm_num [δ] <;> ring <;> simp
#print axioms actual_inv_chain
#print axioms actual_inv_coord_cut
#print axioms actual_inv_dX
#print axioms actual_inv_dY
end AdS5CFT4.Protected.TwoLoopBPS
