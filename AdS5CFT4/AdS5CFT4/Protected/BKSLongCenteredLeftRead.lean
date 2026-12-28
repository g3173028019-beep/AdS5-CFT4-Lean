import AdS5CFT4.Protected.BKSLongCenteredVRead
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
lemma nc_PE_left{R:Type*}[CommRing R](α:R)(A B:Mat N R)(i j:Fin N):
 (∑k:Fin N,(A*PE α (k,i)*B) k j)=trace A*B i j-α*(A*B) i j:=by
 have U(k:Fin N):(A*PE α (k,i)*B) k j=(A*(E (k,i):Mat N R)*B) k j-(if k=i then α*(A*B) k j else 0):=by
   unfold PE;rw [mul_sub,sub_mul,mul_smul_comm,Matrix.mul_one,smul_mul_assoc,Matrix.sub_apply,Matrix.smul_apply,nc_unit_trace]
   by_cases h:k=i <;>simp [h,smul_eq_mul]
 simp_rw [U,sum_sub_distrib];rw [nc_unit_left];simp
def ncCenterLRead(N:ℕ)(a:Fin 2)(P:Mat N (Poly 2 N)):List (Fin 2)→Mat N (Poly 2 N)
 | []=>0
 | b::w=>(if a=b then trace P•ncCenterWord N w-ic 2 N•(P*ncCenterWord N w) else 0)+ncCenterLRead N a (P*S b) w
lemma actual_ncCenterL_aux(a:Fin 2)(P:Mat N (Poly 2 N))(w:List (Fin 2))(i j:Fin N):
 (∑k:Fin N,(P*dm a (k,i) (ncCenterWord N w)) k j)=ncCenterLRead N a P w i j:=by
 induction w generalizing P with
 |nil=>simp [ncCenterWord,ncCenterLRead,nc_dm_one]
 |cons b w ih=>
   have T(k:Fin N):(P*dm a (k,i) (ncCenterWord N (b::w))) k j=(if a=b then (P*PE (ic 2 N) (k,i)*ncCenterWord N w) k j else 0)+(P*S (N:=N) b*dm a (k,i) (ncCenterWord N w)) k j:=by
     rw [ncCenterWord_cons,dm_mul,dm_S]
     by_cases h:a=b <;>simp [δ,h,mul_add,Matrix.add_apply,Matrix.mul_assoc]
   simp_rw [T,sum_add_distrib,ih]
   by_cases h:a=b
   · simp only [h,if_true,ncCenterLRead,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];rw [nc_PE_left]
   · simp [h,ncCenterLRead]
theorem actual_ncCenterL_word(a:Fin 2)(w:List (Fin 2)):ncLeft a (ncCenterWord N w)=ncCenterLRead N a 1 w:=by
 apply Matrix.ext;intro i j
 change (∑k:Fin N,pderiv (a,(k,i)) (ncCenterWord N w k j))=_
 simpa only [dm,Matrix.one_mul] using actual_ncCenterL_aux a (1:Mat N (Poly 2 N)) w i j
#print axioms nc_PE_left
#print axioms actual_ncCenterL_word
end AdS5CFT4.Protected.TwoLoopBPS
