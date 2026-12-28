import AdS5CFT4.Protected.BKSCommWitnessDirectProbe
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
lemma nc_unit_trace{R:Type*}[CommRing R](u v:Fin N):trace (E (u,v):Mat N R)=if u=v then 1 else 0:=by
 calc
  _=trace ((1:Mat N R)*E (u,v)):=by rw [Matrix.one_mul]
  _=(1:Mat N R) v u:=traceE _ _
  _=_:=by simp [Matrix.one_apply,eq_comm]
lemma nc_PE_div{R:Type*}[CommRing R](α:R)(A B:Mat N R)(i j:Fin N):
 (∑k:Fin N,((A*PE α (j,k)*B) i k-(A*PE α (k,i)*B) k j))=trace B*A i j-trace A*B i j:=by
 have T(k:Fin N):(A*PE α (j,k)*B) i k=(A*(E (j,k):Mat N R)*B) i k-(if j=k then α*(A*B) i k else 0):=by
   unfold PE;rw [mul_sub,sub_mul,mul_smul_comm,Matrix.mul_one,smul_mul_assoc,Matrix.sub_apply,Matrix.smul_apply,nc_unit_trace]
   by_cases h:j=k <;>simp [h,smul_eq_mul]
 have U(k:Fin N):(A*PE α (k,i)*B) k j=(A*(E (k,i):Mat N R)*B) k j-(if k=i then α*(A*B) k j else 0):=by
   unfold PE;rw [mul_sub,sub_mul,mul_smul_comm,Matrix.mul_one,smul_mul_assoc,Matrix.sub_apply,Matrix.smul_apply,nc_unit_trace]
   by_cases h:k=i <;>simp [h,smul_eq_mul]
 simp_rw [T,U,sum_sub_distrib]
 rw [nc_unit_right,nc_unit_left]
 have J:(∑k:Fin N,if j=k then α*(A*B) i k else 0)=α*(A*B) i j:=by simp
 have I:(∑k:Fin N,if k=i then α*(A*B) k j else 0)=α*(A*B) i j:=by simp
 rw [J,I];ring
def ncCenterWord(N:ℕ)(w:List (Fin 2)):Mat N (Poly 2 N):=(w.map (S (N:=N))).prod
lemma ncCenterWord_cons(b:Fin 2)(w:List (Fin 2)):ncCenterWord N (b::w)=S b*ncCenterWord N w:=rfl
def ncCenterVRead(N:ℕ)(a:Fin 2)(P:Mat N (Poly 2 N)):List (Fin 2)→Mat N (Poly 2 N)
 | []=>0
 | b::w=>(if a=b then (trace (ncCenterWord N w)•P-trace P•ncCenterWord N w) else 0)+ncCenterVRead N a (P*S b) w
lemma actual_ncCenterV_aux(a:Fin 2)(P:Mat N (Poly 2 N))(w:List (Fin 2))(i j:Fin N):
 (∑k:Fin N,((P*dm a (j,k) (ncCenterWord N w)) i k-(P*dm a (k,i) (ncCenterWord N w)) k j))=ncCenterVRead N a P w i j:=by
 induction w generalizing P with
 |nil=>simp [ncCenterWord,ncCenterVRead,nc_dm_one]
 |cons b w ih=>
   have T(k:Fin N):(P*dm a (j,k) (ncCenterWord N (b::w))) i k-(P*dm a (k,i) (ncCenterWord N (b::w))) k j=
     (if a=b then (P*PE (ic 2 N) (j,k)*ncCenterWord N w) i k-(P*PE (ic 2 N) (k,i)*ncCenterWord N w) k j else 0)+((P*S (N:=N) b*dm a (j,k) (ncCenterWord N w)) i k-(P*S (N:=N) b*dm a (k,i) (ncCenterWord N w)) k j):=by
     rw [ncCenterWord_cons,dm_mul,dm_mul,dm_S,dm_S]
     by_cases h:a=b <;>simp [δ,h,mul_add,Matrix.add_apply,Matrix.mul_assoc] <;>ring
   simp_rw [T,sum_add_distrib,ih]
   by_cases h:a=b
   · simp only [h,if_true,ncCenterVRead,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];rw [nc_PE_div]
   · simp [h,ncCenterVRead]
theorem actual_ncCenterV_word(a:Fin 2)(w:List (Fin 2)):ncV a (ncCenterWord N w)=ncCenterVRead N a 1 w:=by
 apply Matrix.ext;intro i j
 change (∑k:Fin N,pderiv (a,(j,k)) (ncCenterWord N w i k))-(∑k:Fin N,pderiv (a,(k,i)) (ncCenterWord N w k j))=_
 rw [←sum_sub_distrib]
 simpa only [dm,Matrix.one_mul] using actual_ncCenterV_aux a (1:Mat N (Poly 2 N)) w i j
#print axioms nc_PE_div
#print axioms actual_ncCenterV_aux
#print axioms actual_ncCenterV_word
end AdS5CFT4.Protected.TwoLoopBPS
