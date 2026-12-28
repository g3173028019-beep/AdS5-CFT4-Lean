import AdS5CFT4.SUSY.FullMixedVertex
/-! Actual all-letter finite-rank color Gauss generator. Its
bilinear even action is derived from graded CCR/CAR with
the exact normalized Fock operators, not imposed on traces. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
set_option maxHeartbeats 500000
def δ{K L N:ℕ}(p q:MMode K L N):ℂ:=if p=q then 1 else 0
theorem mode_CAR{K L N:ℕ}(p q:MMode K L N):
 remove p*create q=δ p q • (1:Op K L N)+koszul p.1 q.1 • (create q*remove p):=by
 rcases p with ⟨a,i,j⟩;rcases q with ⟨b,k,h⟩
 cases a with
 | inl a=>
  cases b with
  | inl b=>
   apply LinearMap.ext;intro w
   have E:=LinearMap.congr_fun (actual_CCR (L:=L) (a,i,j) (b,k,h)) w
   simp only [LinearMap.sub_apply,Module.End.mul_apply] at E
   have T:=eq_add_of_sub_eq E
   by_cases M:a=b∧i=k∧j=h <;>
    simpa [δ,koszul,odd,create,remove,Prod.mk.injEq,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,M,apply_ite] using T
  | inr b=>
   simp [create,remove,δ,koszul,odd,FC,mul_smul_comm,smul_mul_assoc,cross_BAFC]
   done
 | inr a=>
  cases b with
  | inl b=>
   simp [create,remove,δ,koszul,odd,FA,mul_smul_comm,smul_mul_assoc,←cross_CA]
   done
  | inr b=>
   apply LinearMap.ext;intro w
   have E:=LinearMap.congr_fun (normalizedCAR (K:=K) (a,i,j) (b,k,h)) w
   simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply] at E
   have T:=eq_sub_of_add_eq E
   by_cases M:a=b∧i=k∧j=h <;>
    simpa [δ,koszul,odd,create,remove,Prod.mk.injEq,DerivativeFermion.δ,sub_eq_add_neg,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,Module.End.one_apply,M] using T
def comm{K L N:ℕ}(A B:Op K L N):Op K L N:=A*B-B*A
lemma comm_addL{K L N:ℕ}(A B C:Op K L N):comm (A+B) C=comm A C+comm B C:=by
 apply LinearMap.ext;intro w
 simp only [comm,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,map_add,map_sub]
 abel
lemma comm_subL{K L N:ℕ}(A B C:Op K L N):comm (A-B) C=comm A C-comm B C:=by
 apply LinearMap.ext;intro w
 simp only [comm,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,map_add,map_sub]
 abel
lemma comm_addR{K L N:ℕ}(A B C:Op K L N):comm A (B+C)=comm A B+comm A C:=by
 apply LinearMap.ext;intro w
 simp only [comm,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,map_add,map_sub]
 abel
lemma comm_subR{K L N:ℕ}(A B C:Op K L N):comm A (B-C)=comm A B-comm A C:=by
 apply LinearMap.ext;intro w
 simp only [comm,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,map_add,map_sub]
 abel
lemma comm_mulR{K L N:ℕ}(A B C:Op K L N):comm A (B*C)=comm A B*C+B*comm A C:=by
 apply LinearMap.ext;intro w
 simp only [comm,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,map_add,map_sub]
 abel
lemma comm_sumL{K L N:ℕ}{I:Type*}(s:Finset I)(f:I→Op K L N)(A:Op K L N):
 comm (∑i∈s,f i) A=∑i∈s,comm (f i) A:=by
 apply LinearMap.ext;intro w
 simp only [comm,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.sum_apply,map_sum,Finset.sum_sub_distrib]
lemma comm_sumR{K L N:ℕ}{I:Type*}(s:Finset I)(f:I→Op K L N)(A:Op K L N):
 comm A (∑i∈s,f i)=∑i∈s,comm A (f i):=by
 apply LinearMap.ext;intro w
 simp only [comm,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.sum_apply,map_sum,Finset.sum_sub_distrib]
lemma comm_smulR{K L N:ℕ}(A B:Op K L N)(z:ℂ):comm A (z • B)=z • comm A B:=by
 apply LinearMap.ext;intro w
 simp [comm,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,map_smul,smul_sub]
lemma k_square{K L:ℕ}(a b:Label K L):koszul a b*koszul a b=1:=by
 cases a <;>cases b <;>simp [koszul,odd]
theorem actual_bilinear{K L N:ℕ}(p q r:MMode K L N)(h:p.1=q.1):
 comm (create p*remove q) (create r)=δ q r • create p:=by
 unfold comm
 calc
  _=create p*(remove q*create r)-(create r*create p)*remove q:=by noncomm_ring
  _=create p*(δ q r • 1+koszul q.1 r.1 • (create r*remove q))-(create r*create p)*remove q:=by rw [mode_CAR]
  _=δ q r • create p:=by
    rw [mul_add,mul_smul_comm,mul_one,mul_smul_comm,←mul_assoc (create p),creation_exchange p r,smul_mul_assoc,smul_smul,h,k_square,one_smul]
    abel
def G{K L N:ℕ}(a b:Fin N):Op K L N:=
 ∑c:Label K L,∑k:Fin N,(create (c,a,k)*remove (c,b,k)-create (c,k,b)*remove (c,k,a))
theorem actual_G_create{K L N:ℕ}(a b:Fin N)(c:Label K L)(i j:Fin N):
 comm (G a b) (create (c,i,j))=(if b=i then create (c,a,j) else 0)-(if a=j then create (c,i,b) else 0):=by
 unfold G
 simp_rw [comm_sumL,comm_subL]
 have H(d:Label K L)(x y z t:Fin N):comm (create (d,x,y)*remove (d,z,t)) (create (c,i,j))=
    δ (d,z,t) (c,i,j) • create (d,x,y):=actual_bilinear _ _ _ rfl
 simp_rw [H]
 try simp only [Finset.sum_sub_distrib]
 simp only [δ,Prod.mk.injEq,ite_smul,one_smul,zero_smul]
 have E:(∑d:Label K L,∑k:Fin N,if d=c∧b=i∧k=j then create (d,a,k) else 0)=
     (if b=i then create (c,a,j) else 0):=by
  by_cases h:b=i
  · simp only [h,true_and,ite_true]
    have T(d:Label K L):(∑k:Fin N,if d=c∧k=j then create (d,a,k) else 0)=
       (if d=c then create (d,a,j) else 0):=by
      by_cases M:d=c <;>simp [M,Finset.sum_ite_eq']
    simp_rw [T]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  · simp [h]
 have F:(∑d:Label K L,∑k:Fin N,if d=c∧k=i∧a=j then create (d,k,b) else 0)=
     (if a=j then create (c,i,b) else 0):=by
  by_cases h:a=j
  · simp only [h,and_true,ite_true]
    have T(d:Label K L):(∑k:Fin N,if d=c∧k=i then create (d,k,b) else 0)=
       (if d=c then create (d,i,b) else 0):=by
      by_cases M:d=c <;>simp [M,Finset.sum_ite_eq']
    simp_rw [T]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  · simp [h]
 apply LinearMap.ext;intro w
 have E':=LinearMap.congr_fun E w
 have F':=LinearMap.congr_fun F w
 simp only [LinearMap.sum_apply,LinearMap.sub_apply,Finset.sum_sub_distrib] at E' F' ⊢
 rw [E',F']
theorem G_adjoint{K L N:ℕ}(a b:Fin N):Adj (G (K:=K) (L:=L) a b) (G b a):=by
 unfold G
 apply Adj_sum;intro c _
 apply Adj_sum;intro k _
 exact Adj_sub (Adj_mul (mode_adjoint (c,a,k)) (Adj_symm (mode_adjoint (c,b,k))))
  (Adj_mul (mode_adjoint (c,k,b)) (Adj_symm (mode_adjoint (c,k,a))))
lemma Adj_unique{K L N:ℕ}{A B C:Op K L N}(h:Adj A B)(k:Adj A C):B=C:=by
 apply LinearMap.ext
 intro v
 by_contra E
 let d:=B v-C v
 have F:d≠0:=sub_ne_zero.mpr E
 have H:=gram_positive d F
 have J:gram d d=0:=by
  change gram d (B v-C v)=0
  rw [gram_sub_right,←h,←k,sub_self]
 rw [J] at H
 norm_num at H
lemma Adj_ite{K L N:ℕ}{A B:Op K L N}(h:Adj A B)(c:Prop)[Decidable c]:
 Adj (if c then A else 0) (if c then B else 0):=by
 by_cases H:c
 · simpa [H] using h
 · simp [H,Adj]
theorem actual_G_remove{K L N:ℕ}(a b:Fin N)(c:Label K L)(i j:Fin N):
 comm (G a b) (remove (c,i,j))=(if b=j then remove (c,i,a) else 0)-(if a=i then remove (c,b,j) else 0):=by
 have E:=Adj_sub (Adj_mul (G_adjoint (K:=K) (L:=L) b a) (mode_adjoint (c,i,j)))
  (Adj_mul (mode_adjoint (c,i,j)) (G_adjoint (K:=K) (L:=L) b a))
 have F:=Adj_sub (Adj_ite (mode_adjoint (c,b,j)) (a=i)) (Adj_ite (mode_adjoint (c,i,a)) (b=j))
 rw [←actual_G_create b a c i j] at F
 have J:=Adj_unique E F
 apply LinearMap.ext;intro w
 have T:=LinearMap.congr_fun J w
 simp only [comm,LinearMap.sub_apply,Module.End.mul_apply] at T ⊢
 rw [←neg_sub, T,neg_sub]

#print axioms mode_CAR
#print axioms actual_G_create
#print axioms actual_G_remove
end AdS5CFT4.SUSY.FullMixed
