import AdS5CFT4.Protected.TwoLoopBPSLiteralWardAdjoint
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Finset
open scoped Classical BigOperators
variable {N:ℕ}
abbrev GradBlock(N:ℕ):=Fin N→Fin N→Fin N→Fin N→ℂ
def diagGrad(B:GradBlock N)(i j:Fin N):ℂ:=B i i j j
def offGrad(B:GradBlock N)(i j:Fin N):ℂ:=B i j i j
def colOther(hN:2≤N)(c:Fin N):Fin N:=if c=⟨0,by omega⟩ then ⟨1,by omega⟩ else ⟨0,by omega⟩
lemma colOther_ne(hN:2≤N)(c:Fin N):colOther hN c≠c:=by
 unfold colOther;split_ifs with H
 · rw [H];intro E;have H':(1:ℕ)=0:=congrArg Fin.val E;omega
 · exact Ne.symm H
def colBase(B:GradBlock N)(hN:2≤N)(c:Fin N):ℂ:=diagGrad B (colOther hN c) c
lemma literal_off_only(B:GradBlock N)(W:literalGradLaw B)(i j k l:Fin N)(H:i≠j)(J:¬(i=k∧j=l)):
 B i j k l=0:=by
 by_cases T:k=i
 · subst k
   have L:l≠j:=fun E=>J ⟨rfl,E.symm⟩
   have A:=W j j i j i l
   simp [H,Ne.symm H,L] at A
   exact A
 · have A:=W i i i j k l
   by_cases L:l=i
   · subst l;simp [H,Ne.symm H,T] at A;linear_combination -A/2
   · simp [H,Ne.symm H,T,L] at A;exact A
lemma literal_diag_off(B:GradBlock N)(W:literalGradLaw B)(i k l:Fin N)(H:k≠l):B i i k l=0:=by
 have A:=W k k i i k l
 by_cases U:i=k
 · subst i;simp [H,Ne.symm H] at A;exact A
 · simp [U,H,Ne.symm H] at A;linear_combination A
lemma same_col(B:GradBlock N)(W:literalGradLaw B)(i j c:Fin N)(hi:i≠c)(hj:j≠c):diagGrad B i c=diagGrad B j c:=by
 have A:=W j i i j c c
 simpa [diagGrad,hi,hj,Ne.symm hi,Ne.symm hj,sub_eq_zero] using A
lemma actual_col_entry(B:GradBlock N)(W:literalGradLaw B)(hN:2≤N)(i c:Fin N)(h:i≠c):
 diagGrad B i c=colBase B hN c:=same_col B W i (colOther hN c) c h (colOther_ne hN c)
lemma actual_col_diag(B:GradBlock N)(W:literalGradLaw B)(hN:2≤N)(C:∀c:Fin N,∑i:Fin N,diagGrad B i c=0)(c:Fin N):
 diagGrad B c c= -((N:ℂ)-1)*colBase B hN c:=by
 have T:(∑i:Fin N,diagGrad B i c)=(N:ℂ)*colBase B hN c + (diagGrad B c c-colBase B hN c):=by
   calc
    _=(∑i:Fin N,(colBase B hN c+(if i=c then diagGrad B c c-colBase B hN c else 0))):=by
     apply sum_congr rfl;intro i _;by_cases E:i=c
     · subst i;simp <;> ring
     · simp [E,actual_col_entry B W hN i c E]
    _=_:=by rw [sum_add_distrib];simp [nsmul_eq_mul]
 rw [C c] at T
 linear_combination -T
lemma actual_off_pair(B:GradBlock N)(W:literalGradLaw B)(hN:2≤N)(C:∀c:Fin N,∑i:Fin N,diagGrad B i c=0)(i j:Fin N)(h:i≠j):
 offGrad B i j= -(N:ℂ)*colBase B hN j ∧ offGrad B i j= -(N:ℂ)*colBase B hN i:=by
 have A:=W j i i j j j
 have D:=W j i i j i i
 simp only [if_pos rfl,if_neg h,if_neg (Ne.symm h),zero_sub,sub_zero] at A D
 change diagGrad B i j-diagGrad B j j= -offGrad B i j at A
 change diagGrad B i i-diagGrad B j i=offGrad B i j at D
 rw [actual_col_entry B W hN i j h,actual_col_diag B W hN C j] at A
 rw [actual_col_entry B W hN j i h.symm,actual_col_diag B W hN C i] at D
 constructor
 · linear_combination A
 · linear_combination -D
lemma literal_col_common(B:GradBlock N)(W:literalGradLaw B)(hN:2≤N)(C:∀c:Fin N,∑i:Fin N,diagGrad B i c=0)(i j:Fin N):
 colBase B hN i=colBase B hN j:=by
 by_cases h:i=j
 · rw [h]
 · obtain ⟨A,D⟩:=actual_off_pair B W hN C i j h
   apply mul_left_cancel₀ (show (N:ℂ)≠0 by exact_mod_cast (show N≠0 by omega))
   linear_combination D-A
theorem actual_literal_grad_shape(B:GradBlock N)(W:literalGradLaw B)(hN:2≤N)(C:∀c:Fin N,∑i:Fin N,diagGrad B i c=0)(i j k l:Fin N):
 let t:=colBase B hN ⟨0,by omega⟩
 B i j k l= -(N:ℂ)*t*(if i=k∧j=l then 1 else 0)+t*(if i=j∧k=l then 1 else 0):=by
 let t:=colBase B hN ⟨0,by omega⟩
 change _=-(N:ℂ)*t*(if i=k∧j=l then 1 else 0)+t*(if i=j∧k=l then 1 else 0)
 have T (c:Fin N):colBase B hN c=t:=literal_col_common B W hN C c _
 by_cases A:i=j
 · subst j
   by_cases D:k=l
   · subst l
     change diagGrad B i k=_
     by_cases E:i=k
     · subst k;rw [actual_col_diag B W hN C,T];simp;ring
     · rw [actual_col_entry B W hN i k E,T];simp [E]
   · have H:¬(i=k∧i=l):=fun q=>D (q.1.symm.trans q.2)
     rw [literal_diag_off B W i k l D];simp [H,D]
 · by_cases E:i=k∧j=l
   · rcases E with ⟨rfl,rfl⟩
     change offGrad B i j=_
     rw [(actual_off_pair B W hN C i j A).1,T];simp [A]
   · rw [literal_off_only B W i j k l A E];simp [A,E]
#print axioms actual_literal_grad_shape
end AdS5CFT4.Protected.TwoLoopBPS
