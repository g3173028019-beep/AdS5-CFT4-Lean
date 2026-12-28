import AdS5CFT4.SUSY.DerivativeFermionDynamicAdjoint
/-! Selected actual compact-limit trace inside the derivative
Fock space. Exact one and two weighted contractions on every
cubic zero-derivative color word. The missing higher derivative
levels play no role in these annihilations. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.DerivativeFermion
def X(K N:ℕ):Mat K N:=Φ K N 1
def Y(K N:ℕ):Mat K N:=Φ K N 2
def W(K N:ℕ):Fock K N:=Matrix.trace (X K N^3)
lemma X_read{K N:ℕ}(h:0<K)(i j:Fin N):X K N i j=χ (⟨0,h⟩,i,j):=ψ_read h i j
lemma X_swap{K N:ℕ}(h:0<K)(i j a b:Fin N):
 X K N i j*X K N a b= -(X K N a b*X K N i j):=by
 rw [X_read h i j,X_read h a b,letter_swap]
lemma AΦ_vac(K N m:ℕ)(i j:Fin N):AΦ K N m i j (1:Fock K N)=0:=by
 cases m with
 | zero=>simp [AΦ]
 | succ n=>by_cases h:n<K <;>simp [AΦ,h,A_vac]
lemma AΦ_X_left{K N:ℕ}(h:0<K)(m:ℕ)(i j a b:Fin N)(w:Fock K N):
 AΦ K N m i j (X K N a b*w)=
 (if m=1∧i=a∧j=b then w else 0)-X K N a b*AΦ K N m i j w:=by
 rw [X_read h]
 cases m with
 | zero=>simp [AΦ]
 | succ n=>
   by_cases hn:n<K
   · by_cases E:n=0
     · subst n
       simp [AΦ,h,radialWeight,car_mul,δ,Prod.mk.injEq,ite_smul]
     · simp [AΦ,hn,car_mul,δ,Prod.mk.injEq,E,ite_smul,smul_sub,mul_smul_comm]
   · have E:n≠0:=by intro H;subst n;exact hn h
     simp [AΦ,hn,E]
lemma AΦ_X{K N:ℕ}(h:0<K)(m:ℕ)(i j a b:Fin N):
 AΦ K N m i j (X K N a b)=(if m=1∧i=a∧j=b then (1:Fock K N) else 0):=by
 simpa [AΦ_vac] using AΦ_X_left h m i j a b (1:Fock K N)

lemma W_expand(K N:ℕ):W K N=∑a:Fin N,∑b:Fin N,∑c:Fin N,X K N a b*(X K N b c*X K N c a):=by
 unfold W
 rw [show (3:ℕ)=2+1 by decide,pow_succ',show (2:ℕ)=1+1 by decide,pow_succ',pow_one]
 simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.mul_sum]
lemma triple_AΦ{K N:ℕ}(h:0<K)(m:ℕ)(i j a b c:Fin N):
 AΦ K N m i j (X K N a b*(X K N b c*X K N c a))=
   (if m=1∧i=a∧j=b then X K N b c*X K N c a else 0)-
   (if m=1∧i=b∧j=c then X K N a b*X K N c a else 0)+
   (if m=1∧i=c∧j=a then X K N a b*X K N b c else 0):=by
 rw [AΦ_X_left h,AΦ_X_left h,AΦ_X h]
 by_cases E:m=1 <;>by_cases P:i=a∧j=b<;>by_cases R:i=b∧j=c<;>by_cases S:i=c∧j=a<;>
  simp [E,P,R,S,mul_sub,mul_add,mul_assoc] <;>abel
lemma AΦ_W{K N:ℕ}(h:0<K)(m:ℕ)(i j:Fin N):
 AΦ K N m i j (W K N)=if m=1 then (3:ℂ) • (X K N^2) j i else 0:=by
 rw [W_expand]
 simp only [map_sum,triple_AΦ h,Finset.sum_add_distrib,Finset.sum_sub_distrib,pow_two,Matrix.mul_apply]
 by_cases E:m=1
 · subst m
   have H:(∑ a:Fin N,∑ b:Fin N,∑ c:Fin N,
      if i=b∧j=c then X K N a b*X K N c a else 0)=
      -(∑a:Fin N,X K N j a*X K N a i):=by
    have T:(∑ a:Fin N,∑ b:Fin N,∑ c:Fin N,
      if i=b∧j=c then X K N a b*X K N c a else 0)=
      ∑a:Fin N,X K N a i*X K N j a:=by
      simp [ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq']
    rw [T]
    simp_rw [X_swap h _ i j _,Finset.sum_neg_distrib]
   simp only [true_and,if_true]
   rw [H]
   simp [ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_ite_irrel]
   module
 · simp [E]
lemma AΦ_squareX{K N:ℕ}(h:0<K)(m:ℕ)(i j a b:Fin N):
 AΦ K N m i j ((X K N^2) a b)=
 (if m=1∧i=a then X K N j b else 0)-
 (if m=1∧j=b then X K N a i else 0):=by
 simp only [pow_two,Matrix.mul_apply,map_sum,AΦ_X_left h,AΦ_X h,Finset.sum_sub_distrib]
 by_cases E:m=1 <;>by_cases H:i=a <;>by_cases P:j=b <;>
  simp [E,H,P,ite_and,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
theorem two_weighted_cubic{K N:ℕ}(h:0<K)(a b:ℕ)(i j k:Fin N):
 AΦ K N b k j (AΦ K N a i k (W K N))=
 if a=1∧b=1 then (3:ℂ) • (X K N j i-(if j=i then X K N k k else 0)) else 0:=by
 rw [AΦ_W h]
 by_cases E:a=1 <;>by_cases F:b=1 <;>simp [E,F,AΦ_squareX h]
#print axioms AΦ_X_left
#print axioms AΦ_W
#print axioms two_weighted_cubic
end AdS5CFT4.SUSY.DerivativeFermion
