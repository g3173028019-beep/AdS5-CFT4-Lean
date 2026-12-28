import AdS5CFT4.SUSY.WordQSwapSigns
/-! True adjacent graded interchange is a chain map on every
finite tensor length. The exact no-intervening-slot condition
is stated as the order cut identity k<q iff k < p or k=p.
This avoids importing an assumed exchange symmetry of the
actual single-letter supercharges. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

def prefixMap{n:ℕ}(p:Fin n):WOp n:=PiTensorProduct.map (fun i=>if i < p then parityOp else 1)
lemma odd_prefix_factor{n:ℕ}(p:Fin n)(A:Op):oddSite p A=prefixMap p*site p A:=by
 unfold oddSite prefixMap site;rw [←PiTensorProduct.map_mul]
 apply congrArg PiTensorProduct.map;funext k
 by_cases H:k=p
 · subst k;simp [prefixFamily,siteFamily_here]
 · simp [prefixFamily,H,siteFamily_else _ _ _ H]
lemma adjacent_prefix{n:ℕ}(p q:Fin n)(near:∀k:Fin n,k < q ↔ k < p ∨ k=p):
 prefixMap q=prefixMap p*site p parityOp:=by
 unfold prefixMap site;rw [←PiTensorProduct.map_mul]
 apply congrArg PiTensorProduct.map;funext k
 rw [if_congr (near k) rfl rfl]
 by_cases H:k=p
 · subst k;simp [siteFamily_here]
 · simp [H,siteFamily_else _ _ _ H]

lemma prefix_site_comm{n:ℕ}(p j:Fin n)(h:¬j < p)(A:Op):
 site j A*prefixMap p=prefixMap p*site j A:=by
 unfold site prefixMap;rw [←PiTensorProduct.map_mul,←PiTensorProduct.map_mul]
 apply congrArg PiTensorProduct.map;funext k
 by_cases H:k=j
 · subst k;simp [siteFamily_here,h]
 · simp [siteFamily_else _ _ _ H]
lemma signSwitch_prefix_comm{n:ℕ}(p q:Fin n)(h:p < q):
 signSwitch p q*prefixMap p=prefixMap p*signSwitch p q:=by
 let O:=site p oddProj
 let T:=site q oddProj
 let U:=prefixMap p
 have OU:O*U=U*O:=prefix_site_comm p p (by simp) oddProj
 have TU:T*U=U*T:=prefix_site_comm p q (not_lt_of_ge h.le) oddProj
 change (1-2*(O*T))*U=U*(1-2*(O*T))
 calc
  _=U-2*O*(T*U):=by simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=U-2*(O*U)*T:=by rw [TU];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=_:=by rw [OU];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel

lemma swap_family_fixed{n:ℕ}(p q:Fin n)(f:Fin n→Op)(h:f p=f q):
 (fun k=>f ((Equiv.swap p q).symm k))=f:=by
 funext k;rw [Equiv.symm_swap]
 by_cases H:k=p
 · subst k;rw [Equiv.swap_apply_left,←h]
 · by_cases J:k=q
   · subst k;rw [Equiv.swap_apply_right,h]
   · rw [Equiv.swap_apply_of_ne_of_ne H J]
lemma plainSwap_prefix_comm{n:ℕ}(p q:Fin n)(h:p < q):
 plainWordPerm (Equiv.swap p q)*prefixMap p=prefixMap p*plainWordPerm (Equiv.swap p q):=by
 unfold prefixMap;rw [perm_map]
 have E:(if p < p then parityOp else 1:Op)=(if q < p then parityOp else 1:Op):=by simp [not_lt_of_ge h.le]
 rw [swap_family_fixed p q (fun k=>if k < p then parityOp else 1) E]
lemma plainSwap_outside_odd{n:ℕ}(p q i:Fin n)(nep:p≠i)(neq:q≠i)
 (near:∀k:Fin n,k < q ↔ k < p ∨ k=p)(A:Op):
 plainWordPerm (Equiv.swap p q)*oddSite i A=oddSite i A*plainWordPerm (Equiv.swap p q):=by
 have hpq:p < q:=(near p).mpr (Or.inr rfl)
 have E:prefixFamily i A p=prefixFamily i A q:=by
  rcases lt_or_gt_of_ne nep with H|H
  ·
   have J:q < i:=by
    by_contra hn
    have le:i≤q:=le_of_not_gt hn
    have lt:i < q:=lt_of_le_of_ne le (Ne.symm neq)
    rcases (near i).mp lt with l|e
    · exact (not_lt_of_ge H.le) l
    · exact nep e.symm
   rw [oddFamily_before _ _ _ H,oddFamily_before _ _ _ J]
  · rw [oddFamily_after _ _ _ H,oddFamily_after _ _ _ (lt_trans H hpq)]
 unfold oddSite;rw [perm_map,swap_family_fixed p q _ E]

theorem gradedSwap_outside_odd{n:ℕ}(p q i:Fin n)(nep:p≠i)(neq:q≠i)
 (near:∀k:Fin n,k < q ↔ k < p ∨ k=p)(A:Op):
 gradedWordSwap p q*oddSite i A=oddSite i A*gradedWordSwap p q:=by
 unfold gradedWordSwap
 rw [mul_assoc,signSwitch_comm_outside p q i nep neq,←mul_assoc,
     plainSwap_outside_odd p q i nep neq near,mul_assoc]

theorem gradedSwap_pair_odd{n:ℕ}(p q:Fin n)(near:∀k:Fin n,k < q ↔ k < p ∨ k=p)(A:Op)
 (odd:parityOp*A= -(A*parityOp)):
 gradedWordSwap p q*(oddSite p A+oddSite q A)=(oddSite p A+oddSite q A)*gradedWordSwap p q:=by
 have hpq:p < q:=(near p).mpr (Or.inr rfl)
 have ne:=hpq.ne
 let G:=plainWordPerm (Equiv.swap p q)
 let K:=signSwitch p q
 let U:=prefixMap p
 let X:=site p A
 let Y:=site q A
 let P:=site p parityOp
 let Q:=site q parityOp
 have KU:K*U=U*K:=signSwitch_prefix_comm p q hpq
 have GU:G*U=U*G:=plainSwap_prefix_comm p q hpq
 have KX:K*X=X*Q*K:=signSwitch_flip_left p q ne A odd
 have KY:K*Y=Y*P*K:=signSwitch_flip_right p q ne A odd
 have KP:K*P=P*K:=signSwitch_comm_left_parity p q ne
 have PY:P*Y=Y*P:=site_comm_distinct p q ne parityOp A
 have PP:P*P=1:=site_parity_square p
 have GX:G*X=Y*G:=by
  dsimp [G,X,Y];rw [perm_site,Equiv.swap_apply_left]
 have GY:G*Y=X*G:=by
  dsimp [G,X,Y];rw [perm_site,Equiv.swap_apply_right]
 have GQ:G*Q=P*G:=by
  dsimp [G,Q,P];rw [perm_site,Equiv.swap_apply_right]
 have E:oddSite p A+oddSite q A=U*(X+P*Y):=by
  rw [odd_prefix_factor p A,odd_prefix_factor q A,adjacent_prefix p q near]
  dsimp [U,X,Y,P];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
 have F:K*(X+P*Y)=(X*Q+Y)*K:=by
  calc
   _=K*X+(K*P)*Y:=by simp only [mul_add,mul_assoc]
   _=X*Q*K+P*(Y*P*K):=by rw [KX,KP];simp only [mul_assoc,KY]
   _=X*Q*K+(P*Y)*P*K:=by simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
   _=_:=by
    have YPP:(Y*P)*P=Y:=by rw [mul_assoc,PP,mul_one]
    rw [PY,YPP,add_mul]
 have L:G*(X*Q+Y)=(X+P*Y)*G:=by
  rw [mul_add,←mul_assoc,GX,mul_assoc,GQ,GY]
  rw [←mul_assoc,PY];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
 rw [E]
 change (G*K)*(U*(X+P*Y))=(U*(X+P*Y))*(G*K)
 calc
  _=G*(K*U)*(X+P*Y):=by simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=G*U*(K*(X+P*Y)):=by rw [KU];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=U*(G*(X*Q+Y))*K:=by rw [F,GU];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=_:=by rw [L];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel

theorem actual_gradedSwap_wordOdd{n:ℕ}(p q:Fin n)(near:∀k:Fin n,k < q ↔ k < p ∨ k=p)(A:Op)
 (odd:parityOp*A= -(A*parityOp)):
 gradedWordSwap p q*wordOdd n A=wordOdd n A*gradedWordSwap p q:=by
 have hpq:p < q:=(near p).mpr (Or.inr rfl)
 have ne:=hpq.ne
 let s:Finset (Fin n):=(Finset.univ.erase p).erase q
 have H:wordOdd n A=oddSite p A+oddSite q A+∑i∈s,oddSite i A:=by
  unfold wordOdd s
  have E:=Finset.sum_erase_add (Finset.univ) (fun i:Fin n=>oddSite i A) (Finset.mem_univ p)
  have J:=Finset.sum_erase_add (Finset.univ.erase p) (fun i:Fin n=>oddSite i A)
    (Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ q⟩)
  rw [←E,←J];abel
 rw [H,mul_add,add_mul,gradedSwap_pair_odd p q near A odd,Finset.mul_sum,Finset.sum_mul]
 congr 1
 apply Finset.sum_congr rfl;intro i hi
 have J:=Finset.mem_erase.mp hi
 have K:=Finset.mem_erase.mp J.2
 exact gradedSwap_outside_odd p q i (Ne.symm K.1) (Ne.symm J.1) near A
theorem actual_adjacent_q{n:ℕ}(p q:Fin n)(near:∀k:Fin n,k < q ↔ k < p ∨ k=p):
 gradedWordSwap p q*wordQ n=wordQ n*gradedWordSwap p q:=actual_gradedSwap_wordOdd p q near qOp parity_q
theorem actual_adjacent_s{n:ℕ}(p q:Fin n)(near:∀k:Fin n,k < q ↔ k < p ∨ k=p):
 gradedWordSwap p q*wordS n=wordS n*gradedWordSwap p q:=actual_gradedSwap_wordOdd p q near sOp parity_s
theorem actual_adjacent_h{n:ℕ}(p q:Fin n)(near:∀k:Fin n,k < q ↔ k < p ∨ k=p):
 gradedWordSwap p q*wordH n=wordH n*gradedWordSwap p q:=by
 rw [←actual_word_anticomm]
 calc
  _=(gradedWordSwap p q*wordQ n)*wordS n+(gradedWordSwap p q*wordS n)*wordQ n:=by simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=wordQ n*(gradedWordSwap p q*wordS n)+wordS n*(gradedWordSwap p q*wordQ n):=by
    simp only [actual_adjacent_q p q near,actual_adjacent_s p q near,mul_assoc]
  _=_:=by
    rw [actual_adjacent_s p q near,actual_adjacent_q p q near]
    simp only [add_mul,mul_assoc]
#print axioms gradedSwap_pair_odd
#print axioms actual_gradedSwap_wordOdd
#print axioms actual_adjacent_h
end AdS5CFT4.SUSY.Singleton.IndexDifferential
