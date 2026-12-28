import AdS5CFT4.SUSY.FullMixedPlanarColumn
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators
variable {T:Type*} [Fintype T]
def coeffL1(v:T→₀ℂ):ℝ:=∑t:T,‖v t‖
lemma tv_zero:coeffL1 (0:T→₀ℂ)=0:=by simp [coeffL1]
lemma tv_add(v w:T→₀ℂ):coeffL1 (v+w)≤coeffL1 v+coeffL1 w:=by
 unfold coeffL1;rw [←sum_add_distrib];exact sum_le_sum (fun i _=>norm_add_le _ _)
lemma tv_sub(v w:T→₀ℂ):coeffL1 (v-w)≤coeffL1 v+coeffL1 w:=by
 unfold coeffL1;rw [←sum_add_distrib];exact sum_le_sum (fun i _=>norm_sub_le _ _)
lemma tv_smul(c:ℂ)(v:T→₀ℂ):coeffL1 (c•v)=‖c‖*coeffL1 v:=by
 simp [coeffL1,Finsupp.smul_apply,smul_eq_mul,norm_mul,mul_sum]
lemma tv_single(t:T):coeffL1 (Finsupp.single t (1:ℂ))=1:=by
 unfold coeffL1;rw [sum_eq_single t]
 · simp
 · intro i _ hi;simp [Finsupp.single_apply,hi,Ne.symm hi]
 · simp
lemma tv_sum{α:Type*}(s:Finset α)(v:α→T→₀ℂ):coeffL1 (∑i∈s,v i)≤∑i∈s,coeffL1 (v i):=by
 induction s using Finset.induction_on with
 | empty=>simp [tv_zero]
 | @insert a s ha ih=>rw [sum_insert ha,sum_insert ha];exact (tv_add _ _).trans (add_le_add_right ih _)
lemma tv_four(A B term D:T→₀ℂ):coeffL1 (A+B-term-D)≤coeffL1 A+coeffL1 B+coeffL1 term+coeffL1 D:=by
 linarith [tv_sub (A+B-term) D,tv_sub (A+B) term,tv_add A B]
variable {K L m:ℕ}
lemma tv_tag(a:Fin (m+2)→Label K L)(p:Equiv.Perm (Fin (m+2))):coeffL1 (tagVector a p)=1:=tv_single _
lemma tv_if_tag(a:Fin (m+2)→Label K L)(p:Equiv.Perm (Fin (m+2)))(E:Prop)[Decidable E]:coeffL1 (if E then 0 else tagVector a p)≤1:=by by_cases h:E <;> simp [h,tv_zero,tv_tag]
lemma actual_nonplanar_route_TV(u:LPair K L)(a:Fin (m+2)→Label K L)(π:Equiv.Perm (Fin (m+2)))(r:Fin (m+2)) (j:Fin (m+1)):
 coeffL1 (nonplanarRoutes u a π r j)≤4:=by
 unfold nonplanarRoutes;dsimp only
 apply (tv_four _ _ _ _).trans
 rw [tv_tag,tv_tag]
 linarith [tv_if_tag (markLabels u a r j) (reorderTrace (joinTarget π r (secondSlot r j)) (markedOrder r j)) (r=π (secondSlot r j)),tv_if_tag (markLabels u a r j) (reorderTrace (joinTarget π (secondSlot r j) r) (markedOrder r j)) (secondSlot r j=π r)]
lemma norm_koszul_one(a b:Label K L):‖koszul a b‖=1:=by unfold koszul;split_ifs <;> simp
lemma norm_labelPrefix_one(a:Label K L)(w:List (Label K L))(i:ℕ):‖labelPrefix a w i‖=1:=by
 unfold labelPrefix
 generalize w.take i=l
 induction l with
 | nil=>simp
 | cons b l ih=>simp [norm_mul,norm_koszul_one,ih]
lemma norm_labelPhase_one(a:Fin (m+2)→Label K L)(r:Fin (m+2)) (j:Fin (m+1)):‖labelPhase a r j‖=1:=by simp [labelPhase,norm_mul,norm_labelPrefix_one]
theorem actual_nonplanar_column_TV(h:LPair K L→LPair K L→ℂ)(B:ℝ)(HB:∀v:LPair K L,∑u:LPair K L,‖h u v‖≤B)(t:TraceTag K L m):
 coeffL1 (routeColumn nonplanarRoutes h t)≤2*B*(m+2:ℕ)*(m+1:ℕ):=by
 let term (r:Fin (m+2)) (j:Fin (m+1)) (u:LPair K L):TraceCoord K L m:=((-1/2:ℂ)*h u (t.1 r,t.1 (secondSlot r j))*labelPhase t.1 r j)•nonplanarRoutes u t.1 t.2 r j
 have P(r:Fin (m+2)) (j:Fin (m+1)) (u:LPair K L):coeffL1 (term r j u)≤2*‖h u (t.1 r,t.1 (secondSlot r j))‖:=by
  simp only [term,tv_smul]
  have E:‖(-1/2:ℂ)*h u (t.1 r,t.1 (secondSlot r j))*labelPhase t.1 r j‖=(1/2:ℝ)*‖h u (t.1 r,t.1 (secondSlot r j))‖:=by rw [norm_mul,norm_mul,norm_labelPhase_one,mul_one,norm_div,norm_neg,norm_one];norm_num
  rw [E]
  calc _≤((1/2:ℝ)*‖h u (t.1 r,t.1 (secondSlot r j))‖)*4:=mul_le_mul_of_nonneg_left (actual_nonplanar_route_TV _ _ _ _ _) (by positivity)
       _=_:=by ring
 have W(r:Fin (m+2)) (j:Fin (m+1)):coeffL1 (∑u:LPair K L,term r j u)≤2*B:=by
  calc _≤∑u:LPair K L,coeffL1 (term r j u):=tv_sum _ _
       _≤∑u:LPair K L,2*‖h u (t.1 r,t.1 (secondSlot r j))‖:=sum_le_sum (fun u _=>P r j u)
       _≤_:=by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (HB _) (by norm_num)
 have V(r:Fin (m+2)):coeffL1 (∑j:Fin (m+1),∑u:LPair K L,term r j u)≤(m+1:ℕ)*(2*B):=by
  calc _≤∑j:Fin (m+1),coeffL1 (∑u:LPair K L,term r j u):=tv_sum _ _
       _≤∑_j:Fin (m+1),2*B:=sum_le_sum (fun j _=>W r j)
       _=_:=by simp [nsmul_eq_mul]
 change coeffL1 (∑r:Fin (m+2),∑j:Fin (m+1),∑u:LPair K L,term r j u)≤_
 calc _≤∑r:Fin (m+2),coeffL1 (∑j:Fin (m+1),∑u:LPair K L,term r j u):=tv_sum _ _
      _≤∑_r:Fin (m+2),(m+1:ℕ)*(2*B):=sum_le_sum (fun r _=>V r)
      _=_:=by simp [nsmul_eq_mul];ring
theorem actual_column_correction_TV{N:ℕ}(hn:0<N)(h:LPair K L→LPair K L→ℂ)(B:ℝ)(HB:∀v:LPair K L,∑u:LPair K L,‖h u v‖≤B)(t:TraceTag K L m):
 coeffL1 (traceColumn N h t-routeColumn planarRoutes h t)≤2*B*(m+2:ℕ)*(m+1:ℕ)/(N:ℝ):=by
 rw [exact_column hn h t,add_sub_cancel_left,tv_smul]
 have E:‖(N:ℂ)⁻¹‖=(N:ℝ)⁻¹:=by simp
 rw [E]
 calc _≤(N:ℝ)⁻¹*(2*B*(m+2:ℕ)*(m+1:ℕ)):=mul_le_mul_of_nonneg_left (actual_nonplanar_column_TV h B HB t) (by positivity)
      _=_:=by ring
#print axioms actual_nonplanar_column_TV
#print axioms actual_column_correction_TV
end AdS5CFT4.SUSY.FullMixed
