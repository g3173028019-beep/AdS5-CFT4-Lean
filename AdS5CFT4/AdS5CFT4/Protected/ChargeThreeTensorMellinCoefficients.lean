import AdS5CFT4.Protected.ChargeThreeTensorPosition

/-! All marked weights for the newly solved charge-three massless
Einstein response. The finite 33 tensor graph has a genuine trace
zero-mark contact term and ce mark, unlike the BF22 source. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Tensor
open Real MeasureTheory Set Filter Mellin Finset
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Vector (low1 low2 b2 x y d1 d2)
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33BF (base1 base_rise first_slot fourStrip)

def firstStrip(q:Pair33BF.Strip):Pair22.Strip:=⟨q.p,by linarith [q.hp],q.S,q.T-1,q.U-1,q.hs,by linarith [q.ht],by linarith [q.hu],by linarith [q.sum]⟩
lemma first_base(q:Pair33BF.Strip):Pair22.base (firstStrip q)=base1 q:=by
 apply Pair33BF.strip_congr
 · rfl
 · unfold Pair22.base firstStrip base1;dsimp;ring
 · unfold Pair22.base firstStrip base1;dsimp;ring

def firstRel(q:Pair33BF.Strip):ℝ:=2*q.p*C0 q.p*((x q^2-x q*y q+y q^2)/(d1 q*d2 q)-1)
lemma first_read(n:ℕ)(q:Pair33BF.Strip)(hp:q.p=Pair33Vector.p n):
 (firstTerms n).relative (base1 q)=firstRel q*d2 q:=by
 have H:(firstTerms n).relative (base1 q)=3/4*(Pair22.tensorTerms (n+1)).relative (base1 q):=by unfold firstTerms Pair22.Combination.relative;simp_rw [mul_assoc,←Finset.mul_sum]
 rw [H,←first_base,Pair22.actual_tensor_amplitude (n+1) (firstStrip q) hp]
 unfold firstRel Pair22.tensorAmplitude Pair22.x Pair22.y Pair22.d firstStrip x y d1 d2
 dsimp only
 field_simp [show 2-q.S≠0 by linarith [q.hs],show 4-q.S≠0 by linarith [q.hs]] <;>ring

lemma coeff_new{p:ℝ}(hp:3≤p):coeff 2 4 (p+1) (p+1)=C0 p*(p+1)/(6*p) ∧
 coeff 3 3 (p+1) (p+1)=C0 p*(p+1)/(4*p) ∧
 coeff 3 3 p p=C0 p*p/4 ∧ coeff 2 2 (p+1) (p+1)=C0 p/p:=by
 unfold coeff C0
 rw [show (2+4+(p+1)+(p+1)-4)/2=p+2 by ring,show (3+3+(p+1)+(p+1)-4)/2=p+2 by ring,
 show (3+3+p+p-4)/2=p+1 by ring,show (2+2+(p+1)+(p+1)-4)/2=p+1 by ring]
 have P:0<p:=by linarith
 have H:=Gamma_pos_of_pos P
 have P1:0<p+1:=by linarith
 have G:=Gamma_add_one P1.ne'
 rw [show p+2=p+1+1 by ring,G]
 have E4:Gamma (4:ℝ)=6:=by norm_num [Gamma_nat_eq_factorial]
 simp only [gamma2,gamma3,E4,Gamma_add_one P.ne']
 exact ⟨by field_simp [H.ne',P.ne'] <;>ring,by field_simp [H.ne',P.ne'] <;>ring,by field_simp [H.ne',P.ne'] <;>ring,by field_simp [H.ne',P.ne'] <;>ring⟩
lemma coeff_slots(q:Pair33BF.Strip):
 mellinConstant (raised (raised (b2 q).w .bc) .be)=C0 q.p*(q.p+1)/(6*q.p) ∧
 mellinConstant (raised (raised (b2 q).w .bc) .ae)=C0 q.p*(q.p+1)/(4*q.p) ∧
 mellinConstant (raised (raised (b2 q).w .ac) .be)=C0 q.p*(q.p+1)/(4*q.p) ∧
 mellinConstant (raised (raised (b2 q).w .ac) .ae)=C0 q.p*(q.p+1)/(6*q.p) ∧
 mellinConstant (raised (raised (b2 q).w .ab) .ce)=C0 q.p*(q.p+1)/(4*q.p) ∧
 mellinConstant (raised (b2 q).w .ab)=C0 q.p*q.p/4 ∧
 mellinConstant (raised (b2 q).w .ce)=C0 q.p/q.p:=by
 have ⟨A,B,C,D⟩:=coeff_new q.hp
 have E:=Pair22.perm_coeff 2 4 (q.p+1) (q.p+1)
 simp only [Mixed.coeff_matches]
 unfold b2 Pair33Four.base fourStrip Pair33Four.lowered raised Edge.incA Edge.incB Edge.incC Edge.incE
 norm_num
 simp [A,B,C,D,←E]

def eSlot(q:Pair33BF.Strip):ℝ:=(2*q.p-q.S)/2
def secondRel(q:Pair33BF.Strip):ℝ:=C0 q.p/(5*d2 q)*
 (q.p*(q.p+1)*(3*x q^2-4*x q*y q+3*y q^2-3*d2 q*eSlot q)+3*q.p^2*(q.p-2)*d2 q+6*q.p*eSlot q-8*q.p^2+20*q.p)
lemma second_read(n:ℕ)(q:Pair33BF.Strip)(hp:q.p=Pair33Vector.p n):
 (secondTerms n).relative (b2 q)+noMark n*mellinConstant (b2 q).w/d2 q=secondRel q:=by
 obtain ⟨AB,AC,AE,BC,BE,CE⟩:=Pair33Vector.b2_slots q
 obtain ⟨A,B,C,D,E,F,G⟩:=coeff_slots q
 unfold secondTerms Pair22.Combination.relative noMark
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Pair22.Term.relative]
 rw [Mixed.actual_rel_double,Mixed.actual_rel_double,Mixed.actual_rel_double,Mixed.actual_rel_double,Mixed.actual_rel_double,Mixed.actual_rel_single,Mixed.actual_rel_single,A,B,C,D,E,F,G,AB,AC,AE,BC,BE,CE,←hp]
 have H:mellinConstant (b2 q).w=C0 q.p:=Pair33Four.actual_coeff q.hp
 rw [H];simp [Edge.mark]
 unfold secondRel eSlot d2
 field_simp [show q.p≠0 by linarith [q.hp],show 4-q.S≠0 by linarith [q.hs]] <;>ring

#print axioms first_read
#print axioms second_read
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Tensor
