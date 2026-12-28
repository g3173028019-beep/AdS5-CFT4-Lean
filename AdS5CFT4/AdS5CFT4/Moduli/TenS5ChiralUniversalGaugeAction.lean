import AdS5CFT4.Moduli.TenS5ChiralUniversalMixedGram
noncomputable section
namespace AdS5CFT4.Moduli.ChiralUniversalMixed
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Moduli.ChiralHermitianHessian (alpha_first alpha_last beta_first beta_last pair_double)
open scoped BigOperators
abbrev ThreeR:=Axis→Axis→Axis→ℝ
lemma alpha_cycle(A:AData)(a b c:Axis):alpha A c a b=alpha A a b c:=by rw [alpha_first A a c b,alpha_last A a b c,neg_neg]
lemma beta_cycle(A:AData)(a b c:Axis):beta A c a b=beta A a b c:=by rw [beta_first A a c b,beta_last A a b c,neg_neg]
/-- True independent SO6 plane K_pq has K_pq=1,K_qp=−1;
Lie derivative acts on all three covariant slots of original Ω. -/
def slot1(F G:ThreeR)(p q a b c:Axis):ℝ:=F a b c*(delta q a*G p b c-delta p a*G q b c)
def slot2(F G:ThreeR)(p q a b c:Axis):ℝ:=F a b c*(delta q b*G a p c-delta p b*G a q c)
def slot3(F G:ThreeR)(p q a b c:Axis):ℝ:=F a b c*(delta q c*G a b p-delta p c*G a b q)
def lie(G:ThreeR)(p q a b c:Axis):ℝ:=(delta q a*G p b c-delta p a*G q b c)+(delta q b*G a p c-delta p b*G a q c)+(delta q c*G a b p-delta p c*G a b q)
def actionPair(F G:ThreeR)(p q:Axis):ℝ:=(∑a:Axis,∑b:Axis,∑c:Axis,F a b c*lie G p q a b c)/6
lemma actual_oneSlot_sum(F G:ThreeR)(p q:Axis):
 (∑a:Axis,∑b:Axis,∑c:Axis,slot1 F G p q a b c)=(∑b:Axis,∑c:Axis,F q b c*G p b c)-(∑b:Axis,∑c:Axis,F p b c*G q b c):=by
 unfold slot1
 have E (a b c:Axis):F a b c*(delta q a*G p b c-delta p a*G q b c)=delta q a*(F a b c*G p b c)-delta p a*(F a b c*G q b c):=by ring
 simp_rw [E,sum_sub_distrib,←mul_sum];simp [delta,mul_ite,mul_one,mul_zero]
/-- Three equal action slots by actual alternating/chiral tensor
extension; 3/3!=1/2, no guessed group representation coefficient. -/
lemma actual_actionPair(F G:ThreeR)(p q:Axis)
 (hf:∀a b c,F b a c= -F a b c)(hg:∀a b c,G b a c= -G a b c)
 (hfc:∀a b c,F c a b=F a b c)(hgc:∀a b c,G c a b=G a b c):
 actionPair F G p q=((∑b:Axis,∑c:Axis,F q b c*G p b c)-(∑b:Axis,∑c:Axis,F p b c*G q b c))/2:=by
 have E (a b c:Axis):F a b c*lie G p q a b c=slot1 F G p q a b c+slot2 F G p q a b c+slot3 F G p q a b c:=by unfold lie slot1 slot2 slot3;ring
 have E2 (a b c:Axis):slot2 F G p q a b c=slot1 F G p q b a c:=by unfold slot2 slot1;rw [hf a b c,hg a p c,hg a q c];ring
 have E3 (a b c:Axis):slot3 F G p q a b c=slot1 F G p q c a b:=by unfold slot3 slot1;rw [hfc a b c,hgc a b p,hgc a b q]
 have S2:(∑a:Axis,∑b:Axis,∑c:Axis,slot1 F G p q b a c)=∑a:Axis,∑b:Axis,∑c:Axis,slot1 F G p q a b c:=sum_comm
 have S3:(∑a:Axis,∑b:Axis,∑c:Axis,slot1 F G p q c a b)=∑a:Axis,∑b:Axis,∑c:Axis,slot1 F G p q a b c:=by
  calc _=∑a:Axis,∑c:Axis,∑b:Axis,slot1 F G p q c a b:=by apply sum_congr rfl;intro a _;exact sum_comm
       _=_:=sum_comm
 unfold actionPair;simp_rw [E,sum_add_distrib,E2,E3];rw [S2,S3,actual_oneSlot_sum];ring
def ambientAction(A B:AData)(p q:Axis):ℝ:=actionPair (alpha B) (alpha A) p q+actionPair (beta B) (beta A) p q
lemma actual_ordered_J(A B:AData)(a b:Axis):
 (∑i:Axis,∑j:Axis,alpha B a i j*alpha A b i j)+(∑i:Axis,∑j:Axis,beta B a i j*beta A b i j)=2*Jgram A B a b:=by
 rw [←sum_add_distrib];simp_rw [←sum_add_distrib]
 apply pair_double
 · intro i j;rw [alpha_last B a i j,alpha_last A b i j,beta_last B a i j,beta_last A b i j];ring
 · intro i
   have H:alpha B a i i=0:=by linarith [alpha_last B a i i]
   have K:beta B a i i=0:=by linarith [beta_last B a i i]
   simp [H,K]
theorem actual_ambientAction(A B:AData)(p q:Axis):ambientAction A B p q=Jgram A B q p-Jgram A B p q:=by
 unfold ambientAction
 rw [actual_actionPair _ _ p q (alpha_first B) (alpha_first A) (alpha_cycle B) (alpha_cycle A),actual_actionPair _ _ p q (beta_first B) (beta_first A) (beta_cycle B) (beta_cycle A)]
 linear_combination actual_ordered_J A B q p/2-actual_ordered_J A B p q/2
#print axioms actual_actionPair
#print axioms actual_ordered_J
#print axioms actual_ambientAction
end AdS5CFT4.Moduli.ChiralUniversalMixed
