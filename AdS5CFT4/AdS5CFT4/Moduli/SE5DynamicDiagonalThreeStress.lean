import AdS5CFT4.Moduli.SE5DynamicTenTauEuler
import AdS5CFT4.Moduli.SE5DynamicF5Bianchi
noncomputable section
namespace AdS5CFT4.Moduli.SE5DynamicDiagonalThreeStress
open Finset
open AdS5CFT4.Moduli.SE5DynamicTenTauContraction
open AdS5CFT4.Moduli.RomansSE5 (I e two omR omI three)
open AdS5CFT4.Moduli.SE5DynamicF5Bianchi (hm fm h0 f0 actual_hm actual_fm)
open AdS5CFT4.Moduli.SE5DynamicChiralMatter (Q)
open AdS5CFT4.Moduli.SE5DynamicTenTauEuler (ldot phaseQ)
open scoped BigOperators
/-- Original H/F3 diagonal A.10 contraction, actual adapted metric and literal G tensor. -/
def mixedAng(w:ℝ)(p:ℂ)(i j:I):ℝ:=∑k:I,invI w k*angular2 p i k*angular2 p j k
def pureAng(w:ℝ)(p:ℂ)(i j:I):ℝ:=∑a:I,∑b:I,invI w a*invI w b*angular3 p i a b*angular3 p j a b
lemma actual_mixedAng(w:ℝ)(hw:0<w)(p:ℂ)(i j:I):mixedAng w p i j=if i=j∧i≠4 then 4*rePair p p/w else 0:=by
 fin_cases i <;>fin_cases j <;>norm_num [mixedAng,invI,angular2,omR,omI,two,e,rePair,Fin.sum_univ_succ] <;>field_simp [hw.ne'] <;>ring
lemma actual_pureAng(w:ℝ)(hw:0<w)(p:ℂ)(i j:I):pureAng w p i j=if i=j then (if i=4 then 16*rePair p p/w^2 else 8*rePair p p) else 0:=by
 fin_cases i <;>fin_cases j <;>norm_num [pureAng,invI,angular3,three,angular2,omR,omI,two,e,rePair,Fin.sum_univ_succ] <;>field_simp [hw.ne'] <;>ring
def rawDiag(w:ℝ)(A:ExtMode)(p:ℂ)(m n:Slot):ℝ:=∑j:Slot,∑k:Slot,invG w j*invG w k*G A p m j k*G A p n j k
lemma actual_raw_ext(w:ℝ)(hw:0<w)(A:ExtMode)(p:ℂ)(i j:E):rawDiag w A p (.inl i) (.inl j)=16/w^2*rePair (A i) (A j):=by
 unfold rawDiag
 simp_rw [Fintype.sum_sum_type,invG,Sum.elim_inl,Sum.elim_inr,G]
 simp only [mul_zero,zero_mul,Finset.sum_const_zero,zero_add,add_zero]
 change pair2 w (A i) (A j)=16/w^2*rePair (A i) (A j)
 rw [actual_angular2 w hw];ring
def mixedIn(w:ℝ)(A:ExtMode)(i j:I):ℝ:=∑a:E,invE w a*mixedAng w (A a) i j
lemma actual_raw_int(w:ℝ)(A:ExtMode)(p:ℂ)(i j:I):rawDiag w A p (.inr i) (.inr j)=2*mixedIn w A i j+pureAng w p i j:=by
 unfold rawDiag
 simp_rw [Fintype.sum_sum_type,invG,Sum.elim_inl,Sum.elim_inr,G]
 simp only [mul_zero,zero_mul,Finset.sum_const_zero,zero_add,add_zero,sum_add_distrib]
 have X:(∑a:E,∑k:I,invE w a*invI w k*(-angular2 (A a) i k)*(-angular2 (A a) j k))=mixedIn w A i j:=by
  unfold mixedIn mixedAng;simp_rw [mul_sum];apply sum_congr rfl;intro a _;apply sum_congr rfl;intro k _;ring
 have Y:(∑k:I,∑a:E,invI w k*invE w a*angular2 (A a) i k*angular2 (A a) j k)=mixedIn w A i j:=by
  rw [sum_comm];unfold mixedIn mixedAng;simp_rw [mul_sum];apply sum_congr rfl;intro a _;apply sum_congr rfl;intro k _;ring
 rw [X,Y];change mixedIn w A i j+(mixedIn w A i j+pureAng w p i j)=_;ring
def modeTrace(A:ExtMode):ℝ:=∑a:E,eSign a*rePair (A a) (A a)
lemma actual_mixedIn(w:ℝ)(hw:0<w)(A:ExtMode)(i j:I):mixedIn w A i j=if i=j∧i≠4 then 4*modeTrace A else 0:=by
 unfold mixedIn;simp_rw [actual_mixedAng w hw]
 by_cases h:i=j∧i≠4
 · simp only [if_pos h,invE,modeTrace,mul_sum];apply sum_congr rfl;intro a _;field_simp [hw.ne'] <;>ring
 · simp [h]
def metric(w:ℝ)(m n:Slot):ℝ:=if m=n then metG w m else 0
def stress(w:ℝ)(A B:ExtMode)(p q:ℂ)(m n:Slot):ℝ:=(rawDiag w A p m n+rawDiag w B q m n)/4-metric w m n*(raw w A A p p+raw w B B q q)/48
def T(A B:ExtMode)(p q:ℂ):ℝ:=modeTrace A+modeTrace B+rePair p p+rePair q q
def eta(i j:E):ℝ:=if i=j then eSign i else 0
lemma actual_stress_ext(w:ℝ)(hw:0<w)(A B:ExtMode)(p q:ℂ)(i j:E):stress w A B p q (.inl i) (.inl j)=(4*(rePair (A i) (A j)+rePair (B i) (B j))-eta i j*T A B p q)/w^2:=by
 unfold stress;rw [actual_raw_ext w hw,actual_raw_ext w hw,actual_full_pair w hw,actual_full_pair w hw]
 by_cases h:i=j <;>simp [metric,eta,metG,h,T,modeTrace] <;>field_simp [hw.ne'] <;>ring
lemma actual_stress_int(w:ℝ)(hw:0<w)(A B:ExtMode)(p q:ℂ)(i j:I):stress w A B p q (.inr i) (.inr j)=if i=j then (if i=4 then (3*(rePair p p+rePair q q)-modeTrace A-modeTrace B)/w^2 else T A B p q) else 0:=by
 unfold stress;rw [actual_raw_int,actual_raw_int,actual_mixedIn w hw,actual_mixedIn w hw,actual_pureAng w hw,actual_pureAng w hw,actual_full_pair w hw,actual_full_pair w hw]
 by_cases h:i=j
 · subst j;by_cases k:i=4 <;>simp [metric,metG,k,T,modeTrace] <;>field_simp [hw.ne'] <;>ring
 · simp [metric,h]
lemma actual_light_pair(r u v P R b B c C:ℝ):
 rePair (hm r u P b c) (hm r v R B C)+rePair (fm r u P b c) (fm r v R B C)=2*(u*v+r^2*Q P b*Q R B)+r^2*(c*C+b*B)/2:=by
 rw [actual_hm,actual_hm,actual_fm,actual_fm];simp [rePair,Q,Complex.mul_re,Complex.mul_im] <;>ring
lemma actual_internal_pair(r:ℝ):rePair (h0 r) (h0 r)+rePair (f0 r) (f0 r)=18*r^2:=by simp [rePair,h0,f0,Complex.mul_re,Complex.mul_im] <;>ring
def HA(r:ℝ)(u P b c:E→ℝ):ExtMode:=fun i=>hm r (u i) (P i) (b i) (c i)
def FA(r:ℝ)(u P b c:E→ℝ):ExtMode:=fun i=>fm r (u i) (P i) (b i) (c i)
lemma actual_light_trace(r:ℝ)(u P b c:E→ℝ):modeTrace (HA r u P b c)+modeTrace (FA r u P b c)=2*(ldot u u+r^2*ldot (phaseQ P b) (phaseQ P b))+r^2*(ldot c c+ldot b b)/2:=by
 unfold modeTrace;rw [←sum_add_distrib];simp_rw [←mul_add,HA,FA,actual_light_pair]
 simp [ldot,phaseQ,Fin.sum_univ_succ] <;>ring
#print axioms actual_mixedAng
#print axioms actual_pureAng
#print axioms actual_raw_ext
#print axioms actual_raw_int
#print axioms actual_stress_ext
#print axioms actual_stress_int
#print axioms actual_light_pair
#print axioms actual_internal_pair
#print axioms actual_light_trace
end AdS5CFT4.Moduli.SE5DynamicDiagonalThreeStress
