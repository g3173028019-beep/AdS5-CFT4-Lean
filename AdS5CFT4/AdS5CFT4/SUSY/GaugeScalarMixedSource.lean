import AdS5CFT4.SUSY.GaugeScalarMixedRead
import AdS5CFT4.SUSY.GaugeScalarMixedAngular
/-! Beisert (hep-th/0307015 Eq.(2.16),(2.22),(2.24))
normal-ordered length-two source, in ordered derivative
convention: first annihilate the first tensor slot, then
second, with actual CAR and the same raw pair sign on both
input and output. The two-body coefficient is H12/2;
ordinary color matrices are even. We restrict the actual
operator to the selected length-two domain, so after two
annihilations the remaining coefficient is a scalar.
Not a normal-order vertex for general higher-length words. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.GaugeScalarMixed
open SL2Finite (Poly Coord Ix color)
open SL21Finite (Ext)
set_option backward.isDefEq.respectTransparency false
def sourceTerm{N:ℕ}(s t u v:Bool)(F:Ext N):Ext N:=
 ∑r:Ix N,∑w:Ix N,(∑p:Ix N,∑q:Ix N,color r w p q*rawRead s t p q F) • rawPair u v r w
def Hmixed{N:ℕ}(F:Ext N):Ext N:=
 (-(1/(2*(N:ℂ)))) • ∑s:Bool,∑t:Bool,∑u:Bool,∑v:Bool,(entry s t u v:ℂ) • sourceTerm s t u v F
lemma gauge_term{N:ℕ}(hN:0<N)(s t u v:Bool):
 sourceTerm s t u v (gaugeScalar N)=if s=t then (-2*(N:ℂ)) • tracePair N u v else 0:=by
 unfold sourceTerm tracePair
 by_cases H:s=t
 · simp only [raw_read_gauge,if_pos H,true_pair_color hN,smul_smul,Finset.smul_sum]
 · simp [raw_read_gauge,H]
lemma ferm_term{N:ℕ}(hN:0<N)(s t u v:Bool):
 sourceTerm s t u v (fermPair N)=if s=t then 0 else (-2*(N:ℂ)) • tracePair N u v:=by
 unfold sourceTerm tracePair
 by_cases H:s=t
 · simp [raw_read_ferm,H]
 · simp only [raw_read_ferm,if_neg H,true_pair_color hN,smul_smul,Finset.smul_sum]
lemma sourceTerm_add{N:ℕ}(s t u v:Bool)(F G:Ext N):
 sourceTerm s t u v (F+G)=sourceTerm s t u v F+sourceTerm s t u v G:=by
 simp only [sourceTerm,rawRead_add,mul_add,Finset.sum_add_distrib,add_smul]
lemma sourceTerm_scale{N:ℕ}(s t u v:Bool)(a:ℂ)(F:Ext N):
 sourceTerm s t u v (a • F)=a • sourceTerm s t u v F:=by
 simp only [sourceTerm,rawRead_scale,Finset.smul_sum,smul_smul]
 apply Finset.sum_congr rfl;intro r _
 apply Finset.sum_congr rfl;intro w _
 congr 1
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro p _
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro q _
 ring
lemma Hmixed_add{N:ℕ}(F G:Ext N):Hmixed (F+G)=Hmixed F+Hmixed G:=by
 simp only [Hmixed,sourceTerm_add,smul_add,Finset.sum_add_distrib]
lemma Hmixed_scale{N:ℕ}(a:ℂ)(F:Ext N):Hmixed (a • F)=a • Hmixed F:=by
 unfold Hmixed
 have E(s t u v:Bool):(entry s t u v:ℂ) • sourceTerm s t u v (a • F)=
   a • ((entry s t u v:ℂ) • sourceTerm s t u v F):=by rw [sourceTerm_scale,smul_comm (entry s t u v:ℂ) a]
 simp only [E,←Finset.smul_sum]
 exact smul_comm _ _ _
theorem actual_gauge_H{N:ℕ}(hN:0<N):
 Hmixed (gaugeScalar N)=(2:ℂ) • gaugeScalar N+(4:ℂ) • fermPair N:=by
 unfold Hmixed
 simp only [Fintype.sum_bool,gauge_term hN,measured_mixed]
 simp only [table,trace_even_swap,trace_odd_swap,show tracePair N true true=gaugeScalar N from rfl,
   show tracePair N false true=fermPair N from rfl]
 norm_num
 have N0:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>field_simp [N0]<;>ring
theorem actual_ferm_H{N:ℕ}(hN:0<N):
 Hmixed (fermPair N)=(2:ℂ) • gaugeScalar N+(4:ℂ) • fermPair N:=by
 unfold Hmixed
 simp only [Fintype.sum_bool,ferm_term hN,measured_mixed]
 simp only [table,trace_even_swap,trace_odd_swap,show tracePair N true true=gaugeScalar N from rfl,
   show tracePair N false true=fermPair N from rfl]
 norm_num
 have N0:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>field_simp [N0]<;>ring
def protectedPair(N:ℕ):Ext N:=gaugeScalar N-fermPair N
def longPair(N:ℕ):Ext N:=gaugeScalar N+(2:ℂ) • fermPair N
lemma Hmixed_neg{N:ℕ}(F:Ext N):Hmixed (-F)= -Hmixed F:=by simpa only [neg_one_smul] using Hmixed_scale (-1) F
lemma Hmixed_sub{N:ℕ}(F G:Ext N):Hmixed (F-G)=Hmixed F-Hmixed G:=by simp only [sub_eq_add_neg,Hmixed_add,Hmixed_neg]
theorem selected_spectrum{N:ℕ}(hN:0<N):
 Hmixed (protectedPair N)=0 ∧ Hmixed (longPair N)=(6:ℂ) • longPair N:=by
 constructor
 · rw [protectedPair,Hmixed_sub,actual_gauge_H hN,actual_ferm_H hN,sub_self]
 · rw [longPair,Hmixed_add,Hmixed_scale,actual_gauge_H hN,actual_ferm_H hN]
   module
#print axioms actual_gauge_H
#print axioms actual_ferm_H
#print axioms selected_spectrum
end AdS5CFT4.SUSY.GaugeScalarMixed
