import AdS5CFT4.Protected.FiniteColorScalarHolomorphicPair
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.SUSY.FullMixed (Mix H scalarPairDensity)
open AdS5CFT4.SUSY.SL2Finite (Ix)
open scoped Classical BigOperators
variable {K N:ℕ}
lemma scalar_pair_gen_swap(a b:Fin K)(z:Ix N):scalarPairGen b a z= -scalarPairGen a b z:=by
 unfold scalarPairGen;rw [←sum_neg_distrib];apply sum_congr rfl;intro k _;abel
lemma scalar_pair_low_swap(a b:Fin K)(z:Ix N)(F:ScalarPoly K N):scalarPairLow b a z F= -scalarPairLow a b z F:=by
 unfold scalarPairLow;rw [←sum_neg_distrib];apply sum_congr rfl;intro k _;abel
lemma scalar_pair_term_swap(a b:Fin K)(F:ScalarPoly K N):scalarPairTerm b a F=scalarPairTerm a b F:=by
 unfold scalarPairTerm
 apply sum_congr rfl;intro z _
 rw [scalar_pair_gen_swap a b z,scalar_pair_low_swap a b z F,neg_mul_neg]
lemma scalar_pair_term_diag(a:Fin K)(F:ScalarPoly K N):scalarPairTerm a a F=0:=by simp [scalarPairTerm,scalarPairGen]
theorem actual_scalar_ordered_pair_sum(F:ScalarPoly K N):
 (∑a:Fin K,∑b:Fin K,scalarPairTerm a b F)=2*AdS5CFT4.Perturbative.HolomorphicFterm.H F:=by
 have Q (a b:Fin K):scalarPairTerm a b F=(if a<b then scalarPairTerm a b F else 0)+(if b<a then scalarPairTerm b a F else 0):=by
   rcases lt_trichotomy a b with J|J|J
   · simp [J,not_lt_of_ge J.le]
   · subst b;simp [scalar_pair_term_diag]
   · simp [J,not_lt_of_ge J.le,scalar_pair_term_swap a b F]
 have L:(∑a:Fin K,∑b:Fin K,if a<b then scalarPairTerm a b F else 0)=∑u:AdS5CFT4.Perturbative.HolomorphicFterm.Pair (Fin K),scalarPairTerm u.val.1 u.val.2 F:=by
   rw [←Fintype.sum_prod_type (fun u:Fin K×Fin K=>if u.1<u.2 then scalarPairTerm u.1 u.2 F else 0),←sum_filter,←sum_subtype_eq_sum_filter,subtype_univ]
 have R:(∑a:Fin K,∑b:Fin K,if b<a then scalarPairTerm b a F else 0)=∑a:Fin K,∑b:Fin K,if a<b then scalarPairTerm a b F else 0:=by rw [sum_comm]
 calc
  _=∑a:Fin K,∑b:Fin K,((if a<b then scalarPairTerm a b F else 0)+(if b<a then scalarPairTerm b a F else 0)):=by
    apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;exact Q a b
  _=(∑a:Fin K,∑b:Fin K,if a<b then scalarPairTerm a b F else 0)+(∑a:Fin K,∑b:Fin K,if b<a then scalarPairTerm b a F else 0):=by simp only [sum_add_distrib]
  _=2*(∑u:AdS5CFT4.Perturbative.HolomorphicFterm.Pair (Fin K),scalarPairTerm u.val.1 u.val.2 F):=by rw [R,L];ring
  _=_:=by unfold AdS5CFT4.Perturbative.HolomorphicFterm.H;rw [Fintype.sum_prod_type];rfl
theorem actual_scalar_H_bargmann(hN:0<N)(x:Mix K 0 N):
 scalarBargmannRead K N (H (scalarPairDensity K) x)=((2:ℂ)/(N:ℂ)) • AdS5CFT4.Perturbative.HolomorphicFterm.H (scalarBargmannRead K N x):=by
 rw [actual_scalar_H_raw hN]
 simp_rw [actual_scalar_contract_anti,sum_neg_distrib]
 rw [actual_scalar_ordered_pair_sum]
 rw [div_eq_mul_inv]
 simp only [MvPolynomial.smul_eq_C_mul,map_neg,map_mul,map_ofNat]
 ring
#print axioms actual_scalar_ordered_pair_sum
#print axioms actual_scalar_H_bargmann
end AdS5CFT4.Protected.MultiFlavorJM
