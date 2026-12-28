import AdS5CFT4.Protected.SO6TwentyKSourceGram
import AdS5CFT4.Protected.IndependentLightGaussianQuadratic
noncomputable section
namespace AdS5CFT4.Protected.OddQuartic.Wick
open AdS5CFT4.Protected AdS5CFT4.Protected.TwentyKSource AdS5CFT4.Protected.IndependentLight MvPolynomial Finset MeasureTheory
open scoped Classical ComplexConjugate
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev Q(ι:Type*):=ι×ι×ι×ι
def ex(s t u:F)(a b c d:ι):(F×ι)→₀ℕ:=pairExp (s,a) (s,b)+Finsupp.single (t,c) 1+Finsupp.single (u,d) 1
lemma occ(s t u:F)(a b c d:ι)(f:F)(i:ι):ex s t u a b c d (f,i)=
 (if f=s∧i=a then 1 else 0)+(if f=s∧i=b then 1 else 0)+(if f=t∧i=c then 1 else 0)+(if f=u∧i=d then 1 else 0):=by simp [ex,pair_occ,Finsupp.single_apply,Prod.mk.injEq]
lemma ex_eq(s t u:F)(hst:s≠t)(hsu:s≠u)(htu:t≠u)(a b c d a' b' c' d':ι):ex s t u a b c d=ex s t u a' b' c' d'↔pairExp a b=pairExp a' b'∧c=c'∧d=d':=by
 constructor
 · intro H
   have hc:c=c':=by
     by_contra h;have E:=congrArg (fun p:(F×ι)→₀ℕ=>p (t,c)) H
     simp [occ,hst.symm,htu,h] at E
   have hd:d=d':=by
     by_contra h;have E:=congrArg (fun p:(F×ι)→₀ℕ=>p (u,d)) H
     simp [occ,hsu.symm,htu.symm,h] at E
   subst c';subst d';unfold ex at H
   have K:=add_right_cancel (add_right_cancel H)
   exact ⟨by simpa [pair_eq,Prod.mk.injEq] using K,rfl,rfl⟩
 · rintro ⟨H,rfl,rfl⟩
   have E:pairExp (s,a) (s,b)=pairExp (s,a') (s,b'):=by simpa [pair_eq,Prod.mk.injEq] using H
   simp [ex,E]
lemma ex_mult(s t u:F)(hst:s≠t)(hsu:s≠u)(htu:t≠u)(a b c d:ι):Gaussian.multiplicity (ex s t u a b c d)=Gaussian.multiplicity (pairExp a b):=by
 unfold Gaussian.multiplicity
 rw [Fintype.prod_prod_type]
 have E(f:F):(∏i:ι,(ex s t u a b c d (f,i)).factorial)=if f=s then (∏i:ι,(pairExp a b i).factorial) else 1:=by
   by_cases H:f=s
   · subst f;simp [occ,hst,hsu,pair_occ]
   · rw [if_neg H];apply prod_eq_one;intro i _
     by_cases J:f=t
     · subst f;simp [occ,hst.symm,htu] <;>split_ifs <;>norm_num
     · by_cases K:f=u
       · subst f;simp [occ,hsu.symm,htu.symm] <;>split_ifs <;>norm_num
       · simp [occ,H,J,K]
 simp_rw [E];simp
def atom(s t u:F)(a b c d:ι):P ι:=X (s,a)*X (s,b)*X (t,c)*X (u,d)
lemma wave_add4(D E:(F×ι)→₀ℕ)(x:F×ι→ℂ):Gaussian.wave (D+E) x=Gaussian.wave D x*Gaussian.wave E x:=by unfold Gaussian.wave;simp only [Finsupp.add_apply,pow_add,prod_mul_distrib]
lemma atom_wave(s t u:F)(a b c d:ι)(x:F×ι→ℂ):eval x (atom s t u a b c d)=Gaussian.wave (ex s t u a b c d) x:=by
 simp [atom,ex,wave_add4,pair_wave,single_wave,Matrix.mul_assoc]
theorem actual_atom_pair(s t u:F)(hst:s≠t)(hsu:s≠u)(htu:t≠u)(a b c d a' b' c' d':ι):Gaussian.inner (atom s t u a b c d) (atom s t u a' b' c' d')=
 (if a=a'∧b=b'∧c=c'∧d=d' then 1 else 0)+(if a=b'∧b=a'∧c=c'∧d=d' then 1 else 0):=by
 unfold Gaussian.inner;simp_rw [atom_wave]
 rw [Gaussian.wave_moment]
 simp only [ex_eq s t u hst hsu htu,ex_mult s t u hst hsu htu]
 by_cases hc:c=c' <;>by_cases hd:d=d'
 · subst c';subst d';simp only [and_true,eq_self]
   have E:=(quadratic_entry_pair a b a' b').2
   have H:=Gaussian.wave_moment (pairExp a b) (pairExp a' b')
   simp_rw [pair_wave] at H;rw [H] at E
   by_cases K:pairExp a b=pairExp a' b' <;> simpa [K] using E
 · simp [hc,hd]
 · simp [hc,hd]
 · simp [hc,hd]
lemma ex_flavor_degree(s t u:F)(a b c d:ι)(f:F):
 (∑i:ι,ex s t u a b c d (f,i))=(if f=s then 2 else 0)+(if f=t then 1 else 0)+(if f=u then 1 else 0):=by
 simp_rw [occ,Finset.sum_add_distrib,ite_and]
 by_cases H:f=s <;>by_cases J:f=t <;>by_cases K:f=u <;>simp [H,J,K] <;>split_ifs <;>omega
theorem actual_atom_orth(s r t u:F)(hs:s≠r)(hst:s≠t)(hsu:s≠u)(a b c d a' b' c' d':ι):Gaussian.inner (atom s t u a b c d) (atom r t u a' b' c' d')=0:=by
 unfold Gaussian.inner;simp_rw [atom_wave];rw [Gaussian.wave_moment,if_neg]
 intro H
 have K:=congrArg (fun g:(F×ι)→₀ℕ=>∑i:ι,g (s,i)) H
 simp [ex_flavor_degree,hs,hst,hsu] at K
def flip(v:Q ι):Q ι:=(v.2.1,v.1,v.2.2.1,v.2.2.2)
def m(s t u:F)(v:Q ι):P ι:=atom s t u v.1 v.2.1 v.2.2.1 v.2.2.2
def pkt(s t u:F)(Cof:Q ι→ℂ):P ι:=∑v:Q ι,C (Cof v)*m s t u v
lemma mGram(s t u:F)(hst:s≠t)(hsu:s≠u)(htu:t≠u)(v w:Q ι):Gaussian.inner (m s t u v) (m s t u w)=(if v=w then 1 else 0)+(if flip v=w then 1 else 0):=by
 rcases v with ⟨a,b,c,d⟩;rcases w with ⟨a',b',c',d'⟩
 simpa [m,flip,Prod.mk.injEq,and_left_comm,and_assoc] using actual_atom_pair s t u hst hsu htu a b c d a' b' c' d'
lemma iScalarL(c:ℂ)(p q:P ι):Gaussian.inner (C c*p) q=conj c*Gaussian.inner p q:=by
 unfold Gaussian.inner
 have E(v:F×ι→ℂ):conj (eval v (C c*p))*eval v q=conj c*(conj (eval v p)*eval v q):=by simp;ring
 simp_rw [E,integral_const_mul]
theorem actual_packet_gram(s t u:F)(hst:s≠t)(hsu:s≠u)(htu:t≠u)(A B:Q ι→ℂ):Gaussian.inner (pkt s t u A) (pkt s t u B)=∑v:Q ι,conj (A v)*(B v+B (flip v)):=by
 unfold pkt;simp_rw [iSumL,iSumR,iScalarL,iScalarR,mGram s t u hst hsu htu]
 apply sum_congr rfl;intro v _
 simp_rw [mul_add,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero]
 simp [eq_comm] <;>ring
theorem actual_packet_orth(s r t u:F)(hs:s≠r)(hst:s≠t)(hsu:s≠u)(A B:Q ι→ℂ):Gaussian.inner (pkt s t u A) (pkt r t u B)=0:=by
 unfold pkt;simp_rw [iSumL,iSumR,iScalarL,iScalarR,m,actual_atom_orth s r t u hs hst hsu,mul_zero];simp
#print axioms actual_atom_pair
#print axioms actual_atom_orth
#print axioms actual_packet_gram
#print axioms actual_packet_orth
end AdS5CFT4.Protected.OddQuartic.Wick
