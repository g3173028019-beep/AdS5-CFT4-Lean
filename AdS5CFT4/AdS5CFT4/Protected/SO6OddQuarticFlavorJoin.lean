import AdS5CFT4.Protected.SO6OddQuarticPhysical
import AdS5CFT4.Perturbative.BargmannTransport
import AdS5CFT4.Protected.NormalLinearIsometry
noncomputable section
namespace AdS5CFT4.Protected.OddQuartic.Transition
open Finset MvPolynomial Matrix AdS5CFT4.Protected.TwentyKSource AdS5CFT4.Protected.OddQuartic.Physical AdS5CFT4.Protected.OddQuartic.Wick
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sub_left inner_add_left)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL)
open scoped Classical ComplexConjugate
variable {ι:Type*}[Fintype ι][DecidableEq ι]{n:ℕ}
abbrev VPoly (ι:Type*):=AdS5CFT4.Protected.TwentyKSource.P ι
def fEuler(f:F)(P:VPoly ι):VPoly ι:=∑a:ι,x f a*pderiv (f,a) P
lemma fEuler_X(f g:F)(b:ι):fEuler f (x g b:VPoly ι)=if f=g then x g b else 0:=by
 unfold fEuler
 simp_rw [dx,mul_ite,mul_one,mul_zero,ite_and]
 by_cases H:f=g <;>simp [H]
lemma fEuler_mul(f:F)(P Q:VPoly ι):fEuler f (P*Q)=fEuler f P*Q+P*fEuler f Q:=by
 unfold fEuler;simp only [pderiv_mul,mul_add,sum_add_distrib]
 have A (a:ι):x f a*(pderiv (f,a) P*Q)=(x f a*pderiv (f,a) P)*Q:=by ring
 have B (a:ι):x f a*(P*pderiv (f,a) Q)=P*(x f a*pderiv (f,a) Q):=by ring
 simp_rw [A,B,←sum_mul,←mul_sum]
lemma fEuler_add(f:F)(P Q:VPoly ι):fEuler f (P+Q)=fEuler f P+fEuler f Q:=by simp [fEuler,map_add,mul_add,sum_add_distrib]
lemma fEuler_sub(f:F)(P Q:VPoly ι):fEuler f (P-Q)=fEuler f P-fEuler f Q:=by simp [fEuler,map_sub,mul_sub,sum_sub_distrib]
lemma fEuler_sum{β:Type*}[Fintype β](f:F)(A:β→VPoly ι):fEuler f (∑i,A i)=∑i,fEuler f (A i):=by unfold fEuler;simp_rw [map_sum,mul_sum];exact sum_comm
lemma fEuler_C(f:F)(c:ℂ)(Q:VPoly ι):fEuler f (C c*Q)=C c*fEuler f Q:=by
 unfold fEuler;simp only [pderiv_C_mul]
 have E (a:ι):x f a*(C c*pderiv (f,a) Q)=C c*(x f a*pderiv (f,a) Q):=by ring
 simp_rw [E,←mul_sum]
lemma fEuler_atom(f s:F)(h0:f≠0)(h1:f≠1)(a b c d:ι):fEuler f (atom s 0 1 a b c d)=if f=s then 2*atom s 0 1 a b c d else 0:=by
 change fEuler f (x s a*x s b*x 0 c*x 1 d)=(if f=s then 2*(x s a*x s b*x 0 c*x 1 d) else 0)
 simp_rw [fEuler_mul,fEuler_X]
 by_cases h:f=s
 · subst s;simp [h0,h1] <;>ring
 · simp [h,h0,h1] <;>ring
lemma actual_flavor_degree(e:ι→Matrix (Fin n) (Fin n) ℂ)(f s:F)(h0:f≠0)(h1:f≠1):
 fEuler f (state e s 0 1)=if f=s then 2*state e s 0 1 else 0:=by
 rw [←literal_odd e s 0 1]
 unfold pkt
 simp_rw [fEuler_sum,fEuler_C,m,fEuler_atom f s h0 h1]
 by_cases h:f=s
 · rw [if_pos h];simp only [if_pos h]
   calc
    _=∑v:Q ι,2*(C (AdS5CFT4.Protected.OddQuartic.Physical.coeff e v)*atom s 0 1 v.1 v.2.1 v.2.2.1 v.2.2.2):=by apply sum_congr rfl;intro v _;ring
    _=_:=by rw [mul_sum]
 · simp [h]
lemma actual_diag_join(s:F)(P:VPoly ι):grad (T s s) P=2*fEuler s P:=by
 unfold grad fEuler
 rw [Fintype.sum_prod_type]
 have E (i:F)(a:ι):pderiv (i,a) (T s s)*pderiv (i,a) P=if i=s then 2*(x s a*pderiv (s,a) P) else 0:=by
  rw [dT];by_cases h:i=s
  · subst i;simp;ring
  · simp [h]
 simp_rw [E];rw [sum_comm];simp [←mul_sum]
theorem actual_light_join(s r:F)(P:VPoly ι):grad (H s r) P=2*(fEuler s P-fEuler r P):=by
 calc
  _=grad (T s s) P-grad (T r r) P:=by simp [grad,H,map_sub,sub_mul,sum_sub_distrib]
  _=_:=by rw [actual_diag_join,actual_diag_join];ring
/-- Original one contraction to each heavy endpoint, with the remaining lines
measured in the actual Cartesian Gaussian; no diagram coefficient fitted. -/
def fMeasure(f:F)(P Q:VPoly ι):ℂ:=∑a:ι,Gaussian.inner (pderiv (f,a) P) (pderiv (f,a) Q)
def lightWick(s r:F)(P Q:VPoly ι):ℂ:=2*(fMeasure s P Q-fMeasure r P Q)
lemma fEuler_pair(f:F)(P Q:VPoly ι):Gaussian.inner (fEuler f P) Q=fMeasure f P Q:=by
 unfold fEuler fMeasure x;simp_rw [inner_sum_left,actual_adjoint]
theorem actual_light_Wick(s r:F)(P Q:VPoly ι):lightWick s r P Q=Gaussian.inner (grad (H s r) P) Q:=by
 rw [actual_light_join,show (2:VPoly ι)=C (2:ℂ) from (map_ofNat (C:ℂ→+*VPoly ι) 2).symm,inner_scalarL,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,fEuler_pair,fEuler_pair]
 rw [show conj (2:ℂ)=2 by exact map_ofNat (starRingEnd ℂ) 2];rfl
#print axioms actual_flavor_degree
#print axioms actual_light_join
#print axioms actual_light_Wick
end AdS5CFT4.Protected.OddQuartic.Transition
