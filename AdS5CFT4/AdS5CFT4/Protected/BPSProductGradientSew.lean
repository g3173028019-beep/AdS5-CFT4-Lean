import AdS5CFT4.Protected.IndependentLightHeavySewing
import AdS5CFT4.Protected.NormalLinearIsometry
noncomputable section
namespace AdS5CFT4.Protected.BPSProductGradient
open Finset MeasureTheory MvPolynomial Gaussian IndependentLight
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate
variable {N:ℕ}
abbrev E(N:ℕ):=Fin N×Fin N
abbrev P(N:ℕ):=MvPolynomial (E N) ℂ
def delta(e f:E N):ℂ:=if e=f then 1 else 0
def tau(e:E N):ℂ:=if e.1=e.2 then 1 else 0
def cov(G:P N)(s:ℂ):Prop:=∀e f:E N,inner (pderiv e G) (pderiv f G)=s*(delta e f-tau e*tau f/(N:ℂ))
def ppack(c:E N→ℂ)(G:P N):P N:=∑e,C (c e)*pderiv e G
def grad(G:P N)(x:E N→ℂ):M N:=fun i j=>eval x (pderiv (i,j) G)
def coeff(A:M N)(i j:Fin N)(e:E N):ℂ:=L A i j e-R A i j e
lemma coeff_center(A:M N)(i j:Fin N):∑e:E N,coeff A i j e*tau e=0:=by
 have H:(∑e:E N,coeff A i j e*tau e)=∑a:Fin N,coeff A i j (a,a):=by
  rw [Fintype.sum_prod_type];simp [tau,mul_ite]
 rw [H];simp [coeff,L,R,sum_sub_distrib,eq_comm]
lemma delta_sieve(c:E N→ℂ)(e:E N):(∑f:E N,c f*delta e f)=c e:=by simp [delta,mul_ite,eq_comm]
theorem packet_cov(c:E N→ℂ)(G:P N)(s:ℂ)(H:cov G s)(h:∑e:E N,c e*tau e=0):
 inner (ppack c G) (ppack c G)=s*∑e:E N,conj (c e)*c e:=by
 unfold cov at H
 unfold ppack
 rw [inner_sum_left,mul_sum]
 apply sum_congr rfl;intro e _
 rw [inner_sum_right]
 simp only [inner_scalarL,inner_scalarR,H]
 have K(e f:E N):conj (c e)*(c f*(s*(delta e f-tau e*tau f/(N:ℂ))))=
    (s*conj (c e))*(c f*delta e f)-(s*conj (c e)*tau e/(N:ℂ))*(c f*tau f):=by ring
 have Q(e:E N):(∑f:E N,conj (c e)*(c f*(s*(delta e f-tau e*tau f/(N:ℂ)))))=s*(conj (c e)*c e):=by
  simp_rw [K,sum_sub_distrib,←mul_sum,delta_sieve,h,mul_zero,sub_zero];ring
 calc _ = ∑ f:E N,conj (c e)*(c f*(s*(delta e f-tau e*tau f/(N:ℂ)))):=by apply sum_congr rfl;intro f _;ring
      _=_:=Q e
lemma packet_eval(c:E N→ℂ)(G:P N)(x:E N→ℂ):eval x (ppack c G)=packet c (fun e=>eval x (pderiv e G)):=by simp [ppack,packet]
lemma actual_entry_eval(A:M N)(G:P N)(i j:Fin N)(x:E N→ℂ):eval x (ppack (coeff A i j) G)=(A*grad G x-grad G x*A) i j:=by
 rw [packet_eval]
 change packet (fun e=>L A i j e-R A i j e) (fun e=>eval x (pderiv e G))=_
 rw [packet_sub,left_eval,right_eval];rfl
lemma coeff_sq(A:M N)(i j:Fin N):
 (∑e:E N,conj (coeff A i j e)*coeff A i j e)=
 (∑a,conj (A i a)*A i a)+(∑b,conj (A b j)*A b j)-conj (A i i)*A j j-conj (A j j)*A i i:=by
 simp only [coeff,map_sub,sub_mul,mul_sub,sum_sub_distrib,ll,rr,lr,rl];ring
lemma measured_entry(A:M N)(G:P N)(s:ℂ)(H:cov G s)(i j:Fin N):
 Integrable (fun x=>conj ((A*grad G x-grad G x*A) i j)*(A*grad G x-grad G x*A) i j) (ensemble (E N)) ∧
 (∫x,conj ((A*grad G x-grad G x*A) i j)*(A*grad G x-grad G x*A) i j ∂ensemble (E N))=
 s*((∑a,conj (A i a)*A i a)+(∑b,conj (A b j)*A b j)-conj (A i i)*A j j-conj (A j j)*A i i):=by
 simp_rw [←actual_entry_eval A G i j]
 refine ⟨integrable_pair _ _,?_⟩
 change inner (ppack (coeff A i j) G) (ppack (coeff A i j) G)=_
 rw [packet_cov _ G s H (coeff_center A i j),coeff_sq]
theorem measured_matrix(A:M N)(G:P N)(s:ℂ)(H:cov G s):
 Integrable (fun x=>normSq (A*grad G x-grad G x*A)) (ensemble (E N)) ∧
 (∫x,normSq (A*grad G x-grad G x*A) ∂ensemble (E N))=
 s*(2*(N:ℂ)*normSq A-2*conj (tr A)*tr A):=by
 simp only [normSq] at ⊢
 have I(i j:Fin N):=(measured_entry A G s H i j).1
 refine ⟨integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>I i j)),?_⟩
 rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>I i j))]
 simp_rw [integral_finsetSum _ (fun j _=>I _ j),(measured_entry A G s H _ _).2,←mul_sum]
 simp only [sum_add_distrib,sum_sub_distrib,sum_ll,sum_rr,sum_lr,sum_rl,normSq]
 ring
#print axioms packet_cov
#print axioms measured_matrix
end AdS5CFT4.Protected.BPSProductGradient
