import AdS5CFT4.Protected.GlobalExcitedAngular
import AdS5CFT4.Protected.PlanarSPOFock
/-! Actual finite-mode bosonic Bargmann occupation states for the
first excited two-particle singlet, using six mode variables
(ground, n=1 radial, four l=1 vectors). All Gaussian Gram and pair
annihilator identities use the literal creation/derivative maps. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.Excited
open Real Complex MvPolynomial Finset
open AdS5CFT4.Protected.SingleParticle.PlanarMonic (oscillator_inner_monomial)
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate
abbrev I6:=Fin 6
abbrev P6:=MvPolynomial I6 ℂ

def vecSlot(i:Fin 4):I6:=i.succ.succ
def AState:P6:=X 0*X 1
def rawB:P6:=∑i:Fin 4,X (vecSlot i)^2
def BState:P6:=C (((sqrt 8)⁻¹:ℝ):ℂ)*rawB
def groundPair:P6:=C (((sqrt 2)⁻¹:ℝ):ℂ)*X (0:I6)^2

def occA:I6→₀ℕ:=Finsupp.single 0 1+Finsupp.single 1 1
lemma pair_monomial:AState=monomial occA (1:ℂ):=by
 unfold AState occA X
 rw [monomial_mul,one_mul]
lemma square_monomial(i:I6):(X i:P6)^2=monomial (Finsupp.single i 2) (1:ℂ):=by
 unfold X
 rw [pow_two,monomial_mul,one_mul,←Finsupp.single_add]

lemma square_mult(i:I6):Gaussian.multiplicity (Finsupp.single i 2)=2:=by
 unfold Gaussian.multiplicity
 rw [prod_eq_single i]
 · simp
 · intro j _ hj;simp [Finsupp.single_apply,hj]
 · simp

lemma pair_mult:Gaussian.multiplicity occA=1:=by
 norm_num [Gaussian.multiplicity,occA,Fin.prod_univ_succ,Finsupp.single_apply]

lemma square_inner(i j:I6):
 Gaussian.inner ((X i:P6)^2) ((X j:P6)^2)=if i=j then 2 else 0:=by
 rw [square_monomial,square_monomial,oscillator_inner_monomial _ _ _ _ one_ne_zero,square_mult]
 have E:(Finsupp.single i (2:ℕ)=Finsupp.single j 2)↔i=j:=by
   constructor
   · intro H;by_contra n
     have J:=congrArg (fun d:I6→₀ℕ=>d i) H
     simp [Finsupp.single_apply,n] at J
   · rintro rfl;rfl
 simp [E]

lemma A_square_orth(i:I6):Gaussian.inner AState ((X i:P6)^2)=0:=by
 rw [pair_monomial,square_monomial,oscillator_inner_monomial _ _ _ _ one_ne_zero,if_neg]
 intro H
 have J:=congrArg (fun d:I6→₀ℕ=>d 0) H
 simp only [occA,Finsupp.add_apply,Finsupp.single_apply,if_pos rfl] at J
 by_cases h:(i:I6)=0
 · simp [h] at J
 · simp [h,Ne.symm h] at J

theorem actual_pair_Gram:
 Gaussian.inner AState AState=1 ∧ Gaussian.inner BState BState=1 ∧ Gaussian.inner AState BState=0:=by
 have A:Gaussian.inner AState AState=1:=by
   rw [pair_monomial,oscillator_inner_monomial _ _ _ _ one_ne_zero,pair_mult]
   simp
 have B:Gaussian.inner rawB rawB=8:=by
   unfold rawB
   rw [inner_sum_left]
   simp_rw [inner_sum_right,square_inner]
   norm_num [vecSlot,Fin.succ_inj,Fin.sum_univ_succ]
 have C0:Gaussian.inner AState rawB=0:=by
   unfold rawB
   rw [inner_sum_right]
   simp [A_square_orth]
 have B0:Gaussian.inner BState BState=1:=by
   unfold BState
   rw [inner_scalarL,inner_scalarR,B,Complex.conj_ofReal]
   norm_cast
   field_simp [show sqrt (8:ℝ)≠0 by positivity]
   rw [sq_sqrt (by norm_num : (0:ℝ)≤8)]
 have AB:Gaussian.inner AState BState=0:=by
   unfold BState;rw [inner_scalarR,C0,mul_zero]
 exact ⟨A,B0,AB⟩

def lower(v:I6→ℝ)(F:P6):P6:=∑i:I6,C (v i:ℂ)*pderiv i F
def upper(v:I6→ℝ)(F:P6):P6:=(∑i:I6,C (v i:ℂ)*X i)*F
def pairLower(v:I6→ℝ)(F:P6):P6:=lower v (lower v F)

lemma lower_X(v:I6→ℝ)(i:I6):lower v (X i)=C (v i:ℂ):=by
 unfold lower
 simp [pderiv_X,Pi.single_apply,eq_comm]

lemma lower_C(v:I6→ℝ)(c:ℂ):lower v (C c)=0:=by simp [lower]
lemma lower_add(v:I6→ℝ)(F G:P6):lower v (F+G)=lower v F+lower v G:=by simp [lower,mul_add, sum_add_distrib]
lemma lower_const(v:I6→ℝ)(u:ℂ)(F:P6):lower v (C u*F)=C u*lower v F:=by
 simp [lower,pderiv_C_mul,mul_left_comm,mul_sum]
lemma lower_sum{α:Type*}(v:I6→ℝ)(s:Finset α)(F:α→P6):
 lower v (∑i∈s,F i)=∑i∈s,lower v (F i):=by
 induction s using Finset.induction with
 | empty=>simp [lower]
 | insert i s h ih=>simp [h,lower_add,ih]
lemma lower_product(v:I6→ℝ)(F G:P6):lower v (F*G)=lower v F*G+F*lower v G:=by
 unfold lower
 simp_rw [pderiv_mul]
 have E(i:I6):C (v i:ℂ)*(pderiv i F*G+F*pderiv i G)=
    (C (v i:ℂ)*pderiv i F)*G+F*(C (v i:ℂ)*pderiv i G):=by ring
 simp_rw [E,sum_add_distrib,←sum_mul,←mul_sum]

lemma lower_right(v:I6→ℝ)(u:ℂ)(F:P6):lower v (F*C u)=C u*lower v F:=by
 rw [mul_comm F (C u),lower_const]

lemma actual_upper_adjoint(v:I6→ℝ)(F G:P6):
 Gaussian.inner (upper v F) G=Gaussian.inner F (lower v G):=by
 unfold upper lower
 rw [sum_mul,inner_sum_left,inner_sum_right]
 simp_rw [mul_assoc,inner_scalarL,actual_adjoint,inner_scalarR,Complex.conj_ofReal]

lemma lower_square(v:I6→ℝ)(j:I6):pairLower v ((X j:P6)^2)=C (2*(v j:ℂ)^2):=by
 simp only [pairLower,pow_two,lower_product,lower_X,lower_add,lower_const,lower_right,lower_C,zero_mul,mul_zero,zero_add,add_zero]
 simp only [←map_mul,←map_add]
 congr 1
 ring

theorem actual_pair_annihilators(v:I6→ℝ):
 pairLower v AState=C (2*(v 0:ℂ)*v 1) ∧
 pairLower v BState=C (2*((sqrt 8)⁻¹:ℝ)*(∑i:Fin 4,(v (vecSlot i):ℂ)^2)) ∧
 pairLower v groundPair=C (2*((sqrt 2)⁻¹:ℝ)*(v 0:ℂ)^2):=by
 constructor
 · simp only [pairLower,AState,lower_product,lower_X,lower_add,lower_const,lower_right,lower_C,zero_mul,mul_zero,zero_add,add_zero]
   simp only [←map_mul,←map_add]
   congr 1 <;>ring

 constructor
 · unfold pairLower BState rawB
   rw [lower_const,lower_const,lower_sum,lower_sum]
   change C _*(∑i:Fin 4,pairLower v (X (vecSlot i)^2))=_
   simp_rw [lower_square,←map_sum,←mul_sum,←map_mul]
   congr 1 <;>ring
 · unfold groundPair pairLower
   rw [lower_const,lower_const]
   change C _*pairLower v ((X 0:P6)^2)=_
   rw [lower_square,←map_mul]
   congr 1 <;>ring

theorem actual_number_preserving_matrix(v:I6→ℝ)(F G:P6):
 Gaussian.inner F (upper v (upper v (pairLower v G)))=Gaussian.inner (pairLower v F) (pairLower v G):=by
 unfold pairLower
 rw [←inner_conj,actual_upper_adjoint,actual_upper_adjoint,inner_conj]

#print axioms actual_pair_Gram
#print axioms actual_pair_annihilators
#print axioms actual_number_preserving_matrix
end AdS5CFT4.Protected.GlobalQuartic.Excited
