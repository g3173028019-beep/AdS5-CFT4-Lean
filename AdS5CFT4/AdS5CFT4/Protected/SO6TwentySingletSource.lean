import AdS5CFT4.Protected.SO6GramOriginalRead
/-! The actual O_2 × O_2 R-singlet normal-ordered tree source.
The charge-two operator is a symmetric tracefree six-flavor matrix;
its original finite-color Gaussian norm fixes the R projector scale. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open MvPolynomial Finset Matrix
open AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.WickReal.Frame
open scoped Classical ComplexConjugate
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def delta(s t:Fin 6):ℂ:=if s=t then 1 else 0
def twenty(s t:Fin 6):R ι:=T s t-C (delta s t/6)*K

lemma D_general(s t u v:Fin 6):
 D s t (T u v:R ι)=C ((Fintype.card ι:ℂ)*(delta s u*delta t v+delta s v*delta t u)):=by
 have F(a:ι)(r w:Fin 6):
   pderiv (t,a) (if s=r then x w a else (0:R ι))=
     (if s=r then if t=w then 1 else 0 else 0):=by
   by_cases H:s=r
   · rw [if_pos H,if_pos H,dx];simp only [eq_self,and_true]
   · rw [if_neg H,if_neg H,map_zero]
 unfold D
 simp only [diff_T,map_add,F,sum_const,card_univ,nsmul_eq_mul]
 unfold delta
 split_ifs <;>simp [map_add,map_mul,map_natCast] <;>ring

lemma gram_general(s t u v:Fin 6):
 Gaussian.inner (T s t:R ι) (T u v)=
 (Fintype.card ι:ℂ)*(delta s u*delta t v+delta s v*delta t u):=by
 nth_rw 1 [←mul_one (T s t:R ι)]
 rw [adj,D_general,unit_constant]

lemma twenty_delta_real(s t:Fin 6):conj (delta s t)=delta s t:=by unfold delta;split_ifs <;>simp
lemma gram_TK_delta(s t:Fin 6):Gaussian.inner (T s t:R ι) K=2*(Fintype.card ι:ℂ)*delta s t:=by
 rw [gram_TK];unfold delta;split_ifs <;>ring
lemma gram_KT_delta(s t:Fin 6):Gaussian.inner (K:R ι) (T s t)=2*(Fintype.card ι:ℂ)*delta s t:=by
 rw [←inner_conj,gram_TK_delta]
 simp only [map_mul,map_natCast,map_ofNat,twenty_delta_real]

theorem gram_twenty(s t u v:Fin 6):
 Gaussian.inner (twenty s t:R ι) (twenty u v)=
 2*(Fintype.card ι:ℂ)*((delta s u*delta t v+delta s v*delta t u)/2-delta s t*delta u v/6):=by
 unfold twenty
 simp only [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,inner_scalarL,inner_scalarR,gram_general,gram_TK_delta,gram_KT_delta,
   gram_K,map_div₀,twenty_delta_real,map_ofNat,Fintype.card_fin,Nat.cast_ofNat]
 ring

theorem tracefree_twenty:(∑s:Fin 6,twenty s s:R ι)=0:=by
 unfold twenty
 simp only [sum_sub_distrib,delta,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 change K-6*(C (1/6)*K)=0
 rw [(map_ofNat (MvPolynomial.C:ℂ→+*R ι) 6).symm,←mul_assoc,←map_mul,show (6:ℂ)*(1/6)=1 by norm_num,map_one,one_mul,sub_self]

/-- Bare, no internal contraction, quartic singlet R projection. -/
theorem actual_singlet_source:
 (∑s:Fin 6,∑t:Fin 6,twenty s t*twenty s t:R ι)=E4-C (1/6)*C4:=by
 have J(s t:Fin 6):twenty s t*twenty s t=(T s t:R ι)*T s t+
   (if s=t then -(2*C (1/6)*K*T s t)+(C (1/6))^2*K*K else 0):=by
   unfold twenty delta;split_ifs <;>simp <;>ring
 simp_rw [J,sum_add_distrib]
 rw [show (∑s:Fin 6,∑t:Fin 6, T s t*T s t:R ι)=E4 by rfl]
 simp only [Finset.sum_ite_eq,mem_univ,ite_true]
 simp_rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum]
 rw [show (∑s:Fin 6,T s s:R ι)=K by rfl]
 simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,C4]
 rw [(map_ofNat (MvPolynomial.C:ℂ→+*R ι) 2).symm,(map_natCast (MvPolynomial.C:ℂ→+*R ι) 6).symm]
 have H:-((C (2:ℂ):R ι)*C (1/6))+C (6:ℂ)*(C (1/6))^2= -C (1/6):=by
   rw [←map_mul,←map_pow,←map_mul,←map_neg,←map_add,←map_neg]
   congr 1
   norm_num
 linear_combination K*K*H

#print axioms gram_twenty
#print axioms tracefree_twenty
#print axioms actual_singlet_source
end AdS5CFT4.Protected.RectangularGram
