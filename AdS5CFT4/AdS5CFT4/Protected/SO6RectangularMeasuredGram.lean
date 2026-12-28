import AdS5CFT4.Protected.SO6RectangularGramDerivatives
import AdS5CFT4.Protected.NormalLinearIsometry
/-! Actual finite Gaussian covariance, including the mixed
row/column trace contraction. Derive the full double-trace
2×2 Gram by measured creation adjoints, not planar Wick counting. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open MvPolynomial Finset
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate
variable {σ ι:Type*}[Fintype σ][Fintype ι][DecidableEq σ][DecidableEq ι]

lemma adj(i j:σ)(p q:P σ ι):
 Gaussian.inner (T i j*p) q=Gaussian.inner p (D i j q):=by
 unfold T D
 simp only [Finset.sum_mul,inner_sum_left,inner_sum_right,mul_assoc,x,actual_adjoint]

lemma D_T(i j:σ):
 D i j (T i j:P σ ι)=if i=j then 2*(Fintype.card ι:P σ ι) else (Fintype.card ι:P σ ι):=by
 unfold D
 simp_rw [diff_T]
 by_cases H:i=j
 · subst j;simp [dx,sum_const,nsmul_eq_mul,two_mul]
 · simp [H,dx,Ne.symm H]

lemma D_K(i j:σ):
 D i j (K:P σ ι)=if i=j then 2*(Fintype.card ι:P σ ι) else 0:=by
 unfold D
 simp_rw [diff_K]
 have C2:(2:P σ ι)=MvPolynomial.C (2:ℂ):=(map_ofNat (MvPolynomial.C:ℂ→+*P σ ι) 2).symm
 simp only [C2,pderiv_C_mul,dx,eq_self,and_true]
 by_cases H:i=j
 · subst j;simp [sum_const,nsmul_eq_mul,C2,map_natCast];ring
 · simp [H,Ne.symm H]

lemma one_one:Gaussian.inner (1:P σ ι) 1=1:=by
 simp [Gaussian.inner_coeff,coeff_one,Gaussian.multiplicity]
lemma unit_constant(a:ℂ):Gaussian.inner (1:P σ ι) (MvPolynomial.C a)=a:=by
 rw [←mul_one (MvPolynomial.C a),inner_scalarR,one_one,mul_one]

lemma gram_T(i j:σ):
 Gaussian.inner (T i j:P σ ι) (T i j)=
 ((Fintype.card ι):ℂ)*(1+(if i=j then 1 else 0)):=by
 nth_rw 1 [←mul_one (T i j:P σ ι)]
 rw [adj,D_T]
 by_cases H:i=j
 · subst j
   rw [if_pos rfl]
   rw [show (2*(Fintype.card ι:P σ ι))=MvPolynomial.C (2*(Fintype.card ι:ℂ)) by simp [map_mul,map_ofNat,map_natCast]]
   rw [unit_constant]
   simp only [ite_true]
   ring
 · simp only [if_neg H,add_zero,mul_one]
   rw [←map_natCast (MvPolynomial.C:ℂ→+*P σ ι),unit_constant]

lemma gram_TK(i j:σ):
 Gaussian.inner (T i j:P σ ι) K=if i=j then 2*(Fintype.card ι:ℂ) else 0:=by
 nth_rw 1 [←mul_one (T i j:P σ ι)]
 rw [adj,D_K]
 by_cases H:i=j
 · subst j
   rw [if_pos rfl]
   rw [show (2*(Fintype.card ι:P σ ι))=MvPolynomial.C (2*(Fintype.card ι:ℂ)) by simp [map_mul,map_ofNat,map_natCast]]
   rw [unit_constant,if_pos rfl]
 · simp [H,Gaussian.inner_coeff]

lemma gram_K:Gaussian.inner (K:P σ ι) K=2*(Fintype.card σ:ℂ)*(Fintype.card ι:ℂ):=by
 nth_rw 1 [K]
 simp only [inner_sum_left,gram_TK,ite_true,sum_const,Finset.card_univ,nsmul_eq_mul]
 ring

lemma adj_K(p q:P σ ι):
 Gaussian.inner (K*p) q=∑i:σ,Gaussian.inner p (D i i q):=by
 unfold K
 simp only [sum_mul,inner_sum_left,adj]

lemma total_D_C:
 (∑i:σ,D i i (C4:P σ ι))=4*((Fintype.card σ:P σ ι)*(Fintype.card ι:P σ ι)+2)*K:=by
 simp only [D_C,ite_true,mul_add,Finset.sum_add_distrib,sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum]
 unfold K
 ring
lemma total_D_E:
 (∑i:σ,D i i (E4:P σ ι))=4*((Fintype.card ι:P σ ι)+1+(Fintype.card σ:P σ ι))*K:=by
 simp only [D_E,ite_true,mul_add,Finset.sum_add_distrib,sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum]
 unfold K
 ring

theorem C_norm:
 Gaussian.inner (C4:P σ ι) C4=
 8*(Fintype.card σ:ℂ)*(Fintype.card ι:ℂ)*((Fintype.card σ:ℂ)*(Fintype.card ι:ℂ)+2):=by
 nth_rw 1 [C4]
 rw [adj_K,←inner_sum_right,total_D_C]
 rw [show 4*((Fintype.card σ:P σ ι)*(Fintype.card ι:P σ ι)+2)=
   MvPolynomial.C (4*((Fintype.card σ:ℂ)*(Fintype.card ι:ℂ)+2)) by simp [map_mul,map_add,map_ofNat,map_natCast]]
 rw [inner_scalarR,gram_K]
 ring

theorem CE_gram:
 Gaussian.inner (C4:P σ ι) E4=
 8*(Fintype.card σ:ℂ)*(Fintype.card ι:ℂ)*((Fintype.card σ:ℂ)+(Fintype.card ι:ℂ)+1):=by
 nth_rw 1 [C4]
 rw [adj_K,←inner_sum_right,total_D_E]
 rw [show 4*((Fintype.card ι:P σ ι)+1+(Fintype.card σ:P σ ι))=
   MvPolynomial.C (4*((Fintype.card ι:ℂ)+1+(Fintype.card σ:ℂ))) by simp [map_mul,map_add,map_ofNat,map_natCast]]
 rw [inner_scalarR,gram_K]
 ring

#print axioms C_norm
#print axioms CE_gram
end AdS5CFT4.Protected.RectangularGram
