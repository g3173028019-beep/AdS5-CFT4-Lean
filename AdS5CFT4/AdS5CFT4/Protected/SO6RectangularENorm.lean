import AdS5CFT4.Protected.SO6RectangularMeasuredGram
/-! The second independent quartic norm from its genuine
equal and distinct label derivative entries. This closes the
2×2 Gram without assuming the trace structures are orthogonal. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Finset MvPolynomial
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open scoped Classical
variable {σ ι:Type*}[Fintype σ][Fintype ι][DecidableEq σ][DecidableEq ι]

lemma E_row_norm(i j:σ):
 Gaussian.inner (T i j:P σ ι) (D i j E4)=
 4*(((Fintype.card ι:ℂ)+1)*(Fintype.card ι:ℂ)*(1+(if i=j then 1 else 0))+
   (if i=j then 2*(Fintype.card ι:ℂ) else 0)):=by
 rw [D_E]
 have C4':(4:P σ ι)=MvPolynomial.C (4:ℂ):=(map_ofNat (MvPolynomial.C:ℂ→+*P σ ι) 4).symm
 rw [C4',inner_scalarR,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right]
 rw [show ((Fintype.card ι:P σ ι)+1)=MvPolynomial.C ((Fintype.card ι:ℂ)+1) by simp [map_add,map_natCast]]
 rw [inner_scalarR,gram_T]
 by_cases H:i=j
 · subst j;simp only [ite_true,gram_TK];ring
 · simp [H,Gaussian.inner_coeff]

theorem E_norm:Gaussian.inner (E4:P σ ι) E4=
 4*(Fintype.card σ:ℂ)*(Fintype.card ι:ℂ)*
  ((Fintype.card σ:ℂ)*(Fintype.card ι:ℂ)+(Fintype.card σ:ℂ)+(Fintype.card ι:ℂ)+3):=by
 nth_rw 1 [E4]
 simp only [inner_sum_left,adj,E_row_norm]
 have Row(i:σ):
   (∑j:σ,4*(((Fintype.card ι:ℂ)+1)*(Fintype.card ι:ℂ)*(1+(if i=j then 1 else 0))+
     (if i=j then 2*(Fintype.card ι:ℂ) else 0)))=
    4*(((Fintype.card ι:ℂ)+1)*(Fintype.card ι:ℂ)*((Fintype.card σ:ℂ)+1)+2*(Fintype.card ι:ℂ)):=by
   rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
   simp [Finset.sum_add_distrib,sum_const,nsmul_eq_mul]
 simp_rw [Row]
 simp [sum_const,nsmul_eq_mul]
 ring

#print axioms E_row_norm
#print axioms E_norm
end AdS5CFT4.Protected.RectangularGram
