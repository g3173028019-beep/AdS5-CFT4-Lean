import AdS5CFT4.Protected.SO6ColorCompleteness
/-! Actual selected color trace contractions from the canonical
traceless-generator resolution. These are the color identities
needed by both single-trace quartic and mixed double traces. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset
open AdS5CFT4.Perturbative.QuarticAdjoint
open scoped Classical
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

lemma sum_gen_trace(B:TraceBasis N ι)(hN:0<N):
 (∑a:ι,(eGen B a*eGen B a).trace)=colDim N:=by
 simp only [eGen_pair,ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
 exact actual_basis_card hN B

lemma square_inside(B:TraceBasis N ι)(hN:0<N)(L R:MatN N):
 (∑a:ι,(L*eGen B a*eGen B a*R).trace)=colDim N/(N:ℂ)*(L*R).trace:=by
 simp_rw [Matrix.mul_assoc L (eGen B _) (eGen B _),←Matrix.trace_sum,←Matrix.sum_mul,←Matrix.mul_sum,eGen_square_sum hN B]
 simp [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]

lemma sandwich_trace(B:TraceBasis N ι)(hN:0<N)(X Y:MatN N):
 (∑a:ι,(eGen B a*X*eGen B a*Y).trace)=
 X.trace*Y.trace-(X*Y).trace/(N:ℂ):=by
 rw [←Matrix.trace_sum,←Matrix.sum_mul,eGen_sandwich hN B]
 simp [Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem trace_pair_square(B:TraceBasis N ι)(hN:0<N):
 (∑a:ι,∑b:ι,(eGen B a*eGen B b).trace^2)=colDim N:=by
 simp_rw [eGen_pair]
 simp [sum_const,card_univ]
 exact actual_basis_card hN B

theorem trace_four_parallel(B:TraceBasis N ι)(hN:0<N):
 (∑a:ι,∑b:ι,(eGen B a*eGen B a*eGen B b*eGen B b).trace)=colDim N^2/(N:ℂ):=by
 have H(a b:ι):(eGen B a*eGen B a*eGen B b*eGen B b).trace=
    ((eGen B a*eGen B a)*eGen B b*eGen B b*(1:MatN N)).trace:=by simp
 simp_rw [H,square_inside B hN,Matrix.mul_one,←Finset.mul_sum,sum_gen_trace B hN]
 ring

theorem trace_four_alternate(B:TraceBasis N ι)(hN:0<N):
 (∑a:ι,∑b:ι,(eGen B a*eGen B b*eGen B a*eGen B b).trace)= -colDim N/(N:ℂ):=by
 rw [sum_comm]
 simp_rw [sandwich_trace B hN,eGen_trace,eGen_pair,ite_true,zero_mul,zero_sub]
 simp [sum_const,card_univ,nsmul_eq_mul,actual_basis_card hN B]
 unfold colDim;ring

def triRev(B:TraceBasis N ι):ℂ:=
 ∑b:ι,∑c:ι,∑a:ι,((eGen B b*eGen B c)*eGen B a).trace*(eGen B a*(eGen B c*eGen B b)).trace
def triSame(B:TraceBasis N ι):ℂ:=
 ∑b:ι,∑c:ι,∑a:ι,((eGen B b*eGen B c)*eGen B a).trace*(eGen B a*(eGen B b*eGen B c)).trace

theorem tri_same_value(B:TraceBasis N ι)(hN:0<N):triSame B= -2*colDim N/(N:ℂ):=by
 unfold triSame
 simp_rw [eGen_trace_dual hN B]
 have E(b c:ι):((eGen B b*eGen B c)*(eGen B b*eGen B c)).trace=
   (eGen B b*eGen B c*eGen B b*eGen B c).trace:=by simp [Matrix.mul_assoc]
 simp_rw [E]
 simp_rw [←pow_two,Finset.sum_sub_distrib,←Finset.sum_div,trace_pair_square B hN,trace_four_alternate B hN]
 ring

theorem tri_reverse_value(B:TraceBasis N ι)(hN:0<N):triRev B=colDim N*(colDim N-1)/(N:ℂ):=by
 unfold triRev
 simp_rw [eGen_trace_dual hN B]
 have E(b c:ι):((eGen B b*eGen B c)*(eGen B c*eGen B b)).trace=
   (eGen B b*eGen B b*eGen B c*eGen B c).trace:=by
   rw [←Matrix.mul_assoc]
   rw [Matrix.trace_mul_comm ((eGen B b*eGen B c)*eGen B c) (eGen B b)]
   simp [Matrix.mul_assoc]
 have F(b c:ι):(eGen B b*eGen B c).trace*(eGen B c*eGen B b).trace=
   (eGen B b*eGen B c).trace^2:=by rw [Matrix.trace_mul_comm (eGen B c) (eGen B b),pow_two]
 simp_rw [E,F,Finset.sum_sub_distrib,←Finset.sum_div,trace_four_parallel B hN,trace_pair_square B hN]
 ring

#print axioms square_inside
#print axioms sandwich_trace
#print axioms trace_four_parallel
#print axioms trace_four_alternate
#print axioms tri_same_value
#print axioms tri_reverse_value
end AdS5CFT4.Protected.RectangularGram
