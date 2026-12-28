import AdS5CFT4.Protected.SO6ColorTracePairs
/-! All three cyclically distinct four-generator trace overlaps,
using the actual SU(N) color completeness rather than a large
permutation/rank enumeration. The trilinear contractions remove
the exact singlet-projector subtraction at each glued trace. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset
open AdS5CFT4.Perturbative.QuarticAdjoint
open scoped Classical
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def fourRev(B:TraceBasis N ι):ℂ:=
 ∑b:ι,∑c:ι,∑d:ι,∑a:ι,((eGen B b*eGen B c*eGen B d)*eGen B a).trace*
    (eGen B a*(eGen B d*eGen B c*eGen B b)).trace
def fourSame(B:TraceBasis N ι):ℂ:=
 ∑b:ι,∑c:ι,∑d:ι,∑a:ι,((eGen B b*eGen B c*eGen B d)*eGen B a).trace*
    (eGen B a*(eGen B b*eGen B c*eGen B d)).trace
def fourCross(B:TraceBasis N ι):ℂ:=
 ∑b:ι,∑c:ι,∑d:ι,∑a:ι,((eGen B b*eGen B c*eGen B d)*eGen B a).trace*
    (eGen B a*(eGen B c*eGen B d*eGen B b)).trace

lemma triRev_read(B:TraceBasis N ι):
 (∑b:ι,∑c:ι,∑d:ι,(eGen B b*eGen B c*eGen B d).trace*(eGen B d*eGen B c*eGen B b).trace)=triRev B:=by
 unfold triRev
 simp_rw [Matrix.mul_assoc]
lemma triSame_read(B:TraceBasis N ι):
 (∑b:ι,∑c:ι,∑d:ι,(eGen B b*eGen B c*eGen B d).trace*(eGen B b*eGen B c*eGen B d).trace)=triSame B:=by
 unfold triSame
 simp_rw [Matrix.trace_mul_comm (eGen B _) (eGen B _*eGen B _)]
lemma triCross_read(B:TraceBasis N ι):
 (∑b:ι,∑c:ι,∑d:ι,(eGen B b*eGen B c*eGen B d).trace*(eGen B c*eGen B d*eGen B b).trace)=triSame B:=by
 have E(b c d:ι):(eGen B c*eGen B d*eGen B b).trace=(eGen B b*eGen B c*eGen B d).trace:=by
    rw [Matrix.trace_mul_comm];simp [Matrix.mul_assoc]
 simp_rw [E,triSame_read]

lemma six_rev(B:TraceBasis N ι)(hN:0<N):
 (∑b:ι,∑c:ι,∑d:ι,((eGen B b*eGen B c*eGen B d)*(eGen B d*eGen B c*eGen B b)).trace)=
 colDim N^3/(N:ℂ)^2:=by
 have E(b c d:ι):((eGen B b*eGen B c*eGen B d)*(eGen B d*eGen B c*eGen B b)).trace=
   ((eGen B b*eGen B c)*eGen B d*eGen B d*(eGen B c*eGen B b)).trace:=by simp [Matrix.mul_assoc]
 simp_rw [E,square_inside B hN]
 simp_rw [←Finset.mul_sum]
 have F(b c:ι):((eGen B b*eGen B c)*(eGen B c*eGen B b)).trace=
   (eGen B b*eGen B b*eGen B c*eGen B c).trace:=by
   rw [←Matrix.mul_assoc,Matrix.trace_mul_comm ((eGen B b*eGen B c)*eGen B c) (eGen B b)]
   simp [Matrix.mul_assoc]
 simp_rw [F,trace_four_parallel B hN]
 ring

lemma six_same(B:TraceBasis N ι)(hN:0<N):
 (∑b:ι,∑c:ι,∑d:ι,((eGen B b*eGen B c*eGen B d)*(eGen B b*eGen B c*eGen B d)).trace)=
 colDim N+colDim N/(N:ℂ)^2:=by
 have E(b c d:ι):((eGen B b*eGen B c*eGen B d)*(eGen B b*eGen B c*eGen B d)).trace=
   (eGen B b*(eGen B c*eGen B d)*eGen B b*(eGen B c*eGen B d)).trace:=by simp [Matrix.mul_assoc]
 simp_rw [E]
 rw [sum_comm]
 have F(c:ι):(∑b:ι,∑d:ι,(eGen B b*(eGen B c*eGen B d)*eGen B b*(eGen B c*eGen B d)).trace)=
   ∑d:ι,((eGen B c*eGen B d).trace^2-((eGen B c*eGen B d)*(eGen B c*eGen B d)).trace/(N:ℂ)):=by
   rw [sum_comm];simp_rw [sandwich_trace B hN,pow_two]
 simp_rw [F]
 have R(c d:ι):((eGen B c*eGen B d)*(eGen B c*eGen B d)).trace=
  (eGen B c*eGen B d*eGen B c*eGen B d).trace:=by simp [Matrix.mul_assoc]
 simp_rw [R,Finset.sum_sub_distrib,←Finset.sum_div,trace_pair_square B hN,trace_four_alternate B hN]
 ring

lemma six_cross(B:TraceBasis N ι)(hN:0<N):
 (∑b:ι,∑c:ι,∑d:ι,((eGen B b*eGen B c*eGen B d)*(eGen B c*eGen B d*eGen B b)).trace)=
 -colDim N^2/(N:ℂ)^2:=by
 have E(b c d:ι):((eGen B b*eGen B c*eGen B d)*(eGen B c*eGen B d*eGen B b)).trace=
   ((1:MatN N)*eGen B b*eGen B b*(eGen B c*eGen B d*eGen B c*eGen B d)).trace:=by
    rw [←Matrix.mul_assoc,Matrix.trace_mul_comm ((eGen B b*eGen B c*eGen B d)*(eGen B c*eGen B d)) (eGen B b)]
    simp [Matrix.mul_assoc]
 simp_rw [E]
 rw [sum_comm]
 have F(c:ι):(∑b:ι,∑d:ι,((1:MatN N)*eGen B b*eGen B b*(eGen B c*eGen B d*eGen B c*eGen B d)).trace)=
   ∑d:ι,colDim N/(N:ℂ)*(eGen B c*eGen B d*eGen B c*eGen B d).trace:=by
   rw [sum_comm]
   simp_rw [square_inside B hN,Matrix.one_mul]
 simp_rw [F,←Finset.mul_sum,trace_four_alternate B hN]
 ring

theorem four_rev_value(B:TraceBasis N ι)(hN:0<N):
 fourRev B=colDim N*(colDim N^2-colDim N+1)/(N:ℂ)^2:=by
 unfold fourRev
 simp_rw [eGen_trace_dual hN B,Finset.sum_sub_distrib,←Finset.sum_div,six_rev B hN,triRev_read,tri_reverse_value B hN]
 ring
theorem four_same_value(B:TraceBasis N ι)(hN:0<N):
 fourSame B=colDim N+3*colDim N/(N:ℂ)^2:=by
 unfold fourSame
 simp_rw [eGen_trace_dual hN B,Finset.sum_sub_distrib,←Finset.sum_div,six_same B hN,triSame_read,tri_same_value B hN]
 ring
theorem four_cross_value(B:TraceBasis N ι)(hN:0<N):
 fourCross B=colDim N*(2-colDim N)/(N:ℂ)^2:=by
 unfold fourCross
 simp_rw [eGen_trace_dual hN B,Finset.sum_sub_distrib,←Finset.sum_div,six_cross B hN,triCross_read,tri_same_value B hN]
 ring

#print axioms four_rev_value
#print axioms four_same_value
#print axioms four_cross_value
end AdS5CFT4.Protected.RectangularGram
