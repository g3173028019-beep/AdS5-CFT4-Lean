import AdS5CFT4.Protected.SO6SingletMixedCompleteness
/-! Second normal-ordered scalar vertex on an arbitrary four-letter
single trace: same-flavour Hessian arcs with the original finite-color
commutator insertions. Exact factor 2 from the two ordered derivatives
cancels the original half in the physical vertex. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open AdS5CFT4.Perturbative.SO6 (unit)
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def mixedCut(s t:F)(V W:PM ι):P ι:=
 if s=t then -∑q:F,mixSew (field q) V W else 0

lemma mixed_normal_cut(q b s t:F)(V W:PM ι):
 (∑a:ι,∑c:ι,∑i:ι,∑j:ι,∑k:ι,∑l:ι,
   dA q (unit a c) i j*dA q (unit c a) k l*twoMarks b b s t l k j i V W)=
 if b=s∧b=t then 2*mixSew (field q) V W else 0:=by
 simp_rw [marked_double_insert]
 by_cases H:b=s∧b=t
 · rcases H with ⟨rfl,rfl⟩
   simp only [and_self,ite_true,Finset.sum_add_distrib,dA,lift_unit,mixed_unit_sew,mixSew_symm (field q) W V]
   ring
 · simp [H]

def mixedSeam(q b s t:F)(a c i j k l:ι)(V W:PM ι):P ι:=
 dA q (unit a c) i j*dA q (unit c a) k l*twoMarks b b s t l k j i V W

lemma all_mixed_normal_cut(s t:F)(V W:PM ι):
 (∑q:F,∑b:F,∑a:ι,∑c:ι,∑i:ι,∑j:ι,∑k:ι,∑l:ι,mixedSeam q b s t a c i j k l V W)=
 -2*mixedCut s t V W:=by
 unfold mixedSeam
 simp_rw [mixed_normal_cut]
 by_cases H:s=t
 · subst t
   simp [mixedCut,←Finset.mul_sum]
 · have E(b:F):¬(b=s∧b=t):=fun P=>H (P.1.symm.trans P.2)
   simp [mixedCut,H,E]

theorem actual_mixed_trace4(s t u v:F):
 scalarLengthTwoOperator (tr [s,t,u,v]:P ι)=
 mixedCut s t 1 (field u*field v)+
 mixedCut s u (field t) (field v)+mixedCut v s 1 (field t*field u)+
 mixedCut t u 1 (field v*field s)+mixedCut t v (field u) (field s)+
 mixedCut u v 1 (field s*field t):=by
 unfold scalarLengthTwoOperator mixedNormal
 have D(b:F)(i j k l:ι):pderiv (b,k,l) (pderiv (b,i,j) (tr [s,t,u,v]))=
  twoMarks b b s t l k j i 1 (field u*field v)+
  twoMarks b b s u l k j i (field t) (field v)+
  twoMarks b b v s l k j i 1 (field t*field u)+
  twoMarks b b t u l k j i 1 (field v*field s)+
  twoMarks b b t v l k j i (field u) (field s)+
  twoMarks b b u v l k j i 1 (field s*field t):=
   second_trace_four b b s t u v l k j i
 simp_rw [D]
 have E(q b:F)(a c i j k l:ι):
  dA q (unit a c) i j*dA q (unit c a) k l*
   (twoMarks b b s t l k j i 1 (field u*field v)+
    twoMarks b b s u l k j i (field t) (field v)+
    twoMarks b b v s l k j i 1 (field t*field u)+
    twoMarks b b t u l k j i 1 (field v*field s)+
    twoMarks b b t v l k j i (field u) (field s)+
    twoMarks b b u v l k j i 1 (field s*field t))=
    mixedSeam q b s t a c i j k l 1 (field u*field v)+
    mixedSeam q b s u a c i j k l (field t) (field v)+
    mixedSeam q b v s a c i j k l 1 (field t*field u)+
    mixedSeam q b t u a c i j k l 1 (field v*field s)+
    mixedSeam q b t v a c i j k l (field u) (field s)+
    mixedSeam q b u v a c i j k l 1 (field s*field t):=by
   unfold mixedSeam;ring
 simp_rw [E,Finset.sum_add_distrib,all_mixed_normal_cut]
 have H:(MvPolynomial.C (1/2:ℂ):P ι)*2=1:=by
  rw [←map_ofNat (MvPolynomial.C:ℂ→+*P ι) 2,←map_mul];norm_num
 linear_combination ((mixedCut s t 1 (field u*field v)+
   mixedCut s u (field t) (field v)+mixedCut v s 1 (field t*field u)+
   mixedCut t u 1 (field v*field s)+mixedCut t v (field u) (field s)+
   mixedCut u v 1 (field s*field t)))*H

#print axioms mixed_normal_cut
#print axioms actual_mixed_trace4
end AdS5CFT4.Protected.SixSinglet
