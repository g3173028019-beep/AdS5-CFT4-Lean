import AdS5CFT4.Protected.SO6SingletCutCompleteness
/-! The original antisymmetric-derivative commutator vertex on
single-trace length four, written as actual pairs of surviving arcs.
Every flavor and color contraction is summed, without a planar limit. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open AdS5CFT4.Perturbative.SO6 (unit)
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

lemma mark_forward(a b s t:F)(C V W:PM ι):
 (∑i:ι,∑j:ι,∑k:ι,C j i*(mark a s i k*V*mark b t k j*W).trace)=
 if a=s∧b=t then (C*V).trace*W.trace else 0:=by
 by_cases A:a=s <;> by_cases B:b=t <;> simp [mark,A,B,triple_unit_forward]

lemma mark_backward(a b s t:F)(C V W:PM ι):
 (∑i:ι,∑j:ι,∑k:ι,C j i*(mark b s k j*V*mark a t i k*W).trace)=
 if b=s∧a=t then V.trace*(C*W).trace else 0:=by
 by_cases A:b=s <;> by_cases B:a=t <;> simp [mark,A,B,triple_unit_backward]

def commCut(s t:F)(V W:PM ι):P ι:=
 2*((bracket (field s) (field t)*V).trace*W.trace-
    V.trace*(bracket (field s) (field t)*W).trace)

def commSeam(a b s t:F)(i j k:ι)(V W:PM ι):P ι:=
 (bracket (field a) (field b):PM ι) j i*
  (twoMarks a b s t i k k j V W-twoMarks b a s t i k k j V W)

lemma raw_seam_sum(a b s t:F)(V W:PM ι):
 (∑i:ι,∑j:ι,∑k:ι,commSeam a b s t i j k V W)=
 (if a=s∧b=t then (bracket (field a) (field b)*V).trace*W.trace else 0)+
 (if b=s∧a=t then V.trace*(bracket (field a) (field b)*W).trace else 0)-
 (if b=s∧a=t then (bracket (field a) (field b)*V).trace*W.trace else 0)-
 (if a=s∧b=t then V.trace*(bracket (field a) (field b)*W).trace else 0):=by
 unfold commSeam twoMarks
 simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
 rw [mark_forward,mark_backward]
 -- Remaining two terms have reversed derivative flavours.
 rw [mark_forward,mark_backward]
 ring

lemma comm_seam_sum(s t:F)(V W:PM ι):
 (∑a:F,∑b:F,∑i:ι,∑j:ι,∑k:ι,commSeam a b s t i j k V W)=commCut s t V W:=by
 simp_rw [raw_seam_sum]
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,ite_and,Finset.sum_ite_eq,
   Finset.sum_ite_eq',Finset.mem_univ,ite_true]
 -- avoid distributing the remaining unconditional sum by hand.
 simp [commCut,bracket,sub_mul,Matrix.trace_sub]
 ring

lemma trace_color_contract(a b:F)(f:P ι):
 (bracket (field a) (field b)*dComm a b f).trace=
 ∑i:ι,∑j:ι,∑k:ι,(bracket (field a) (field b):PM ι) j i*
  (pcolor a i k (pcolor b k j f)-pcolor b i k (pcolor a k j f)):=by
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,dComm,antisymDerivative,Finset.mul_sum]
 rw [Finset.sum_comm]

theorem actual_comm_trace4(s t u v:F):
 commVertex (tr [s,t,u,v]:P ι)=
 -(commCut s t 1 (field u*field v)+
 commCut s u (field t) (field v)+commCut v s 1 (field t*field u)+
 commCut t u 1 (field v*field s)+commCut t v (field u) (field s)+
 commCut u v 1 (field s*field t)):=by
 unfold commVertex
 simp_rw [trace_color_contract,second_trace_four]
 have E(a b:F)(i j k:ι):
  (bracket (field a) (field b):PM ι) j i*
   ((twoMarks a b s t i k k j 1 (field u*field v)+
   twoMarks a b s u i k k j (field t) (field v)+
   twoMarks a b v s i k k j 1 (field t*field u)+
   twoMarks a b t u i k k j 1 (field v*field s)+
   twoMarks a b t v i k k j (field u) (field s)+
   twoMarks a b u v i k k j 1 (field s*field t))-
   (twoMarks b a s t i k k j 1 (field u*field v)+
   twoMarks b a s u i k k j (field t) (field v)+
   twoMarks b a v s i k k j 1 (field t*field u)+
   twoMarks b a t u i k k j 1 (field v*field s)+
   twoMarks b a t v i k k j (field u) (field s)+
   twoMarks b a u v i k k j 1 (field s*field t)))=
   commSeam a b s t i j k 1 (field u*field v)+
   commSeam a b s u i j k (field t) (field v)+
   commSeam a b v s i j k 1 (field t*field u)+
   commSeam a b t u i j k 1 (field v*field s)+
   commSeam a b t v i j k (field u) (field s)+
   commSeam a b u v i j k 1 (field s*field t):=by unfold commSeam;ring
 simp_rw [E,Finset.sum_add_distrib,comm_seam_sum]

#print axioms comm_seam_sum
#print axioms actual_comm_trace4
end AdS5CFT4.Protected.SixSinglet
