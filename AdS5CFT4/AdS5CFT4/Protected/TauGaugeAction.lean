import AdS5CFT4.Protected.TauFieldCovariance
import Mathlib.Analysis.Calculus.Deriv.Mul
/-! Literal four-dimensional gauge terms of the marginal source.
Use tr(T_a T_b)=δ_ab/2; a=θ/(2π), b=4π/gYM². The two source
derivatives are taken at fixed connection. Matter is canonically
normalized in the chosen free representative; full interacting
superconformal completion and nonrenormalization remain inputs. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau
open Finset Complex Real
open AdS5CFT4.Gauge AdS5CFT4.Gauge.FreeVector
open scoped BigOperators
def orderedF(v:Fslot→ℂ)(a b:Space):ℂ:=
 ∑i:Fslot,(if a=leftIndex i∧b=rightIndex i then v i else if b=leftIndex i∧a=rightIndex i then -v i else 0)
def inversionCount(a b c d:Space):ℕ:=
 (if b<a then 1 else 0)+(if c<a then 1 else 0)+(if d<a then 1 else 0)+
 (if c<b then 1 else 0)+(if d<b then 1 else 0)+(if d<c then 1 else 0)
def levi(a b c d:Space):ℂ:=
 if a=b∨a=c∨a=d∨b=c∨b=d∨c=d then 0 else (-1:ℂ)^inversionCount a b c d
def dualOrdered(v:Fslot→ℂ)(a b:Space):ℂ:=(∑c:Space,∑d:Space,levi a b c d*orderedF v c d)/2
theorem actual_dual(v:Fslot→ℂ)(a b:Space):
 dualOrdered v a b=orderedF (fun i=>(dualSign i:ℂ)*v (complement i)) a b:=by
 fin_cases a <;>fin_cases b <;>
 norm_num [dualOrdered,orderedF,levi,inversionCount,dualSign,complement,leftIndex,rightIndex,Fin.sum_univ_four,Fin.sum_univ_succ] <;>ring
lemma ordered_contraction(v w:Fslot→ℂ):
 (∑a:Space,∑b:Space,orderedF v a b*orderedF w a b)/2=∑i:Fslot,v i*w i:=by
 norm_num [orderedF,leftIndex,rightIndex,Fin.sum_univ_four,Fin.sum_univ_succ] <;>ring
def traceEven{d:ℕ}(f:Fin d→Fslot→ℂ):ℂ:=
 (∑c:Fin d,∑a:Space,∑b:Space,orderedF (f c) a b*orderedF (f c) a b)/2
def traceOdd{d:ℕ}(f:Fin d→Fslot→ℂ):ℂ:=
 (∑c:Fin d,∑a:Space,∑b:Space,orderedF (f c) a b*dualOrdered (f c) a b)/2
theorem actual_trace_even{d:ℕ}(f:Fin d→Fslot→ℂ):
 traceEven f=∑c:Fin d,∑i:Fslot,f c i^2:=by
 unfold traceEven
 rw [sum_div]
 simp_rw [ordered_contraction,pow_two]
theorem actual_trace_odd{d:ℕ}(f:Fin d→Fslot→ℂ):
 traceOdd f=∑c:Fin d,∑i:Fslot,(dualSign i:ℂ)*f c i*f c (complement i):=by
 unfold traceOdd
 rw [sum_div]
 simp_rw [actual_dual,ordered_contraction]
 apply sum_congr rfl;intro c hc
 apply sum_congr rfl;intro i hi;ring
def gaugeLag{d:ℕ}(a b:ℝ)(f:Fin d→Fslot→ℂ):ℂ:=
 ((b:ℂ)*traceEven f-Complex.I*(a:ℂ)*traceOdd f)/(8*(π:ℂ))
def gaugeLagG{d:ℕ}(g2 θ:ℝ)(f:Fin d→Fslot→ℂ):ℂ:=
 traceEven f/(2*(g2:ℂ))-Complex.I*(θ:ℂ)*traceOdd f/(16*(π:ℂ)^2)
theorem actual_coupling_source{d:ℕ}(a b:ℝ)(hb:b≠0)(f:Fin d→Fslot→ℂ):
 gaugeLagG (4*π/b) (2*π*a) f=gaugeLag a b f:=by
 unfold gaugeLagG gaugeLag
 push_cast
 have H:(b:ℂ)≠0:=by exact_mod_cast hb
 have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 field_simp [H,P] <;>ring
def axionInsertion{d:ℕ}(f:Fin d→Fslot→ℂ):ℂ:=-Complex.I*traceOdd f/(8*(π:ℂ))
def dilatonInsertion{d:ℕ}(f:Fin d→Fslot→ℂ):ℂ:=traceEven f/(8*(π:ℂ))
theorem actual_axion_source{d:ℕ}(a b:ℝ)(f:Fin d→Fslot→ℂ):
 HasDerivAt (fun x:ℝ=>gaugeLag x b f) (axionInsertion f) a:=by
 have H:HasDerivAt (fun x:ℝ=>(x:ℂ)) (1:ℂ) a:=by simpa using (hasDerivAt_id' a).ofReal_comp
 unfold gaugeLag axionInsertion
 convert ((((H.const_mul (-Complex.I)).mul_const (traceOdd f)).const_add ((b:ℂ)*traceEven f)).div_const (8*(π:ℂ))) using 1
 · funext x;ring
 · ring
theorem actual_dilaton_source{d:ℕ}(a b:ℝ)(f:Fin d→Fslot→ℂ):
 HasDerivAt (fun x:ℝ=>gaugeLag a x f) (dilatonInsertion f) b:=by
 have H:HasDerivAt (fun x:ℝ=>(x:ℂ)) (1:ℂ) b:=by simpa using (hasDerivAt_id' b).ofReal_comp
 unfold gaugeLag dilatonInsertion
 convert (((H.mul_const (traceEven f)).sub_const (Complex.I*(a:ℂ)*traceOdd f)).div_const (8*(π:ℂ))) using 1 <;>simp
end AdS5CFT4.Protected.Tau
#print axioms AdS5CFT4.Protected.Tau.actual_dual
#print axioms AdS5CFT4.Protected.Tau.actual_trace_even
#print axioms AdS5CFT4.Protected.Tau.actual_trace_odd
#print axioms AdS5CFT4.Protected.Tau.actual_axion_source
#print axioms AdS5CFT4.Protected.Tau.actual_dilaton_source
