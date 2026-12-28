import AdS5CFT4.Moduli.TenS5ChiralHolomorphicTrace
import Mathlib.Analysis.Calculus.Deriv.Pow
noncomputable section
namespace AdS5CFT4.Moduli.ChiralHolomorphic
open Finset Complex AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open scoped BigOperators
abbrev QM:=Axis→Axis→ℂ
def polar(Q:QM)(y v:Vec):ℂ:=polyPair Q y v+polyPair Q v y
def along(Q:QM)(y v:Vec)(t:ℝ):ℂ:=poly Q (fun a=>y a+t*v a)
lemma actual_poly_path(Q:QM)(y v:Vec)(t:ℝ):along Q y v t=poly Q y+(t:ℂ)*polar Q y v+(t:ℂ)^2*poly Q v:=by
 unfold along poly polar polyPair
 have E (a b:Axis):((y a+t*v a:ℝ):ℂ)*((y b+t*v b:ℝ):ℂ)*Q a b=
 (y a:ℂ)*(y b:ℂ)*Q a b+(t:ℂ)*((y a:ℂ)*(v b:ℂ)*Q a b)+(t:ℂ)*((v a:ℂ)*(y b:ℂ)*Q a b)+(t:ℂ)^2*((v a:ℂ)*(v b:ℂ)*Q a b):=by push_cast;ring
 simp_rw [E,sum_add_distrib,←mul_sum];ring
lemma actual_poly_jet(Q:QM)(y v:Vec)(t:ℝ):HasDerivAt (along Q y v) (polar Q y v+2*(t:ℂ)*poly Q v) t:=by
 have J:HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 t:=(hasDerivAt_id' t).ofReal_comp
 have H:=(((J.mul_const (polar Q y v)).const_add (poly Q y)).add ((J.fun_pow 2).mul_const (poly Q v)))
 convert H using 1
 · funext s;rw [actual_poly_path];simp <;> ring
 · simp <;> ring
lemma actual_poly_second(Q:QM)(y v:Vec)(t:ℝ):deriv (fun s=>deriv (along Q y v) s) t=2*poly Q v:=by
 have E:(fun s=>deriv (along Q y v) s)=(fun s:ℝ=>2*(s:ℂ)*poly Q v+polar Q y v):=by
  funext s;rw [(actual_poly_jet Q y v s).deriv];ring
 rw [E]
 have J:HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 t:=(hasDerivAt_id' t).ofReal_comp
 have H:=(((J.const_mul 2).mul_const (poly Q v)).const_add (polar Q y v)).deriv
 convert H using 1 <;>simp
lemma actual_poly_axis(Q:QM)(i:Axis):poly Q (axis i)=Q i i:=by
 have E (a:Axis):((axis i a:ℝ):ℂ)=(if i=a then 1 else 0):=by unfold axis delta;split_ifs <;>norm_num
 unfold poly polyPair
 rw [Finset.sum_eq_single i]
 · rw [Finset.sum_eq_single i]
   · simp [E]
   · intro b _ hbi
     rw [E b] <;> simp [Ne.symm hbi]
   · simp
 · intro a _ hai
   apply Finset.sum_eq_zero;intro b _
   rw [E a] <;> simp [Ne.symm hai]
 · simp
/-- Genuine ambient projected Hessian trace minus 5 times radial
first derivative on the unit S5 (standard induced connection formula). -/
def sphereLap(Q:QM)(y:Vec):ℂ:= (∑a:Axis,deriv (fun t=>deriv (along Q y (axis a)) t) 0)-deriv (fun t=>deriv (along Q y y) t) 0-5*deriv (along Q y y) 0
theorem actual_poly_sphereLap(Q:QM)(y:Vec)(h:(∑a:Axis,Q a a)=0):sphereLap Q y= -12*poly Q y:=by
 unfold sphereLap
 simp_rw [actual_poly_second,actual_poly_axis,←mul_sum,h,(actual_poly_jet Q y y 0).deriv]
 unfold polar poly;norm_num;ring
theorem actual_chiral_sphereLap(A B:AData)(y:Vec):sphereLap (qMat A B) y= -12*radialPair A B y:=by
 rw [actual_poly_sphereLap _ _ (actual_qtrace_zero A B),actual_radial_poly]
#print axioms actual_poly_path
#print axioms actual_poly_jet
#print axioms actual_poly_second
#print axioms actual_poly_axis
#print axioms actual_chiral_sphereLap
end AdS5CFT4.Moduli.ChiralHolomorphic
