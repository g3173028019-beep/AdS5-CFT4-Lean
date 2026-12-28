import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
/-! Original five-form linear stress for a tracefree internal
metric deformation in an orthonormal S5 coframe. The independent
background has F5 magnetic amplitude f=4/L. With f_(linear)=0,
the actual linearized IIB Einstein RR row contains +1/24 times
the contraction with one inverse-metric variation (all four
raised slots). The finite ordered epsilon contraction is checked
before simplifying it to the metric tensor. -/
noncomputable section
namespace AdS5CFT4.Protected.ShapeTensor.RR
open Finset
open scoped BigOperators
abbrev I:=Fin 5
abbrev H:=I→I→ℂ
def de(a b:I):ℤ:=if a=b then 1 else 0
def inv(a b:I):ℕ:=if b<a then 1 else 0
def eps(a b c d e:I):ℤ:=
 if ([a,b,c,d,e]:List I).Nodup then
 (-1)^(inv a b+inv a c+inv a d+inv a e+inv b c+inv b d+inv b e+inv c d+inv c e+inv d e) else 0
def tripleContraction(a k b l:I):ℤ:=∑i:I,∑j:I,∑m:I,eps a k i j m*eps b l i j m
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem original_epsilon_three:∀a k b l:I,tripleContraction a k b l=6*(de a b*de k l-de a l*de k b):=by
 decide +kernel
def trace(h:H):ℂ:=∑i:I,h i i
def stress(f:ℂ)(h:H)(a b:I):ℂ:=
 (f^2/24)*(∑k:I,∑l:I,h k l*(∑i:I,∑j:I,∑m:I,(eps a k i j m:ℂ)*(eps b l i j m:ℂ)))
lemma epsilon_complex(a k b l:I):
 (∑i:I,∑j:I,∑m:I,(eps a k i j m:ℂ)*(eps b l i j m:ℂ))=
 6*((de a b:ℂ)*(de k l:ℂ)-(de a l:ℂ)*(de k b:ℂ)):=by
 exact_mod_cast original_epsilon_three a k b l
lemma trace_delta(h:H)(a b:I):
 (∑k:I,∑l:I,h k l*((de a b:ℂ)*(de k l:ℂ)-(de a l:ℂ)*(de k b:ℂ)))=
 (de a b:ℂ)*trace h-h b a:=by
 simp_rw [mul_sub,sum_sub_distrib]
 have A:(∑k:I,∑l:I,h k l*((de a b:ℂ)*(de k l:ℂ)))=(de a b:ℂ)*trace h:=by
   have E(k l:I):h k l*((de a b:ℂ)*(de k l:ℂ))=(de a b:ℂ)*(h k l*(de k l:ℂ)):=by ring
   simp_rw [E,←mul_sum]
   simp [trace,de,mul_ite]
 have B:(∑k:I,∑l:I,h k l*((de a l:ℂ)*(de k b:ℂ)))=h b a:=by
   simp [de,mul_ite,ite_mul,eq_comm]
 rw [A,B]
theorem original_RR_stress(f:ℂ)(h:H)(a b:I):
 stress f h a b=(f^2/4)*((de a b:ℂ)*trace h-h b a):=by
 unfold stress
 simp_rw [epsilon_complex,show ∀k l:I,h k l*(6*((de a b:ℂ)*(de k l:ℂ)-(de a l:ℂ)*(de k b:ℂ)))=
   6*(h k l*((de a b:ℂ)*(de k l:ℂ)-(de a l:ℂ)*(de k b:ℂ))) by intros;ring,←mul_sum,trace_delta]
 ring
theorem physical_tracefree(f:ℂ)(h:H)(ht:trace h=0)(hs:∀a b,h a b=h b a)(a b:I):
 stress f h a b= -(f^2/4)*h a b:=by rw [original_RR_stress,ht,←hs a b,mul_zero,zero_sub];ring
/-- The five raised-index variation of the original top form in the
increasing physical internal slot. Its coefficient is exactly the
trace, not five times a selected component. Other mixed-type slots
cannot be populated by a block-diagonal metric perturbation. -/
def internalStarInsertion(h:H):ℂ:=∑i:I,
 (h 0 i*(eps i 1 2 3 4:ℂ)+h 1 i*(eps 0 i 2 3 4:ℂ)+h 2 i*(eps 0 1 i 3 4:ℂ)+
 h 3 i*(eps 0 1 2 i 4:ℂ)+h 4 i*(eps 0 1 2 3 i:ℂ))
theorem original_top_form_linear(h:H):internalStarInsertion h=trace h:=by
 norm_num [internalStarInsertion,trace,Fin.sum_univ_five,eps,inv]
theorem tracefree_selfdual_slot(f:ℂ)(h:H)(ht:trace h=0):
 f*((trace h)/2-internalStarInsertion h)=0∧f*((trace h)/2)=0:=by rw [original_top_form_linear,ht];ring_nf;simp
end AdS5CFT4.Protected.ShapeTensor.RR
#print axioms AdS5CFT4.Protected.ShapeTensor.RR.original_epsilon_three
#print axioms AdS5CFT4.Protected.ShapeTensor.RR.original_RR_stress
#print axioms AdS5CFT4.Protected.ShapeTensor.RR.tracefree_selfdual_slot
