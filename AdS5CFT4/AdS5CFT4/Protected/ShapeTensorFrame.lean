import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
/-! True embedded S5 orthonormal tangent-frame contractions.
The selected complex antisymmetric generator uses two mutually
orthogonal complex null ambient polarizations. S5 itself and its
orthonormal tangent vectors are real. No KK mass or Laplace
eigenvalue is assumed. The unit-radius convention will be restored
at the metric equation. -/
noncomputable section
namespace AdS5CFT4.Protected.ShapeTensor
open Finset Complex Real
open scoped BigOperators
abbrev A:=Fin 6
abbrev T:=Fin 5
abbrev V:=A→ℝ
abbrev C:=A→ℂ
def realDot (x y:V):ℝ:=∑a:A,x a*y a
def pair (z:C)(x:V):ℂ:=∑a:A,z a*(x a:ℂ)
def bil (z w:C):ℂ:=∑a:A,z a*w a
def castV(x:V):C:=fun a=>x a
lemma pair_real(x y:V):pair (castV x) y=(realDot x y:ℂ):=by
 unfold pair castV realDot;push_cast;rfl
lemma pair_add(z w:C)(x:V):pair (z+w) x=pair z x+pair w x:=by
 unfold pair;simp [Pi.add_apply,add_mul,sum_add_distrib]
lemma pair_sub(z w:C)(x:V):pair (z-w) x=pair z x-pair w x:=by
 unfold pair;simp [Pi.sub_apply,sub_mul,sum_sub_distrib]
lemma pair_scale(c:ℂ)(z:C)(x:V):pair (c • z) x=c*pair z x:=by
 unfold pair;simp [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
lemma bil_comm(z w:C):bil z w=bil w z:=by unfold bil;simp_rw [mul_comm]
lemma bil_add(z w t:C):bil (z+w) t=bil z t+bil w t:=by
 unfold bil;simp [Pi.add_apply,add_mul,sum_add_distrib]
lemma bil_sub(z w t:C):bil (z-w) t=bil z t-bil w t:=by
 unfold bil;simp [Pi.sub_apply,sub_mul,sum_sub_distrib]
lemma bil_scale(c:ℂ)(z w:C):bil (c • z) w=c*bil z w:=by
 unfold bil;simp [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
lemma bil_sub_right(z w t:C):bil z (w-t)=bil z w-bil z t:=by rw [bil_comm z _,bil_sub,bil_comm w z,bil_comm t z]
lemma bil_scale_right(c:ℂ)(z w:C):bil z (c • w)=c*bil z w:=by rw [bil_comm z _,bil_scale,bil_comm w z]
structure Frame (x:V) where
 E:T→V
 sphere:realDot x x=1
 tangent:∀i,realDot x (E i)=0
 orthonormal:∀i j,realDot (E i) (E j)=if i=j then 1 else 0
 complete:∀a b:A,(∑i:T,E i a*E i b)=(if a=b then 1 else 0)-x a*x b
lemma cast_complete(x:V)(F:Frame x)(a b:A):
 (∑i:T,(F.E i a:ℂ)*(F.E i b:ℂ))=(if a=b then 1 else 0)-(x a:ℂ)*(x b:ℂ):=by
 have H:=congrArg (fun r:ℝ=>(r:ℂ)) (F.complete a b)
 by_cases h:a=b <;> push_cast at H <;> simpa [h] using H
lemma pair_frame(x:V)(F:Frame x)(z w:C):
 (∑i:T,pair z (F.E i)*pair w (F.E i))=bil z w-pair z x*pair w x:=by
 unfold pair bil
 have E(i:T):(∑a:A,z a*(F.E i a:ℂ))*(∑b:A,w b*(F.E i b:ℂ))=
   ∑a:A,∑b:A,z a*w b*((F.E i a:ℂ)*(F.E i b:ℂ)):=by
   rw [sum_mul];apply sum_congr rfl;intro a _;rw [mul_sum]
   apply sum_congr rfl;intro b _;ring
 simp_rw [E]
 rw [sum_comm]
 have H(a:A):(∑i:T,∑b:A,z a*w b*((F.E i a:ℂ)*(F.E i b:ℂ)))=
   ∑b:A,z a*w b*((if a=b then 1 else 0)-(x a:ℂ)*(x b:ℂ)):=by
   rw [sum_comm];apply sum_congr rfl;intro b _;rw [←mul_sum,cast_complete]
 simp_rw [H,mul_sub,sum_sub_distrib]
 have D(a:A):(∑b:A,z a*w b*(if a=b then 1 else 0))=z a*w a:=by
   simp [mul_ite,eq_comm]
 simp_rw [D]
 rw [sum_mul];congr 1
 apply sum_congr rfl;intro a _;rw [mul_sum]
 apply sum_congr rfl;intro b _;ring
def u:C:=fun a=>if a=0 then 1 else if a=1 then I else 0
def v:C:=fun a=>if a=2 then 1 else if a=3 then I else 0
lemma uu:bil u u=0:=by norm_num [u,bil,Fin.sum_univ_six,Complex.I_mul_I]
lemma vv:bil v v=0:=by norm_num [v,bil,Fin.sum_univ_six,Complex.I_mul_I]
lemma uv:bil u v=0:=by norm_num [u,v,bil,Fin.sum_univ_six]
lemma vu:bil v u=0:=by rw [bil_comm,uv]
def Y(x:V):ℂ:=pair u x
def skewRead(x:V):C:=Y x • v-pair v x • u
def W(x a:V):ℂ:=pair (skewRead x) a
lemma W_read(x a:V):W x a=Y x*pair v a-pair v x*Y a:=by
 unfold W skewRead Y;rw [pair_sub,pair_scale,pair_scale]
lemma W_swap(x a:V):W x a= -W a x:=by rw [W_read,W_read];ring
lemma W_self(x:V):W x x=0:=by rw [W_read];ring
lemma null_u(x:V):bil u (skewRead x)=0:=by rw [skewRead,bil_sub_right,bil_scale_right,bil_scale_right,uv,uu];ring
lemma null_skew(x y:V):bil (skewRead x) (skewRead y)=0:=by
 unfold skewRead;simp_rw [bil_sub,bil_sub_right,bil_scale,bil_scale_right,uv,vu,uu,vv];ring
lemma sum_YY(x:V)(F:Frame x):(∑i:T,Y (F.E i)^2)= -(Y x)^2:=by
 simp_rw [Y,pow_two,pair_frame,uu,zero_sub]
lemma sum_YW(x:V)(F:Frame x)(a:V):(∑i:T,Y (F.E i)*W (F.E i) a)= -Y x*W x a:=by
 simp_rw [W_swap _ a,mul_neg,Finset.sum_neg_distrib]
 unfold Y W
 rw [pair_frame,null_u]
 have E:pair (skewRead a) x= -W x a:=W_swap a x
 rw [E];ring
lemma sum_WW(x:V)(F:Frame x)(a b:V):(∑i:T,W (F.E i) a*W (F.E i) b)= -(W x a*W x b):=by
 simp_rw [W_swap _ a,W_swap _ b,neg_mul_neg]
 unfold W
 rw [pair_frame,null_skew,zero_sub]
lemma sum_trace(x:V)(F:Frame x):(∑i:T,W x (F.E i)^2)=0:=by
 simp_rw [W,pow_two,pair_frame,null_skew,show pair (skewRead x) x=0 from W_self x,zero_mul,sub_zero]
lemma sum_div_first(x:V)(F:Frame x):(∑i:T,Y (F.E i)*W x (F.E i))=0:=by
 unfold Y W
 rw [pair_frame,null_u,show pair (skewRead x) x=0 from W_self x,mul_zero,sub_zero]
lemma sum_div_second(x:V)(F:Frame x)(a:V):(∑i:T,W x (F.E i)*W (F.E i) a)=0:=by
 simp_rw [W_swap _ a,mul_neg,Finset.sum_neg_distrib]
 unfold W
 rw [pair_frame,null_skew,show pair (skewRead x) x=0 from W_self x,zero_mul,sub_zero,neg_zero]
lemma sum_parallel(x:V)(F:Frame x)(a:V)(h:realDot x a=0):
 (∑i:T,(realDot a (F.E i):ℂ)*W x (F.E i))=W x a:=by
 simp_rw [←pair_real,W]
 rw [pair_frame,show pair (castV a) x=0 by rw [pair_real,show realDot a x=realDot x a by unfold realDot;simp_rw [mul_comm (a _)]];exact_mod_cast h,zero_mul,sub_zero]
 unfold bil pair castV;simp_rw [mul_comm]
end AdS5CFT4.Protected.ShapeTensor
#print axioms AdS5CFT4.Protected.ShapeTensor.pair_frame
#print axioms AdS5CFT4.Protected.ShapeTensor.sum_WW
#print axioms AdS5CFT4.Protected.ShapeTensor.sum_parallel
