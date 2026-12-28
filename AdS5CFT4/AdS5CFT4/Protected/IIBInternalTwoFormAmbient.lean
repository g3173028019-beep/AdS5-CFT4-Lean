import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
/-! Ambient six-real-dimensional differential identity for the
internal complex two-form harmonics. Use the actual holomorphic
3-form Ω=dz₁∧dz₂∧dz₃ and its contraction with the radial position
X. For any holomorphic linear power P=Z^n, d(P ι_X Ω)=(n+3)P Ω.
All derivatives are the original real Frechet derivatives; this
does not rely on an assumed internal KK eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTwo
open Finset Complex
open scoped BigOperators
abbrev Axis:=Fin 6
abbrev Chart6:=Axis→ℝ
abbrev Pol:=Axis→ℂ
def holRow(a:Fin 3):Pol:=fun i=>if i.val=2*a.val then 1 else if i.val=2*a.val+1 then Complex.I else 0
def omega(a b c:Pol)(i j k:Axis):ℂ:=
 a i*(b j*c k-b k*c j)-a j*(b i*c k-b k*c i)+a k*(b i*c j-b j*c i)
def holOmega(i j k:Axis):ℂ:=omega (holRow 0) (holRow 1) (holRow 2) i j k
lemma omega_cycle(a b c:Pol)(i j k:Axis):omega a b c j k i=omega a b c i j k:=by unfold omega;ring
lemma omega_swap(a b c:Pol)(i j k:Axis):omega a b c j i k= -omega a b c i j k:=by unfold omega;ring
/-- The first holomorphic one-form is already a factor of Ω: the
4-form with another copy of that factor vanishes identically. -/
lemma hol_wedge_cancel(a b c:Pol)(i j k l:Axis):
 a i*omega a b c l j k+a j*omega a b c l k i+a k*omega a b c l i j=a l*omega a b c i j k:=by
 unfold omega;ring
def basis6(i:Axis):Chart6:=fun j=>if j=i then 1 else 0
def linC(v:Pol):Chart6→L[ℝ] ℂ:=∑i:Axis,v i •(Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))
lemma linC_read(v:Pol)(x:Chart6):linC v x=∑i:Axis,v i*(x i:ℂ):=by
 let ev:(Chart6→L[ℝ] ℂ)→+ℂ:={toFun:=fun f=>f x,map_zero':=rfl,map_add':=fun _ _=>rfl}
 change ev (∑i:Axis,v i •(Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)))=_
 rw [map_sum]
 rfl
lemma linC_basis(v:Pol)(i:Axis):linC v (basis6 i)=v i:=by
 rw [linC_read,sum_eq_single i]
 · simp [basis6]
 · intro j hj ne;simp [basis6,ne]
 · simp
def z(v:Pol)(x:Chart6):ℂ:=linC v x
def radialTwo(a b c:Pol)(x:Chart6)(i j:Axis):ℂ:=linC (fun l=>omega a b c l i j) x
def omegaMode(a b c:Pol)(n:ℕ)(x:Chart6)(i j:Axis):ℂ:=z a x^n*radialTwo a b c x i j
def pd6(f:Chart6→ℂ)(x:Chart6)(i:Axis):ℂ:=fderiv ℝ f x (basis6 i)
def dAmbient(A:Chart6→Axis→Axis→ℂ)(x:Chart6)(i j k:Axis):ℂ:=
 pd6 (fun y=>A y j k) x i+pd6 (fun y=>A y k i) x j+pd6 (fun y=>A y i j) x k
lemma mode_derivative(a b c:Pol)(n:ℕ)(x:Chart6)(i j l:Axis):
 pd6 (fun y=>omegaMode a b c n y i j) x l=
 (n:ℂ)*z a x^(n-1)*a l*radialTwo a b c x i j+z a x^n*omega a b c l i j:=by
 unfold pd6 omegaMode z radialTwo
 have H:=(((linC a).hasFDerivAt (x:=x)).pow n).mul ((linC (fun t=>omega a b c t i j)).hasFDerivAt (x:=x))
 change (fderiv ℝ ((fun y:Chart6=>(linC a) y^n)*(linC (fun t=>omega a b c t i j):Chart6→ℂ)) x) (basis6 l)=_
 rw [H.fderiv]
 simp [nsmul_eq_mul,linC_basis]
 ring
lemma radial_identity(a b c:Pol)(x:Chart6)(i j k:Axis):
 a i*radialTwo a b c x j k+a j*radialTwo a b c x k i+a k*radialTwo a b c x i j=
 z a x*omega a b c i j k:=by
 unfold radialTwo z
 simp_rw [linC_read,mul_sum,sum_mul,←sum_add_distrib]
 apply sum_congr rfl;intro l _
 linear_combination (x l:ℂ)*hol_wedge_cancel a b c i j k l
/-- Full real ambient exterior derivative; the n+3 shift is derived
from the actual linear contraction and holomorphic wedge identity. -/
theorem original_d(a b c:Pol)(n:ℕ)(x:Chart6)(i j k:Axis):
 dAmbient (omegaMode a b c n) x i j k=((n:ℂ)+3)*z a x^n*omega a b c i j k:=by
 unfold dAmbient
 simp_rw [mode_derivative,omega_cycle a b c i j k,←omega_cycle a b c k i j]
 have H:=radial_identity a b c x i j k
 cases n with
 | zero=>norm_num;ring
 | succ n=>
   simp only [Nat.cast_succ,Nat.add_one_sub_one,pow_succ]
   linear_combination ((n:ℂ)+1)*z a x^n*H
lemma tangency(a b c:Pol)(n:ℕ)(x:Chart6)(j:Axis):
 (∑i:Axis,(x i:ℂ)*omegaMode a b c n x i j)=0:=by
 have E(i:Axis):(x i:ℂ)*omegaMode a b c n x i j=
   z a x^n*∑l:Axis,(x i:ℂ)*(x l:ℂ)*omega a b c l i j:=by
   unfold omegaMode radialTwo
   rw [linC_read]
   calc _=z a x^n*((x i:ℂ)*∑l:Axis,(fun t=>omega a b c t i j) l*(x l:ℂ)):=by ring
    _=_:=by rw [mul_sum];congr 1;apply sum_congr rfl;intro l _;ring
 simp_rw [E,←mul_sum]
 apply mul_eq_zero_of_right
 let F:Axis→Axis→ℂ:=fun i l=>(x i:ℂ)*(x l:ℂ)*omega a b c l i j
 have A:(∑i:Axis,∑l:Axis,F i l)=∑i:Axis,∑l:Axis,F l i:=Finset.sum_comm
 have B(i l:Axis):F l i= -F i l:=by unfold F;rw [omega_swap a b c l i j];ring
 have R:(∑i:Axis,∑l:Axis,F l i)= - (∑i:Axis,∑l:Axis,F i l):=by
   rw [←sum_neg_distrib];apply sum_congr rfl;intro i _;rw [←sum_neg_distrib];apply sum_congr rfl;intro l _;exact B i l
 rw [R] at A
 change (∑i,∑l,F i l)=0
 linear_combination A/2
end AdS5CFT4.Protected.KK.InternalTwo
#print axioms AdS5CFT4.Protected.KK.InternalTwo.original_d
#print axioms AdS5CFT4.Protected.KK.InternalTwo.tangency
