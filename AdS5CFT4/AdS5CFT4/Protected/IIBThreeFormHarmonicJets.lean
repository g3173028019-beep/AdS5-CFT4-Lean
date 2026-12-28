import AdS5CFT4.Protected.IIBThreeFormSphereDiff
import Mathlib.Analysis.Calculus.FDeriv.Pow
/-! A genuine stereographic scalar harmonic selected from the
[0,k,0] tower. The literal Cartesian null linear power in ambient
R^6 restricts to (2(y0+i y1)/(1+|y|²))^k; we drop its harmless 2^k
constant here. Every derivative below is an actual real Frechet
partial derivative of a complex-valued function. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Complex
open scoped BigOperators
def zc(i:Idx)(x:Chart):ℂ:=x i
def pol(i:Idx):ℂ:=if i=0 then 1 else if i=1 then Complex.I else 0
def numerator(x:Chart):ℂ:=zc 0 x+Complex.I*zc 1 x
def denominator(x:Chart):ℂ:=1+∑i:Idx,zc i x^2
def invPower(n:ℕ)(x:Chart):ℂ:=(denominator x)⁻¹^n
def term(r s:ℕ)(x:Chart):ℂ:=numerator x^r*invPower s x
def selectedY(k:ℕ):Chart→ℂ:=term k k
lemma den_real(x:Chart):denominator x=((1+∑i:Idx,x i^2:ℝ):ℂ):=by unfold denominator zc;push_cast;rfl
lemma den_ne(x:Chart):denominator x≠0:=by rw [den_real];exact_mod_cast (show (1+∑i:Idx,x i^2)>0 by positivity).ne'
lemma smooth_zc(i:Idx)(x:Chart):DifferentiableAt ℝ (zc i) x:=by
 unfold zc;fun_prop
lemma smooth_num(x:Chart):DifferentiableAt ℝ numerator x:=by unfold numerator;exact (smooth_zc 0 x).add ((smooth_zc 1 x).const_mul _)
lemma smooth_den(x:Chart):DifferentiableAt ℝ denominator x:=by unfold denominator;exact (differentiableAt_const _).add (DifferentiableAt.fun_sum (fun i _=>((smooth_zc i x).pow 2)))
lemma smooth_inv(n:ℕ)(x:Chart):DifferentiableAt ℝ (invPower n) x:=by
 unfold invPower;exact ((smooth_den x).inv (den_ne x)).pow n
lemma smooth_term(r s:ℕ)(x:Chart):DifferentiableAt ℝ (term r s) x:=by
 unfold term;exact ((smooth_num x).pow r).mul (smooth_inv s x)
lemma pd_add(f g:Chart→ℂ)(x:Chart)(i:Idx)(hf:DifferentiableAt ℝ f x)(hg:DifferentiableAt ℝ g x):
 partDeriv (fun y=>f y+g y) x i=partDeriv f x i+partDeriv g x i:=by
 unfold partDeriv;rw [fderiv_fun_add hf hg];rfl
lemma pd_sub(f g:Chart→ℂ)(x:Chart)(i:Idx)(hf:DifferentiableAt ℝ f x)(hg:DifferentiableAt ℝ g x):
 partDeriv (fun y=>f y-g y) x i=partDeriv f x i-partDeriv g x i:=by
 unfold partDeriv;rw [fderiv_fun_sub hf hg];rfl
lemma pd_mul(f g:Chart→ℂ)(x:Chart)(i:Idx)(hf:DifferentiableAt ℝ f x)(hg:DifferentiableAt ℝ g x):
 partDeriv (fun y=>f y*g y) x i=f x*partDeriv g x i+g x*partDeriv f x i:=by
 unfold partDeriv;rw [fderiv_fun_mul hf hg];rfl
lemma pd_const(c:ℂ)(f:Chart→ℂ)(x:Chart)(i:Idx)(h:DifferentiableAt ℝ f x):
 partDeriv (fun y=>c*f y) x i=c*partDeriv f x i:=by
 unfold partDeriv;rw [fderiv_const_mul h];rfl
lemma pd_pow(f:Chart→ℂ)(n:ℕ)(x:Chart)(i:Idx)(hf:DifferentiableAt ℝ f x):
 partDeriv (fun y=>f y^n) x i=(n:ℂ)*f x^(n-1)*partDeriv f x i:=by
 unfold partDeriv;rw [fderiv_fun_pow n hf];simp [nsmul_eq_mul]
lemma pd_inv(f:Chart→ℂ)(x:Chart)(i:Idx)(hf:DifferentiableAt ℝ f x)(hn:f x≠0):
 partDeriv (fun y=>(f y)⁻¹) x i= -(f x)⁻¹^2*partDeriv f x i:=by
 unfold partDeriv
 have H:HasFDerivAt (fun y=>(f y)⁻¹) ((-ContinuousLinearMap.mulLeftRight ℝ ℂ (f x)⁻¹ (f x)⁻¹).comp (fderiv ℝ f x)) x:=
  (hasFDerivAt_inv' (𝕜:=ℝ) hn).comp x hf.hasFDerivAt
 rw [H.fderiv]
 simp [ContinuousLinearMap.mulLeftRight_apply];ring
lemma pd_zc(i j:Idx)(x:Chart):
 partDeriv (zc j) x i=if j=i then 1 else 0:=by
 let P:Chart→L[ℝ] ℂ:=Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
 change fderiv ℝ P x (basis i)=_
 rw [P.fderiv];by_cases h:j=i <;>simp [P,basis,h]
lemma pd_num(x:Chart)(i:Idx):partDeriv numerator x i=pol i:=by
 unfold numerator
 rw [pd_add _ _ _ _ (smooth_zc _ _) ((smooth_zc _ _).const_mul _),pd_const _ _ _ _ (smooth_zc _ _),pd_zc,pd_zc]
 fin_cases i <;>norm_num [pol]
lemma pd_den(x:Chart)(i:Idx):partDeriv denominator x i=2*zc i x:=by
 unfold denominator
 have H:DifferentiableAt ℝ (fun y=>∑j:Idx,zc j y^2) x:=DifferentiableAt.fun_sum (fun j _=>((smooth_zc j x).pow 2))
 rw [pd_add (fun _=>1) _ x i (differentiableAt_const _) H]
 have E:partDeriv (fun y=>1) x i=0:=by simp [partDeriv]
 rw [E,zero_add]
 unfold partDeriv
 rw [fderiv_fun_sum (A:=fun j:Idx=>fun y:Chart=>zc j y^2) (u:=univ) (fun j _=>((smooth_zc j x).pow 2)) ]
 let ev:(Chart→L[ℝ] ℂ)→+ℂ:={toFun:=fun f=>f (basis i),map_zero':=rfl,map_add':=fun _ _=>rfl}
 change ev (∑j:Idx,fderiv ℝ (fun y=>zc j y^2) x)=_
 rw [map_sum]
 change ∑j:Idx,partDeriv (fun y=>zc j y^2) x i=_
 simp_rw [pd_pow _ 2 _ _ (smooth_zc _ _),pd_zc]
 rw [sum_eq_single i]
 · simp
 · intro j hj ne; simp [ne]
 · simp
lemma pd_invPower(s:ℕ)(x:Chart)(i:Idx):
 partDeriv (invPower s) x i= -2*(s:ℂ)*zc i x*invPower (s+1) x:=by
 cases s with
 | zero=>rw [show invPower 0=fun _=>1 by funext y;simp [invPower]];simp [partDeriv]
 | succ s=>
   unfold invPower
   rw [pd_pow (fun y=>(denominator y)⁻¹) (s+1) x i ((smooth_den x).inv (den_ne x)),pd_inv denominator x i (smooth_den x) (den_ne x),pd_den]
   simp only [Nat.add_one_sub_one,Nat.cast_succ,pow_succ]
   ring
theorem actual_term_derivative(r s:ℕ)(x:Chart)(i:Idx):
 partDeriv (term r s) x i=(r:ℂ)*pol i*term (r-1) s x-2*(s:ℂ)*zc i x*term r (s+1) x:=by
 unfold term
 rw [pd_mul (fun y=>numerator y^r) (invPower s) x i ((smooth_num x).pow r) (smooth_inv s x),
   pd_pow numerator r x i (smooth_num x),pd_num,pd_invPower]
 ring
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.actual_term_derivative
