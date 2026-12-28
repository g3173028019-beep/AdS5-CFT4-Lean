import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
/-! Actual three independent STU charge ratios x_i=√κ_i.
A constant mass M=K⁴ family has h=K P^(−1/4),
P=Π(1+x_i²). Intensive sources are
μ_i=K P^(1/4)x_i/(1+x_i²), 2πT=K P^(1/4)(2−Σκ_i/(1+κ_i)).
The horizon and original thermodynamic normalization will be
bound independently. The derivative kernel is the symmetric
charge Hessian in the true affine path dx_i=(1+x_i²) z_i. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGrandZero
open Real Set Filter
open scoped BigOperators Topology
abbrev Charge:=Fin 3→ℝ
def den(x:Charge)(i:Fin 3):ℝ:=1+x i^2
def prod(x:Charge):ℝ:=den x 0*den x 1*den x 2
def S(x z:Charge):ℝ:=x 0*z 0+x 1*z 1+x 2*z 2
def D(x:Charge):ℝ:=2-(x 0^2/den x 0+x 1^2/den x 1+x 2^2/den x 2)
def path(x z:Charge)(t:ℝ):Charge:=fun i=>x i+t*den x i*z i
def h(K:ℝ)(x:Charge):ℝ:=K*exp (-log (prod x)/4)
def scale(K:ℝ)(x:Charge):ℝ:=K*exp (log (prod x)/4)
def mu(K:ℝ)(x:Charge)(i:Fin 3):ℝ:=scale K x*x i/den x i
def twoPiT(K:ℝ)(x:Charge):ℝ:=scale K x*D x
def charge(K:ℝ)(x:Charge)(i:Fin 3):ℝ:=2*K^2*h K x*x i
def B(x z:Charge)(i:Fin 3):ℝ:=(1-x i^2)*z i+x i*S x z/2
theorem den_pos(x:Charge)(i:Fin 3):0<den x i:=by unfold den;positivity
theorem prod_pos(x:Charge):0<prod x:=mul_pos (mul_pos (den_pos x 0) (den_pos x 1)) (den_pos x 2)
theorem h_pos{K:ℝ}(hK:0<K)(x:Charge):0<h K x:=mul_pos hK (exp_pos _)
theorem scale_pos{K:ℝ}(hK:0<K)(x:Charge):0<scale K x:=mul_pos hK (exp_pos _)
@[simp] theorem path0(x z:Charge):path x z 0=x:=by funext i;simp [path]
theorem path_jet(x z:Charge)(i:Fin 3):
    HasDerivAt (fun t=>path x z t i) (den x i*z i) 0:=by
  unfold path
  convert (((hasDerivAt_id' (0:ℝ)).mul_const (den x i)).mul_const (z i)).const_add (x i) using 1
  ring
theorem den_jet(x z:Charge)(i:Fin 3):
    HasDerivAt (fun t=>den (path x z t) i) (2*x i*den x i*z i) 0:=by
  unfold den
  apply (((path_jet x z i).pow 2).const_add 1).congr_deriv
  rw [path0];unfold den;ring
theorem prod_jet(x z:Charge):
    HasDerivAt (fun t=>prod (path x z t)) (2*prod x*S x z) 0:=by
  unfold prod
  apply (((den_jet x z 0).fun_mul (den_jet x z 1)).fun_mul (den_jet x z 2)).congr_deriv
  simp only [path0]
  unfold S
  ring
theorem logprod_jet(x z:Charge):
    HasDerivAt (fun t=>log (prod (path x z t))) (2*S x z) 0:=by
  have N:prod (path x z 0)≠0:=(prod_pos _).ne'
  apply ((prod_jet x z).log N).congr_deriv
  rw [path0]
  field_simp [(prod_pos x).ne']
theorem h_jet(K:ℝ)(x z:Charge):
    HasDerivAt (fun t=>h K (path x z t)) (-(h K x)*S x z/2) 0:=by
  apply ((((logprod_jet x z).neg.div_const 4).exp).const_mul K).congr_deriv
  simp only [Pi.neg_apply,path0];unfold h;ring
theorem scale_jet(K:ℝ)(x z:Charge):
    HasDerivAt (fun t=>scale K (path x z t)) (scale K x*S x z/2) 0:=by
  apply ((((logprod_jet x z).div_const 4).exp).const_mul K).congr_deriv
  rw [path0];unfold scale;ring
theorem mu_jet(K:ℝ)(x z:Charge)(i:Fin 3):
    HasDerivAt (fun t=>mu K (path x z t) i) (scale K x*B x z i/den x i) 0:=by
  have N:den (path x z 0) i≠0:=(den_pos _ _).ne'
  apply (((scale_jet K x z).fun_mul (path_jet x z i)).div (den_jet x z i) N).congr_deriv
  rw [path0]
  unfold B den
  have N0:1+x i^2≠0:=by positivity
  field_simp [N0];ring
theorem ratio_jet(x z:Charge)(i:Fin 3):
    HasDerivAt (fun t=>path x z t i^2/den (path x z t) i) (2*x i*z i/den x i) 0:=by
  have N:den (path x z 0) i≠0:=(den_pos _ _).ne'
  apply (((path_jet x z i).pow 2).div (den_jet x z i) N).congr_deriv
  simp only [Pi.pow_apply,path0];unfold den
  have N0:1+x i^2≠0:=by positivity
  field_simp [N0];ring
theorem D_jet(x z:Charge):
    HasDerivAt (fun t=>D (path x z t)) (-(2*x 0*z 0/den x 0+2*x 1*z 1/den x 1+2*x 2*z 2/den x 2)) 0:=by
  unfold D
  apply (((ratio_jet x z 0).add (ratio_jet x z 1)).add (ratio_jet x z 2)).const_sub 2
theorem Treadout(K:ℝ)(x z:Charge):
    HasDerivAt (fun t=>twoPiT K (path x z t))
      (-(scale K x)*(x 0*B x z 0/den x 0+x 1*B x z 1/den x 1+x 2*B x z 2/den x 2)) 0:=by
  unfold twoPiT
  apply ((scale_jet K x z).fun_mul (D_jet x z)).congr_deriv
  rw [path0];unfold D B S den
  have N0:1+x 0^2≠0:=by positivity
  have N1:1+x 1^2≠0:=by positivity
  have N2:1+x 2^2≠0:=by positivity
  field_simp [N0,N1,N2];ring
theorem actual_fixed_intensive {K:ℝ}(hK:0<K)(x z:Charge):
    (∀i,B x z i=0)↔(∀i,deriv (fun t=>mu K (path x z t) i) 0=0)∧
      deriv (fun t=>twoPiT K (path x z t)) 0=0:=by
  constructor
  · intro Q
    refine ⟨?_,?_⟩
    · intro i;rw [(mu_jet K x z i).deriv,Q i,mul_zero,zero_div]
    · rw [(Treadout K x z).deriv,Q 0,Q 1,Q 2];ring
  · rintro ⟨M,_⟩ i
    have E:=M i
    rw [(mu_jet K x z i).deriv] at E
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp E).resolve_right (den_pos x i).ne')).resolve_left (scale_pos hK x).ne'
theorem charge_jet(K:ℝ)(x z:Charge)(i:Fin 3):
    HasDerivAt (fun t=>charge K (path x z t) i)
      (2*K^2*h K x*(den x i*z i-x i*S x z/2)) 0:=by
  unfold charge
  apply ((((h_jet K x z).const_mul (2*K^2)).fun_mul (path_jet x z i))).congr_deriv
  rw [path0];ring
theorem charge_tangent_injective {K:ℝ}(hK:0<K){x z:Charge}(T:0<D x)
    (Z:∀i,deriv (fun t=>charge K (path x z t) i) 0=0):z=0:=by
  have F:∀i,z i=x i*S x z/(2*den x i):=by
    intro i
    have E:=Z i;rw [(charge_jet K x z i).deriv] at E
    have N:2*K^2*h K x≠0:=by have H:=h_pos hK x;positivity
    have W:den x i*z i-x i*S x z/2=0:=(mul_eq_zero.mp E).resolve_left N
    apply (eq_div_iff (by have d:=den_pos x i;positivity)).mpr
    linarith
  have E:S x z*D x=0:=by
    conv_lhs => unfold D
    have J0:=F 0
    have J1:=F 1
    have J2:=F 2
    -- use the unscaled finite sum directly
    have W0:x 0*z 0=x 0^2*S x z/(2*den x 0):=by rw [J0];ring
    have W1:x 1*z 1=x 1^2*S x z/(2*den x 1):=by rw [J1];ring
    have W2:x 2*z 2=x 2^2*S x z/(2*den x 2):=by rw [J2];ring
    have E: S x z=x 0^2*S x z/(2*den x 0)+x 1^2*S x z/(2*den x 1)+x 2^2*S x z/(2*den x 2):=by
      unfold S at ⊢
      -- preserve the common S on the right as a named expression
      exact (congrArg₂ (·+·) (congrArg₂ (·+·) W0 W1) W2)
    linear_combination 2*E
  have S0: S x z=0:=(mul_eq_zero.mp E).resolve_right T.ne'
  funext i
  rw [F i,S0,mul_zero,zero_div] <;>rfl
#print axioms actual_fixed_intensive
#print axioms charge_tangent_injective
end AdS5CFT4.Gauge.STUGrandZero
