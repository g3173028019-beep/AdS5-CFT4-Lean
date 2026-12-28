import AdS5CFT4.Localization.DGWGeneratingPDE
import Mathlib.MeasureTheory.Function.JacobianOneDim
/-! # Real fractional linear chart of the DGW generating kernel
u∈(−1,1) ↦ t=(1+u)/(1−u)∈(0,∞) is a genuine one-variable
Jacobian with explicit inverse. Exact algebra on positive rpow
branches, with the inverse-square-root measure included separately.
-/
noncomputable section
open Real Set MeasureTheory
namespace AdS5CFT4.Localization.DGWGeneratingAlgebra
def v(u:ℝ):ℝ:=(1+u)/(1-u)
def dv(u:ℝ):ℝ:=2/(1-u)^2
def invv(t:ℝ):ℝ:=(t-1)/(t+1)
def chDom:=Ioo (-1:ℝ) 1
def K(z u:ℝ):ℝ:=1-z*u^2
def M(z u:ℝ):ℝ:=z*u^4+4*(1-z)*u^2-1
def measureScale(z:ℝ):ℝ:=(3/8)*z^2*(A z)^(-3/2:ℝ)
def kernel(z u:ℝ):ℝ:=M z u*(K z u)^(-7/2:ℝ)
def weighted(z u:ℝ):ℝ:=sqrt (1-u^2)*kernel z u

theorem K_pos{z u:ℝ}(Z:0≤z)(Z1:z<1)(U:u∈Icc (-1:ℝ) 1):0<K z u:=by
  have E:u^2≤1:=by nlinarith [mul_nonneg (show 0≤u+1 by linarith [U.1]) (show 0≤1-u by linarith [U.2])]
  unfold K
  linarith [mul_le_mul_of_nonneg_left E Z]
theorem inside{u:ℝ}(U:u∈chDom):u∈Icc (-1:ℝ) 1:=⟨U.1.le,U.2.le⟩
theorem v_pos{u:ℝ}(U:u∈chDom):0<v u:=by
  unfold v
  exact div_pos (by linarith [U.1]) (by linarith [U.2])
theorem v_D{u:ℝ}(U:u∈chDom):HasDerivAt v (dv u) u:=by
  have B:(1-u)≠0:=by linarith [U.2]
  have I:=hasDerivAt_id' u
  apply (((I.const_add 1).fun_div (I.const_sub 1) B)).congr_deriv
  unfold dv;ring
theorem inv_v{u:ℝ}(U:u∈chDom):invv (v u)=u:=by
  have E:1-u≠0:=by linarith [U.2]
  have J:v u+1≠0:=by linarith [v_pos U]
  unfold invv
  apply (div_eq_iff J).mpr
  unfold v
  field_simp [E];ring
theorem v_inj:InjOn v chDom:=by
  intro u U w E H
  simpa only [inv_v U,inv_v E] using congrArg invv H
theorem v_image:v '' chDom=Ioi 0:=by
  ext t;constructor
  · rintro ⟨u,U,rfl⟩;exact v_pos U
  · intro T
    have T0:0<t:=T
    have N:t+1≠0:=by linarith
    have H:invv t∈chDom:=by
      unfold invv chDom
      constructor
      · rw [lt_div_iff₀ (by linarith : 0<t+1)];linarith
      · rw [div_lt_iff₀ (by linarith : 0<t+1)];linarith
    refine ⟨invv t,H,?_⟩
    have J:1-invv t≠0:=by linarith [H.2]
    unfold v
    apply (div_eq_iff J).mpr
    unfold invv
    field_simp [N];ring
theorem chart_eq{z u:ℝ}(Z:0≤z)(Z1:z<1)(U:u∈chDom):
    dv u*gen (v u) z=measureScale z*(1+u)*kernel z u:=by
  have E:0<1-u:=by linarith [U.2]
  have H:=K_pos Z Z1 (inside U)
  have S:0≤2/(1-u):=by positivity
  have D0:D (v u) z=(2/(1-u))^2*K z u:=by
    unfold D v K;field_simp [E.ne'];ring
  have P0:P (v u) z=16*z^2*(1+u)*M z u/(1-u)^5:=by
    unfold P v a b M;field_simp [E.ne'];ring
  have R:((2/(1-u):ℝ)^2)^(-7/2:ℝ)=(2/(1-u))^(-7:ℝ):=by
    rw [←Real.rpow_natCast_mul S 2]
    congr 1;norm_num
  unfold gen W dv measureScale kernel
  rw [D0,P0,Real.mul_rpow (by positivity) H.le,R,show (-7:ℝ)= -(7:ℝ) by ring,
    Real.rpow_neg S,show (7:ℝ)=(7:ℕ) by norm_num,Real.rpow_natCast]
  field_simp [E.ne']
  <;>ring

theorem root_factor{u:ℝ}(U:u∈chDom):
    (1+u)/sqrt (v u)=sqrt (1-u^2):=by
  have V:=v_pos U
  have A0:0<1+u:=by linarith [U.1]
  have E:0<1-u:=by linarith [U.2]
  apply (div_eq_iff (sqrt_pos.mpr V).ne').mpr
  rw [mul_comm,←Real.sqrt_mul V.le]
  have J:v u*(1-u^2)=(1+u)^2:=by unfold v;field_simp [E.ne'];ring
  rw [J,sqrt_sq_eq_abs,abs_of_pos A0]
theorem weighted_chart{z u:ℝ}(Z:0≤z)(Z1:z<1)(U:u∈chDom):
    dv u*(gen (v u) z/sqrt (v u))=measureScale z*weighted z u:=by
  rw [show dv u*(gen (v u) z/sqrt (v u))=(dv u*gen (v u) z)/sqrt (v u) by ring,
    chart_eq Z Z1 U]
  unfold weighted
  rw [←root_factor U]
  ring
#print axioms v_image
#print axioms chart_eq
#print axioms weighted_chart
end AdS5CFT4.Localization.DGWGeneratingAlgebra
