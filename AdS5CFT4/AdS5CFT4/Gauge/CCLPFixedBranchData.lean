import AdS5CFT4.Gauge.CCLPFixedJacobian
import AdS5CFT4.Gauge.CCLPFixedSurface
/-! Exact fixed-charge IFT branch has spin, charge parameter and mass
parameter all stationary to first order in shifted horizon x. The
positive-temperature side is the physical outer simple root. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPFixed
open Real Filter Set
open scoped Topology

theorem fixed_q_diff(a b:ℝ):DifferentiableAt ℝ (q a) b:=by unfold q X;fun_prop

theorem fixed_m_diff(a:ℝ){b:ℝ}(bp:0<b):DifferentiableAt ℝ (m a) b:=by
  unfold m
  have D:DifferentiableAt ℝ (X) b:=by unfold X;fun_prop
  have J:=((D.pow 3).const_mul (jBar a)).div differentiableAt_id bp.ne'
  have E:DifferentiableAt ℝ (fun s:ℝ=>q a s*(1+s^2)) b:=
    (fixed_q_diff a b).mul ((differentiableAt_const (1:ℝ)).add (differentiableAt_id.pow 2))
  exact (J.sub E).div_const 2

theorem along_parameters {a:ℝ}(ap:0<a)(au:a<1){b:ℝ→ℝ}
    (b0:b (x0 a)=a)(bd:HasDerivAt b 0 (x0 a)):
    HasDerivAt (fun x=>q a (b x)) 0 (x0 a) ∧
    HasDerivAt (fun x=>m a (b x)) 0 (x0 a) ∧
    q a (b (x0 a))=q0 a ∧ m a (b (x0 a))=m0 a:=by
  have Q:HasDerivAt (q a) (deriv (q a) a) (b (x0 a)):=by rw [b0];exact (fixed_q_diff a a).hasDerivAt
  have M:HasDerivAt (m a) (deriv (m a) a) (b (x0 a)):=by rw [b0];exact (fixed_m_diff a ap).hasDerivAt
  exact ⟨by simpa [Function.comp_def] using Q.comp _ bd,by simpa [Function.comp_def] using M.comp _ bd,
    by rw [b0,(fixed_base ap au).1],by rw [b0,(fixed_base ap au).2]⟩

theorem base_px_zero(a:ℝ):px a (m0 a) (x0 a)=0:=by
  simp only [px,R,m0,q0,x0]
  ring

theorem along_px {a:ℝ}(ap:0<a)(au:a<1){b:ℝ→ℝ}
    (b0:b (x0 a)=a)(bd:HasDerivAt b 0 (x0 a)):
    HasDerivAt (fun x=>px (b x) (m a (b x)) x) (2*(1+a)*(5*a+1)) (x0 a):=by
  have B:=along_parameters ap au b0 bd
  have J:=hasDerivAt_id' (x0 a)
  have Rj:=J.add (bd.fun_pow 2)
  have P:=(((Rj.const_mul 2).mul (J.const_add 1)).add (Rj.fun_pow 2)).sub (B.2.1.const_mul 2)
  apply P.congr_deriv
  simp only [Pi.add_apply,b0]
  unfold x0
  ring

theorem positive_right_jet {f:ℝ→ℝ}{x v:ℝ}(H:HasDerivAt f v x)(F0:f x=0)(vp:0<v):
    ∀ᶠ y in 𝓝[>] x,0<f y:=by
  have T:=H.tendsto_slope.mono_left (nhdsWithin_mono _ (show Ioi x⊆({x}:Set ℝ)ᶜ from fun y hy=>ne_of_gt hy))
  have U:=T.eventually (lt_mem_nhds vp)
  filter_upwards [U,self_mem_nhdsWithin] with y h hy
  change x<y at hy
  rw [slope_def_field,F0,sub_zero] at h
  exact (div_pos_iff_of_pos_right (sub_pos.mpr hy)).mp h

theorem outer_simple_branch {a:ℝ}(ap:0<a)(au:a<1){b:ℝ→ℝ}
    (b0:b (x0 a)=a)(bd:HasDerivAt b 0 (x0 a)):
    ∀ᶠ x in 𝓝[>] (x0 a),0<px (b x) (m a (b x)) x:=by
  apply positive_right_jet (along_px ap au b0 bd)
  · rw [b0,(fixed_base ap au).2,base_px_zero]
  · positivity

theorem outer_horizon {b qv mv x y:ℝ}(xp:0<x)(outer:0<px b mv x)
    (root:horizonP b qv mv x=0)(xy:x<y):0<horizonP b qv mv y:=by
  have P:0<y-x:=sub_pos.mpr xy
  have Y:0<y:=xp.trans xy
  have K:0≤(y-x)^2*(2*b^2+1+2*x+y):=by positivity
  have E:horizonP b qv mv y=horizonP b qv mv x+(y-x)*px b mv x+
      (y-x)^2*(2*b^2+1+2*x+y):=by unfold horizonP px R;ring
  rw [E,root,zero_add]
  exact add_pos_of_pos_of_nonneg (mul_pos P outer) K

theorem positive_q_along {a:ℝ}(ap:0<a)(au:a<1){b:ℝ→ℝ}
    (b0:b (x0 a)=a)(bd:HasDerivAt b 0 (x0 a)):
    ∀ᶠ x in 𝓝 (x0 a),0<q a (b x):=by
  have H:=along_parameters ap au b0 bd
  have E:0<q0 a:=by unfold q0;positivity
  have E0:0<q a (b (x0 a)):=by rw [H.2.2.1];exact E
  exact H.1.continuousAt.eventually (lt_mem_nhds E0)

#print axioms along_parameters
#print axioms along_px
#print axioms outer_horizon
#print axioms outer_simple_branch
end AdS5CFT4.Gauge.CCLPFixed
