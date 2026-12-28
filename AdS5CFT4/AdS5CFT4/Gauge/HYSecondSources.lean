import AdS5CFT4.Gauge.HYFirstProfile
/-! # Reconstructed exact second-order tensor source primitives
The four sources in neutral conformal five-dimensional Einstein fluid/gravity
(0806.4602, eq.3.13). Their primitive integrals, boundary contact terms and
normalizable coefficients are proved here. Independent original Einstein
jet contraction is in the geometry lane, not part of these definitions.
-/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity
open Real Set Filter MeasureTheory
open scoped Topology
inductive Row where
  | changing | shear2 | mixed | vortex2
  deriving DecidableEq
open Row
def J : Row→ℝ→ℝ
  | changing,r=>3*r^2*F r+2*r^3*D r-r
  | shear2,r=>3*r^2*F r+(1-r^4)*r*(D r)^2-r
  | mixed,r=>2*r+6*r^2*F r+4*r^3*D r
  | vortex2,r=> -4/r^3-4*r
def A0 (t:ℝ):= -log (1+t)/2+log (1+t^2)/4-arctan t/2
theorem A0_d {t:ℝ} (h:0≤t):HasDerivAt A0 (-1/((1+t)*(1+t^2))) t:=by
  have a:HasDerivAt (fun x:ℝ=>1+x) 1 t:=(hasDerivAt_id t).const_add 1
  have b:HasDerivAt (fun x:ℝ=>1+x^2) (2*t) t:=by simpa using (hasDerivAt_pow 2 t).const_add 1
  have d:=(((a.log (by positivity)).neg.div_const 2).add ((b.log (by positivity)).div_const 4)).sub ((hasDerivAt_arctan t).div_const 2)
  apply d.congr_deriv;field_simp [show 1+t≠0 by positivity,show 1+t^2≠0 by positivity] <;>ring
def P0 (r:ℝ):=r^3*F r-r^2-F 1+1+A0 (1/r)-A0 1
def primitive : Row→ℝ→ℝ
  | changing,r=>P0 r
  | shear2,r=>(r^3-1)*F r-(r^2-1)/2
  | mixed,r=>2*P0 r+2*(r^2-1)
  | vortex2,r=>2/r^2-2*r^2
theorem P0_d {r:ℝ} (h:0<r):HasDerivAt P0 (J changing r) r:=by
  have d:HasDerivAt (fun x:ℝ=>1/x) (-1/r^2) r:=by
    apply ((hasDerivAt_const r (1:ℝ)).fun_div (hasDerivAt_id r) h.ne').congr_deriv;simp [id_eq] <;>ring
  have a:=((A0_d (one_div_nonneg.mpr h.le)).comp r d)
  have H:HasDerivAt (fun x=>A0 (1/x)) (r/((r+1)*(r^2+1))) r:=by
    apply a.congr_deriv;field_simp [h.ne',show r+1≠0 by positivity,show r^2+1≠0 by positivity] <;>ring
  have d3:=hasDerivAt_pow 3 r;have d2:=hasDerivAt_pow 2 r
  apply (((((d3.mul (F_d h)).sub d2).sub_const (F 1)).add_const 1).add H).sub_const (A0 1) |>.congr_deriv
  unfold J D;field_simp [h.ne',show r+1≠0 by positivity,show r^2+1≠0 by positivity] <;>ring
theorem primitive_d (i:Row) {r:ℝ} (h:0<r):HasDerivAt (primitive i) (J i r) r:=by
  cases i
  · exact P0_d h
  · have a:=(((hasDerivAt_pow 3 r).sub_const 1).mul (F_d h)).sub (((hasDerivAt_pow 2 r).sub_const 1).div_const 2)
    apply a.congr_deriv
    unfold J D;field_simp [h.ne',show r+1≠0 by positivity,show r^2+1≠0 by positivity] <;>ring
  · apply (((P0_d h).const_mul 2).add (((hasDerivAt_pow 2 r).sub_const 1).const_mul 2)).congr_deriv
    unfold J;ring
  · have a:HasDerivAt (fun x:ℝ=>2/x^2) _ r:=(hasDerivAt_const r (2:ℝ)).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 h.ne')
    apply (a.sub ((hasDerivAt_pow 2 r).const_mul 2)).congr_deriv
    unfold J;field_simp [h.ne'] <;>ring
theorem primitive_horizon (i:Row):primitive i 1=0:=by cases i <;>simp [primitive,P0]
theorem source_identity (r:ℝ) (h:0<r):
    2*J changing r-4*J shear2 r-J mixed r = -4*deriv (fun x=>(x^3-1)*F x) r:=by
  have a:=(((hasDerivAt_pow 3 r).sub_const 1).mul (F_d h)).deriv
  have e:deriv (fun x:ℝ=>(x^3-1)*F x) r=_:=a
  rw [e];unfold J D;field_simp [h.ne',show r+1≠0 by positivity,show r^2+1≠0 by positivity] <;>ring
def ct : Row→ℝ
  | changing=>0
  | shear2=>1/2
  | mixed=>2
  | vortex2=> -2
def transport : Row→ℝ
  | changing=>1-log 2/2
  | shear2=>1/2
  | mixed=> -log 2
  | vortex2=>0
def res0 (t:ℝ):=(Fc t-t)/t^3-F 1+1+A0 t-A0 1
def residual : Row→ℝ→ℝ
  | changing,t=>res0 t
  | shear2,t=>(Fc t-t)/t^3-Fc t+1/2
  | mixed,t=>2*res0 t-2
  | vortex2,t=>2*t^2
theorem residual_exact (i:Row) {t:ℝ} (h:0<t):
    residual i t=primitive i (1/t)-ct i/t^2:=by
  cases i <;>simp only [residual,res0,primitive,P0,F,ct,one_div_div,div_inv_eq_mul,inv_inv,one_div] <;>field_simp [h.ne'] <;>ring
theorem residual_limit (i:Row):Tendsto (residual i) (𝓝[>] 0) (𝓝 (transport i)):=by
  have t:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have fr:Tendsto (fun t:ℝ=>(Fc t-t)/t^3) (𝓝[>] 0) (𝓝 0):=by
    have a:=first_coefficient.mul t;simp only [mul_zero] at a;apply a.congr'
    filter_upwards [self_mem_nhdsWithin] with x (h:0<x);field_simp [h.ne']
  have fc:Tendsto Fc (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa [Fc0] using (Fc_d (t:=0) (by norm_num)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have A0z:A0 0=0:=by simp [A0]
  have ac:Tendsto A0 (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have h:Tendsto A0 (𝓝[>] (0:ℝ)) (𝓝 (A0 0)):=(A0_d (t:=0) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [A0z] at h;exact h
  have c1: -F 1+1-A0 1=1-log 2/2:=by norm_num [F,Fc,A0] <;>ring
  have p:Tendsto res0 (𝓝[>] 0) (𝓝 (1-log 2/2)):=by
    unfold res0;convert ((((fr.sub_const (F 1)).const_add 1).add ac).sub_const (A0 1)) using 2 <;>simp <;>linarith [c1]
  cases i
  · exact p
  · unfold residual transport;simpa only [sub_zero,zero_add] using (fr.sub fc).add_const (1/2)
  · unfold residual transport;convert (p.const_mul 2).sub_const 2 using 2 <;>ring
  · unfold residual transport;simpa using (t.pow 2).const_mul 2
#print axioms primitive_d
#print axioms source_identity
#print axioms residual_limit
end AdS5CFT4.Gauge.FluidGravity

