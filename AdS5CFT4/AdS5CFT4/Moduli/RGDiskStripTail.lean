import AdS5CFT4.Moduli.RGDiskStripGeometry
/-! The exact physical wall ratio has an exponential tail, not
a large-z ansatz. It provides the independently measured strip width
kernel at every fixed distance from the turning point as s→∞. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.CB.Strip
open Real Filter Set
open scoped Topology
def corr(x:ℝ):ℝ:=(1+x)/(1-x)^3
def E(L a z:ℝ):ℝ:=exp (-2*k L a*z)
theorem E_tends {L a:ℝ}(lp:0<L)(ap:0<a):Tendsto (E L a) atTop (𝓝 0):=by
  unfold E
  exact tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (show -2*k L a<0 by linarith [kpos lp ap])).mpr tendsto_id)
theorem corr_cont:ContinuousAt corr 0:=by unfold corr;fun_prop (disch:=norm_num)
theorem corr_tends {L a t:ℝ}(lp:0<L)(ap:0<a):
    Tendsto (fun s=>corr (E L a (s-t))) atTop (𝓝 1):=by
  have shift:Tendsto (fun s:ℝ=>s-t) atTop atTop:=by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+t)] with s hs
    linarith
  have h:=(E_tends lp ap).comp shift
  simpa [corr,Function.comp_def] using corr_cont.tendsto.comp h
theorem actual_warp3 {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):
    warp3 L a z=4*(a/L)^3*E L a z*corr (E L a z):=by
  have tp:=mul_pos (kpos lp ap) zp
  have sp:=sinh_pos_iff.mpr tp
  have cp:=cosh_pos (k L a*z)
  have er:0<a/L:=by positivity
  unfold warp3 AC
  rw [show 3*(log (a/L)+log (cosh (k L a*z))/3-log (sinh (k L a*z)))=
    3*log (a/L)+log (cosh (k L a*z))-3*log (sinh (k L a*z)) by ring]
  rw [exp_sub,exp_add,exp_log cp]
  have a1:exp (3*log (a/L))=(a/L)^3:=by
    calc
      _=exp (log (a/L))^3:=by rw [←exp_nat_mul];norm_num
      _=_:=by rw [exp_log er]
  have a2:exp (3*log (sinh (k L a*z)))=sinh (k L a*z)^3:=by
    calc
      _=exp (log (sinh (k L a*z)))^3:=by rw [←exp_nat_mul];norm_num
      _=_:=by rw [exp_log sp]
  rw [a1,a2]
  let x:=k L a*z
  let e:=exp (-2*x)
  have Eeq:E L a z=e:=by unfold E e x;congr 1;ring
  have ex:exp x*e=exp (-x):=by unfold e;rw [←exp_add];congr 1;ring
  have sh:sinh x=exp x*(1-e)/2:=by rw [sinh_eq,←ex];ring
  have ch:cosh x=exp x*(1+e)/2:=by rw [cosh_eq,←ex];ring
  have ep:e<1:=by unfold e;rw [←exp_zero,exp_lt_exp];linarith
  have t:exp x^2*e=1:=by
    unfold e
    rw [←exp_nat_mul,←exp_add,←exp_zero]
    congr 1
    norm_num
  change (a/L)^3*cosh x/sinh x^3=_
  rw [Eeq,ch,sh,corr]
  field_simp [(exp_pos x).ne', (sub_pos.mpr ep).ne']
  linear_combination -4*(1+e)*t
theorem ratio_warp {L a s t:ℝ}(lp:0<L)(ap:0<a)(tp:0<t)(ts:t<s):
    exp (ratioExponent L a s t)=exp (2*k L a*t)*(corr (E L a (s-t))/corr (E L a s)):=by
  have r:exp (ratioExponent L a s t)=warp3 L a (s-t)/warp3 L a s:=by
    unfold ratioExponent warp3
    rw [show 3*(AC L a (s-t)-AC L a s)=3*AC L a (s-t)-3*AC L a s by ring,exp_sub]
  have e:E L a (s-t)=E L a s*exp (2*k L a*t):=by
    unfold E;rw [←exp_add];congr 1;ring
  have nz:corr (E L a s)≠0:=by
    unfold corr E
    have p:exp (-2*k L a*s)<1:=by rw [←exp_zero,exp_lt_exp];nlinarith [mul_pos (kpos lp ap) (tp.trans ts)]
    positivity
  rw [r,actual_warp3 lp ap (sub_pos.mpr ts),actual_warp3 lp ap (tp.trans ts),e]
  field_simp [lp.ne',ap.ne',nz,(exp_pos _).ne',show E L a s≠0 from (exp_pos _).ne'] <;>ring
theorem kernel_tail {L a t:ℝ}(lp:0<L)(ap:0<a)(tp:0<t):
    Tendsto (fun s=>kernel L a s t) atTop (𝓝 (capKernel L a t)):=by
  have a1:=corr_tends (t:=t) lp ap
  have b1:=corr_tends (t:=0) lp ap
  simp only [sub_zero] at b1
  have q:=(a1.div b1 (by norm_num)).const_mul (exp (2*k L a*t))
  have v:Tendsto (fun s=>exp (ratioExponent L a s t)) atTop (𝓝 (exp (2*k L a*t))) :=by
    simp only [div_one,mul_one] at q
    apply q.congr'
    filter_upwards [eventually_gt_atTop t] with s hs
    exact (ratio_warp lp ap tp hs).symm
  have w:=((v.pow 2).sub_const 1).sqrt
  have d:0<exp (2*k L a*t)^2-1:=by
    have e:1<exp (2*k L a*t):=one_lt_exp_iff.mpr (by positivity [kpos lp ap])
    nlinarith
  have h:=(tendsto_const_nhds : Tendsto (fun _:ℝ=>(1:ℝ)) atTop (𝓝 1)).div w (sqrt_pos.mpr d).ne'
  change Tendsto (fun s=>1/sqrt (exp (ratioExponent L a s t)^2-1)) atTop (𝓝 (1/sqrt (exp (2*k L a*t)^2-1))) at h
  simpa [kernel,capKernel,←exp_nat_mul,show (↑2:ℝ)*(2*k L a*t)=4*k L a*t by ring,
    show ∀s:ℝ,(↑2:ℝ)*ratioExponent L a s t=2*ratioExponent L a s t by norm_num] using h
#print axioms actual_warp3
#print axioms ratio_warp
#print axioms kernel_tail
end AdS5CFT4.Moduli.RGWall.Disk.CB.Strip
