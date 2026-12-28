import AdS5CFT4.Moduli.SphereSTUDualLimit
/-! Distinguish the varying-J grand-canonical trial from a
single fixed J. At every fixed canonical p in L=1 units,
the actual static radial energy instead grows as +r²/2
even when χ>1. Thus the grand-canonical unboundedness theorem
is not an escaping radial trajectory at fixed angular charge. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUDualProbe
open Real SphereSTUOne Filter Set
open scoped Topology

def farg(q h p r:ℝ):ℝ:=
  (1+(1-mAt 1 q h/r^2)*t q r)*(1+(p-aAt 1 q h)^2*t q r/r^4)
def froot(q h p r:ℝ):ℝ:=sqrt (farg q h p r)
def fUV(q h p r:ℝ):ℝ:=
 (1-mAt 1 q h/r^2)*(r^2/(r^2+q))+
  (p-aAt 1 q h)^2*t q r/r^2*(1+(1-mAt 1 q h/r^2)*t q r)

theorem fixed_arg_eq{q h r:ℝ}(qp:0≤q)(hp:0<h)(hr:h<r)(p:ℝ):
    farg q h p r=
    (f 1 (mAt 1 q h) q r/H q r/r^2)*(1+(p-shift 1 q h)^2/(H q r*r^6)):=by
  have rp:=hp.trans hr
  have P:=H_pos qp rp
  have B:=denom_pos qp rp
  unfold farg f H shift t
  norm_num
  field_simp [rp.ne',P.ne',B.ne'] <;>ring
theorem fixed_arg_positive{q h r:ℝ}(qp:0≤q)(hp:0<h)(hr:h<r)(p:ℝ):0<farg q h p r:=by
  rw [fixed_arg_eq qp hp hr]
  have rp:=hp.trans hr
  positivity [exterior_positive one_pos hp hr qp,H_pos qp (hp.trans hr)]
theorem fixed_sqrt{q h r:ℝ}(qp:0≤q)(hp:0<h)(hr:h<r)(p:ℝ):
    sqrt (f 1 (mAt 1 q h) q r/H q r)*massEff 1 q h r p=r^4*froot q h p r:=by
  have rp:=hp.trans hr
  have P:=H_pos qp rp
  have F:=exterior_positive one_pos hp hr qp
  have E:=fixed_arg_positive qp hp hr p
  unfold massEff B froot
  simp only [one_pow,one_mul]
  rw [←sqrt_mul (div_pos F P).le]
  symm
  apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
  rw [mul_pow,sq_sqrt E.le,sq_sqrt (by positivity)]
  rw [fixed_arg_eq qp hp hr]
  have rp:=hp.trans hr
  field_simp [rp.ne',P.ne'] <;>ring

theorem fixed_UV_exact{q h r:ℝ}(qp:0≤q)(hp:0<h)(hr:h<r)(p:ℝ):
    r^2*(froot q h p r-1)=fUV q h p r/(1+froot q h p r):=by
  have P:0<froot q h p r:=sqrt_pos.mpr (fixed_arg_positive qp hp hr p)
  have rp:=hp.trans hr
  apply (eq_div_iff (show 1+froot q h p r≠0 by positivity)).mpr
  have E:froot q h p r^2=farg q h p r:=sq_sqrt (fixed_arg_positive qp hp hr p).le
  calc
    _=r^2*(froot q h p r^2-1):=by ring
    _=_:=by rw [E];unfold farg fUV t;field_simp [rp.ne',(denom_pos qp rp).ne'] <;>ring

theorem farg_limit(q h p:ℝ):Tendsto (farg q h p) atTop (𝓝 1):=by
  have I:=(invr2_zero.const_mul (mAt 1 q h)).const_sub 1
  have A:=((I.mul (t_limit q)).const_add 1)
  have C:=(((t_limit q).const_mul ((p-aAt 1 q h)^2)).mul (invr2_zero.pow 2)).const_add 1
  convert A.mul C using 1
  · funext r;unfold farg;ring
  · norm_num
theorem fUV_limit{q:ℝ}(qp:0≤q)(h p:ℝ):Tendsto (fUV q h p) atTop (𝓝 1):=by
  have I:=(invr2_zero.const_mul (mAt 1 q h)).const_sub 1
  have A:=I.mul (radius_ratio qp)
  have C:=(((t_limit q).const_mul ((p-aAt 1 q h)^2)).mul invr2_zero).mul
    ((I.mul (t_limit q)).const_add 1)
  convert A.add C using 1
  · funext r;unfold fUV;ring
  · norm_num

theorem fixed_static_UV{q h:ℝ}(qp:0≤q)(hp:0<h)(p:ℝ):
    Tendsto (fun r=>reducedEnergy 1 q h r 0 p/r^2) atTop (𝓝 (1/2)):=by
  have W:Tendsto (froot q h p) atTop (𝓝 1):=by
    change Tendsto (fun z=>sqrt (farg q h p z)) _ _
    simpa using (farg_limit q h p).sqrt
  have A:=(fUV_limit qp h p).div (W.const_add 1) (by norm_num)
  have B:=invr2_zero.const_mul (h^4)
  have C:=((physical_source 1 h q).mul invr2_zero).const_mul (p-shift 1 q h)
  have D:=(A.add B).sub C
  norm_num at D
  apply D.congr'
  filter_upwards [eventually_gt_atTop h] with r hr
  have rp:=hp.trans hr
  rw [static_energy_formula,fixed_sqrt qp hp hr]
  unfold Ct gauge
  norm_num
  rw [←fixed_UV_exact qp hp hr]
  field_simp [rp.ne'] <;>ring

#print axioms fixed_UV_exact
#print axioms fixed_static_UV
end AdS5CFT4.Moduli.SphereSTUDualProbe
