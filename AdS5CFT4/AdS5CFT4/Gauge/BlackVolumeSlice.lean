import AdS5CFT4.Gauge.NeutralScalarLorentz
/-! Homogeneous codimension-one spacelike volume surface in the
actual five-dimensional neutral black-D3 ingoing EF metric.
Dimensionless L=H=1. Its density r³√(2v'-Fv'²) is a volume,
not the codimension-two HRT area. The CV identification would
be a separate conjectural physical input. -/
noncomputable section
namespace AdS5CFT4.Gauge.BlackVolume
open Real Set Matrix
open AdS5CFT4.Gauge.NeutralScalar (F)
def mom(b:ℝ):ℝ:=sqrt (b*(1-b))
def rad(b x:ℝ):ℝ:=sqrt (sqrt (b+x))
def radD(b x:ℝ):ℝ:=1/(4*rad b x^3)
def discr(b x:ℝ):ℝ:=x*(x+2*b-1)
def EFvelocity(b x:ℝ):ℝ:=rad b x^6/(sqrt (discr b x)*(sqrt (discr b x)+mom b))
def volumeDensity(r w:ℝ):ℝ:=r^3*sqrt (2*w-F r*w^2)
def timeKernel(b x:ℝ):ℝ:=rad b x^3/(4*sqrt (discr b x)*(sqrt (discr b x)+mom b))
def volumeKernel(b x:ℝ):ℝ:=rad b x^3/(4*sqrt (discr b x))
theorem mom_pos {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1):0<mom b:=by
  unfold mom;apply sqrt_pos.mpr
  exact mul_pos (by linarith [hb.1]) (sub_pos.mpr hb.2)
theorem discr_pos {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0<x):0<discr b x:=by
  unfold discr
  exact mul_pos hx (by linarith [hb.1])
theorem rad_pos {b x:ℝ}(hb:0<b+x):0<rad b x:=by unfold rad;positivity
theorem rad_pow4 {b x:ℝ}(hb:0≤b+x):rad b x^4=b+x:=by
  unfold rad
  rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hb]
theorem radial_jet {b x:ℝ}(h:0<b+x):HasDerivAt (rad b) (radD b x) x:=by
  have A:=(((hasDerivAt_id' x).const_add b).sqrt h.ne').sqrt (sqrt_pos.mpr h).ne'
  apply A.congr_deriv
  unfold radD rad
  have S:0<sqrt (b+x):=sqrt_pos.mpr h
  have T:0<sqrt (sqrt (b+x)):=sqrt_pos.mpr S
  have E:sqrt (sqrt (b+x))^2=sqrt (b+x):=sq_sqrt S.le
  norm_num
  field_simp [S.ne',T.ne']
  linear_combination 4*E
theorem actual_discr {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0≤x):
    mom b^2+F (rad b x)*rad b x^6=discr b x:=by
  have H:0<b+x:=by linarith [hb.1]
  have Q:rad b x^4=b+x:=rad_pow4 H.le
  have A:rad b x≠0:=(rad_pos H).ne'
  have B:mom b^2=b*(1-b):=sq_sqrt (mul_nonneg (by linarith [hb.1]) (sub_nonneg.mpr hb.2.le))
  unfold F discr
  rw [B]
  calc
    _=b*(1-b)+(rad b x^4)^2-rad b x^4:=by field_simp [A] <;>ring
    _=_:=by rw [Q];ring
/-- Literal 4×4 induced metric on a homogeneous slice in EF
coordinates, time/areal coordinate tangent (w,1). -/
def induced(r w:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=diagonal ![2*w-F r*w^2,r^2,r^2,r^2]
theorem measured_volume {r w:ℝ}(hr:0<r)(hw:0≤2*w-F r*w^2):
    sqrt (induced r w).det=volumeDensity r w:=by
  unfold induced volumeDensity
  rw [det_diagonal]
  norm_num [Fin.prod_univ_succ]
  rw [show (2*w-F r*w^2)*(r^2*(r^2*r^2))=(r^3)^2*(2*w-F r*w^2) by ring]
  rw [sqrt_mul (sq_nonneg _),sqrt_sq (pow_nonneg hr.le _)]
theorem actual_spacelike {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0<x):
    2*EFvelocity b x-F (rad b x)*EFvelocity b x^2=rad b x^6/discr b x:=by
  have A:0<rad b x:=rad_pos (by linarith [hb.1])
  have S:0<discr b x:=discr_pos hb hx
  have P:0<mom b:=mom_pos hb
  have G:sqrt (discr b x)^2=discr b x:=sq_sqrt S.le
  have E:=actual_discr hb hx.le
  have H:F (rad b x)=(discr b x-mom b^2)/rad b x^6:=by
    apply (eq_div_iff (by positivity:rad b x^6≠0)).2
    linarith
  unfold EFvelocity
  rw [H,←G]
  simp only [sqrt_sq (sqrt_nonneg _)]
  field_simp [A.ne',(sqrt_pos.mpr S).ne',show sqrt (discr b x)+mom b≠0 by positivity] <;>ring
theorem actual_volume_time {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0<x):
    EFvelocity b x*radD b x=timeKernel b x∧
    volumeDensity (rad b x) (EFvelocity b x)*radD b x=volumeKernel b x:=by
  have A:0<rad b x:=rad_pos (by linarith [hb.1])
  have S:0<discr b x:=discr_pos hb hx
  have P:0<mom b:=mom_pos hb
  constructor
  · unfold EFvelocity radD timeKernel
    field_simp [A.ne',(sqrt_pos.mpr S).ne',show sqrt (discr b x)+mom b≠0 by positivity] <;>ring
  · unfold volumeDensity
    rw [actual_spacelike hb hx,Real.sqrt_div (by positivity),show rad b x^6=(rad b x^3)^2 by ring,
       sqrt_sq (pow_nonneg A.le _)]
    unfold volumeKernel radD
    field_simp [A.ne',(sqrt_pos.mpr S).ne'] <;>ring
theorem actual_killing_momentum {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0<x):
    HasDerivAt (volumeDensity (rad b x)) (mom b) (EFvelocity b x):=by
  have A:0<rad b x:=rad_pos (by linarith [hb.1])
  have S:0<discr b x:=discr_pos hb hx
  have P:0<mom b:=mom_pos hb
  have K:0<2*EFvelocity b x-F (rad b x)*EFvelocity b x^2:=by
    rw [actual_spacelike hb hx]
    positivity
  have V:=hasDerivAt_id' (EFvelocity b x)
  have H:=(((V.const_mul 2).sub ((V.pow 2).const_mul (F (rad b x)))).sqrt K.ne').const_mul (rad b x^3)
  apply H.congr_deriv
  simp only [Pi.sub_apply,Pi.pow_apply,id_eq,mul_one]
  norm_num
  rw [actual_spacelike hb hx,Real.sqrt_div (by positivity),show rad b x^6=(rad b x^3)^2 by ring,
    sqrt_sq (pow_nonneg A.le _)]
  have E:F (rad b x)=(discr b x-mom b^2)/rad b x^6:=by
    apply (eq_div_iff (by positivity:rad b x^6≠0)).2
    linarith [actual_discr hb hx.le]
  rw [E]
  unfold EFvelocity
  rw [←sq_sqrt S.le]
  simp only [sqrt_sq (sqrt_nonneg _)]
  field_simp [A.ne',(sqrt_pos.mpr S).ne',show sqrt (discr b x)+mom b≠0 by positivity] <;>ring
theorem max_momSq(b:ℝ):mom b^2≤1/4:=by
  unfold mom
  by_cases h:0≤b*(1-b)
  · rw [sq_sqrt h];nlinarith [sq_nonneg (b-1/2)]
  · rw [sqrt_eq_zero_of_nonpos (le_of_lt (not_le.mp h))]
    norm_num
theorem bottleneck_at_half:mom (1/2)=1/2:=by
  unfold mom
  norm_num [show (1/2:ℝ)*(1-1/2)=(1/2)^2 by norm_num,sqrt_sq (by norm_num:0≤(1/2:ℝ))]
#print axioms actual_discr
#print axioms measured_volume
#print axioms actual_killing_momentum
#print axioms actual_volume_time
#print axioms bottleneck_at_half
end AdS5CFT4.Gauge.BlackVolume
