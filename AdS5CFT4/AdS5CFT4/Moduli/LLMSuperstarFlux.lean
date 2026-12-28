import AdS5CFT4.Moduli.LLMSuperstarField
import AdS5CFT4.Moduli.LLMFluxEdgeData
import AdS5CFT4.Moduli.D3GlobalProfile
/-! Actual oriented magnetic LLM two-form flux for the gray
disk on the positive-height cutoff sheet and its boundary
limit. Since the gray boundary is singular these are limiting
integrals, not claims of a smooth topological cycle. Flux area
normalization agrees with the independent AdS5×S5 D3 charge. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Superstar
open Real Set Filter MeasureTheory Metric
open scoped Topology Interval

def source(q r y:ℝ):ℝ:=fill q*(Flux.slope (rad q) r y-2*(diskZ (rad q) r y-1/2))
def magneticBt(y z:ℝ):ℝ:=-(y^2/4)*((1-2*z)/(1+2*z))
def magPotential(q r y:ℝ):ℝ:=magneticBt y (greyZ q r y)*greyV q r y
def magPolar(q y r:ℝ):ℝ:= -deriv (fun s=>magPotential q s y) r+
    r/4*y^3*deriv (fun s=>(greyZ q r s-1/2)/s^2) y
def fivePeriod(gs q y:ℝ):ℝ:=(4/gs)*(∫_:ℝ in 0..2*Real.pi,(1:ℝ))*
     Global.area3.real univ*(∫r in 0..rad q,magPolar q y r)

theorem rad_pos{q:ℝ}(Q:0≤q):0<rad q:=by unfold rad;positivity
theorem fill_pos{q:ℝ}(Q:0≤q):0<fill q:=by unfold fill;positivity
theorem fill_le_one{q:ℝ}(Q:0≤q):fill q≤1:=by unfold fill;apply div_le_one_of_le₀ <;>linarith

theorem grey_range{q r y:ℝ}(Q:0≤q)(Y:0<y):
    -(1/2)<greyZ q r y ∧ greyZ q r y<1/2:=by
  obtain ⟨A,B⟩:=disk_range (rad_pos Q) Y r
  have P:=fill_pos Q
  have U:=fill_le_one Q
  unfold greyZ
  constructor
  · nlinarith only [mul_pos P (show 0<1/2+diskZ (rad q) r y by linarith),
       mul_nonneg (sub_nonneg.mpr U) (show 0≤1 by norm_num)]
  · exact sub_lt_self _ (mul_pos P (sub_pos.mpr B))

theorem source_jet{q y:ℝ}(Q:0≤q)(Y:0<y)(r:ℝ):
    HasDerivAt (fun s=>(greyZ q r s-1/2)/s^2) (source q r y/y^3) y:=by
  have A:=((((Flux.height_jet (rad_pos Q) Y r).const_sub (1/2:ℝ)).const_mul (fill q)).const_sub (1/2:ℝ))
  have A':HasDerivAt (greyZ q r) (fill q*Flux.dyZ (rad q) r y) y:=by
    convert A using 1
    all_goals first | rfl | (funext s;unfold greyZ;dsimp;ring) | ring
  apply ((A'.sub_const (1/2:ℝ)).fun_div ((hasDerivAt_id' y).fun_pow 2) (pow_ne_zero _ Y.ne')).congr_deriv
  unfold source Flux.slope greyZ
  field_simp [Y.ne'] <;>ring

theorem source_bound{q y:ℝ}(Q:0≤q)(Y:0<y)(r:ℝ):|source q r y|≤5/2:=by
  have A:=abs_le.mp (Flux.slope_bound (rad_pos Q) Y r)
  have B:=disk_range (rad_pos Q) Y r
  have F:=fill_pos Q
  have U:=fill_le_one Q
  unfold source
  rw [abs_mul,abs_of_pos F]
  have D:|Flux.slope (rad q) r y-2*(diskZ (rad q) r y-1/2)|≤5/2:=by apply abs_le.mpr;constructor <;>linarith [A.1,A.2,B.1,B.2]
  exact (mul_le_mul_of_nonneg_left D F.le).trans (by linarith)

theorem source_interior{q r:ℝ}(Q:0≤q)(P:0≤r)(R:r<rad q):
    Tendsto (source q r) (𝓝[>] (0:ℝ)) (𝓝 (2*fill q)):=by
  have A:=(Flux.slope_off (rad_pos Q) P R.ne).1
  have B:=disk_boundary (rad_pos Q) P R.ne
  rw [if_pos R] at B
  have D:=((A.sub ((B.sub_const (1/2:ℝ)).const_mul 2)).const_mul (fill q))
  convert D using 1
  · rfl
  · ring

theorem radial_disc_smooth{q y:ℝ}(Q:0≤q)(Y:0<y):ContDiff ℝ 1 (fun r=>disc (rad q) r y):=by
  unfold disc B
  apply ContDiff.sqrt
  · fun_prop
  · intro r;positivity [rad_pos Q]

theorem mag_smooth{q y:ℝ}(Q:0≤q)(Y:0<y):ContDiff ℝ 1 (fun r=>magPotential q r y):=by
  have D:=radial_disc_smooth Q Y
  have DN(r:ℝ):disc (rad q) r y≠0:=(disc_pos (rad_pos Q) Y r).ne'
  have Z:ContDiff ℝ 1 (fun r=>greyZ q r y):=by unfold greyZ diskZ B;fun_prop (disch:=first | exact fun r=>mul_ne_zero two_ne_zero (DN r) | assumption)
  have V:ContDiff ℝ 1 (fun r=>greyV q r y):=by unfold greyV diskV A;fun_prop (disch:=assumption)
  have N(r:ℝ):1+2*greyZ q r y≠0:=by have Z:=grey_range Q Y (r:=r);linarith [Z.1]
  unfold magPotential magneticBt
  fun_prop (disch:=assumption)

theorem source_continuous{q y:ℝ}(Q:0≤q)(Y:0<y):Continuous (fun r=>source q r y):=by
  have D:Continuous (fun r=>disc (rad q) r y):=(radial_disc_smooth Q Y).continuous
  have DN(r:ℝ):disc (rad q) r y≠0:=(disc_pos (rad_pos Q) Y r).ne'
  unfold source Flux.slope Flux.dyZ diskZ B
  fun_prop (disch:=first | exact fun r=>mul_ne_zero two_ne_zero (DN r) | exact fun r=>pow_ne_zero _ (DN r) | assumption)

theorem actual_fixed_height_flux{q y:ℝ}(Q:0≤q)(Y:0<y):
    (∫r in 0..rad q,magPolar q y r)=magPotential q 0 y-magPotential q (rad q) y+
    (∫r in 0..rad q,r*source q r y)/4:=by
  let p:=fun r=>magPotential q r y
  have S:=mag_smooth Q Y
  have dp:Continuous (deriv p):=S.continuous_deriv (by norm_num)
  have cc:=source_continuous Q Y
  have C:Continuous (fun r=>r*source q r y/4):=by fun_prop
  have E(r:ℝ):magPolar q y r= -deriv p r+r*source q r y/4:=by
    rw [magPolar,(source_jet Q Y r).deriv]
    field_simp [Y.ne'] <;>ring
  simp_rw [E]
  rw [intervalIntegral.integral_add (f:=fun r=> -deriv p r) (g:=fun r=>r*source q r y/4) (dp.neg.intervalIntegrable _ _) (C.intervalIntegrable _ _),
    intervalIntegral.integral_neg,intervalIntegral.integral_deriv_eq_sub (fun x _=>(S.differentiable (by norm_num)).differentiableAt) (dp.intervalIntegrable _ _)]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  ring

theorem axis_mag_zero(q y:ℝ)(Q:0≤q)(Y:0<y):magPotential q 0 y=0:=by
  have D:disc (rad q) 0 y=(rad q)^2+y^2:=by
    unfold disc B
    rw [show ((0:ℝ)^2+y^2-rad q^2)^2+4*y^2*rad q^2=(rad q^2+y^2)^2 by ring,sqrt_sq (by positivity)]
  have E:diskV (rad q) 0 y=0:=by
    unfold diskV A
    rw [D]
    have P:0<rad q^2+y^2:=by positivity
    field_simp [P.ne'] <;>ring
  simp [magPotential,greyV,E]

theorem grey_edge_limit{q:ℝ}(Q:0≤q):
    Tendsto (magPotential q (rad q)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  obtain ⟨Z,V⟩:=Flux.on_edge (rad_pos Q)
  have A:Tendsto (greyZ q (rad q)) (𝓝[>] (0:ℝ)) (𝓝 (1/2-fill q/2)):=by
    have L:=((Z.const_sub (1/2:ℝ)).const_mul (fill q)).const_sub (1/2:ℝ)
    convert L using 1
    · rfl
    · congr 1;ring
  have B:Tendsto (fun y=>y*greyV q (rad q) y) (𝓝[>] (0:ℝ)) (𝓝 (fill q*(rad q/2))):=by
    convert V.const_mul (fill q) using 1
    funext y;unfold greyV;ring
  have Y:Tendsto (fun y:ℝ=>y) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have P:2-fill q≠0:=by linarith [fill_le_one Q]
  have C:=((A.const_mul 2).const_sub (1:ℝ)).div ((A.const_mul 2).const_add (1:ℝ))
     (by convert P using 1;ring)
  have L:=(((Y.mul B).mul C).div_const 4).neg
  convert L using 1
  · funext y;unfold magPotential magneticBt;simp only [Pi.div_apply];ring
  · ring

theorem radial_integral_limit{q:ℝ}(Q:0≤q):
    Tendsto (fun y=>∫r in 0..rad q,r*source q r y) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have RP:=rad_pos Q
  have E:(∫r in 0..rad q,r*(2*fill q))=1:=by
    rw [intervalIntegral.integral_mul_const,integral_id]
    have R2:rad q^2=1+q:=sq_sqrt (by positivity)
    simp only [zero_pow (by decide:2≠0),sub_zero]
    rw [R2]
    unfold fill
    field_simp [show 1+q≠0 by positivity] <;>ring
  rw [←E]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>3*rad q)
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y Y
    exact (continuous_id.mul (source_continuous Q Y)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y Y
    filter_upwards with r;intro R
    rw [uIoc_of_le RP.le] at R
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos R.1]
    calc
      _≤r*(5/2):=mul_le_mul_of_nonneg_left (source_bound Q Y r) R.1.le
      _≤3*rad q:=by linarith [R.2,RP]
  · exact intervalIntegrable_const
  · filter_upwards [volume.ae_ne (rad q)] with r ne;intro R
    rw [uIoc_of_le RP.le] at R
    exact (source_interior Q R.1.le (lt_of_le_of_ne R.2 ne)).const_mul r

theorem actual_gray_D3_period{q:ℝ}(Q:0≤q)(gs:ℝ):
    Tendsto (fivePeriod gs q) (𝓝[>] (0:ℝ)) (𝓝 (4*Real.pi^3/gs)):=by
  have A: Tendsto (fun y=>magPotential q 0 y) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y Y
    exact (axis_mag_zero q y Q Y).symm
  have L:=(A.sub (grey_edge_limit Q)).add ((radial_integral_limit Q).div_const 4)
  have B:Tendsto (fun y=>∫r in 0..rad q,magPolar q y r) (𝓝[>] (0:ℝ)) (𝓝 (1/4)):=by
    apply (show Tendsto _ _ (𝓝 (1/4:ℝ)) from by simpa using L).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y Y
    exact (actual_fixed_height_flux Q Y).symm
  unfold fivePeriod
  rw [Global.unit3_area]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  convert B.const_mul (4/gs*(2*Real.pi)*(2*Real.pi^2)) using 1
  all_goals first | (congr 1;ring) | (funext y;ring)

#print axioms actual_fixed_height_flux
#print axioms radial_integral_limit
#print axioms actual_gray_D3_period
end AdS5CFT4.Moduli.LLM.Superstar
