import AdS5CFT4.Gauge.KerrHydroFGIntegral
/-! Actual FG fourth-order state coefficient using the physical
radial map. No formal inversion of the radial series; vacuum factor
identity cancels the lower orders exactly. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHydro
open Real Filter Set MeasureTheory
open scoped Topology Interval
def expMean(x:ℝ):ℝ:=∫t in (0:ℝ)..1,exp (2*x*t)
theorem mean_exact(x:ℝ):exp (2*x)-1=2*x*expMean x:=by
  have D(t:ℝ):HasDerivAt (fun t=>exp (2*x*t)) (2*x*exp (2*x*t)) t:=by
    convert (((hasDerivAt_id' t).const_mul (2*x)).exp) using 1 <;>ring
  have C:Continuous (fun t:ℝ=>2*x*exp (2*x*t)):=by fun_prop
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D t) (C.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at E
  simpa [expMean] using E.symm
theorem mean_limit:Tendsto expMean (𝓝 0) (𝓝 1):=by
  have E:∀x:ℝ,exp (-2*|x|)≤expMean x ∧ expMean x≤exp (2*|x|):=by
    intro x
    have C:Continuous (fun t:ℝ=>exp (2*x*t)):=by fun_prop
    have bounds(t:ℝ)(ht:t∈Icc (0:ℝ) 1):-2*|x|≤2*x*t ∧ 2*x*t≤2*|x|:=by
      have P:|x*t|≤|x|:=by rw [abs_mul,abs_of_nonneg ht.1];exact mul_le_of_le_one_right (abs_nonneg _) ht.2
      have Q:=abs_le.mp (show |x*t|≤|x| from P)
      constructor <;> linarith [Q.1,Q.2]
    constructor
    · have L:=intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (intervalIntegrable_const (c:=exp (-2*|x|)))
        (C.intervalIntegrable 0 1) (fun t ht=>exp_le_exp.mpr (bounds t ht).1)
      simpa [expMean] using L
    · have L:=intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (C.intervalIntegrable 0 1)
        (intervalIntegrable_const (c:=exp (2*|x|))) (fun t ht=>exp_le_exp.mpr (bounds t ht).2)
      simpa [expMean] using L
  have A:Tendsto (fun x:ℝ=>exp (-2*|x|)) (𝓝 0) (𝓝 1):=by
    have C:Continuous (fun x:ℝ=>exp (-2*|x|)):=by fun_prop
    simpa using C.continuousAt (x:=(0:ℝ)).tendsto
  have B:Tendsto (fun x:ℝ=>exp (2*|x|)) (𝓝 0) (𝓝 1):=by
    have C:Continuous (fun x:ℝ=>exp (2*|x|)):=by fun_prop
    simpa using C.continuousAt (x:=(0:ℝ)).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le A B (fun x=>(E x).1) (fun x=>(E x).2)
theorem scale_square_limit(m b:ℝ):Tendsto (fun y=>(scale m b y^2-1)/y^4) (𝓝[>] (0:ℝ)) (𝓝 (a m b/4)):=by
  have M:=mean_limit.comp (J_zero_limit m b)
  have E:=((J_limit m b).const_mul 2).mul M
  have A:2*(a m b/8)*1=a m b/4:=by ring
  rw [A] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
  have hp:0<y:=hy
  have H:scale m b y^2=exp (2*J m b y):=by unfold scale;rw [←exp_nat_mul];norm_num
  rw [H,mean_exact (J m b y)]
  simp only [Function.comp_apply]
  field_simp [hp.ne'] <;>ring
theorem scale_limit(m b:ℝ):Tendsto (scale m b) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have T:=Real.continuous_exp.continuousAt.tendsto.comp (J_zero_limit m b)
  change Tendsto (scale m b) _ (𝓝 (exp 0)) at T
  simpa only [exp_zero] using T
def k(y:ℝ):ℝ:=2/(1+root0 y)
private theorem one_plus_root0_ne(y:ℝ):1+root0 y≠0:=by
  have H:0≤root0 y:=sqrt_nonneg _
  linarith
theorem k_limit:Tendsto k (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have C:Continuous k:=by
    unfold k
    exact continuous_const.div (root0_cont.const_add 1) one_plus_root0_ne
  have T:=(C.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have Z:k 0=1:=by norm_num [k,root0]
  simpa only [Z] using T
theorem fg_ratio(m b:ℝ):Tendsto (fun y=>fg m b y/y) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have T:=k_limit.mul (scale_limit m b)
  rw [one_mul] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
  have hp:0<y:=hy
  unfold fg z0 k
  field_simp [hp.ne'] <;>ring
theorem z0_limit:Tendsto z0 (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have C:Continuous z0:=by
    unfold z0
    exact (continuous_const.mul continuous_id).div (root0_cont.const_add 1) one_plus_root0_ne
  have T:=(C.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have Z:z0 0=0:=by norm_num [z0,root0]
  simpa only [Z] using T
theorem exact_scalar_remainder {m b y:ℝ}(hy:0<y):
    (fg m b y)^2/y^2-(1-(fg m b y)^2/2+(fg m b y)^4/16)=
      (scale m b y^2-1)*(k y^2+z0 y^2/2-z0 y^4*(scale m b y^2+1)/16):=by
  have Z:z0 y=y*k y:=by unfold z0 k;ring
  have V:k y^2=(1-z0 y^2/4)^2:=vacuum_identity y
  have K:fg m b y^2/y^2 = k y^2*scale m b y^2:=by
    unfold fg
    rw [Z]
    field_simp [hy.ne']
  rw [K]
  unfold fg
  linear_combination V
theorem fg_scalar_coefficient(m b:ℝ):Tendsto
    (fun y=>((fg m b y)^2/y^2-(1-(fg m b y)^2/2+(fg m b y)^4/16))/(fg m b y)^4)
    (𝓝[>] (0:ℝ)) (𝓝 (a m b/4)):=by
  have S:=scale_square_limit m b
  have X:=scale_limit m b
  have K:=k_limit
  have Z:=z0_limit
  have B:=((K.pow 2).add ((Z.pow 2).div_const 2)).sub
    (((Z.pow 4).mul ((X.pow 2).add_const 1)).div_const 16)
  have R: (1:ℝ)^2+0^2/2-0^4*(1^2+1)/16=1:=by norm_num
  rw [R] at B
  have D:=(fg_ratio m b).pow 4
  have T:=(S.mul B).div D (by norm_num: (1:ℝ)^4≠0)
  norm_num at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
  have hp:0<y:=hy
  rw [exact_scalar_remainder hp]
  change ((scale m b y^2-1)/y^4*(k y^2+z0 y^2/2-z0 y^4*(scale m b y^2+1)/16))/(fg m b y/y)^4=_
  field_simp [hp.ne',(fg_positive hp).ne'] <;>ring
def fgSource(v w:Tangent):ℝ:= -(background v w)/2-v 0*w 0
def fgResponse(m b:ℝ)(v w:Tangent):ℝ:=
  (1/16+a m b/4)*background v w+m*oneform b v*oneform b w
theorem actual_FG_response {m b:ℝ}(hm:0≤m)(v w:Tangent):
    Tendsto (fun y=>((fg m b y)^2/y^2*compactInduced m b y v w-background v w-
      (fg m b y)^2*fgSource v w)/(fg m b y)^4)
      (𝓝[>] (0:ℝ)) (𝓝 (fgResponse m b v w)):=by
  have A:=fg_scalar_coefficient m b
  have B:=(A.add_const (1/16)).mul_const (background v w)
  have C:=((fg_ratio m b).pow 2).inv₀ (by norm_num:(1:ℝ)^2≠0)
  have D:=C.const_mul (m*oneform b v*oneform b w)
  have T:=B.add D
  have E:(a m b/4+1/16)*background v w+m*oneform b v*oneform b w*((1:ℝ)^2)⁻¹=fgResponse m b v w:=by unfold fgResponse;ring
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
  have hp:0<y:=hy
  rw [actual_rank_one (positive_squash hm y)]
  unfold fgSource
  field_simp [hp.ne',(fg_positive hp).ne'] <;>ring
#print axioms actual_FG_response
end AdS5CFT4.Gauge.KerrHydro
