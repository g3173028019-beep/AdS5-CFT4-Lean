import AdS5CFT4.Moduli.HMRebuiltStrip
/-! Quantitative width divergence and bounded difference from thermal
volume law for the actual static strip. UV cutoff is fixed until after
the wide limit. -/
noncomputable section
namespace AdS5CFT4.Moduli.HM.Strip
open Real Set Filter MeasureTheory
open scoped Topology Interval
def stripCore(a:ℝ):ℝ:=sqrt (1-a)
private theorem poly_bound {a x:ℝ}(ap:0≤a)(a1:a≤1)(xp:0≤x)(xa:x≤1):poly a x≤6:=by
  unfold poly
  have p(n:ℕ):a^n≤1:=pow_le_one₀ ap a1
  have q(n:ℕ):x^n≤1:=pow_le_one₀ xp xa
  have b(k l:ℕ):a^k*x^l≤1:=by simpa using mul_le_mul (p k) (q l) (pow_nonneg xp _) (by norm_num:0≤(1:ℝ))
  linarith only [p 5,q 5,b 4 1,b 3 2,b 2 3,b 1 4]
theorem width_barrier {a y:ℝ}(ah:3/4≤a)(a1:a<1)(lo:stripCore a≤y)(hi:y≤1/2):
    (1/36:ℝ)/y≤wd a y:=by
  have yc:0<stripCore a:=sqrt_pos.mpr (sub_pos.mpr a1)
  have yp:=yc.trans_le lo
  have y2:y^2≤1/4:=by nlinarith [pow_le_pow_left₀ yp.le hi 2]
  let x:=depthS a y
  have xl:1/2≤x:=by dsimp [x,depthS];linarith
  have xa:x≤a:=by dsimp [x,depthS];linarith [sq_nonneg y]
  have xh:x<1:=xa.trans_lt a1
  have xp:0<x:=by linarith
  have ap:0<a:=by linarith
  have f:0<sf x:=sub_pos.mpr (pow_lt_one₀ xp.le xh (by decide))
  have P:0<poly a x:=by unfold poly;positivity
  have SQ:(stripCore a)^2=1-a:=sq_sqrt (sub_nonneg.mpr a1.le)
  have d:1-x≤2*y^2:=by dsimp [x,depthS];linarith only [pow_le_pow_left₀ yc.le lo 2,SQ]
  have sf_b:sf x≤8*y^2:=by
    have e:1+x+x^2+x^3≤4:=by linarith [pow_le_one₀ xp.le xh.le (n:=2),pow_le_one₀ xp.le xh.le (n:=3)]
    have j:=mul_le_mul d e (by positivity :0≤1+x+x^2+x^3) (by positivity :0≤2*y^2)
    unfold sf;nlinarith only [j]
  have sf_s:sqrt (sf x)≤3*y:=by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt f.le];nlinarith [sq_nonneg y]
  have p_s:sqrt (poly a x)≤3:=by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by norm_num)).mp
    rw [sq_sqrt P.le];linarith [poly_bound ap.le a1.le xp.le xh.le]
  have N:1/4≤2*x^3:=by nlinarith only [pow_le_pow_left₀ (show 0≤(1:ℝ)/2 by norm_num) xl 3]
  have B:=mul_le_mul sf_s p_s (sqrt_nonneg _) (by positivity :0≤3*y)
  unfold wd;change (1/36:ℝ)/y ≤ 2*x^3/(sqrt (sf x)*sqrt (poly a x))
  apply (div_le_div_iff₀ yp (mul_pos (sqrt_pos.mpr f) (sqrt_pos.mpr P))).mpr
  nlinarith only [B,mul_nonneg (sub_nonneg.mpr N) yp.le]
theorem core_shrink:Tendsto stripCore (𝓝[<] 1) (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have C:Continuous stripCore:=by unfold stripCore;fun_prop
    simpa [stripCore] using C.continuousAt (x:=1).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with a (ha:a<1);exact sqrt_pos.mpr (sub_pos.mpr ha)
theorem width_unbounded {ε:ℝ}(ep:0<ε)(eh:ε≤1/2):
    Tendsto (fun a=>halfWidth a ε) (𝓝[<] 1) atTop:=by
  have lower:∀ᶠ a:ℝ in 𝓝[<] 1,3/4<a:= (eventually_gt_nhds (show (3:ℝ)/4<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have tend:=tendsto_neg_atTop_iff.mpr (tendsto_log_nhdsGT_zero.comp core_shrink)
  have g: Tendsto (fun a=>(log (1/2)-log (stripCore a))/36) (𝓝[<] 1) atTop:=
    (((tendsto_atTop_add_const_left atTop (log (1/2)) tendsto_id).comp tend).atTop_div_const (by norm_num))
  apply tendsto_atTop_mono' _ _ g
  filter_upwards [lower,self_mem_nhdsWithin,(tendsto_nhdsWithin_iff.mp core_shrink).1.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with a al (a1:a<1) core
  have ae:ε<a:=by linarith
  have cp:0<stripCore a:=sqrt_pos.mpr (sub_pos.mpr a1)
  have capB:1/2≤cap a ε:=by
    apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp
    change (1/2:ℝ)^2≤sqrt (a-ε)^2
    rw [sq_sqrt (sub_nonneg.mpr ae.le)];linarith
  have W:=width_cont ep ae a1
  have iz:IntervalIntegrable (wd a) volume 0 (cap a ε):=W.intervalIntegrable_of_Icc (sqrt_nonneg _)
  have i:IntervalIntegrable (fun y:ℝ=>(1/36:ℝ)/y) volume (stripCore a) (1/2):=
    (continuousOn_const.div continuousOn_id (fun y hy=> (cp.trans_le hy.1).ne') :
      ContinuousOn (fun y:ℝ=>(1/36:ℝ)/y) (Icc (stripCore a) (1/2))).intervalIntegrable_of_Icc core.le
  have z:IntervalIntegrable (wd a) volume (stripCore a) (1/2):= (W.mono (show Icc (stripCore a) (1/2:ℝ)⊆Icc 0 (cap a ε) from fun y hy=>⟨cp.le.trans hy.1,hy.2.trans capB⟩)).intervalIntegrable_of_Icc core.le
  have m:=intervalIntegral.integral_mono_on core.le i z (fun y hy=>width_barrier al.le a1 hy.1 hy.2)
  have l:=intervalIntegral.integral_mono_interval cp.le core.le capB (show 0≤ᵐ[volume.restrict (Ioc (0:ℝ) (cap a ε))] wd a by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have h:=physical_root ep ae a1 ⟨hy.1.le,hy.2⟩
    unfold wd;positivity [ep.trans_le h.1]) iz
  have m2:=m.trans l;change _≤halfWidth a ε at m2
  simp_rw [div_eq_mul_inv] at m2
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos cp (by norm_num),log_div (by norm_num) cp.ne'] at m2
  linarith
theorem finite_strip_diff {a ε:ℝ}(ep:0<ε)(eh:ε≤1/2)(ah:3/4≤a)(a1:a<1):
    0≤halfArea a ε-(1/a^3)*halfWidth a ε ∧
    halfArea a ε-(1/a^3)*halfWidth a ε≤48/ε^3:=by
  have ae:ε<a:=by linarith
  have ap:0<a:=by linarith
  have c:0≤cap a ε:=sqrt_nonneg _
  have c1:cap a ε≤1:=by unfold cap;rw [←sqrt_one];exact sqrt_le_sqrt (show a-ε≤1 by linarith)
  have A:= (area_cont ep ae a1).intervalIntegrable_of_Icc (μ:=volume) c
  have W:= (width_cont ep ae a1).intervalIntegrable_of_Icc (μ:=volume) c
  have diff(y:ℝ)(hy:y∈Icc 0 (cap a ε)):
      0≤ad a y-(1/a^3)*wd a y ∧ ad a y-(1/a^3)*wd a y≤48/ε^3:=by
    have P:=physical_root ep ae a1 hy
    let x:=depthS a y
    have xp:0<x:=ep.trans_le P.1
    have xh:x≤1:=P.2.1.trans a1.le
    have yp:=hy.1
    have y1:=hy.2.trans c1
    have fs:0<sqrt (sf x):=sqrt_pos.mpr P.2.2.1
    have ps:0<sqrt (poly a x):=sqrt_pos.mpr P.2.2.2
    have id:ad a y-(1/a^3)*wd a y=2*y^2*sqrt (poly a x)/(a^3*x^3*sqrt (sf x)):=by
      unfold ad wd
      change 2*a^3/(x^3*sqrt (sf x)*sqrt (poly a x))-1/a^3*(2*x^3/(sqrt (sf x)*sqrt (poly a x)))=_
      field_simp [ap.ne',xp.ne',fs.ne',ps.ne']
      rw [sq_sqrt P.2.2.2.le,show a^6-x^6=y^2*poly a x from root_poly a y] <;>ring
    rw [id]
    constructor
    · positivity
    · have wy:y≤sqrt (sf x):=by
        apply (sq_le_sq₀ yp (sqrt_nonneg _)).mp
        rw [sq_sqrt P.2.2.1.le]
        have w:x^4≤x:=by
          have K:=pow_le_one₀ xp.le xh (n:=3)
          nlinarith only [mul_le_mul_of_nonneg_left K xp.le]
        unfold sf
        have xx:x=a-y^2:=rfl
        linarith only [w,xx,a1]
      have polB:sqrt (poly a x)≤3:=by
        apply (sq_le_sq₀ ps.le (by norm_num)).mp;rw [sq_sqrt P.2.2.2.le];linarith [poly_bound ap.le a1.le xp.le xh]
      have ac:(1/8:ℝ)≤a^3:=by nlinarith only [pow_le_pow_left₀ (show 0≤(1:ℝ)/2 by norm_num) (show 1/2≤a by linarith) 3]
      have xc:=pow_le_pow_left₀ ep.le P.1 3
      have g:ε^3/8*y≤a^3*x^3*sqrt (sf x):=by
        have q:=mul_le_mul ac xc (pow_nonneg ep.le _) (pow_nonneg ap.le _)
        nlinarith only [mul_le_mul (show ε^3/8≤a^3*x^3 by linarith [q]) wy yp (show 0≤a^3*x^3 by positivity)]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have num:=mul_le_mul_of_nonneg_left polB (show 0≤2*y^2 by positivity)
      have yy:=mul_nonneg (sub_nonneg.mpr y1) yp
      nlinarith only [num,yy,mul_le_mul_of_nonneg_left g (by norm_num:0≤(48:ℝ)),mul_le_mul_of_nonneg_left (show 2*y^2*sqrt (poly a x)≤6*y by nlinarith only [num,yy]) (pow_nonneg ep.le 3)]
  have eq:halfArea a ε-(1/a^3)*halfWidth a ε=(∫y in (0:ℝ)..cap a ε,ad a y-(1/a^3)*wd a y):=by
    rw [halfArea,halfWidth,intervalIntegral.integral_sub A (W.const_mul _),intervalIntegral.integral_const_mul]
  rw [eq]
  constructor
  · exact intervalIntegral.integral_nonneg c (fun y hy=>(diff y hy).1)
  · have j:=intervalIntegral.integral_mono_on c (A.sub (W.const_mul _)) (intervalIntegrable_const (c:=48/ε^3)) (fun y hy=>(diff y hy).2)
    rw [intervalIntegral.integral_const] at j
    simp only [sub_zero,smul_eq_mul] at j
    exact j.trans (by simpa using mul_le_mul_of_nonneg_right c1 (show 0≤48/ε^3 by positivity))
theorem wide_volume {ε:ℝ}(ep:0<ε)(eh:ε≤1/2):
    Tendsto (fun a=>halfArea a ε/halfWidth a ε) (𝓝[<] 1) (𝓝 1):=by
  have w:=width_unbounded ep eh
  have h:∀ᶠ a:ℝ in 𝓝[<] 1,3/4<a:=(eventually_gt_nhds (show (3:ℝ)/4<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have K:Tendsto (fun a:ℝ=>(1:ℝ)/a^3) (𝓝[<] 1) (𝓝 1):=by
    have C:ContinuousAt (fun a:ℝ=>1/a^3) 1:=by fun_prop (disch:=norm_num)
    simpa using C.tendsto.mono_left nhdsWithin_le_nhds
  have r:Tendsto (fun a=>(halfArea a ε-(1/a^3)*halfWidth a ε)/halfWidth a ε) (𝓝[<] 1) (𝓝 0):=by
    apply squeeze_zero' _ _ (show Tendsto (fun a=>(48/ε^3)/halfWidth a ε) _ (𝓝 0) from tendsto_const_nhds.div_atTop w)
    · filter_upwards [h,self_mem_nhdsWithin,w.eventually_gt_atTop 0] with a al (au:a<1) p
      exact div_nonneg (finite_strip_diff ep eh al.le au).1 p.le
    · filter_upwards [h,self_mem_nhdsWithin,w.eventually_gt_atTop 0] with a al (au:a<1) p
      exact div_le_div_of_nonneg_right (finite_strip_diff ep eh al.le au).2 p.le
  have j:=r.add K;simp only [zero_add] at j
  apply j.congr';filter_upwards [w.eventually_gt_atTop 0] with a p
  change (halfArea a ε-(1/a^3)*halfWidth a ε)/halfWidth a ε+1/a^3=halfArea a ε/halfWidth a ε
  field_simp [p.ne'] <;>ring
#print axioms width_unbounded
#print axioms wide_volume
end AdS5CFT4.Moduli.HM.Strip
