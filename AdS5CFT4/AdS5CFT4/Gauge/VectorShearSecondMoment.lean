import AdS5CFT4.Gauge.VectorSourceRegularity

/-! # The D3 dimension-specific diffusion correction: the radial moment

The first correction to the eigenfunction is the actual kernel applied to
the constant profile. Its two moments combine by radial integration by parts;
what remains is the original integral of t³/(1+t²), not a fitted log 2. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorSource
open Real Set Filter MeasureTheory VectorShear
open ShearVolterra (Seg clip clipC)
open scoped Topology Interval

private theorem Aone (x : Seg) : A (1:S) x=1/4 := by
  change (∫ t in (0:ℝ)..1,(clip t:ℝ)^3*1)=_
  rw [intervalIntegral.integral_congr (g:=fun t : ℝ=>t^3) (by
    intro t ht; rw [uIcc_of_le zero_le_one] at ht;simp [clip,projIcc_of_mem zero_le_one ht]),integral_pow];norm_num
private theorem Rone (x : Seg) : R 3 (1:S) x=ShearVolterra.q x/4 := by
  change (∫ t in (0:ℝ)..1,(right x (clip t):ℝ)^3*1)=_
  have e := intervalIntegral.integral_congr (μ:=volume) (a:=(0:ℝ)) (b:=1)
    (f:=fun t : ℝ=>(right x (clip t):ℝ)^3*1) (g:=fun t=>(x+(1-(x:ℝ))*t)^3) (by
      intro t ht;rw [uIcc_of_le zero_le_one] at ht;simp [right,clip,projIcc_of_mem zero_le_one ht])
  rw [e]
  let F := fun t : ℝ=>(x:ℝ)^3*t+3*(x:ℝ)^2*(1-x)*t^2/2+(x:ℝ)*(1-x)^2*t^3+(1-x)^3*t^4/4
  have d (t : ℝ) : HasDerivAt F (((x:ℝ)+(1-x)*t)^3) t := by
    have a := hasDerivAt_id t
    have h := (((a.const_mul ((x:ℝ)^3)).add (((a.pow 2).const_mul (3*(x:ℝ)^2*(1-x))).div_const 2)).add
      ((a.pow 3).const_mul ((x:ℝ)*(1-x)^2))).add (((a.pow 4).const_mul ((1-(x:ℝ))^3)).div_const 4)
    apply h.congr_deriv;simp;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>d t)
    ((by fun_prop : Continuous (fun t : ℝ=>((x:ℝ)+(1-x)*t)^3)).intervalIntegrable _ _)]
  unfold F ShearVolterra.q;ring

theorem kernel_first (x : Seg) : Ktwo (1:S) x= -1/(4*ShearVolterra.q x) := by
  have e : R 0 (0:S)=0 := by have e := R_sub 0 (0:S) 0; simpa only [sub_zero,sub_self] using e
  change (-R 0 (0:S) x+coeff x*A (1:S) x-R 3 (1:S) x)/ShearVolterra.q x=_
  rw [e,Aone,Rone]; simp only [ContinuousMap.zero_apply,neg_zero,zero_add]
  have p := (zero_lt_one.trans_le (ShearVolterra.q_one x)).ne'
  field_simp [p];unfold coeff ShearVolterra.q;ring

private theorem integ_parts (W : S) : mass (T W) = -(1/4)*(∫ t in (0:ℝ)..1,t^4*extn W t) := by
  let F := fun t : ℝ=>t^4/4*(charge W t-1)
  have Der (t : ℝ) : HasDerivAt F (t^3*(charge W t-1)+t^4/4*extn W t) t := by
    apply ((((hasDerivAt_id t).pow 4).div_const 4).mul ((charge_deriv W t).sub_const 1)).congr_deriv
    simp
  have q : Continuous (charge W) := continuous_iff_continuousAt.mpr fun t=>(charge_deriv W t).continuousAt
  have w : Continuous (extn W) := W.continuous.comp clipC
  have a : Continuous (fun t : ℝ=>t^3*(charge W t-1)) := by fun_prop
  have b : Continuous (fun t : ℝ=>t^4/4*extn W t) := by fun_prop
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun t _=>Der t)
    ((a.add b).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add (a.intervalIntegrable 0 1) (b.intervalIntegrable 0 1)] at d
  have e : (∫t in (0:ℝ)..1,t^3*extn (T W) t)=∫t in (0:ℝ)..1,t^3*(charge W t-1) := by
    apply intervalIntegral.integral_congr;intro t ht; rw [uIcc_of_le zero_le_one] at ht
    let x : Seg:=⟨t,ht⟩;have a := extn_at (T W) x
    change extn (T W) t=Q W x-1 at a;rw [Q_integral] at a; change _=charge W t-1 at a; exact congrArg (fun y=>t^3*y) a
  change M 3 (T W)=_;rw [mass_integral,e]
  have f : (∫t in (0:ℝ)..1,t^4/4*extn W t)=(1/4)*(∫t in (0:ℝ)..1,t^4*extn W t) := by
    rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro t _;ring
  rw [f] at d
  simp only [F,show charge W 1=1 by simp [charge],sub_self,mul_zero,zero_pow (by decide : 4≠0),zero_div,zero_mul] at d
  linarith

theorem shear_second_moment : mass (Ktwo (1:S))/4-mass (T (Ktwo (1:S)))= -(1-log 2)/32 := by
  let W:= Ktwo (1:S)
  change M 3 W/4-mass (T W)=_
  rw [mass_integral,integ_parts]
  have w : Continuous (extn W) := W.continuous.comp clipC
  have ex : (∫t in (0:ℝ)..1,t^3*extn W t)+(∫t in (0:ℝ)..1,t^4*extn W t)=
      -(1/4)*(∫t in (0:ℝ)..1,t^3/(1+t^2)) := by
    rw [←intervalIntegral.integral_add (f:=fun t : ℝ=>t^3*extn W t) (g:=fun t : ℝ=>t^4*extn W t) (((continuous_id.pow 3).mul w).intervalIntegrable _ _)
      (((continuous_id.pow 4).mul w).intervalIntegrable _ _),←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr;intro t ht;rw [uIcc_of_le zero_le_one] at ht
    let x : Seg:=⟨t,ht⟩;have v := extn_at W x;change extn W t=Ktwo (1:S) x at v;rw [kernel_first] at v
    change t^3*extn W t+t^4*extn W t=_
    rw [v];change (t^3*(-1/(4*(1+t+t^2+t^3)))+t^4*(-1/(4*(1+t+t^2+t^3))))= _
    have pos : 0<1+t+t^2+t^3 := by linarith [ht.1,sq_nonneg t,pow_nonneg ht.1 3]
    field_simp [pos.ne',show 0<(1+t^2) by positivity];ring
  have integ : (∫t in (0:ℝ)..1,t^3/(1+t^2))=(1-log 2)/2 := by
    let F:=fun t : ℝ=>(t^2-log (1+t^2))/2
    have d (t : ℝ) : HasDerivAt F (t^3/(1+t^2)) t := by
      have nz : 1+t^2≠0 := by positivity
      have h := (((hasDerivAt_id t).pow 2).sub ((((hasDerivAt_id t).pow 2).const_add 1).log nz)).div_const 2
      apply h.congr_deriv;simp;field_simp;ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>d t)
      ((by fun_prop (disch:=intro x;positivity) : Continuous (fun t : ℝ=>t^3/(1+t^2))).intervalIntegrable _ _)]
    norm_num [F]
  rw [integ] at ex;linarith

#print axioms shear_second_moment
end AdS5CFT4.Gauge.VectorSource
