import AdS5CFT4.Perturbative.NestedGluonEliminate
import AdS5CFT4.Perturbative.NestedGluonLeading

/-! Actual effective nested density Eq4.34 has a genuine
small-coupling bounded source/operator regularization. Use
the same Bose-weighted BCF as the high-spin and AF equations,
but a different signed kernel containing the Fermi nesting
and two original nonlocal Fermi corrections. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NestedGluon
open Real MeasureTheory Set Filter BES BES.Cusp AF
open scoped Topology Interval BoundedContinuousFunction

def nestedMean(t:ℝ):ℝ:=∫r in (0:ℝ)..2,exp (-|t| *r)
def nestedSwitch(t:ℝ):ℝ:=1-exp (-|t| *2)

theorem nestedMean_cont:Continuous nestedMean:=by
  unfold nestedMean
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (fun p:ℝ×ℝ=>exp (-|p.1| *p.2)) by fun_prop) _ _

theorem nestedMean_bound(t:ℝ):|nestedMean t|≤2:=by
  unfold nestedMean
  have C:Continuous (fun r:ℝ=>exp (-|t| *r)):=by fun_prop
  have P:∀r∈Icc (0:ℝ) 2,0≤exp (-|t| *r):=fun r _=>(exp_pos _).le
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg (by norm_num) P)]
  have E:=intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=2) (by norm_num)
    (C.intervalIntegrable _ _) (intervalIntegrable_const (c:=(1:ℝ))) (fun r R=>exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg t)) R.1))
  simpa using E

theorem nestedMean_eval(t:ℝ):|t| * nestedMean t=nestedSwitch t:=by
  have D(r:ℝ):HasDerivAt (fun r=>exp (-|t| *r)) (-|t| *exp (-|t| *r)) r:=by
    convert ((hasDerivAt_id' r).const_mul (-|t|)).exp using 1
    ring
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=2)
    (fun r _=>D r) ((show Continuous (fun r=> -|t| *exp (-|t| *r)) by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at H
  unfold nestedMean nestedSwitch
  norm_num at H
  simp only [neg_mul] 
  linarith

theorem nestedSwitch_cont:Continuous nestedSwitch:=by unfold nestedSwitch;fun_prop
theorem nestedSwitch_bound(t:ℝ):|nestedSwitch t|≤1:=by
  unfold nestedSwitch
  have P:exp (-|t| *2)≤1:=exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg t)) (by norm_num))
  rw [abs_of_nonneg (sub_nonneg.mpr P)]
  linarith [exp_pos (-|t| *2)]

theorem nestedMean_zero:nestedMean 0=2:=by simp [nestedMean]

theorem nested_weight(t:ℝ)(T:0≤t):zbar t*nestedMean t=effectiveWeight t:=by
  by_cases H:t=0
  · subst t
    rw [zbar_zero,nestedMean_zero]
    norm_num [effectiveWeight]
  · have P:0<t:=lt_of_le_of_ne T (Ne.symm H)
    have E:=nestedMean_eval t
    rw [abs_of_nonneg T] at E
    have M:nestedMean t=nestedSwitch t/t:=(eq_div_iff H).mpr (by linarith [mul_comm t (nestedMean t)])
    rw [zbar_actual P,M]
    unfold z boseMoment nestedSwitch effectiveWeight
    rw [abs_of_nonneg T,show -t*2= -(t+t) by ring,show -2*t= -(t+t) by ring,exp_neg,exp_add,pow_one]
    have Q:exp t-1≠0:=(sub_pos.mpr (one_lt_exp_iff.mpr P)).ne'
    field_simp [H,Q,(exp_pos t).ne']
    <;> ring

theorem nested_switch_eq(t:ℝ)(T:0≤t):nestedSwitch t=t*nestedMean t:=by
  rw [←nestedMean_eval,abs_of_nonneg T]

def effectiveKernel(g t s:ℝ):ℝ:=
  Kmain g t s+Kd g t s+Kn g t s-fermi t*K0 g t s-fermi s*K1 g t s
def effectiveCap(g:ℝ):ℝ:=2+2*g^2*moment 1+g^2*fMoment 1

theorem effectiveKernel_cont(g:ℝ):Continuous (fun p:ℝ×ℝ=>effectiveKernel g p.1 p.2):=by
  unfold effectiveKernel
  exact (((continuous_Kmain g).add (continuous_Kd g)).add (Kn_cont g)).sub
    ((fermi_cont.comp continuous_fst).mul (continuous_K0 g)) |>.sub
    ((fermi_cont.comp continuous_snd).mul (continuous_K1 g))

theorem effectiveKernel_bound(g t s:ℝ):|effectiveKernel g t s|≤effectiveCap g:=by
  have A:|fermi t*K0 g t s|≤1/2:=by
    rw [abs_mul]
    exact (mul_le_mul (fermi_bound _) (K0_bound _ _ _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have B:|fermi s*K1 g t s|≤1/2:=by
    rw [abs_mul]
    exact (mul_le_mul (fermi_bound _) (K1_bound _ _ _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have C:|Kmain g t s+Kd g t s+Kn g t s|≤1+2*g^2*moment 1+g^2*fMoment 1:=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (Kmain_bound _ _ _) (Kd_bound _ _ _))) (Kn_bound _ _ _))
  unfold effectiveKernel effectiveCap
  have D:=abs_sub_le (Kmain g t s+Kd g t s+Kn g t s-fermi t*K0 g t s) 0 (fermi s*K1 g t s)
  have E:=abs_sub_le (Kmain g t s+Kd g t s+Kn g t s) 0 (fermi t*K0 g t s)
  simp only [sub_zero,zero_sub,abs_neg] at D E
  linarith

def nestedKernel(g:ℝ):Kernel where
  run:=fun t s=>nestedSwitch t*effectiveKernel g t s
  cap:=effectiveCap g
  nonneg:=by unfold effectiveCap;positivity [(moment_pos 1 (by decide)).le,fMoment_nonneg 1]
  continuous:=(nestedSwitch_cont.comp continuous_fst).mul (effectiveKernel_cont g)
  bound:=fun t s=>by
    rw [abs_mul]
    exact (mul_le_mul (nestedSwitch_bound _) (effectiveKernel_bound _ _ _) (abs_nonneg _)
      (by norm_num)).trans_eq (one_mul _)

def nestedSource(g:ℝ):B:=bounded (fun t=>nestedMean t*bessel0 (g*t)) 2
  (nestedMean_cont.mul (continuous_bessel0.comp (by fun_prop)))
  (fun t=>by rw [abs_mul];exact (mul_le_mul (nestedMean_bound _) (bessel0_bound _) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _))

theorem nestedSource_eval(g t:ℝ):nestedSource g t=nestedMean t*bessel0 (g*t):=rfl
theorem nestedSource_norm(g:ℝ):‖nestedSource g‖≤2:=bounded_norm _ _ (by norm_num) _ _
theorem nested_contraction(g:ℝ):contraction g (nestedKernel g)=4*g^2*effectiveCap g*moment 1:=rfl

theorem nested_small_neighborhood:∀ᶠ g:ℝ in 𝓝 0,contraction g (nestedKernel g)<1:=by
  simp_rw [nested_contraction]
  have C:Continuous (fun g:ℝ=>4*g^2*effectiveCap g*moment 1):=by unfold effectiveCap;fun_prop
  have D:Tendsto (fun g:ℝ=>4*g^2*effectiveCap g*moment 1) (𝓝 0) (𝓝 0):=by simpa using C.tendsto 0
  exact D.eventually (Iio_mem_nhds (by norm_num))

#print axioms nested_weight
#print axioms effectiveKernel_bound
#print axioms nested_small_neighborhood
end AdS5CFT4.Perturbative.NestedGluon
