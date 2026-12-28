import AdS5CFT4.Perturbative.NestedGluonWeakBranch

/-! Actual weak limit of the nested integral field from the
source equation, not an assumed expansion in physical roots. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NestedGluon
open Real MeasureTheory Set Filter BES BES.Cusp AF
open scoped Topology

theorem weight_split(t:ℝ):effectiveWeight t=exp (-t)+exp (-2*t):=by
  unfold effectiveWeight
  rw [mul_add,mul_one,←exp_add,show -2*t+t= -t by ring]
  ring

theorem weight_fermi(t:ℝ):effectiveWeight t*(1-fermi t)=exp (-t):=by
  unfold effectiveWeight fermi
  rw [show -2*t= -(t+t) by ring,exp_neg,exp_add,exp_neg]
  field_simp [(exp_pos t).ne',show exp t+1≠0 by positivity]
  <;> ring

theorem scaled_exp_moment(n:ℕ){a:ℝ}(A:0<a):
    (∫t in Ioi (0:ℝ),t^n*exp (-a*t))= (n.factorial:ℝ)/a^(n+1):=by
  have E:=integral_comp_mul_left_Ioi (fun t:ℝ=>t^n*exp (-t)) 0 A
  simp only [mul_zero,smul_eq_mul] at E
  rw [Octagon.expMoment] at E
  have J:(fun t:ℝ=>(a*t)^n*exp (-(a*t)))=fun t=>a^n*(t^n*exp (-a*t)):=by
    funext t
    rw [mul_pow,show -(a*t)= -a*t by ring]
    ring
  rw [J,integral_const_mul] at E
  apply (eq_div_iff (pow_ne_zero _ A.ne')).mpr
  rw [pow_succ]
  calc _=a*(a^n*(∫t in Ioi (0:ℝ),t^n*exp (-a*t))) :=by ring
       _=_:=by rw [E];field_simp [A.ne']

theorem scaled_exp_L1(n:ℕ){a:ℝ}(A:0<a):IntegrableOn (fun t:ℝ=>t^n*exp (-a*t)) (Ioi 0):=
  Integrable.of_integral_ne_zero (by rw [scaled_exp_moment n A];positivity)

theorem weight_moment_two(n:ℕ):(∫t in Ioi (0:ℝ),t^n*effectiveWeight t)=(n.factorial:ℝ)*(1+1/2^(n+1)):=by
  simp_rw [weight_split,mul_add]
  have J:IntegrableOn (fun t:ℝ=>t^n*exp (-t)) (Ioi 0):=by simpa using scaled_exp_L1 n (show 0<(1:ℝ) by norm_num)
  rw [integral_add J (scaled_exp_L1 n (show 0<(2:ℝ) by norm_num))]
  rw [show (∫t in Ioi (0:ℝ),t^n*exp (-t))=∫t in Ioi (0:ℝ),t^n*exp (-1*t) by congr 1;funext t;ring_nf]
  rw [scaled_exp_moment n (show 0<(1:ℝ) by norm_num),scaled_exp_moment n (show 0<(2:ℝ) by norm_num)]
  simp only [one_pow,div_one]
  ring

theorem weight_L1(n:ℕ):IntegrableOn (fun t:ℝ=>t^n*effectiveWeight t) (Ioi 0):=by
  simp_rw [weight_split,mul_add]
  have J:IntegrableOn (fun t:ℝ=>t^n*exp (-t)) (Ioi 0):=by simpa using scaled_exp_L1 n (show 0<(1:ℝ) by norm_num)
  exact J.add (scaled_exp_L1 n (show 0<(2:ℝ) by norm_num))

theorem limitQuadratic{f:ℝ→ℝ}{l A:ℝ}(H:∀g,|f g-l|≤g^2*A):
    Tendsto f (𝓝[>] 0) (𝓝 l):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (g:=fun g:ℝ=>g^2*A) (Eventually.of_forall (fun g=>abs_nonneg _)) (Eventually.of_forall H)
  have C:Continuous (fun g:ℝ=>g^2*A):=by fun_prop
  simpa using (C.tendsto 0).mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)

theorem weak_kernel_limit(t s:ℝ):Tendsto (fun g:ℝ=>effectiveKernel g t s) (𝓝[>] 0) (𝓝 ((1-fermi t)/2)):=by
  have A:Tendsto (fun g:ℝ=>K0 g t s) (𝓝[>] 0) (𝓝 (1/2)):=limitQuadratic (A:=(t^2+s^2)/2)
    (fun g=>by
      calc _≤g^2*(t^2+s^2)/2:=K0_deficit _ _ _
           _=_:=by ring)
  have B:Tendsto (fun g:ℝ=>K1 g t s) (𝓝[>] 0) (𝓝 0):=limitQuadratic (A:=|t*s|/4)
    (fun g=>by simpa [mul_div_assoc] using K1_small g t s)
  have C:Tendsto (fun g:ℝ=>Kd g t s) (𝓝[>] 0) (𝓝 0):=limitQuadratic (A:=2*moment 1)
    (fun g=>by rw [sub_zero,show g^2*(2*moment 1)=2*g^2*moment 1 by ring];exact Kd_bound g t s)
  have D:Tendsto (fun g:ℝ=>Kn g t s) (𝓝[>] 0) (𝓝 0):=limitQuadratic
    (fun g=>by simpa using Kn_bound g t s)
  convert ((((A.add B).add C).add D).sub (A.const_mul (fermi t))).sub (B.const_mul (fermi s)) using 1
  · rfl
  · ring

theorem cap_near:∀ᶠ g:ℝ in 𝓝[>] 0,effectiveCap g≤effectiveCap 1:=by
  have E:Tendsto (fun g:ℝ=>g) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  filter_upwards [E.eventually (Ioo_mem_nhds (by norm_num: -1<(0:ℝ)) (by norm_num: (0:ℝ)<1))] with g G
  unfold effectiveCap
  have J:g^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr G.2.le) (show 0≤1+g by linarith [G.1])]
  nlinarith [mul_le_mul_of_nonneg_right J (moment_pos 1 (by decide)).le,mul_le_mul_of_nonneg_right J (fMoment_nonneg 1)]

theorem weak_field_bound:
    ∀ᶠ g:ℝ in 𝓝[>] 0,∀ t:ℝ,|weakField g t|≤effectiveCap 1*4*moment 1:=by
  filter_upwards [cap_near,weak_density_bound] with g H B
  intro t
  have J:∀ᵐ s:ℝ ∂volume.restrict (Ioi 0),‖effectiveKernel g t s*weakDensity g s‖≤(effectiveCap 1*4)*z s:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s S
    rw [Real.norm_eq_abs,abs_mul]
    calc _≤effectiveCap 1*(4*z s):=mul_le_mul ((effectiveKernel_bound _ _ _).trans H) (B s S) (abs_nonneg _) (by unfold effectiveCap;positivity [(moment_pos 1 (by decide)).le,fMoment_nonneg 1])
         _=_:=by ring
  have E:=norm_integral_le_of_norm_le (z_L1.const_mul (effectiveCap 1*4)) J
  rw [Real.norm_eq_abs,integral_const_mul,z_int] at E
  exact E

theorem weak_field_limit(t:ℝ):Tendsto (fun g:ℝ=>weakField g t) (𝓝[>] 0) (𝓝 (3*(1-fermi t)/4)):=by
  have E:(∫s in Ioi (0:ℝ),((1-fermi t)/2)*effectiveWeight s)=3*(1-fermi t)/4:=by
    rw [integral_const_mul]
    have J:=weight_moment_two 0
    norm_num at J
    rw [J]
    ring
  rw [←E]
  unfold weakField Kact
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun s=>effectiveCap 1*4*z s)
  · exact Eventually.of_forall (fun g=>(Kact_L1 (effectiveKernel_cont g) _ (effectiveKernel_bound g) (weak_density_L1 g) t).aestronglyMeasurable)
  · filter_upwards [cap_near,weak_density_bound] with g H B
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s S
    rw [Real.norm_eq_abs,abs_mul]
    calc _≤effectiveCap 1*(4*z s):=mul_le_mul ((effectiveKernel_bound _ _ _).trans H) (B s S) (abs_nonneg _) (by unfold effectiveCap;positivity [(moment_pos 1 (by decide)).le,fMoment_nonneg 1])
         _=_:=by ring
  · exact z_L1.const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s S
    exact (weak_kernel_limit t s).mul (weak_density_limit s S.le)

#print axioms weight_moment_two
#print axioms weak_field_limit
end AdS5CFT4.Perturbative.NestedGluon
