import AdS5CFT4.Perturbative.BESCuspThreeLoopEdge
import AdS5CFT4.Perturbative.BESCuspAllCouplingReadout
import AdS5CFT4.Perturbative.BESCuspFiniteGKernelContinuity

/-! True small-g branch of the actual all-g BES solution. The original
integral equation gives the first variation by dominated thermal
convolution, not an assumed formal perturbation series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false

theorem weakCap_event:∀ᶠ g:ℝ in 𝓝[>] 0,
    major g≤2 ∧ contraction g (fullKernel g)<1/2 ∧ g^2≤1:=by
  have C:Continuous major:=by unfold major;fun_prop
  have D:Continuous (fun g=>contraction g (fullKernel g)):=by
    change Continuous (fun g:ℝ=>4*g^2*major g*moment 1)
    exact (((continuous_const.mul (continuous_id.pow 2)).mul C).mul continuous_const)
  have E:Continuous (fun g:ℝ=>g^2):=continuous_id.pow 2
  have H0:∀ᶠ g:ℝ in 𝓝 0,major g<2:=C.continuousAt.eventually_lt continuousAt_const (by norm_num [major])
  have H1:∀ᶠ g:ℝ in 𝓝 0,contraction g (fullKernel g)<1/2:=
    D.continuousAt.eventually_lt continuousAt_const (by norm_num [contraction])
  have H2:∀ᶠ g:ℝ in 𝓝 0,g^2<1:=E.continuousAt.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [(H0.filter_mono nhdsWithin_le_nhds),(H1.filter_mono nhdsWithin_le_nhds),
    (H2.filter_mono nhdsWithin_le_nhds)] with g A B C
  exact ⟨A.le,B,C.le⟩

theorem actual_small_norm(g:ℝ)(A:major g≤2)(H:contraction g (fullKernel g)<1/2):
    ‖physicalQuotient g‖≤4:=by
  have P:contraction g (fullKernel g)<1:=H.trans (by norm_num)
  have E:physicalQuotient g=solve g (fullKernel g) P:=by
    exact (actual_finite_g_BES g).unique (physicalQuotient_spec g) (solve_integral_equation g (fullKernel g) P)
  rw [E]
  apply (solve_norm _ _ _).trans
  apply (div_le_iff₀ (sub_pos.mpr P)).2
  change major g≤_
  linarith

def actualField(g t:ℝ):ℝ:=thermalApply (fullKernel g) (physicalQuotient g) t

theorem actual_field_bound(g t:ℝ)(A:major g≤2)(H:contraction g (fullKernel g)<1/2):
    |actualField g t|≤8*moment 1:=by
  unfold actualField
  have E:=apply_bound (fullKernel g) (physicalQuotient g) t
  calc _≤(fullKernel g).cap*moment 1*‖physicalQuotient g‖:=E
       _≤(2*moment 1)*4:=mul_le_mul
         (mul_le_mul_of_nonneg_right A (moment_pos 1 (by decide)).le)
         (actual_small_norm g A H) (norm_nonneg _) (by positivity [(moment_pos 1 (by decide)).le])
       _=_:=by ring

def stateJet(g t:ℝ):ℝ:=(physicalQuotient g t-1/2)/g^2

theorem stateJet_eq {g:ℝ}(G:g≠0)(t:ℝ):stateJet g t=sourceJet g t-4*actualField g t:=by
  have E:=physicalQuotient_spec g t
  unfold stateJet sourceJet actualField
  rw [E]
  field_simp [G] <;>ring

theorem stateJet_bound {g:ℝ}(G:g≠0)(t:ℝ)(A:major g≤2)
    (H:contraction g (fullKernel g)<1/2)(G1:g^2≤1):
    |stateJet g t|≤t^2/2+|t| *moment 2+32*moment 1:=by
  rw [stateJet_eq G,abs_sub_comm]
  have E:|4*actualField g t-sourceJet g t|≤
      |4*actualField g t|+|sourceJet g t|:=by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (4*actualField g t) (-sourceJet g t)
  apply E.trans
  rw [abs_mul,abs_of_nonneg (by norm_num:0≤(4:ℝ))]
  have B:=actual_field_bound g t A H
  have C:=sourceJet_bound G t
  have M:=mul_le_mul_of_nonneg_right G1 (mul_nonneg (abs_nonneg t) (moment_pos 2 (by decide)).le)
  linarith

theorem physical_state_weak(t:ℝ):Tendsto (fun g:ℝ=>physicalQuotient g t) (𝓝[>] 0) (𝓝 (1/2)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (g:=fun g:ℝ=>g^2*(t^2/2+|t| *moment 2+32*moment 1))
    (Eventually.of_forall (fun _=>abs_nonneg _))
  · filter_upwards [weakCap_event,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with g H G
    have N:g≠0:=ne_of_gt G
    have E:physicalQuotient g t-1/2=g^2*stateJet g t:=by unfold stateJet;field_simp [N]
    rw [E,abs_mul,abs_of_nonneg (sq_nonneg g)]
    exact mul_le_mul_of_nonneg_left (stateJet_bound N t H.1 H.2.1 H.2.2) (sq_nonneg g)
  · have C:Continuous (fun g:ℝ=>g^2*(t^2/2+|t| *moment 2+32*moment 1)):=by fun_prop
    simpa using (C.tendsto 0).mono_left nhdsWithin_le_nhds

theorem Kfull_zero(g t s:ℝ)(G:g=0):Kfull g t s=1/2:=by
  subst g
  simp [Kfull,Kmain,K0,K1,Kd,bessel0_zero,bessel1_zero,integral_id]

theorem Kfull_weak(t s:ℝ):Tendsto (fun g:ℝ=>Kfull g t s) (𝓝[>] 0) (𝓝 (1/2)):=by
  have E:=((Kfull_param t s).tendsto 0).mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)
  rw [Kfull_zero 0 t s rfl] at E
  exact E

theorem actual_field_weak(t:ℝ):Tendsto (fun g:ℝ=>actualField g t) (𝓝[>] 0) (𝓝 (moment 1/4)):=by
  unfold actualField thermalApply
  have E:(∫s in Ioi (0:ℝ),z s*(1/2*(1/2)))=moment 1/4:=by
    rw [show (fun s:ℝ=>z s*(1/2*(1/2)))=fun s=>(1/4)*z s by funext s;ring,
      integral_const_mul,z_int]
    ring
  rw [←E]
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun s:ℝ=>8*z s)
  · exact Eventually.of_forall (fun g=>(apply_L1 (fullKernel g) (physicalQuotient g) t).aestronglyMeasurable)
  · filter_upwards [weakCap_event] with g H
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s S
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (z_pos S),abs_mul]
    have B:= (Kfull_bound g t s).trans H.1
    have C:|physicalQuotient g s|≤4:=by
      simpa only [Real.norm_eq_abs] using ((physicalQuotient g).norm_coe_le_norm s).trans (actual_small_norm g H.1 H.2.1)
    have D:=mul_le_mul B C (abs_nonneg _) (by norm_num:0≤(2:ℝ))
    calc _≤z s*(2*4):=mul_le_mul_of_nonneg_left D (z_pos S)
         _=_:=by ring
  · exact z_L1.const_mul 8
  · exact ae_of_all _ (fun s=>((Kfull_weak t s).mul (physical_state_weak s)).const_mul (z s))

theorem actual_stateJet_limit(t:ℝ):Tendsto (fun g:ℝ=>stateJet g t) (𝓝[>] 0) (𝓝 (-t^2/4-moment 1)):=by
  have E: Tendsto (fun g:ℝ=>sourceJet g t-4*actualField g t) (𝓝[>] 0) (𝓝 (-t^2/4-moment 1)):=by
    convert (sourceJet_limit t).sub ((actual_field_weak t).const_mul 4) using 1 <;>ring
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with g G
  exact (stateJet_eq (ne_of_gt G) t).symm

#print axioms actual_field_weak
#print axioms actual_stateJet_limit
end AdS5CFT4.Perturbative.BES.Cusp
