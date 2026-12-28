import AdS5CFT4.Perturbative.BESCuspCouplingMainJet

/-! The actual ordered thermal dressing convolution's finite real
coupling derivative. The differentiated unbounded middle coordinate
is dominated by its first two already measured Bose moments. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def dressedCore(g t s:ℝ):ℝ:=∫r in Ioi (0:ℝ),z r*(K1 g t r*K0 g r s)
def dressedCoreJet(g t s:ℝ):ℝ:=∫r in Ioi (0:ℝ),z r*
  (mainPairJet true g t r*K0 g r s+K1 g t r*mainPairJet false g r s)

theorem K0_actual_g_jet(g t s:ℝ):HasDerivAt (fun a=>K0 a t s) (mainPairJet false g t s) g:=by
  simpa only [mainPair_actual,Bool.false_eq_true,ite_false] using actual_main_pair_jet false g t s
theorem K1_actual_g_jet(g t s:ℝ):HasDerivAt (fun a=>K1 a t s) (mainPairJet true g t s) g:=by
  simpa only [mainPair_actual,ite_true] using actual_main_pair_jet true g t s

theorem mainPairJet_joint(odd:Bool)(g:ℝ):Continuous (fun p:ℝ×ℝ=>mainPairJet odd g p.1 p.2):=by
  unfold mainPairJet
  have C:Continuous (fun p:(ℝ×ℝ)×ℝ=>mainIntegrandJet odd p.1.1 p.1.2 g p.2):=by
    unfold mainIntegrandJet
    apply continuous_snd.mul
    apply Continuous.add
    · exact ((by fun_prop :Continuous (fun p:(ℝ×ℝ)×ℝ=>p.2*p.1.1)).mul
          ((modeJet_cont odd).comp (by fun_prop))).mul ((mode_cont odd).comp (by fun_prop))
    · exact (((mode_cont odd).comp (by fun_prop)).mul
          (by fun_prop:Continuous (fun p:(ℝ×ℝ)×ℝ=>p.2*p.1.2))).mul ((modeJet_cont odd).comp (by fun_prop))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' C _ _

theorem dressed_integrand_g_bound(g t s r:ℝ):
    |mainPairJet true g t r*K0 g r s+K1 g t r*mainPairJet false g r s|≤|t|+|s|+2*|r|:=by
  have A:|mainPairJet true g t r*K0 g r s|≤2*(|t|+|r|)*(1/2):=by
    rw [abs_mul]
    exact mul_le_mul (actual_main_pair_jet_bound _ _ _ _) (K0_bound _ _ _) (abs_nonneg _) (by positivity)
  have B:|K1 g t r*mainPairJet false g r s|≤(1/2)*(2*(|r|+|s|)):=by
    rw [abs_mul]
    exact mul_le_mul (K1_bound _ _ _) (actual_main_pair_jet_bound _ _ _ _) (abs_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans ((add_le_add A B).trans_eq (by ring))

set_option backward.isDefEq.respectTransparency true in
theorem dressed_integrand_meas(g t s:ℝ):
    Measurable (fun r=>z r*(mainPairJet true g t r*K0 g r s+K1 g t r*mainPairJet false g r s)):=by
  have C1:Continuous (fun r:ℝ=>(t,r)):=continuous_const.prodMk continuous_id
  have C2:Continuous (fun r:ℝ=>(r,s)):=continuous_id.prodMk continuous_const
  have A:Continuous ((fun p:ℝ×ℝ=>mainPairJet true g p.1 p.2) ∘ (fun r:ℝ=>(t,r))):=(mainPairJet_joint true g).comp C1
  have B:Continuous ((fun p:ℝ×ℝ=>mainPairJet false g p.1 p.2) ∘ (fun r:ℝ=>(r,s))):=(mainPairJet_joint false g).comp C2
  change Continuous (fun r:ℝ=>mainPairJet true g t r) at A
  change Continuous (fun r:ℝ=>mainPairJet false g r s) at B
  exact z_meas.mul (((A.mul (K0_left_cont g s)).add ((K1_right_cont g t).mul B)).measurable)

theorem dressed_g_dominator(g t s:ℝ):
    IntegrableOn (fun r=> (|t|+|s|)*z r+2*boseMoment 2 r) (Ioi 0):=
  (z_L1.const_mul (|t|+|s|)).add ((bose_L1 2 (by decide)).const_mul 2)

theorem actual_dressed_core_jet(g t s:ℝ):
    HasDerivAt (fun a=>dressedCore a t s) (dressedCoreJet g t s) g:=by
  unfold dressedCore dressedCoreJet
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict (Ioi (0:ℝ))) (F:=fun a r=>z r*(K1 a t r*K0 a r s))
    (F':=fun a r=>z r*(mainPairJet true a t r*K0 a r s+K1 a t r*mainPairJet false a r s))
    (bound:=fun r=>(|t|+|s|)*z r+2*boseMoment 2 r) univ_mem
    (Eventually.of_forall (fun a=>(Kd_integrable a t s).aestronglyMeasurable))
    (Kd_integrable g t s)
    (dressed_integrand_meas g t s).aestronglyMeasurable
    ?_ (dressed_g_dominator g t s) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r R
    intro a _
    change 0<r at R
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (z_pos R)]
    have H:=dressed_integrand_g_bound a t s r
    rw [abs_of_pos R] at H
    have X:=mul_le_mul_of_nonneg_left H (z_pos R)
    rw [←thermal_power 1 r,pow_one]
    linarith
  · exact ae_of_all _ (fun r a _=>by
      have J:=((K1_actual_g_jet a t r).mul (K0_actual_g_jet a r s)).const_mul (z r)
      exact J)

theorem dressedCoreJet_bound(g t s:ℝ):|dressedCoreJet g t s|≤(|t|+|s|)*moment 1+2*moment 2:=by
  unfold dressedCoreJet
  have H:∀ᵐ r ∂volume.restrict (Ioi 0),‖z r*(mainPairJet true g t r*K0 g r s+K1 g t r*mainPairJet false g r s)‖≤
      (|t|+|s|)*z r+2*boseMoment 2 r:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r R
    change 0<r at R
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (z_pos R),←thermal_power 1 r,pow_one]
    have U:=dressed_integrand_g_bound g t s r
    rw [abs_of_pos R] at U
    linarith [mul_le_mul_of_nonneg_left U (z_pos R)]
  have T:=norm_integral_le_of_norm_le (dressed_g_dominator g t s) H
  rw [Real.norm_eq_abs,integral_add (z_L1.const_mul (|t|+|s|)) ((bose_L1 2 (by decide)).const_mul 2),
    integral_const_mul,integral_const_mul,z_int,bose_eval 2 (by decide)] at T
  exact T

def KfullJet(g t s:ℝ):ℝ:=mainPairJet false g t s+mainPairJet true g t s+
  16*g*dressedCore g t s+8*g^2*dressedCoreJet g t s

theorem actual_Kfull_g_jet(g t s:ℝ):
    HasDerivAt (fun a=>Kfull a t s) (KfullJet g t s) g:=by
  have A:HasDerivAt (fun a:ℝ=>8*a^2) (16*g) g:=by
    convert ((hasDerivAt_id' g).pow 2).const_mul 8 using 1 <;>ring
  have B:=A.mul (actual_dressed_core_jet g t s)
  have C:=((K0_actual_g_jet g t s).add (K1_actual_g_jet g t s)).add B
  unfold Kfull Kmain Kd KfullJet
  convert C using 1
  · funext x;rfl
  · ring

#print axioms actual_Kfull_g_jet
#print axioms dressedCoreJet_bound
end AdS5CFT4.Perturbative.BES.Cusp
