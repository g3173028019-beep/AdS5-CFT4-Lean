import AdS5CFT4.Localization.CommutingShellLogJet
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Actual shell-touching angular integral and radial variational test
At q=1 the logarithm is singular only at the north pole. The
literal sin⁴θ measure gives a uniform integrable bound even
as q→1 from below. Consequently the value at the shell is a
genuine measured integral. The exterior follows by a reciprocal
radius identity. Minimize the continuum one-point potential
against the uniform shell and the independent dilation energy.
This is a continuum mean-field candidate/first variation test,
not asserted uniqueness of the full interacting SYM geometry
or convergence of every finite-N eigenvalue.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CommutingShellVariational
open CommutingShellPolar CommutingShellPoisson CommutingShellLogJet

theorem D_lower_touch{q t:ℝ}(Q0:1/2 ≤ q)(Q1:q≤1):
    1-cos t≤D q t:=by
  unfold D
  nlinarith only [sq_nonneg (1-q),mul_nonneg (show 0≤2*q-1 by linarith) (sub_nonneg.mpr (cos_le_one t))]
theorem D_upper_touch{q t:ℝ}(Q0:1/2 ≤ q)(Q1:q≤1):D q t≤4:=by
  unfold D
  have A:0≤q:=by linarith
  nlinarith [mul_nonneg A (show 0≤1+cos t by linarith [neg_one_le_cos t]),
    mul_nonneg (sub_nonneg.mpr Q1) (show 0≤1+q by linarith)]
theorem nonpole{t:ℝ}(T0:0<t)(T1:t≤π):0<1-cos t:=by
  have H:=cos_lt_cos_of_nonneg_of_le_pi (by norm_num:0≤(0:ℝ)) T1 T0
  simpa using sub_pos.mpr (show cos t<1 by simpa using H)
theorem bound_touch{q t:ℝ}(Q0:1/2 ≤ q)(Q1:q≤1)(T0:0<t)(T1:t≤π):‖logTerm q t‖≤4:=by
  have L:=nonpole T0 T1
  have D0:=L.trans_le (D_lower_touch (t:=t) Q0 Q1)
  have W:0≤weight t ∧weight t≤1:=by
    unfold weight
    refine ⟨by positivity,?_⟩
    calc sin t^4=|sin t|^4:=by rw [←abs_pow,abs_of_nonneg (by positivity:0≤sin t^4)]
      _≤1:=pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
  have U:=D_upper_touch (t:=t) Q0 Q1
  unfold logTerm
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg W.1,abs_of_pos (by norm_num: (0:ℝ)<2)]
  by_cases B:1≤D q t
  · rw [abs_of_nonneg (log_nonneg B)]
    have H:log (D q t)≤3:=(log_le_sub_one_of_pos D0).trans (by linarith)
    have E:=mul_le_mul W.2 H (log_nonneg B) (by norm_num:0≤(1:ℝ))
    linarith
  · have B':D q t<1:=lt_of_not_ge B
    rw [abs_of_nonpos (log_neg D0 B').le]
    have H: -log (D q t)≤(D q t)⁻¹:=by
      rw [←log_inv]
      exact (log_le_sub_one_of_pos (inv_pos.mpr D0)).trans (by linarith)
    have E:weight t/(D q t)≤8:=by
      calc _≤weight t/(1-cos t):=div_le_div_of_nonneg_left W.1 L (D_lower_touch Q0 Q1)
        _=(1-cos t)*(1+cos t)^2:=by
          unfold weight;field_simp [L.ne']
          rw [show sin t^4=(sin t^2)^2 by ring,show sin t^2=1-cos t^2 by nlinarith [sin_sq_add_cos_sq t]]
          ring
        _≤8:=by
          have A:1-cos t≤2:=by linarith [neg_one_le_cos t]
          have B:0≤1+cos t:=by linarith [neg_one_le_cos t]
          have C:(1+cos t)^2≤4:=by nlinarith [mul_nonneg (show 0≤1-cos t by linarith [cos_le_one t]) (show 0≤3+cos t by linarith [neg_one_le_cos t])]
          exact (mul_le_mul A C (sq_nonneg _) (by norm_num:0≤(2:ℝ))).trans_eq (by norm_num)
    have K:=mul_le_mul_of_nonneg_left H W.1
    rw [←div_eq_mul_inv] at K
    linarith

theorem touch_limit:Tendsto avg (𝓝[<] (1:ℝ)) (𝓝 (avg 1)):=by
  have A:∀ᶠq:ℝ in 𝓝[<] 1,(1/2:ℝ)≤q∧q≤1:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num:(1/2:ℝ)<1))] with q Q P
    exact ⟨(mem_Ioi.mp P).le,(mem_Iio.mp Q).le⟩
  have H:=intervalIntegral.tendsto_integral_filter_of_dominated_convergence (a:=0) (b:=π)
    (μ:=volume) (F:=logTerm) (f:=logTerm 1) (bound:=fun _ ↦4)
    (Eventually.of_forall (fun q ↦by unfold logTerm weight D;fun_prop))
    (A.mono (fun q Q ↦by
      apply Eventually.of_forall;intro t T
      rw [uIoc_of_le pi_pos.le] at T
      exact bound_touch Q.1 Q.2 T.1 T.2))
    intervalIntegrable_const
    (by
      apply Eventually.of_forall;intro t T
      rw [uIoc_of_le pi_pos.le] at T
      have B:=nonpole T.1 T.2
      have C:ContinuousAt (fun q:ℝ ↦D q t) 1:=by unfold D;fun_prop
      have D1:D 1 t=2*(1-cos t):=by unfold D;ring
      have L:ContinuousAt (fun q:ℝ ↦logTerm q t) 1:=by
        unfold logTerm
        exact (continuousAt_const.mul (C.log (by rw [D1];positivity))).div_const 2
      exact L.tendsto.mono_left nhdsWithin_le_nhds)
  unfold avg
  exact H.div_const mass

theorem at_shell:avg 1=7/24:=by
  have T:Tendsto (fun q:ℝ ↦q^2/3-q^4/24) (𝓝[<] 1) (𝓝 (7/24)):=by
    have C:Continuous (fun q:ℝ ↦q^2/3-q^4/24):=by fun_prop
    convert (C.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ))) using 1 <;>norm_num
  have E:avg=ᶠ[𝓝[<] 1]fun q ↦q^2/3-q^4/24:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with q Q P
    exact actual_inside (mem_Ioi.mp P).le (mem_Iio.mp Q)
  exact tendsto_nhds_unique_of_eventuallyEq touch_limit T E

theorem reciprocal{q:ℝ}(Q:1<q):avg q=log q+avg (1/q):=by
  have Q0:0<q:=zero_lt_one.trans Q
  have H:0<1/q:=by positivity
  have J:1/q<1:=(div_lt_one Q0).mpr Q
  have E(t:ℝ):D q t=q^2*D (1/q) t:=by unfold D;field_simp [Q0.ne'];ring
  have F(t:ℝ):logTerm q t=log q*weight t+logTerm (1/q) t:=by
    unfold logTerm;rw [E,log_mul (pow_ne_zero 2 Q0.ne') (D_pos H.le J t).ne',log_pow];ring
  have C:Continuous (logTerm (1/q)):=by
    unfold logTerm
    have P:Continuous (D (1/q)):=by unfold D;fun_prop
    exact ((by unfold weight;fun_prop : Continuous weight).mul (P.log (fun t ↦(D_pos H.le J t).ne'))).div_const 2
  have W:IntervalIntegrable (fun t ↦log q*weight t) volume 0 π:=((by unfold weight;fun_prop : Continuous weight).const_mul (log q)).intervalIntegrable _ _
  unfold avg
  simp_rw [F]
  rw [intervalIntegral.integral_add W (C.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  change (log q*mass+(∫t in (0:ℝ)..π,logTerm (1/q) t))/mass=_
  field_simp [mass_pos.ne'] <;>ring

def potential(q:ℝ):ℝ:=q^2/2-2*avg q
theorem at_shell_potential:potential 1= -1/12:=by unfold potential;rw [at_shell];norm_num
theorem inside_gap{q:ℝ}(Q:0≤q)(Q1:q<1):
    potential q-potential 1=(1-q^2)^2/12:=by
  unfold potential;rw [actual_inside Q Q1,at_shell];ring

def exterior(q:ℝ):ℝ:=q^2/2-2*log q-2/(3*q^2)+1/(12*q^4)
theorem exterior_eq{q:ℝ}(Q:1<q):potential q=exterior q:=by
  unfold potential exterior;rw [reciprocal Q,actual_inside (by positivity) ((div_lt_one (zero_lt_one.trans Q)).mpr Q)]
  field_simp [ne_of_gt (zero_lt_one.trans Q)] <;>ring
theorem exterior_one:exterior 1=potential 1:=by rw [at_shell_potential];norm_num [exterior]
theorem exterior_jet{q:ℝ}(Q:0<q):
    HasDerivAt exterior ((q^2-1)*(3*q^4-3*q^2+1)/(3*q^5)) q:=by
  unfold exterior
  have E:=((((hasDerivAt_pow 2 q).div_const 2).sub ((hasDerivAt_log Q.ne').const_mul 2)).sub
    ((hasDerivAt_const q (2:ℝ)).div ((hasDerivAt_pow 2 q).const_mul 3) (by dsimp;positivity))).add
    ((hasDerivAt_const q (1:ℝ)).div ((hasDerivAt_pow 4 q).const_mul 12) (by dsimp;positivity))
  apply E.congr_deriv
  field_simp [Q.ne'] <;>ring
theorem ext_pos_deriv{q:ℝ}(Q:1<q):0<deriv exterior q:=by
  rw [(exterior_jet (zero_lt_one.trans Q)).deriv]
  have H:0<q^2-1:=by nlinarith [mul_pos (sub_pos.mpr Q) (show 0<q+1 by linarith)]
  have J:0<3*q^4-3*q^2+1:=by nlinarith only [H,mul_pos H (show 0<q^2 by positivity)]
  positivity
theorem exterior_mono:StrictMonoOn exterior (Ici 1):=by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro q Q;exact (exterior_jet (zero_lt_one.trans_le Q)).continuousAt.continuousWithinAt
  · intro q Q
    rw [interior_Ici] at Q
    exact ext_pos_deriv (mem_Ioi.mp Q)
theorem unique_radial_min{q:ℝ}(Q0:0≤q)(N:q≠1):potential 1<potential q:=by
  rcases lt_or_gt_of_ne N with Q|Q
  · have E:=inside_gap Q0 Q
    have H:0<(1-q^2)^2:=sq_pos_of_pos (by nlinarith [mul_pos (sub_pos.mpr Q) (show 0<1+q by linarith)])
    linarith only [E,H]
  · rw [exterior_eq Q,←exterior_one]
    exact exterior_mono (by simp) Q.le Q

#print axioms at_shell
#print axioms reciprocal
#print axioms unique_radial_min
end AdS5CFT4.Localization.CommutingShellVariational
