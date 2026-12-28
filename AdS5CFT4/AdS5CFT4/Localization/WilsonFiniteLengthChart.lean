import AdS5CFT4.Localization.WilsonFiniteLengthTurning
/-! Actual three radial measures of Correa–Maldacena–Sever
App.C (134–136). The monotone turning chart removes both
endpoint square-root singularities; genuine interval integrability
is transferred, rather than invoking totalized division at endpoints. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.WilsonFiniteLength

def sRad(e a x:ℝ):ℝ:=x/(Real.sqrt (1-x^2)*Real.sqrt (rad e a x))
def lRad(e a x:ℝ):ℝ:=gam e*x*Real.sqrt (1-x^2)/Real.sqrt (rad e a x)
def tRad(e a x:ℝ):ℝ:=ell e a/(x*Real.sqrt (1-x^2)*Real.sqrt (rad e a x))
def sC(e a t:ℝ):ℝ:=1/(gam e*P e a*Real.sqrt (q (compD e a) t))
def lC(e a t:ℝ):ℝ:=S e a*Real.cos t^2/(P e a*Real.sqrt (q (compD e a) t))
def tC(e a t:ℝ):ℝ:=e*Real.sqrt (a*(a-1))/(rho e a t^2*P e a*Real.sqrt (q (compD e a) t))
def sHalf(e a:ℝ):ℝ:=∫x in r0 e a..1,sRad e a x
def lScaled(e a:ℝ):ℝ:=∫x in r0 e a..1,lRad e a x
def tHalf(e a:ℝ):ℝ:=∫x in r0 e a..1,tRad e a x

lemma trig_pos{t:ℝ}(T:t∈Ioo 0 (π/2)):0<Real.sin t ∧ 0<Real.cos t:=by
  exact ⟨Real.sin_pos_of_pos_of_lt_pi T.1 (T.2.trans (by linarith [Real.pi_pos])),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [T.1,Real.pi_pos],T.2⟩⟩

lemma pull_s{e a:ℝ}(V:Valid e a){t:ℝ}(T:t∈Ioo 0 (π/2)):
    sRad e a (rho e a t)*rhoD e a t=sC e a t:=by
  have H:=trig_pos T
  have A:0<Real.sqrt (S e a):=Real.sqrt_pos.2 (S_pos V)
  have Q:0<Real.sqrt (q (compD e a) t):=Real.sqrt_pos.2 (q_pos (comp_pos V) t)
  have P':0<P e a:=P_pos V
  have G:=gam_pos V
  unfold sRad rhoD sC
  rw [rho_complement V (Ioo_subset_Icc_self T),rad_sqrt V (Ioo_subset_Icc_self T)]
  field_simp [(rho_pos V t).ne',A.ne',H.1.ne',H.2.ne',Q.ne',P'.ne',G.ne']
  <;> try rw [Real.sq_sqrt (S_pos V).le] <;> ring

lemma pull_l{e a:ℝ}(V:Valid e a){t:ℝ}(T:t∈Ioo 0 (π/2)):
    lRad e a (rho e a t)*rhoD e a t=lC e a t:=by
  have H:=trig_pos T
  have A:0<Real.sqrt (S e a):=Real.sqrt_pos.2 (S_pos V)
  have Q:0<Real.sqrt (q (compD e a) t):=Real.sqrt_pos.2 (q_pos (comp_pos V) t)
  have P':0<P e a:=P_pos V
  have G:=gam_pos V
  unfold lRad rhoD lC
  rw [rho_complement V (Ioo_subset_Icc_self T),rad_sqrt V (Ioo_subset_Icc_self T)]
  field_simp [(rho_pos V t).ne',A.ne',H.1.ne',H.2.ne',Q.ne',P'.ne',G.ne']
  <;> try rw [Real.sq_sqrt (S_pos V).le] <;> ring

lemma pull_t{e a:ℝ}(V:Valid e a){t:ℝ}(T:t∈Ioo 0 (π/2)):
    tRad e a (rho e a t)*rhoD e a t=tC e a t:=by
  have H:=trig_pos T
  have A:0<Real.sqrt (S e a):=Real.sqrt_pos.2 (S_pos V)
  have Q:0<Real.sqrt (q (compD e a) t):=Real.sqrt_pos.2 (q_pos (comp_pos V) t)
  have P':0<P e a:=P_pos V
  have G:=gam_pos V
  unfold tRad rhoD tC ell
  rw [rho_complement V (Ioo_subset_Icc_self T),rad_sqrt V (Ioo_subset_Icc_self T)]
  field_simp [(rho_pos V t).ne',A.ne',H.1.ne',H.2.ne',Q.ne',P'.ne',G.ne']
  <;> try rw [Real.sq_sqrt (S_pos V).le] <;> ring

lemma sC_cont{e a:ℝ}(V:Valid e a):Continuous (sC e a):=by
  have H:Continuous (fun t=>Real.sqrt (q (compD e a) t)):=Real.continuous_sqrt.comp (q_cont_t _)
  unfold sC
  exact continuous_const.div (continuous_const.mul H) (fun t=>(show 0<gam e*P e a*Real.sqrt (q (compD e a) t) by positivity [gam_pos V,P_pos V,Real.sqrt_pos.2 (q_pos (comp_pos V) t)]).ne')
lemma lC_cont{e a:ℝ}(V:Valid e a):Continuous (lC e a):=by
  have H:Continuous (fun t=>Real.sqrt (q (compD e a) t)):=Real.continuous_sqrt.comp (q_cont_t _)
  unfold lC
  exact (continuous_const.mul (Real.continuous_cos.pow 2)).div (continuous_const.mul H) (fun t=>(show 0<P e a*Real.sqrt (q (compD e a) t) by positivity [P_pos V,Real.sqrt_pos.2 (q_pos (comp_pos V) t)]).ne')
lemma tC_cont{e a:ℝ}(V:Valid e a):Continuous (tC e a):=by
  have H:Continuous (fun t=>Real.sqrt (q (compD e a) t)):=Real.continuous_sqrt.comp (q_cont_t _)
  unfold tC
  exact continuous_const.div ((((rho_cont e a).pow 2).mul continuous_const).mul H) (fun t=>(show 0<rho e a t^2*P e a*Real.sqrt (q (compD e a) t) by positivity [rho_pos V t,P_pos V,Real.sqrt_pos.2 (q_pos (comp_pos V) t)]).ne')

lemma pull_actual{e a:ℝ}(V:Valid e a)(f h:ℝ→ℝ)(H:Continuous h)
    (J:∀t∈Ioo 0 (π/2),f (rho e a t)*rhoD e a t=h t):
    IntervalIntegrable f volume (r0 e a) 1 ∧
      (∫x in r0 e a..1,f x)=∫t in (0:ℝ)..π/2,h t:=by
  have O:(0:ℝ)≤π/2:=by positivity
  have E:min (0:ℝ) (π/2)=0:=min_eq_left O
  have F:max (0:ℝ) (π/2)=π/2:=max_eq_right O
  have D:∀t∈Ioo (min (0:ℝ) (π/2)) (max 0 (π/2)),HasDerivAt (rho e a) (rhoD e a t) t:=
    fun t _=>rho_actual V t
  have B:∀t∈Ioo (min (0:ℝ) (π/2)) (max 0 (π/2)),0≤rhoD e a t:=by
    rw [E,F]
    intro t T
    have U:=trig_pos T
    unfold rhoD
    positivity [S_pos V,rho_pos V t,U.1,U.2]
  have Eq:(uIoo (0:ℝ) (π/2)).EqOn (fun t=>(f ∘ rho e a) t*rhoD e a t) h:=by
    rw [uIoo_of_le O]
    exact J
  have U:IntervalIntegrable (fun t=>(f ∘ rho e a) t*rhoD e a t) volume 0 (π/2):=
    (intervalIntegrable_congr_uIoo Eq).2 (H.intervalIntegrable _ _)
  have M:IntervalIntegrable f volume (rho e a 0) (rho e a (π/2)):=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (rho_cont e a).continuousOn (fun t _=>rho_actual V t) B).1 U
  have N:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g:=f) (rho_cont e a).continuousOn D B
  rw [intervalIntegral.integral_congr_uIoo Eq,rho_zero,rho_end] at N
  rw [rho_zero,rho_end] at M
  exact ⟨M,N.symm⟩

theorem s_actual{e a:ℝ}(V:Valid e a):
    IntervalIntegrable (sRad e a) volume (r0 e a) 1 ∧ sHalf e a=K (compD e a)/(gam e*P e a):=by
  obtain ⟨I,J⟩:=pull_actual V (sRad e a) (sC e a) (sC_cont V) (fun t T=>pull_s V T)
  refine ⟨I,?_⟩
  unfold sHalf K
  rw [J]
  have E(t:ℝ):sC e a t=(Real.sqrt (q (compD e a) t))⁻¹/(gam e*P e a):=by unfold sC;ring
  simp_rw [E,intervalIntegral.integral_div]

theorem l_actual{e a:ℝ}(V:Valid e a):
    IntervalIntegrable (lRad e a) volume (r0 e a) 1 ∧ lScaled e a=P e a*(K (compD e a)-E (compD e a)):=by
  obtain ⟨I,J⟩:=pull_actual V (lRad e a) (lC e a) (lC_cont V) (fun t T=>pull_l V T)
  refine ⟨I,?_⟩
  unfold lScaled
  rw [J]
  have H(t:ℝ):lC e a t=P e a*((Real.sqrt (q (compD e a) t))⁻¹-Real.sqrt (q (compD e a) t)):=by
    have D:0<Real.sqrt (q (compD e a) t):=Real.sqrt_pos.2 (q_pos (comp_pos V) t)
    unfold lC
    field_simp [(P_pos V).ne',D.ne']
    rw [Real.sq_sqrt (q_pos (comp_pos V) t).le]
    have U:=comp_relation V
    have F:1-q (compD e a) t=(1-compD e a)*Real.cos t^2:=by unfold q;linear_combination (Real.sin_sq_add_cos_sq t).symm
    rw [F,←mul_assoc,U.2]
  have C:Continuous (fun t=>Real.sqrt (q (compD e a) t)):=Real.continuous_sqrt.comp (q_cont_t _)
  have D:Continuous (fun t=>(Real.sqrt (q (compD e a) t))⁻¹):=C.inv₀ (fun t=>(Real.sqrt_pos.2 (q_pos (comp_pos V) t)).ne')
  simp_rw [H,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub (D.intervalIntegrable _ _) (C.intervalIntegrable _ _)]
  rfl

theorem theta_actual{e a:ℝ}(V:Valid e a):
    IntervalIntegrable (tRad e a) volume (r0 e a) 1 ∧ tHalf e a=∫t in (0:ℝ)..π/2,tC e a t:=
  pull_actual V (tRad e a) (tC e a) (tC_cont V) (fun t T=>pull_t V T)

#print axioms s_actual
#print axioms l_actual
#print axioms theta_actual
end AdS5CFT4.Localization.WilsonFiniteLength
