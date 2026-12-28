import AdS5CFT4.Gauge.RNScalarNearLapse
import AdS5CFT4.Gauge.RNScalarCompactC1
/-! Genuine compact static quadratic-form continuity under
the charge-parametrized RN family, on fixed positive-depth
trial support with actual lapse controlled from below. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real Filter Set MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Moduli.Charge
def safeDensity (L H a q M2 ε T lam u:ℝ):ℝ:=
  let x:=max (lo H ε T) u
  radialDensity L H (cap lam*a) q M2 x (trialCore H ε T x) (trialCoreD H ε T x)
theorem safe_cont {L H a ε T:ℝ} (lp:0<L) (hp:0<H) (ep:0<ε)
    (ext:a^2*L^2=6*H^6) (q M2:ℝ):
    Continuous (Function.uncurry (safeDensity L H a q M2 ε T)):=by
  let X:=fun (p : ℝ × ℝ)=>max (lo H ε T) p.2
  let A:=fun (p : ℝ × ℝ)=>cap p.1*a
  have xc:Continuous X:=continuous_const.max continuous_snd
  have ac:Continuous A:=(cap_cont.comp continuous_fst).mul_const a
  have P(p : ℝ × ℝ):H<X p:=(zoom_exterior ep T 0).trans_le (le_max_left _ _)
  have pn(k:ℕ)(p : ℝ × ℝ):X p^k≠0:=pow_ne_zero _ (hp.trans (P p)).ne'
  have hm:Continuous (fun p=>horizonM L H (A p)):=by
    unfold horizonM
    exact continuous_const.add ((ac.pow 2).div_const _)
  have fc:Continuous (fun p=>exteriorF L H (A p) (X p)):=by
    unfold exteriorF blackF
    exact (((xc.pow 2).div_const _).sub (hm.div (xc.pow 2) (pn 2))).add
      ((ac.pow 2).div ((xc.pow 4).const_mul 3) (fun p=>mul_ne_zero (by norm_num:(3:ℝ)≠0) (pn 4 p)))
  have fp(p : ℝ × ℝ):0<exteriorF L H (A p) (X p):=capped_lapse_positive lp hp (P p) ext (cap_bounds p.1).1 (cap_bounds p.1).2
  have ec:Continuous (fun p=>Aphys L H (A p) (X p)):=by
    unfold Aphys phi
    exact (((ac.div_const _).sub (ac.div (xc.pow 2) (pn 2))).div_const _)
  have vc:Continuous (fun p=>trialCore H ε T (X p)):=continuousOn_univ.mp
    ((core_continuous (H:=H) (T:=T) ep).1.comp xc.continuousOn (fun p _=>P p))
  have dc:Continuous (fun p=>trialCoreD H ε T (X p)):=continuousOn_univ.mp
    ((core_continuous (H:=H) (T:=T) ep).2.comp xc.continuousOn (fun p _=>P p))
  have W:Continuous (fun p=>X p^3/L^3):=(xc.pow 3).div_const _
  unfold safeDensity Function.uncurry radialDensity
  exact W.mul ((fc.mul (dc.pow 2)).add ((continuous_const.sub (((ec.pow 2).const_mul (q^2)).div fc (fun p=>(fp p).ne'))).mul (vc.pow 2)))
theorem action_continuous_cap {L H a ε T:ℝ} (lp:0<L) (hp:0<H) (ep:0<ε) (Tp:0<T)
    (ext:a^2*L^2=6*H^6) (q M2:ℝ):
    Continuous (fun lam=>exteriorTrialEnergy L H (cap lam*a) q M2 ε T):=by
  let A:=lo H ε T
  let B:=hi H ε T
  have AB:A≤B:=(support_order ep Tp).le
  have C:=continuous_parametric_integral_of_continuous (μ:=volume) (safe_cont lp hp ep ext (T:=T) q M2)
    (isCompact_Icc (a:=A) (b:=B))
  have E(lam:ℝ):(∫u:ℝ in Icc A B,safeDensity L H a q M2 ε T lam u)=
      exteriorTrialEnergy L H (cap lam*a) q M2 ε T:=by
    unfold exteriorTrialEnergy
    change _=∫u in A..B,_
    rw [intervalIntegral.integral_of_le AB,←integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    unfold safeDensity
    rw [show max (lo H ε T) u=u from max_eq_right hu.1]
  exact C.congr E
theorem actual_near_extremal_negative {L H a ε T q M2:ℝ} (lp:0<L) (hp:0<H) (ep:0<ε) (Tp:0<T)
    (ext:a^2*L^2=6*H^6) (neg:exteriorTrialEnergy L H a q M2 ε T<0):
    ∀ᶠ lam:ℝ in 𝓝[<] (1:ℝ),0<lam ∧ 0<Tcharged L H (lam*a) ∧
      actualStaticEnergy L H (lam*a) q M2 (compactTrial H ε T)<0:=by
  have C:=action_continuous_cap lp hp ep Tp ext q M2
  have E:cap (1:ℝ)=1:=cap_eq zero_le_one le_rfl
  have C0:ContinuousAt (fun lam:ℝ=>exteriorTrialEnergy L H (cap lam*a) q M2 ε T) 1:=C.continuousAt
  have H:Tendsto (fun lam:ℝ=>exteriorTrialEnergy L H (cap lam*a) q M2 ε T) (𝓝[<] (1:ℝ))
    (𝓝 (exteriorTrialEnergy L H (cap 1*a) q M2 ε T)):=C0.tendsto.mono_left nhdsWithin_le_nhds
  rw [E,one_mul] at H
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one),self_mem_nhdsWithin,H.eventually (Iio_mem_nhds neg)] with lam l0 l1 neglam
  have P:0<lam:=l0
  have B:lam<1:=l1
  refine ⟨P,actual_positive_temperature lp hp ext P.le B,?_⟩
  rw [compact_action_equal ep Tp]
  rwa [cap_eq P.le B.le] at neglam
#print axioms action_continuous_cap
#print axioms actual_near_extremal_negative
end AdS5CFT4.Gauge.RNScalar
