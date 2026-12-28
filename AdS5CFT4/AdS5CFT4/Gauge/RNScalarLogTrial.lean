import AdS5CFT4.Gauge.RNScalarHardy
import AdS5CFT4.Gauge.RNScalarExterior
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Actual exterior logarithmic compact trial, not just an AdS₂
index. Coordinate u=H+ε exp(T s), 0≤s≤1, with scalar
f(u)=(u−H)^(-1/2) p(log((u−H)/ε)/T). Both genuine derivatives
and the finite-cutoff area change of variables are checked. The
real static quadratic action is exactly the transformed energy
density and its limit is derived in the following module. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real MeasureTheory Set Filter
open scoped Interval Topology
def zoom (H ε T s:ℝ):ℝ:=H+ε*exp (T*s)
def logCoord (H ε T u:ℝ):ℝ:=log ((u-H)/ε)/T
def trialCore (H ε T u:ℝ):ℝ:=bump (logCoord H ε T u)/sqrt (u-H)
def trialCoreD (H ε T u:ℝ):ℝ:=
  (bumpD (logCoord H ε T u)/T-bump (logCoord H ε T u)/2)/((u-H)*sqrt (u-H))
theorem zoom_exterior {H ε:ℝ} (ep:0<ε) (T s:ℝ):H<zoom H ε T s:=by unfold zoom;linarith [mul_pos ep (exp_pos (T*s))]
theorem zoom_jet (H ε T s:ℝ):HasDerivAt (zoom H ε T) (T*(zoom H ε T s-H)) s:=by
  unfold zoom
  apply ((((hasDerivAt_id' s).const_mul T).exp.const_mul ε).const_add H).congr_deriv
  ring
theorem logCoord_jet {H ε T u:ℝ} (ep:0<ε) (Tp:0<T) (h:H<u):
    HasDerivAt (logCoord H ε T) (1/(T*(u-H))) u:=by
  unfold logCoord
  have E:(u-H)/ε≠0:=div_ne_zero (sub_pos.mpr h).ne' ep.ne'
  apply ((((hasDerivAt_id' u).sub_const H).div_const ε).log E).div_const T |>.congr_deriv
  field_simp [ep.ne',Tp.ne',(sub_pos.mpr h).ne'] <;>ring
theorem actual_core_jet {H ε T u:ℝ} (ep:0<ε) (Tp:0<T) (h:H<u):
    HasDerivAt (trialCore H ε T) (trialCoreD H ε T u) u:=by
  have A:0<u-H:=sub_pos.mpr h
  have S:=((hasDerivAt_id' u).sub_const H).sqrt A.ne'
  have B:HasDerivAt (fun u=>bump (logCoord H ε T u))
      (bumpD (logCoord H ε T u)*(1/(T*(u-H)))) u:=
    (bump_jet (logCoord H ε T u)).comp u (logCoord_jet ep Tp h)
  unfold trialCore trialCoreD
  apply (B.fun_div S (sqrt_pos.mpr A).ne').congr_deriv
  have E:(sqrt (u-H))^2=u-H:=sq_sqrt A.le
  field_simp [Tp.ne',A.ne',(sqrt_pos.mpr A).ne']
  rw [E]
  ring
theorem coord_zoom {H ε T:ℝ} (ep:0<ε) (Tp:0<T) (s:ℝ):logCoord H ε T (zoom H ε T s)=s:=by
  unfold logCoord zoom
  rw [show (H+ε*exp (T*s)-H)/ε=exp (T*s) by field_simp [ep.ne'] <;>ring,log_exp]
  field_simp [Tp.ne']
theorem zero_endpoint {H ε T:ℝ} (ep:0<ε) (Tp:0<T):
    trialCore H ε T (zoom H ε T 0)=0 ∧ trialCore H ε T (zoom H ε T 1)=0 ∧
    trialCoreD H ε T (zoom H ε T 0)=0 ∧ trialCoreD H ε T (zoom H ε T 1)=0:=by
  unfold trialCore trialCoreD
  simp [coord_zoom ep Tp,bump_ends]
def transformedDensity (L H a q M2 ε T s:ℝ):ℝ:=
  let u:=zoom H ε T s
  T*(u^3/L^3)*(throatB L H u*(bumpD s/T-bump s/2)^2+reducedPotential L H a q M2 u*(bump s)^2)
theorem actual_transformed_density {L H a ε T:ℝ} (lp:0<L) (hp:0<H) (ep:0<ε) (Tp:0<T)
    (ext:a^2*L^2=6*H^6) (q M2 s:ℝ):
    let u:=zoom H ε T s
    radialDensity L H a q M2 u (trialCore H ε T u) (trialCoreD H ε T u)*(T*(u-H))=
      transformedDensity L H a q M2 ε T s:=by
  intro u
  have h:H<u:=zoom_exterior ep T s
  have x:0<u-H:=sub_pos.mpr h
  have S:sqrt (u-H)≠0:=(sqrt_pos.mpr x).ne'
  rw [true_reduced_density lp hp h ext]
  unfold trialCore trialCoreD transformedDensity
  change _=T*(u^3/L^3)*(throatB L H u*(bumpD s/T-bump s/2)^2+reducedPotential L H a q M2 u*(bump s)^2)
  have E:logCoord H ε T u=s:=coord_zoom ep Tp s
  rw [E]
  field_simp [lp.ne',Tp.ne',x.ne',S]
  rw [sq_sqrt x.le] <;> ring
theorem core_continuous {H ε T:ℝ} (ep:0<ε) :
    ContinuousOn (trialCore H ε T) (Ioi H) ∧ ContinuousOn (trialCoreD H ε T) (Ioi H):=by
  have A:ContinuousOn (fun u:ℝ=>u-H) (Ioi H):=(continuous_id.sub continuous_const).continuousOn
  have S:ContinuousOn (fun u:ℝ=>sqrt (u-H)) (Ioi H):=A.sqrt
  have L:ContinuousOn (logCoord H ε T) (Ioi H):=by
    unfold logCoord
    exact ((A.div_const ε).log (fun u h=>div_ne_zero (sub_pos.mpr h).ne' ep.ne')).div_const T
  have B:ContinuousOn (fun u=>bump (logCoord H ε T u)) (Ioi H):=bump_cont.comp_continuousOn L
  have D:ContinuousOn (fun u=>bumpD (logCoord H ε T u)) (Ioi H):=bumpD_cont.comp_continuousOn L
  have E(u:ℝ)(h:u∈Ioi H):sqrt (u-H)≠0:=(sqrt_pos.mpr (sub_pos.mpr h)).ne'
  exact ⟨B.div S E,((D.div_const T).sub (B.div_const 2)).div (A.mul S) (fun u h=>mul_ne_zero (sub_pos.mpr h).ne' (E u h))⟩
theorem throatB_continuous {L H:ℝ} (lp:0<L):ContinuousOn (throatB L H) (Ioi (0:ℝ)):=by
  unfold throatB
  fun_prop (disch:=first | exact lp.ne'|intro u hu;have h:0<u:=hu;positivity)
theorem throatC_continuous {L H a:ℝ} (lp:0<L) (hp:0<H):ContinuousOn (throatC L H a) (Ioi (0:ℝ)):=by
  unfold throatC
  fun_prop (disch:=first | exact lp.ne' | exact hp.ne' | intro u hu;have h:0<u:=hu;positivity)
theorem reduced_continuous {L H a q M2:ℝ} (lp:0<L) (hp:0<H):
    ContinuousOn (reducedPotential L H a q M2) (Ioi (0:ℝ)):=by
  have A:ContinuousOn (throatC L H a) (Ioi (0:ℝ)):=throatC_continuous lp hp
  have B:ContinuousOn (throatB L H) (Ioi (0:ℝ)):=throatB_continuous lp
  have Q:ContinuousOn (fun u=>q^2*(throatC L H a u)^2) (Ioi (0:ℝ)):=(A.pow 2).const_mul (q^2)
  unfold reducedPotential
  exact continuousOn_const.sub (Q.div B (fun u hu=>(B_positive lp hp hu).ne'))
theorem true_core_action {L H a ε T:ℝ} (lp:0<L) (hp:0<H) (ep:0<ε) (Tp:0<T)
    (ext:a^2*L^2=6*H^6) (q M2:ℝ):
    (∫u in zoom H ε T 0..zoom H ε T 1,
      radialDensity L H a q M2 u (trialCore H ε T u) (trialCoreD H ε T u))=
    ∫s in (0:ℝ)..1,transformedDensity L H a q M2 ε T s:=by
  have I:ContinuousOn (fun u=>radialDensity L H a q M2 u (trialCore H ε T u) (trialCoreD H ε T u)) (Ioi H):=by
    have ⟨V,D⟩:=core_continuous (H:=H) (T:=T) ep
    have U:ContinuousOn (fun u:ℝ=>u-H) (Ioi H):=(continuous_id.sub continuous_const).continuousOn
    have R:ContinuousOn (fun u=>throatB L H u) (Ioi H):=(throatB_continuous lp).mono (Ioi_subset_Ioi hp.le)
    have P:ContinuousOn (fun u=>reducedPotential L H a q M2 u) (Ioi H):=
      (reduced_continuous lp hp).mono (Ioi_subset_Ioi hp.le)
    have Q:ContinuousOn (fun u:ℝ=>u^3/L^3) (Ioi H):=(continuous_id.pow 3).continuousOn.div_const _
    apply (Q.mul (((U.pow 2).mul R |>.mul (D.pow 2)).add (P.mul (V.pow 2)))).congr
    intro u hu
    exact true_reduced_density lp hp hu ext q M2 _ _
  have J:ContinuousOn (fun s=>T*(zoom H ε T s-H)) (uIcc (0:ℝ) 1):=by unfold zoom;fun_prop
  have K:ContinuousOn (fun u=>radialDensity L H a q M2 u (trialCore H ε T u) (trialCoreD H ε T u))
    ((zoom H ε T) '' uIcc (0:ℝ) 1):=I.mono (by rintro _ ⟨s,hs,rfl⟩;exact zoom_exterior ep T s)
  have D:=intervalIntegral.integral_comp_mul_deriv' (a:=(0:ℝ)) (b:=1) (fun s _=>zoom_jet H ε T s) J K
  rw [←D]
  apply intervalIntegral.integral_congr
  intro s hs
  exact actual_transformed_density lp hp ep Tp ext q M2 s
#print axioms actual_core_jet
#print axioms actual_transformed_density
#print axioms true_core_action
end AdS5CFT4.Gauge.RNScalar

