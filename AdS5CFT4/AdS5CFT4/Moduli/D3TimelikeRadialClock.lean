import AdS5CFT4.Moduli.D3Throat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
namespace AdS5CFT4.Moduli.TimelikeClock
open Real Set Filter Finset MeasureTheory
open scoped Topology Interval BigOperators

def warp(h Q r:ℝ):ℝ:=h+Q/r^4
def lapse(h Q r:ℝ):ℝ:=r^2/sqrt (Q+h*r^4)
lemma lapse_den {h Q r:ℝ}(h0:0≤h)(qp:0<Q):0<sqrt (Q+h*r^4):=by positivity
lemma lapse_pos {h Q r:ℝ}(h0:0≤h)(qp:0<Q)(rp:0<r):0<lapse h Q r:=by unfold lapse;positivity
lemma actual_lapse {h Q r:ℝ}(h0:0≤h)(qp:0<Q)(rp:0<r):lapse h Q r=(sqrt (warp h Q r))⁻¹:=by
  have W:0<warp h Q r:=by unfold warp;positivity
  have E:Q+h*r^4=r^4*warp h Q r:=by unfold warp;field_simp [rp.ne'] <;>ring
  unfold lapse
  rw [E,sqrt_mul (pow_nonneg rp.le 4),show r^4=(r^2)^2 by ring,sqrt_sq (sq_nonneg r)]
  field_simp [rp.ne',(sqrt_pos.mpr W).ne']

def timeAxis(dt:ℝ):FourTangent:=fun i=>if i=0 then dt else 0
lemma actual_radial_metric {h Q r:ℝ}(h0:0≤h)(qp:0<Q)(rp:0<r)(dt dr:ℝ)(v:D3Transverse)(vn:‖v‖=1):
    d3MetricPair (warp h Q r) (timeAxis dt) (timeAxis dt) (dr • v) (dr • v)=
       -lapse h Q r*dt^2+dr^2/lapse h Q r:=by
  rw [actual_lapse h0 qp rp]
  unfold d3MetricPair
  rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,vn,mul_one,sq_abs]
  simp [minkowski4,timeAxis,Fin.sum_univ_succ,div_eq_mul_inv] <;>ring

theorem actual_normalized_constraint {h Q r:ℝ}(h0:0≤h)(qp:0<Q)(rp:0<r)(E dt dr:ℝ)
   (v:D3Transverse)(vn:‖v‖=1)(en:lapse h Q r*dt=E)
   (pr:d3MetricPair (warp h Q r) (timeAxis dt) (timeAxis dt) (dr • v) (dr • v)= -1):
   dt=E/lapse h Q r ∧ dr^2=E^2-lapse h Q r:=by
  have p:=lapse_pos h0 qp rp
  have D:dt=E/lapse h Q r:=(eq_div_iff p.ne').mpr (by simpa [mul_comm] using en)
  rw [actual_radial_metric h0 qp rp dt dr v vn,D] at pr
  refine ⟨D,?_⟩
  field_simp [p.ne'] at pr
  nlinarith

def speed(h Q E r:ℝ):ℝ:=sqrt (E^2-lapse h Q r)
def properRate(h Q E r:ℝ):ℝ:=1/speed h Q E r
def timeRate(h Q E r:ℝ):ℝ:=E/(lapse h Q r*speed h Q E r)
lemma lapse_upper {h Q r R:ℝ}(h0:0≤h)(qp:0<Q)(r0:0≤r)(rr:r≤R):lapse h Q r≤R^2/sqrt Q:=by
  unfold lapse
  calc
    _≤r^2/sqrt Q:=div_le_div_of_nonneg_left (sq_nonneg r) (sqrt_pos.mpr qp) (sqrt_le_sqrt (le_add_of_nonneg_right (by positivity : 0≤h*r^4)))
    _≤_:=div_le_div_of_nonneg_right (by nlinarith) (sqrt_nonneg _)
lemma speed_pos {h Q E r R:ℝ}(h0:0≤h)(qp:0<Q)(r0:0≤r)(rr:r≤R)(ep:R^2/sqrt Q<E^2):0<speed h Q E r:=by
  unfold speed
  exact sqrt_pos.mpr (sub_pos.mpr ((lapse_upper h0 qp r0 rr).trans_lt ep))
lemma lapse_cont {h Q:ℝ}(h0:0≤h)(qp:0<Q):Continuous (lapse h Q):=by
  unfold lapse
  exact (continuous_id.pow 2).div (by fun_prop) (fun r=> (lapse_den (r:=r) h0 qp).ne')
lemma proper_cont {h Q E R:ℝ}(h0:0≤h)(qp:0<Q)(ep:R^2/sqrt Q<E^2):
   ContinuousOn (properRate h Q E) (Icc (0:ℝ) R):=by
  unfold properRate
  apply continuousOn_const.div
  · exact (continuousOn_const.sub (lapse_cont h0 qp).continuousOn).sqrt
  · intro r hr;exact (speed_pos h0 qp hr.1 hr.2 ep).ne'

theorem finite_actual_proper_clock {h Q E R:ℝ}(h0:0≤h)(qp:0<Q)(Rp:0<R)(ep:R^2/sqrt Q<E^2):
   Tendsto (fun e:ℝ=>∫r in e..R,properRate h Q E r) (𝓝[>]0)
     (𝓝 (∫r in (0:ℝ)..R,properRate h Q E r)):=by
  have C:IntegrableOn (properRate h Q E) (uIcc (0:ℝ) R):=by
    rw [uIcc_of_le Rp.le];exact (proper_cont h0 qp ep).integrableOn_Icc
  have T:=intervalIntegral.continuousOn_primitive_interval_left C 0 left_mem_uIcc
  apply T.tendsto.mono_left
  rw [uIcc_of_le Rp.le]
  apply nhdsWithin_le_iff.mpr
  filter_upwards [Ioo_mem_nhdsGT Rp] with t ht
  exact ⟨ht.1.le,ht.2.le⟩

lemma external_density_lower {h Q E r R:ℝ}(h0:0≤h)(qp:0<Q)(rp:0<r)(rr:r≤R)(Ep:0<E)(ep:R^2/sqrt Q<E^2):
    sqrt Q/r^2≤timeRate h Q E r:=by
  have p:=lapse_pos h0 qp rp
  have q:=speed_pos h0 qp rp.le rr ep
  have f:=lapse_upper (R:=r) h0 qp rp.le le_rfl
  have A:sqrt Q/r^2≤(lapse h Q r)⁻¹:=by
    have E:sqrt Q/r^2=(r^2/sqrt Q)⁻¹:=by field_simp [rp.ne',(sqrt_pos.mpr qp).ne']
    rw [E]
    exact (inv_le_inv₀ (by positivity : 0<r^2/sqrt Q) p).mpr f
  have B:speed h Q E r≤E:=by
    unfold speed
    calc _≤sqrt (E^2):=sqrt_le_sqrt (sub_le_self _ p.le)
         _=E:=sqrt_sq Ep.le
  unfold timeRate
  apply A.trans
  apply (le_div_iff₀ (mul_pos p q)).mpr
  calc _=speed h Q E r:=by field_simp [p.ne']
       _≤E:=B

theorem actual_external_cutoff_bound {h Q E e R:ℝ}(h0:0≤h)(qp:0<Q)(Ep:0<E)(ep:0<e)(er:e≤R)
  (ee:R^2/sqrt Q<E^2):sqrt Q*(e⁻¹-R⁻¹)≤∫r in e..R,timeRate h Q E r:=by
  have C:ContinuousOn (timeRate h Q E) (Icc e R):=by
    unfold timeRate
    apply continuousOn_const.div
    · apply (lapse_cont h0 qp).continuousOn.mul
      exact (continuousOn_const.sub (lapse_cont h0 qp).continuousOn).sqrt
    · intro r hr
      exact mul_ne_zero (lapse_pos h0 qp (ep.trans_le hr.1)).ne' (speed_pos h0 qp (ep.trans_le hr.1).le hr.2 ee).ne'
  have D:ContinuousOn (fun r:ℝ=>sqrt Q/r^2) (Icc e R):=continuousOn_const.div (continuous_id.pow 2).continuousOn
     (fun r hr=>by change r^2≠0;exact pow_ne_zero _ (ep.trans_le hr.1).ne')
  have P:ContinuousOn (fun r:ℝ=>-sqrt Q/r) (Icc e R):=continuousOn_const.div continuousOn_id (fun r hr=>(ep.trans_le hr.1).ne')
  have J(r:ℝ)(hr:r∈Ioo e R):HasDerivAt (fun r=>-sqrt Q/r) (sqrt Q/r^2) r:=by
    apply ((hasDerivAt_const r (-sqrt Q)).div (hasDerivAt_id r) (ep.trans hr.1).ne').congr_deriv
    simp only [id_eq];ring
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le er P J (D.intervalIntegrable_of_Icc er)
  have H':(∫r in e..R,sqrt Q/r^2)=sqrt Q*(e⁻¹-R⁻¹):=by rw [H];ring
  rw [←H']
  exact intervalIntegral.integral_mono_on er (D.intervalIntegrable_of_Icc er) (C.intervalIntegrable_of_Icc er)
    (fun r hr=>external_density_lower h0 qp (ep.trans_le hr.1) hr.2 Ep ee)

theorem infinite_actual_external_clock {h Q E R:ℝ}(h0:0≤h)(qp:0<Q)(Ep:0<E)(Rp:0<R)(ee:R^2/sqrt Q<E^2):
  Tendsto (fun e:ℝ=>∫r in e..R,timeRate h Q E r) (𝓝[>]0) atTop:=by
  have A0:Tendsto (fun e:ℝ=>e⁻¹-R⁻¹) (𝓝[>]0) atTop:=by
    simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right _ (-R⁻¹) tendsto_inv_nhdsGT_zero)
  apply tendsto_atTop_mono' _ ?_ (A0.const_mul_atTop (sqrt_pos.mpr qp))
  filter_upwards [Ioo_mem_nhdsGT Rp] with e he
  exact actual_external_cutoff_bound h0 qp Ep he.1 he.2.le ee
#print axioms actual_normalized_constraint
#print axioms finite_actual_proper_clock
#print axioms infinite_actual_external_clock
end AdS5CFT4.Moduli.TimelikeClock
