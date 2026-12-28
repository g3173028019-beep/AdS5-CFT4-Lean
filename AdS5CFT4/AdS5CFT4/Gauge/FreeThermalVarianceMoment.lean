import AdS5CFT4.Gauge.FreeThermalNumberVariance
import AdS5CFT4.Moduli.D3ThermalGas
import AdS5CFT4.Gauge.ShearSpectralFluxLimit
/-! The number-diagonal variance moment in the actual massless gas.
Use the exact differentiated Bose/Fermi occupation and true endpoint
work to obtain the fourth-momentum variance integral from the already
proved independent third-momentum energy integral. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeThermal
open Real Filter Set MeasureTheory Moduli.Black.Gas
open scoped Topology
def occupation (F:Bool) (k x:ℝ):ℝ:=if F then nF k x else nB k x
def fluctuation (F:Bool) (k x:ℝ):ℝ:=if F then vF k x else vB k x
def mom (F:Bool) (k x:ℝ):ℝ:=x^3*occupation F k x
def occWork (F:Bool) (k x:ℝ):ℝ:=x^4*occupation F k x
def varMom (F:Bool) (k x:ℝ):ℝ:=k*x^4*fluctuation F k x
theorem mom_eq (F:Bool) (k:ℝ):mom F k=(if F then fermi k else bose k):=by
  cases F <;>funext x <;>simp [mom,occupation,nB,nF,bose,fermi,div_eq_mul_inv]
theorem mom_integrable (F:Bool) {k:ℝ} (h:0<k):IntegrableOn (mom F k) (Ioi 0):=by
  rw [mom_eq];cases F
  · exact bose_integrable h
  · exact fermi_integrable h
theorem occupation_d (F:Bool) {k x:ℝ} (h:0<k) (p:0<x):
    HasDerivAt (occupation F k) (-k*fluctuation F k x) x:=by
  cases F
  · exact nB_d h p
  · exact nF_d k x
theorem occWork_d (F:Bool) {k x:ℝ} (h:0<k) (p:0<x):
    HasDerivAt (occWork F k) (4*mom F k x-varMom F k x) x:=by
  apply ((hasDerivAt_pow 4 x).mul (occupation_d F h p)).congr_deriv
  unfold mom varMom;norm_num <;>ring
theorem varMom_nonneg (F:Bool) {k x:ℝ} (h:0<k) (p:0<x):0≤varMom F k x:=by
  unfold varMom fluctuation;cases F
  · exact mul_nonneg (by positivity) (vB_nonneg h p)
  · exact mul_nonneg (by positivity) (vF_nonneg k x)
theorem occWork_nonneg (F:Bool) {k x:ℝ} (h:0<k) (p:0<x):0≤occWork F k x:=by
  unfold occWork occupation;cases F
  · exact mul_nonneg (by positivity) (nB_nonneg h p)
  · exact mul_nonneg (by positivity) (nF_range k x).1
theorem occWork_uv (F:Bool) {k:ℝ} (h:0<k):
    Tendsto (occWork F k) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have t:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=((t.pow 3).div_const k).add (t.pow 4);norm_num at A
  apply squeeze_zero' _ _ A
  · filter_upwards [self_mem_nhdsWithin] with x (p:0<x);exact occWork_nonneg F h p
  · filter_upwards [self_mem_nhdsWithin] with x (p:0<x)
    unfold occWork occupation;cases F
    · have D:0<Real.exp (k*x)-1:=sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos h p))
      have e:k*x≤Real.exp (k*x)-1:=by linarith [Real.add_one_le_exp (k*x)]
      simp only [Bool.false_eq_true,if_false,nB]
      have B:x^4/(Real.exp (k*x)-1)≤x^4/(k*x):=div_le_div_of_nonneg_left (by positivity) (mul_pos h p) e
      have v:x^4/(k*x)=x^3/k:=by field_simp [h.ne',p.ne'] <;>ring
      rw [v] at B
      calc _=x^4/(Real.exp (k*x)-1):=by ring
        _≤x^3/k:=B
        _≤_:=le_add_of_nonneg_right (by positivity)
    · simp only [ite_true]
      calc _≤x^4:=mul_le_of_le_one_right (by positivity) (nF_range k x).2
        _≤_:=le_add_of_nonneg_left (by positivity)
theorem occWork_ir (F:Bool) {k:ℝ} (h:0<k):Tendsto (occWork F k) atTop (𝓝 0):=by
  have A:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℝ) k h).const_mul 2;norm_num at A
  apply squeeze_zero' _ _ A
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x p;exact occWork_nonneg F h p
  · filter_upwards [eventually_ge_atTop (1/k)] with x p
    have X:0<x:=(one_div_pos.mpr h).trans_le p
    have K:1≤k*x:=by simpa only [mul_comm] using (div_le_iff₀ h).mp p
    have E:2≤Real.exp (k*x):=by linarith [Real.add_one_le_exp (k*x)]
    have t:0<Real.exp (k*x):=Real.exp_pos _
    have B:1/(Real.exp (k*x)-1)≤2/Real.exp (k*x):=by
      apply (div_le_div_iff₀ (by linarith) t).mpr;linarith
    have C:1/(Real.exp (k*x)+1)≤2/Real.exp (k*x):=by
      apply (div_le_div_iff₀ (by positivity) t).mpr;linarith
    rw [Real.exp_neg]
    unfold occWork occupation;cases F
    · simp only [Bool.false_eq_true,if_false,nB]
      calc _≤x^4*(2/Real.exp (k*x)):=mul_le_mul_of_nonneg_left B (by positivity)
        _=_:=by ring
    · simp only [ite_true,nF]
      calc _≤x^4*(2/Real.exp (k*x)):=mul_le_mul_of_nonneg_left C (by positivity)
        _=_:=by ring
theorem mom_cont (F:Bool) {k:ℝ} (h:0<k):ContinuousOn (mom F k) (Ioi 0):=by
  intro x p;exact ((continuous_id.continuousAt.pow 3).mul (occupation_d F h p).continuousAt).continuousWithinAt
theorem mom_primitive_d (F:Bool) {k x:ℝ} (h:0<k) (p:0<x):
    HasDerivAt (fun y=>∫u in (0:ℝ)..y,mom F k u) (mom F k x) x:=by
  have i:IntervalIntegrable (mom F k) volume 0 x:=(intervalIntegrable_iff_integrableOn_Ioc_of_le p.le).mpr ((mom_integrable F h).mono_set Ioc_subset_Ioi_self)
  have c:ContinuousAt (mom F k) x:=((mom_cont F h) x p).continuousAt (Ioi_mem_nhds p)
  have m:StronglyMeasurableAtFilter (mom F k) (𝓝 x) volume:=ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (fun t ht=>((mom_cont F h) t ht).continuousAt (Ioi_mem_nhds ht)) x p
  exact intervalIntegral.integral_hasDerivAt_right i m c
theorem variance_moment (F:Bool) {k:ℝ} (h:0<k):
    IntegrableOn (varMom F k) (Ioi 0) ∧ (∫x in Ioi (0:ℝ),varMom F k x)=4*(∫x in Ioi (0:ℝ),mom F k x):=by
  let P:=fun x:ℝ=>4*(∫u in (0:ℝ)..x,mom F k u)-occWork F k x
  have Fd:∀x∈Ioi (0:ℝ),HasDerivAt P (varMom F k x) x:=by
    intro x p;apply (((mom_primitive_d F h p).const_mul 4).sub (occWork_d F h p)).congr_deriv;ring
  have p0:P 0=0:=by simp [P,occWork]
  have B:Tendsto (fun x=>∫u in (0:ℝ)..x,mom F k u) (𝓝[>] 0) (𝓝 0):=by
    have A:=(ShearSpectral.tail_cont (mom_integrable F h)).const_sub (∫t in Ioi (0:ℝ),mom F k t)
    simp only [sub_self] at A
    apply A.congr'
    filter_upwards [self_mem_nhdsWithin] with x (p:0<x)
    exact intervalIntegral.integral_Ioi_sub_Ioi (mom_integrable F h) p.le
  have U:Tendsto P (𝓝[>] 0) (𝓝 0):=by simpa only [mul_zero,sub_self] using (B.const_mul 4).sub (occWork_uv F h)
  have UV:ContinuousWithinAt P (Ici 0) 0:=by
    have e : Ici (0:ℝ)=insert 0 (Ioi 0):=by ext x;simp only [mem_Ici,mem_insert_iff,mem_Ioi];exact ⟨fun h=>h.eq_or_lt.imp Eq.symm id,fun h=>h.elim (fun e=>e.ge) le_of_lt⟩
    rw [e,continuousWithinAt_insert_self];change Tendsto _ _ (𝓝 (P 0));rw [p0];exact U
  have G:Tendsto P atTop (𝓝 (4*(∫u in Ioi (0:ℝ),mom F k u))):=by
    have A:Tendsto (fun x=>∫u in (0:ℝ)..x,mom F k u) atTop (𝓝 (∫u in Ioi (0:ℝ),mom F k u)):=intervalIntegral_tendsto_integral_Ioi 0 (mom_integrable F h) tendsto_id
    simpa only [sub_zero] using (A.const_mul 4).sub (occWork_ir F h)
  have E:=integrableOn_Ioi_deriv_of_nonneg UV Fd (fun x hx=>varMom_nonneg F h hx) G
  refine ⟨E,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto UV Fd E G,p0,sub_zero]
#print axioms variance_moment
end AdS5CFT4.Gauge.FreeThermal

