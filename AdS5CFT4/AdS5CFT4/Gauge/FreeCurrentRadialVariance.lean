import AdS5CFT4.Gauge.FreeThermalVarianceMoment
import AdS5CFT4.Moduli.RenyiRebuiltFreeModes
/-! The charged-current diagonal number variance has the genuine radial
p² measure, not the p⁴ stress moment. Integration by parts uses the
actual Gibbs derivative and both endpoint limits. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeCurrent
open Real Filter Set MeasureTheory
open scoped Topology
open FreeThermal (occupation fluctuation occupation_d nB nF nB_nonneg nF_range vB_nonneg vF_nonneg)
open Moduli.RenyiRebuilt (bose1 fermi1 bose1_L1 fermi1_L1 bose1_integral fermi1_integral)
def radial1(F:Bool)(k p:ℝ):ℝ:=p*occupation F k p
def work(F:Bool)(k p:ℝ):ℝ:=p^2*occupation F k p
def variance2(F:Bool)(k p:ℝ):ℝ:=k*p^2*fluctuation F k p
theorem radial1_eq(F:Bool)(k:ℝ):radial1 F k=if F then fermi1 k else bose1 k:=by
  cases F <;>funext p <;>simp [radial1,occupation,nB,nF,bose1,fermi1,div_eq_mul_inv]
theorem radial1_L1(F:Bool){k:ℝ}(h:0<k):IntegrableOn (radial1 F k) (Ioi 0):=by
  rw [radial1_eq];cases F
  · exact bose1_L1 h
  · exact fermi1_L1 h
theorem work_d(F:Bool){k p:ℝ}(h:0<k)(hp:0<p):
    HasDerivAt (work F k) (2*radial1 F k p-variance2 F k p) p:=by
  apply ((hasDerivAt_pow 2 p).mul (occupation_d F h hp)).congr_deriv
  unfold radial1 variance2;norm_num;ring
theorem variance_pos(F:Bool){k p:ℝ}(h:0<k)(hp:0<p):0≤variance2 F k p:=by
  unfold variance2 fluctuation;cases F
  · exact mul_nonneg (by positivity) (vB_nonneg h hp)
  · exact mul_nonneg (by positivity) (vF_nonneg k p)
theorem work_pos(F:Bool){k p:ℝ}(h:0<k)(hp:0<p):0≤work F k p:=by
  unfold work occupation;cases F
  · exact mul_nonneg (by positivity) (nB_nonneg h hp)
  · exact mul_nonneg (by positivity) (nF_range k p).1
theorem work_uv(F:Bool){k:ℝ}(h:0<k):Tendsto (work F k) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have t:Tendsto (fun p:ℝ=>p) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=(t.div_const k).add (t.pow 2);norm_num at A
  apply squeeze_zero' _ _ A
  · filter_upwards [self_mem_nhdsWithin] with p (hp:0<p)
    exact work_pos F h hp
  · filter_upwards [self_mem_nhdsWithin] with p (hp:0<p)
    unfold work occupation;cases F
    · have E:k*p≤exp (k*p)-1:=by linarith [add_one_le_exp (k*p)]
      simp only [Bool.false_eq_true,if_false,nB]
      have K:p^2/(exp (k*p)-1)≤p^2/(k*p):=div_le_div_of_nonneg_left (by positivity) (mul_pos h hp) E
      have J:p^2/(k*p)=p/k:=by field_simp [h.ne',hp.ne'] <;>ring
      rw [J] at K
      calc _=p^2/(exp (k*p)-1):=by ring
           _≤p/k:=K
           _≤_:=le_add_of_nonneg_right (by positivity)
    · simp only [if_true]
      calc _≤p^2:=mul_le_of_le_one_right (by positivity) (nF_range k p).2
           _≤_:=le_add_of_nonneg_left (by positivity)
theorem work_ir(F:Bool){k:ℝ}(h:0<k):Tendsto (work F k) atTop (𝓝 0):=by
  have A:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) k h).const_mul 2;norm_num at A
  apply squeeze_zero' _ _ A
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp;exact work_pos F h hp
  · filter_upwards [eventually_ge_atTop (1/k)] with p hp
    have P:0<p:=(one_div_pos.mpr h).trans_le hp
    have K:1≤k*p:=by simpa only [mul_comm] using (div_le_iff₀ h).mp hp
    have E:2≤exp (k*p):=by linarith [add_one_le_exp (k*p)]
    have t:=exp_pos (k*p)
    have B:1/(exp (k*p)-1)≤2/exp (k*p):=by
      apply (div_le_div_iff₀ (by linarith) t).mpr;linarith
    have C:1/(exp (k*p)+1)≤2/exp (k*p):=by
      apply (div_le_div_iff₀ (by positivity) t).mpr;linarith
    rw [exp_neg]
    unfold work occupation;cases F
    · simp only [Bool.false_eq_true,if_false,nB]
      calc _≤p^2*(2/exp (k*p)):=mul_le_mul_of_nonneg_left B (by positivity)
           _=_:=by ring
    · simp only [if_true,nF]
      calc _≤p^2*(2/exp (k*p)):=mul_le_mul_of_nonneg_left C (by positivity)
           _=_:=by ring
theorem radial1_cont(F:Bool){k:ℝ}(h:0<k):ContinuousOn (radial1 F k) (Ioi 0):=by
  intro p hp
  exact (continuous_id.continuousAt.mul (occupation_d F h hp).continuousAt).continuousWithinAt
theorem primitive_d(F:Bool){k p:ℝ}(h:0<k)(hp:0<p):
    HasDerivAt (fun y=>∫u in (0:ℝ)..y,radial1 F k u) (radial1 F k p) p:=by
  have I:IntervalIntegrable (radial1 F k) volume 0 p:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).mpr ((radial1_L1 F h).mono_set Ioc_subset_Ioi_self)
  have C:ContinuousAt (radial1 F k) p:=((radial1_cont F h) p hp).continuousAt (Ioi_mem_nhds hp)
  have M:StronglyMeasurableAtFilter (radial1 F k) (𝓝 p) volume:=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun t ht=>((radial1_cont F h) t ht).continuousAt (Ioi_mem_nhds ht)) p hp
  exact intervalIntegral.integral_hasDerivAt_right I M C
theorem physical_variance_moment(F:Bool){k:ℝ}(h:0<k):
    IntegrableOn (variance2 F k) (Ioi 0)∧
    (∫p in Ioi (0:ℝ),variance2 F k p)=2*(∫p in Ioi (0:ℝ),radial1 F k p):=by
  let P:=fun p:ℝ=>2*(∫u in (0:ℝ)..p,radial1 F k u)-work F k p
  have D:∀p∈Ioi (0:ℝ),HasDerivAt P (variance2 F k p) p:=by
    intro p hp
    apply (((primitive_d F h hp).const_mul 2).sub (work_d F h hp)).congr_deriv;ring
  have P0:P 0=0:=by simp [P,work]
  have B:Tendsto (fun p=>∫u in (0:ℝ)..p,radial1 F k u) (𝓝[>] 0) (𝓝 0):=by
    have A:=(ShearSpectral.tail_cont (radial1_L1 F h)).const_sub (∫t in Ioi (0:ℝ),radial1 F k t)
    simp only [sub_self] at A
    apply A.congr'
    filter_upwards [self_mem_nhdsWithin] with p (hp:0<p)
    exact intervalIntegral.integral_Ioi_sub_Ioi (radial1_L1 F h) hp.le
  have U:Tendsto P (𝓝[>] 0) (𝓝 0):=by
    simpa only [mul_zero,sub_self] using (B.const_mul 2).sub (work_uv F h)
  have UV:ContinuousWithinAt P (Ici 0) 0:=by
    have E:Ici (0:ℝ)=insert 0 (Ioi 0):=by
      ext p;simp only [mem_Ici,mem_insert_iff,mem_Ioi]
      exact ⟨fun h=>h.eq_or_lt.imp Eq.symm id,fun h=>h.elim (fun e=>e.ge) le_of_lt⟩
    rw [E,continuousWithinAt_insert_self];change Tendsto _ _ (𝓝 (P 0));rw [P0];exact U
  have G:Tendsto P atTop (𝓝 (2*(∫p in Ioi (0:ℝ),radial1 F k p))):=by
    have A:Tendsto (fun p=>∫u in (0:ℝ)..p,radial1 F k u) atTop
       (𝓝 (∫p in Ioi (0:ℝ),radial1 F k p)):=
      intervalIntegral_tendsto_integral_Ioi 0 (radial1_L1 F h) tendsto_id
    simpa only [sub_zero] using (A.const_mul 2).sub (work_ir F h)
  have I:=integrableOn_Ioi_deriv_of_nonneg UV D (fun p hp=>variance_pos F h hp) G
  refine ⟨I,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto UV D I G,P0,sub_zero]
theorem boson_number_mass {k:ℝ}(h:0<k):
    (∫p in Ioi (0:ℝ),variance2 false k p)=π^2/(3*k^2):=by
  rw [(physical_variance_moment false h).2,radial1_eq]
  simp only [Bool.false_eq_true,if_false]
  rw [bose1_integral h];ring
theorem fermion_number_mass {k:ℝ}(h:0<k):
    (∫p in Ioi (0:ℝ),variance2 true k p)=π^2/(6*k^2):=by
  rw [(physical_variance_moment true h).2,radial1_eq]
  simp only [if_true];rw [fermi1_integral h];ring
#print axioms physical_variance_moment
#print axioms boson_number_mass
#print axioms fermion_number_mass
end AdS5CFT4.Gauge.FreeCurrent
