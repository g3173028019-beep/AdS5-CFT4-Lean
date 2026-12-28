import AdS5CFT4.Perturbative.BFKLLogRadius

/-! # Fubini and absolute integrability for the transverse emission integral

Pull back the actual Cartesian Lebesgue measure to the punctured polar
chart. The zero-measure unit radial shell is not a physical pole after
real–virtual cancellation. The log-radial absolute bound is uniform, so
no formal subtraction of divergent child trajectories occurs. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Filter MeasureTheory Set AdS5CFT4.Moduli.LLM
open scoped Interval Topology
set_option linter.unusedSimpArgs false

def boxA :=Ioo (-π) π
def boxR :=Ioi (0:ℝ)
def J (F:ℝ→ℝ) (p:ℝ×ℝ):=p.1*child F (polarPoint p.1 p.2)
def radialBound (F:ℝ→ℝ) (r:ℝ):=|F 0| *radialC r+|F (log r)-F 0| *radialA r
def logShell (F:ℝ→ℝ) (x:ℝ):=F 0*base x+(F x-F 0)*transfer x

theorem half_log_L1 {F:ℝ→ℝ} (M:Measurable F) {k:ℝ} (K:0≤k) (V:∀x,|F x-F 0|≤k*|x|):
    IntegrableOn (radialBound F) boxR:=by
  apply (integrable_comp_exp (radialBound F)).mp
  have I:= (base_L1.const_mul |F 0|).add (major_L1.const_mul k)
  have mc:Measurable radialC:=by
    unfold radialC;apply Measurable.ite (measurableSet_lt measurable_id measurable_const) <;> fun_prop
  have m:Measurable (fun x:ℝ=>exp x • radialBound F (exp x)):=by unfold radialBound radialA;fun_prop
  apply I.mono' m.aestronglyMeasurable
  apply Eventually.of_forall;intro x
  simp only [radialBound,smul_eq_mul,log_exp,Pi.add_apply]
  have P:exp x*(|F 0| *radialC (exp x)+|F x-F 0| *radialA (exp x))=
      |F 0| *base x+|F x-F 0| *transfer x:=by rw [←log_base,←log_transfer];ring
  rw [P,Real.norm_of_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (by unfold base;positivity))
      (mul_nonneg (abs_nonneg _) (transfer_nonneg _)))]
  apply add_le_add_right
  calc
    _≤(k*|x|)*transfer x:=mul_le_mul_of_nonneg_right (V x) (transfer_nonneg _)
    _=k*(|x| *transfer x):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (collinear_major x) K

theorem angle_seam (f:ℝ→ℝ) (H:Function.Periodic f (2*π)):
    (∫θ in boxA,f θ)=∫θ in (0:ℝ)..2*π,f θ:=by
  unfold boxA;rw [setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le (by linarith [pi_pos])]
  simpa only [show -π+2*π=π by ring,zero_add] using H.intervalIntegral_add_eq (-π) 0

theorem angle_L1 (F:ℝ→ℝ) {r:ℝ} (R:0<r) (N:r≠1):
    IntegrableOn (fun θ=>J F (r,θ)) boxA ∧ (∫θ in boxA,‖J F (r,θ)‖)≤radialBound F r:=by
  have C:Continuous (fun θ=>J F (r,θ)):=by
    change Continuous (fun θ=>r*child F (polarPoint r θ));simp_rw [physical_angle F R]
    exact ((az_cont R N).2.const_mul _).add ((az_cont R N).1.const_mul _)
  refine ⟨C.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self,?_⟩
  rw [angle_seam _ (fun θ=>by simp only [J,polar_period r θ])]
  let up:=fun θ=>|F 0| *cancelAz r θ+|F (log r)-F 0| *unitAz r θ
  have Q:Continuous up:=((az_cont R N).2.const_mul _).add ((az_cont R N).1.const_mul _)
  have B (θ:ℝ):‖J F (r,θ)‖≤up θ:=by
    unfold J up;rw [physical_angle F R,Real.norm_eq_abs];apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (az_positive R N θ).1,abs_of_nonneg (az_positive R N θ).2]
  apply (intervalIntegral.integral_mono (by positivity : (0:ℝ)≤2*π) (C.norm.intervalIntegrable ..) (Q.intervalIntegrable ..) B).trans_eq
  unfold up radialBound;rw [intervalIntegral.integral_add (((az_cont R N).2.const_mul _).intervalIntegrable ..)
      (((az_cont R N).1.const_mul _).intervalIntegrable ..)]
  simp only [intervalIntegral.integral_const_mul,(full_azimuth R N).1,(full_azimuth R N).2]

theorem jac_of_bound {F:ℝ→ℝ} (M:Measurable F) (bound:IntegrableOn (radialBound F) boxR):
    IntegrableOn (J F) (boxR ×ˢ boxA):=by
  have m:Measurable (J F):=by unfold J child state polarPoint;fun_prop
  rw [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict]
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  have E:∀ᵐ r∂volume.restrict boxR,0<r ∧ r≠1:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi,ae_restrict_of_ae (volume.ae_ne (1:ℝ))] with r H N
    exact ⟨H,N⟩
  refine ⟨E.mono (fun r h=>(angle_L1 F h.1 h.2).1),?_⟩
  have m2: AEStronglyMeasurable (fun r:ℝ=>∫θ in boxA,‖J F (r,θ)‖) (volume.restrict boxR):=
    m.aestronglyMeasurable.norm.integral_prod_right'
  apply bound.mono' m2
  filter_upwards [E] with r h
  rw [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))]
  exact (angle_L1 F h.1 h.2).2

theorem jac_L1 {F:ℝ→ℝ} (M:Measurable F) {k:ℝ} (K:0≤k) (V:∀x,|F x-F 0|≤k*|x|):
    IntegrableOn (J F) (boxR ×ˢ boxA):=jac_of_bound M (half_log_L1 M K V)

theorem child_of_jac {F:ℝ→ℝ} (M:Measurable F) (A:IntegrableOn (J F) (boxR ×ˢ boxA)):
    Integrable (child F):=by
  have JI:=A.hasFiniteIntegral
  refine ⟨(show Measurable (child F) by unfold child state;fun_prop).aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral at JI ⊢
  rw [←Complex.lintegral_comp_polarCoord_symm,polarCoord_target]
  apply lt_of_eq_of_lt _ JI
  apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  change ENNReal.ofReal p.1*‖child F (Complex.polarCoord.symm p)‖ₑ=‖J F p‖ₑ
  simp only [J,eNorm_mul,Real.eNorm_eq_ofReal hp.1.le,Complex.polarCoord_symm_apply,polarPoint]

theorem child_L1 {F:ℝ→ℝ} (M:Measurable F) {k:ℝ} (K:0≤k) (V:∀x,|F x-F 0|≤k*|x|):
    Integrable (child F):=child_of_jac M (jac_L1 M K V)

theorem plane_of_bound {F:ℝ→ℝ} (M:Measurable F) (bound:IntegrableOn (radialBound F) boxR):
    Integrable (dipole F) ∧ (∫z:ℂ,dipole F z)/(2*π)=(∫x:ℝ,logShell F x)/π:=by
  have JI:=jac_of_bound M bound
  have A:=child_of_jac M JI
  have B:Integrable (fun z:ℂ=>child F (1-z)):=A.comp_sub_left 1
  have D:dipole F=fun z=>child F z+child F (1-z):=funext (divide_virtual F)
  have H:(∫z:ℂ,child F z)=∫r in boxR,∫θ in boxA,J F (r,θ):=by
    rw [←Complex.integral_comp_polarCoord_symm,polarCoord_target];simp only [Complex.polarCoord_symm_apply,smul_eq_mul]
    change (∫p in boxR ×ˢ boxA,J F p)=_
    rw [Measure.volume_eq_prod];exact setIntegral_prod (J F) (by simpa only [←Measure.volume_eq_prod] using JI)
  have U:(∫r in boxR,∫θ in boxA,J F (r,θ))=∫r in boxR,F 0*radialC r+(F (log r)-F 0)*radialA r:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi,ae_restrict_of_ae (volume.ae_ne (1:ℝ))] with r R N
    rw [angle_seam _ (fun θ=>by simp only [J,polar_period r θ])];exact sphere_slice F R N
  have S:(∫r in boxR,F 0*radialC r+(F (log r)-F 0)*radialA r)=∫u:ℝ,logShell F u:=by
    unfold boxR;rw [←integral_comp_exp];congr 1;funext u;simp only [smul_eq_mul,log_exp,logShell,←log_base,←log_transfer];ring
  rw [D,integral_add A B,integral_sub_left_eq_self,H,U,S]
  exact ⟨A.add B,by ring⟩

theorem true_plane {F:ℝ→ℝ} (M:Measurable F) {k:ℝ} (K:0≤k) (V:∀x,|F x-F 0|≤k*|x|):
    Integrable (dipole F) ∧ (∫z:ℂ,dipole F z)/(2*π)=(∫x:ℝ,logShell F x)/π:=
  plane_of_bound M (half_log_L1 M K V)

end AdS5CFT4.Perturbative.Regge
#print axioms AdS5CFT4.Perturbative.Regge.true_plane
