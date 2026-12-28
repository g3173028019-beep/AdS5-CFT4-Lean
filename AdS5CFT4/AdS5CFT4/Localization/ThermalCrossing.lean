import AdS5CFT4.Localization.ThermalFreeEnergy
import AdS5CFT4.Localization.ThermalProfile

/-! # Thermal action crossing, not just loss of the connected solution
For shallow turns the connected saddle is energetically preferred. Close
to the horizon we prove the opposite sign by a *divergent logarithmic*
lower bound on the appropriately rescaled positive area density. An
interior action crossing follows. This does not assume or assert that
the maximum geometric separation equals the screening transition. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ThermalString
open VacuumStripMath

theorem rational_cost {Z t : ℝ} (hZ : Z∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    counterDensity t (effective Z t) = black Z*t^2/
       (sqrt (1-t^4)*(sqrt (black (Z*t))+sqrt (1-t^4))) := by
  let F := black (Z*t)
  let G := 1-t^4
  have hf : 0<F := interior_scaled (Ioo_subset_Icc_self hZ) ht
  have hg : 0<G := turnPositive ht
  have hb : 0<black Z := turnPositive hZ
  have eq : F=G+t^4*black Z := by dsimp [F,G];linarith only [black_factor_cancellation Z t]
  have e : sqrt (1+(effective Z t)^2) = sqrt F/sqrt G := by
    rw [←sqrt_div hf.le]
    congr 1
    unfold effective turnSlope
    change 1+(sqrt (black Z)*(t^2/sqrt G))^2=F/G
    rw [mul_pow,div_pow,sq_sqrt hb.le,sq_sqrt hg.le,eq]
    field_simp [hg.ne']
  change (sqrt (1+(effective Z t)^2)-1)/t^2=black Z*t^2/(sqrt G*(sqrt F+sqrt G))
  rw [e]
  field_simp [ht.1.ne',(sqrt_pos.mpr hg).ne', (show sqrt F+sqrt G≠0 by positivity)]
  linear_combination (norm:=ring_nf) (sq_sqrt hf.le)-(sq_sqrt hg.le)+eq

theorem horizon_majorant_below {Z t : ℝ} (hZ : Z∈Ioo (1/2:ℝ) 1) (ht : t∈Icc (1/2) Z) :
    black Z/(64*(1-t)) ≤ counterDensity t (effective Z t) := by
  have hzi : Z∈Ioo (0:ℝ) 1 := ⟨by linarith [hZ.1],hZ.2⟩
  have hti : t∈Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],ht.2.trans_lt hZ.2⟩
  have hz : 0<black Z := turnPositive hzi
  have hf := interior_scaled (Ioo_subset_Icc_self hzi) hti
  have hg := turnPositive hti
  have leFG : 1-t^4≤black (Z*t) := by linarith [black_factor_cancellation Z t, mul_nonneg (pow_nonneg hti.1.le 4) hz.le]
  have prod : sqrt (1-t^4)*sqrt (black (Z*t)) ≤ black (Z*t) := by
    simpa only [←sq,sq_sqrt hf.le] using
      mul_le_mul_of_nonneg_right (sqrt_le_sqrt leFG) (sqrt_nonneg (black (Z*t)))
  have denom : sqrt (1-t^4)*(sqrt (black (Z*t))+sqrt (1-t^4)) ≤ 2*black (Z*t) := by
    nlinarith only [prod,sq_sqrt hg.le,leFG]
  have xt : Z*t∈Icc (0:ℝ) 1 := ⟨mul_nonneg hzi.1.le hti.1.le,
    (mul_le_mul_of_nonneg_right hZ.2.le hti.1.le).trans (by simpa using hti.2.le)⟩
  have bl : black (Z*t) ≤ 4*(1-Z*t) := by
    rw [black,show 1-(Z*t)^4=(1-(Z*t))*(1+(Z*t)+(Z*t)^2+(Z*t)^3) by ring]
    have e : 1+(Z*t)+(Z*t)^2+(Z*t)^3≤4 := by
      linarith [xt.2,pow_le_one₀ (n:=2) xt.1 xt.2,pow_le_one₀ (n:=3) xt.1 xt.2]
    simpa only [mul_comm (4:ℝ)] using mul_le_mul_of_nonneg_left e (sub_nonneg.mpr xt.2)
  have bl' : black (Z*t) ≤ 8*(1-t) := by
    nlinarith [bl,mul_nonneg (sub_nonneg.mpr ht.2) hti.1.le,sq_nonneg (1-t)]
  have tr : (1:ℝ)/4≤t^2 := by nlinarith [sq_nonneg (t-1/2),ht.1]
  have ep : 0<sqrt (1-t^4)*(sqrt (black (Z*t))+sqrt (1-t^4)) := by positivity
  rw [rational_cost hzi hti,div_le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr hti.2)) ep]
  have dl : sqrt (1-t^4)*(sqrt (black (Z*t))+sqrt (1-t^4)) ≤ t^2*(64*(1-t)) := by
    nlinarith [denom,bl',mul_nonneg (sub_nonneg.mpr tr) (sub_nonneg.mpr hti.2.le)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left dl hz.le

private theorem log_band {Z : ℝ} (hZ : Z∈Ioo (1/2:ℝ) 1) :
    (∫t in (1/2:ℝ)..Z,1/(1-t))=log (1/2)-log (1-Z) := by
  have C : ContinuousOn (fun t : ℝ ↦ -log (1-t)) (Icc (1/2) Z) := by
    apply ContinuousOn.neg;apply ContinuousOn.log (by fun_prop)
    exact fun t ht ↦ (sub_pos.mpr (ht.2.trans_lt hZ.2)).ne'
  have D (t : ℝ) (ht : t∈Ioo (1/2) Z) :
      HasDerivAt (fun t : ℝ ↦ -log (1-t)) (1/(1-t)) t := by
    have h := (((hasDerivAt_id' t).const_sub (1:ℝ)).log (sub_pos.mpr (ht.2.trans hZ.2)).ne').neg
    convert h using 1 <;> ring
  have J : ContinuousOn (fun t : ℝ ↦ 1/(1-t)) (uIcc (1/2) Z) := by
    rw [uIcc_of_le hZ.1.le]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun t ht ↦ (sub_pos.mpr (ht.2.trans_lt hZ.2)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hZ.1.le C D J.intervalIntegrable]
  rw [show (1-(1/2):ℝ)=1/2 by norm_num];ring

theorem log_cost_lower {Z : ℝ} (hZ : Z∈Ioo (1/2:ℝ) 1) :
    black Z/64*(log (1/2)-log (1-Z)) ≤ cost Z := by
  have hz : Z∈Icc (0:ℝ) 1 := ⟨by linarith [hZ.1],hZ.2.le⟩
  let g := fun t ↦ counterDensity t (effective Z t)
  have gi : IntegrableOn g (Ioo 0 1) := (effective_admissible hz).2
  have subset : Ioo ((1:ℝ)/2) Z ⊆ Ioo 0 1 := Ioo_subset_Ioo (by norm_num) hZ.2.le
  have J : IntervalIntegrable g volume (1/2) Z :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hZ.1.le).mpr (gi.mono_set subset)
  have K : ContinuousOn (fun t : ℝ ↦ black Z/64*(1/(1-t))) (uIcc (1/2) Z) := by
    rw [uIcc_of_le hZ.1.le]
    exact continuousOn_const.mul (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ (sub_pos.mpr (ht.2.trans_lt hZ.2)).ne')
  have L := intervalIntegral.integral_mono_on hZ.1.le K.intervalIntegrable J (fun t ht ↦
    (show black Z/64*(1/(1-t)) = black Z/(64*(1-t)) by simp only [div_eq_mul_inv,mul_inv_rev];ring).le.trans (horizon_majorant_below hZ ht))
  rw [intervalIntegral.integral_const_mul,log_band hZ,intervalIntegral.integral_of_le hZ.1.le,integral_Ioc_eq_integral_Ioo] at L
  apply L.trans;apply setIntegral_mono_set gi _ subset.eventuallySubset
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht using (cost_bound hz ht).1

theorem shallow_lower : ∀ᶠ Z : ℝ in 𝓝[>] 0,freeEnergy Z < -2 := by
  have near : ∀ᶠ Z : ℝ in 𝓝[>] 0, Z∈Ioo 0 1 := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with Z a b using ⟨a,b⟩
  have hsub : 𝓝[>] (0:ℝ)≤𝓝[Icc 0 1] 0 := nhdsWithin_le_iff.mpr (near.mono (fun _ h ↦ Ioo_subset_Icc_self h))
  have L := (cost_continuous 0 (by norm_num)).tendsto.mono_left hsub
  rw [cost_endpoints.1] at L
  have H := L.add (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  have p : 1-widthConstant+(0:ℝ)<1 := by linarith [widthConstant_pos]
  filter_upwards [H.eventually (gt_mem_nhds p),near] with Z h hz
  unfold freeEnergy
  rw [div_mul_eq_mul_div, div_lt_iff₀ hz.1]
  change cost Z+Z<1 at h
  linarith

theorem deep_higher : ∀ᶠ Z : ℝ in 𝓝[<] 1, -2<freeEnergy Z := by
  have T : Tendsto (fun Z : ℝ ↦ 1-Z) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have c : ContinuousAt (fun Z : ℝ ↦ 1-Z) 1 := by fun_prop
      simpa using c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
    · filter_upwards [self_mem_nhdsWithin] with Z hZ using sub_pos.mpr (show Z<1 from hZ)
  have TL := Real.tendsto_log_nhdsGT_zero.comp T
  filter_upwards [TL.eventually (eventually_lt_atBot (log (1/2)-64)),self_mem_nhdsWithin,
       (eventually_gt_nhds (show (1/2:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with Z h h1 h0
  change log (1-Z)<log (1/2)-64 at h
  have hz : Z∈Ioo (0:ℝ) 1 := ⟨by linarith, h1⟩
  have e := log_cost_lower (show Z∈Ioo ((1:ℝ)/2) 1 from ⟨h0,h1⟩)
  have bk : 0<black Z := turnPositive hz
  have B : 1-Z≤black Z := by
    unfold black
    have l := mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=3) hz.1.le hz.2.le) hz.1.le
    nlinarith
  have H : 1-Z<cost Z := by
    nlinarith only [B,e,mul_pos bk (show 0<log (1/2)-log (1-Z)-64 by linarith)]
  unfold freeEnergy;rw [div_mul_eq_mul_div,lt_div_iff₀ hz.1];linarith

theorem action_crossing : ∃ Z : ℝ, Z∈Ioo 0 1 ∧ freeEnergy Z= -2 := by
  have A : ∀ᶠ a : ℝ in 𝓝[>] 0, (0<a ∧ a<1/2) ∧ freeEnergy a< -2 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)).filter_mono nhdsWithin_le_nhds,
      shallow_lower] with a a0 ah e using ⟨⟨a0,ah⟩,e⟩
  have B : ∀ᶠ b : ℝ in 𝓝[<] 1, (b<1 ∧ 1/2<b) ∧ -2<freeEnergy b := by
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (show (1/2:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      deep_higher] with b b1 bh e using ⟨⟨b1,bh⟩,e⟩
  obtain ⟨a,⟨h0,ha⟩,ea⟩ := A.exists
  obtain ⟨b,⟨h1,hb⟩,eb⟩ := B.exists
  have a0 : 0<a := h0
  have b1 : b<1 := h1
  have ab := ha.trans hb
  have C : ContinuousOn freeEnergy (Icc a b) := by
    unfold freeEnergy
    exact (continuousOn_const.div continuousOn_id (fun z (hz : z∈Icc a b) ↦ (a0.trans_le hz.1).ne')).mul
      ((cost_continuous.mono (Icc_subset_Icc a0.le b1.le)).sub continuousOn_const)
  obtain ⟨Z,hZ,eq⟩ := intermediate_value_Icc ab.le C (show (-2:ℝ)∈Icc (freeEnergy a) (freeEnergy b) from ⟨ea.le,eb.le⟩)
  exact ⟨Z,⟨a0.trans_le hZ.1,hZ.2.trans_lt b1⟩,eq⟩

/-- Actual regulated actions at the crossing agree in the UV limit. -/
theorem physical_action_crossing :
    ∃ Z : ℝ, Z∈Ioo 0 1 ∧ 0<width Z ∧
      Tendsto (fun ε ↦ connectedCut Z ε-straightCut ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨Z,hZ,e⟩ := action_crossing
  refine ⟨Z,hZ,width_positive hZ,?_⟩
  simpa only [e,sub_self] using (connected_renormalized hZ).sub disconnected_renormalized

#print axioms physical_action_crossing
#print axioms short_width_energy
end AdS5CFT4.Localization.ThermalString
