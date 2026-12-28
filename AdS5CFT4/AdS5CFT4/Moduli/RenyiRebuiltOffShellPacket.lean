import AdS5CFT4.Moduli.RenyiRebuiltOffShell
import AdS5CFT4.Moduli.RenyiRebuiltBFNegative
/-! Apply the nonlinear variation to the SAME true finite-q packet,
rather than a free trial energy parameter. Source-free r⁻³ tail and
compact angular shell are retained; the metric stays unperturbed. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Set Filter MeasureTheory AdS5CFT4.Localization.ReplicaBlackHole
open scoped Topology Interval
def packetD:Set (ℝ×ℝ):=Ioi 0 ×ˢ Ioc 0 1
def packetMeasure:Measure (ℝ×ℝ):=volume.restrict packetD
def testR(h z:ℝ):ℝ:=sqrt (z+h^2)
def b0:ℝ:=1/6
def trueTest(h:ℝ)(p:ℝ×ℝ):ℝ:=packetD.indicator (fun p:ℝ×ℝ=>field h b0 (testR h p.1)*packet p.2) p
def weight(h:ℝ)(p:ℝ×ℝ):ℝ:=packetD.indicator (fun p:ℝ×ℝ=>(p.1+h^2)/2*12*sinh (shellS p.2)^2) p
def massRad(h z:ℝ):ℝ:=(z+h^2)/(2*(z+b0)^3)
theorem D_meas:MeasurableSet packetD:=measurableSet_Ioi.prod measurableSet_Ioc
theorem weight_pos(h:ℝ)(p:ℝ×ℝ):0≤weight h p:=by
  by_cases e:p∈packetD
  · rw [weight,indicator_of_mem e];have z:0<p.1:=e.1;positivity
  · rw [weight,indicator_of_notMem e]
theorem test_bound {h:ℝ}(hh:0<h):∃M:ℝ,∀p,|trueTest h p|≤M:=by
  have F:Continuous (fun t:ℝ=>sinh (shellS t)):=by unfold shellS;fun_prop
  have C:ContinuousOn packet (Icc 0 1):=by
    unfold packet;exact (show Continuous bump by unfold bump;fun_prop).continuousOn.div F.continuousOn
      (fun t ht=>(sinh_pos_iff.mpr (shell_pos ht.1)).ne')
  obtain ⟨M,m⟩:=isCompact_Icc.bddAbove_image C.abs
  let B:=15*|M|
  refine ⟨B,fun p=>?_⟩
  by_cases ee:p∈packetD
  · rw [trueTest,indicator_of_mem ee,abs_mul]
    have z:0<p.1:=ee.1
    let r:=testR h p.1
    have r2:r^2=p.1+h^2:=sq_sqrt (by positivity)
    have rp:0<r:=by dsimp [r,testR];positivity
    have hr:h≤r:=by nlinarith [sq_nonneg (r-h)]
    have a:|field h b0 r|≤15:=by
      apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
      rw [sq_abs,field_sq (by norm_num [b0]) hh hr,r2]
      have b:0<p.1+b0:=by unfold b0;positivity
      have j:(1/6:ℝ)^3≤(p.1+b0)^3:=pow_le_pow_left₀ (by norm_num) (by unfold b0;linarith) 3
      rw [show p.1+h^2-h^2+b0=p.1+b0 by ring]
      apply (div_le_iff₀ (pow_pos b 3)).mpr
      norm_num at j ⊢;linarith only [j]
    exact mul_le_mul a ((m ⟨p.2,⟨ee.2.1.le,ee.2.2⟩,rfl⟩).trans (le_abs_self M)) (abs_nonneg _) (by norm_num)
  · rw [trueTest,indicator_of_notMem ee,abs_zero];dsimp [B];positivity
private theorem offset_integrable (n:ℕ)(np:0<n):IntegrableOn (fun z:ℝ=>1/(z+b0)^(n+1)) (Ioi 0):=by
  let P:=fun z:ℝ=>(-1/(n:ℝ))/(z+b0)^n
  have D(z:ℝ)(zp:z∈Ici 0):HasDerivAt P (1/(z+b0)^(n+1)) z:=by
    have zz:0<z+b0:=by unfold b0;linarith [zp.out]
    have nn:(n:ℝ)≠0:=by exact_mod_cast np.ne'
    have y:=((hasDerivAt_id z).add_const b0).pow n
    apply ((hasDerivAt_const z (-1/(n:ℝ))).div y (pow_ne_zero _ zz.ne')).congr_deriv
    simp only [id_eq,Pi.pow_apply,mul_one,zero_mul,zero_sub,neg_mul,neg_div,neg_neg]
    have k:(z+b0)^n=(z+b0)^(n-1)*(z+b0):=by rw [←pow_succ,Nat.sub_add_cancel np]
    rw [pow_succ (z+b0) n,k]
    field_simp [zz.ne',nn] <;>ring
  have lim:Tendsto P atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop np.ne').comp (tendsto_atTop_add_const_right atTop b0 tendsto_id))
  exact integrableOn_Ioi_deriv_of_nonneg' D (fun z hz=>by unfold b0;positivity [hz.out]) lim
theorem massRad_L1(h:ℝ):IntegrableOn (massRad h) (Ioi 0):=by
  have eq(z:ℝ)(zpos:0<z):massRad h z=(1/2)*(1/(z+b0)^2)+((h^2-b0)/2)*(1/(z+b0)^3):=by
    unfold massRad b0;field_simp [show z+1/6≠0 by positivity] <;>ring
  have I:IntegrableOn (fun z:ℝ=>(1/2)*(1/(z+b0)^2)+((h^2-b0)/2)*(1/(z+b0)^3)) (Ioi 0):= ((offset_integrable 1 (by decide)).const_mul (1/2)).add ((offset_integrable 2 (by decide)).const_mul ((h^2-b0)/2))
  exact I.congr_fun (fun z hz=>(eq z hz.out).symm) measurableSet_Ioi
theorem genuine_mass_density {h:ℝ}(hh:0<h)(p:ℝ×ℝ)(hp:p∈packetD):
    weight h p*(trueTest h p)^2=massRad h p.1*angN p.2:=by
  have z:0<p.1:=hp.1
  let r:=testR h p.1
  have r2:r^2=p.1+h^2:=sq_sqrt (by positivity)
  have rp:0<r:=by dsimp [r,testR];positivity
  have hr:h≤r:=by nlinarith [sq_nonneg (r-h)]
  rw [weight,trueTest,indicator_of_mem hp,indicator_of_mem hp]
  change (p.1+h^2)/2*12*sinh (shellS p.2)^2*(field h b0 r*packet p.2)^2=_
  rw [mul_pow,field_sq (by norm_num [b0]) hh hr,r2]
  unfold massRad angN;field_simp [show p.1+b0≠0 by unfold b0;positivity] <;>ring
theorem genuine_kinetic_density {h:ℝ}(hh:0<h)(p:ℝ×ℝ)(hp:p∈packetD):
    let r:=testR h p.1
    joint h b0 p.1 p.2+4*(weight h p*(trueTest h p)^2)=
      r^3/(2*r)*(f (mass h) r*(deriv (field h b0) r)^2*angN p.2+
        field h b0 r^2/r^2*angD p.2):=by
  dsimp only
  let r:=testR h p.1
  have zp:0<p.1:=hp.1
  have rp:0<r:=by dsimp [r,testR];positivity
  have e:r^2=p.1+h^2:=sq_sqrt (by positivity)
  have hr:h≤r:=by nlinarith [sq_nonneg (r-h)]
  have a:=physical_product hh (by norm_num [b0] :0<b0) zp p.2
  change r^3/(2*r)*((f (mass h) r*(deriv (field h b0) r)^2-4*field h b0 r^2)*angN p.2+
    field h b0 r^2/r^2*angD p.2)=joint h b0 p.1 p.2 at a
  rw [←a,genuine_mass_density hh p hp]
  change _=r^3/(2*r)*_
  rw [field_sq (by norm_num [b0]) hh hr,e]
  unfold massRad
  have rr:r^3/(2*r)=(p.1+h^2)/2:=by field_simp [rp.ne'];nlinarith only [e]
  rw [rr]
  field_simp [show p.1+b0≠0 by unfold b0;positivity] <;>ring
private theorem nL:IntegrableOn angN (Ioc 0 1):=by
  apply Integrable.of_integral_ne_zero
  rw [←intervalIntegral.integral_of_le zero_le_one,angular_measures.1];norm_num
private theorem dL:IntegrableOn angD (Ioc 0 1):=by
  apply Integrable.of_integral_ne_zero
  rw [←intervalIntegral.integral_of_le zero_le_one,angular_measures.2];norm_num
theorem test_mass_L1 {h:ℝ}(hh:0<h):Integrable (fun p=>weight h p*(trueTest h p)^2) packetMeasure:=by
  have a:IntegrableOn (fun p:ℝ×ℝ=>massRad h p.1*angN p.2) packetD:=by
    rw [IntegrableOn,packetD,Measure.volume_eq_prod,←Measure.prod_restrict]
    exact (massRad_L1 h).mul_prod nL
  exact a.congr_fun (fun p hp=>(genuine_mass_density hh p hp).symm) D_meas
private theorem joint_L1 {q:ℝ}(hq:48≤q):Integrable (fun p:ℝ×ℝ=>joint (H q) b0 p.1 p.2) packetMeasure:=by
  have r:IntegrableOn (density (H q) b0 (13/12)) (Ioi 0):=by
    apply Integrable.of_integral_ne_zero
    have neg:=radial_negative hq
    unfold b0;linarith
  have d:IntegrableOn (density (H q) b0 0) (Ioi 0):=by
    have e(z:ℝ):density (H q) b0 0 z=density (H q) b0 (13/12) z-(13/24)*(1/(z+b0)^3):=by unfold density;ring
    exact (r.sub ((offset_integrable 2 (by decide)).const_mul (13/24))).congr_fun (fun z hz=>(e z).symm) measurableSet_Ioi
  have p:IntegrableOn (fun z=>1/(2*(z+b0)^3)) (Ioi 0):=by
    have I:IntegrableOn (fun z:ℝ=>(1/2)*(1/(z+b0)^3)) (Ioi 0):=(offset_integrable 2 (by decide)).const_mul (1/2)
    exact I.congr_fun (fun z hz=>by
      have b:0<z+b0:=by unfold b0;positivity [hz.out]
      field_simp [b.ne'] <;>ring) measurableSet_Ioi
  unfold packetMeasure packetD;rw [Measure.volume_eq_prod,←Measure.prod_restrict]
  have s:Integrable (fun p:ℝ×ℝ=>density (H q) b0 0 p.1*angN p.2+1/(2*(p.1+b0)^3)*angD p.2) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1))) :=
    (d.mul_prod nL).add (p.mul_prod dL)
  apply s.congr;filter_upwards with p;unfold joint;ring
def kineticValue(h:ℝ):ℝ:=∫p,joint h b0 p.1 p.2+4*(weight h p*(trueTest h p)^2) ∂packetMeasure
theorem negative_mass_combination {q:ℝ}(hq:48≤q):
    kineticValue (H q)/2-2*(∫p,weight (H q) p*(trueTest (H q) p)^2 ∂packetMeasure)≤ -197/286720:=by
  have qp:0<q:=by linarith
  unfold kineticValue
  rw [integral_add (joint_L1 hq) ((test_mass_L1 (hpos qp)).const_mul 4),integral_const_mul]
  have n:(∫p,joint (H q) b0 p.1 p.2 ∂packetMeasure)≤ -(197/143360:ℝ):=by
    have i:=joint_L1 hq
    unfold packetMeasure packetD at i ⊢;rw [Measure.volume_eq_prod,←Measure.prod_restrict] at i ⊢
    rw [integral_prod _ i]
    simp_rw [←intervalIntegral.integral_of_le zero_le_one]
    exact genuine_negative hq
  linarith only [n]
theorem actual_packet_decreases {q:ℝ}(hq:48≤q):
    ∀ᶠ t in 𝓝[≠] (0:ℝ),fullChange packetMeasure (weight (H q)) (trueTest (H q)) (kineticValue (H q)) t<0:=by
  have qp:0<q:=by linarith
  obtain ⟨M,b⟩:=test_bound (hpos qp)
  have wm:Measurable (weight (H q)):=by unfold weight;apply Measurable.indicator _ D_meas;unfold shellS;fun_prop
  have pm:Measurable (trueTest (H q)):=by unfold trueTest;apply Measurable.indicator _ D_meas;unfold field testR packet shellS bump;fun_prop
  exact actual_action_decreases packetMeasure _ _ wm pm M _ b (weight_pos _) (test_mass_L1 (hpos qp)) (lt_of_le_of_lt (negative_mass_combination hq) (by norm_num))
#print axioms genuine_kinetic_density
#print axioms genuine_mass_density
#print axioms negative_mass_combination
#print axioms actual_packet_decreases
end AdS5CFT4.Moduli.RenyiRebuilt
