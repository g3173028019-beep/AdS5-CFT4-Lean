import AdS5CFT4.Gauge.MagneticWallEnds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Reconstruct one actual magnetic metric on the whole proper radial line
The shooting orbit is nonconstant (m goes from 12 to 0). Its magnetic
scale is reconstructed from B²/W², and the longitudinal scale from a
positive exponential integral with P(0)=1. Every original Einstein row
holds everywhere. In units L=1 the IR magnetic size is |B|/(2√3);
finite-temperature UV-to-BTZ matching is a different boundary problem. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real Set Filter MeasureTheory
open scoped Topology
def base:E:=Classical.choose spanning
theorem data:base∈box ∧ base.1=6 ∧ ∀t,flow.atTime base t∈wedgeSet:=Classical.choose_spec spanning
def M0:=m base
def V0:=v base
def A0 (t:ℝ):=U (M0 t) (V0 t)
theorem everywhere (t:ℝ):HasDerivAt M0 (-4*M0 t*V0 t) t ∧ HasDerivAt V0 (vEq (A0 t) (V0 t) (M0 t)) t:=by
  have e:=cap_id (data.2.2 t).1
  exact ⟨by simpa [ext,e,f,M0,V0,m,v] using M (box_region data.1) t,
    by simpa [ext,e,f,M0,V0,m,v,A0] using V (box_region data.1) t⟩
theorem A0_jet (t:ℝ):HasDerivAt A0 (aEq (A0 t) (V0 t) (M0 t)) t:=
  reconstructed_jet (show M0 t≤12 from (data.2.2 t).1.2.1) (everywhere t).1 (everywhere t).2
theorem magnetic_positive (t:ℝ):0<M0 t:=by
  have z:M0 0=6:=by change (flow.atTime base 0).1=_;rw [flow.start _ (box_region data.1),data.2.1]
  rcases le_total t 0 with lt|gt
  · exact lt_of_lt_of_le (by linarith:0<M0 0) (m_antitone (box_region data.1) lt)
  · have q:=positive_mass data.1 (a:=0) le_rfl gt;change exp _*M0 0≤M0 t at q;rw [z] at q;exact lt_of_lt_of_le (by positivity) q
def W (B t:ℝ):=abs B/sqrt (M0 t)
def P (t:ℝ):=exp (2*(∫s in (0:ℝ)..t,A0 s))
theorem W_pos {B:ℝ} (b:B≠0) (t:ℝ):0<W B t:=div_pos (abs_pos.mpr b) (sqrt_pos.mpr (magnetic_positive t))
theorem flux {B:ℝ} (b:B≠0) (t:ℝ):(B/W B t)^2=M0 t:=by
  unfold W;field_simp [(sqrt_pos.mpr (magnetic_positive t)).ne',abs_ne_zero.mpr b];rw [sq_sqrt (magnetic_positive t).le,sq_abs]
theorem W_jet {B:ℝ} (b:B≠0) (t:ℝ):HasDerivAt (W B) (2*W B t*V0 t) t:=by
  apply ((hasDerivAt_const t (abs B)).div ((everywhere t).1.sqrt (magnetic_positive t).ne') (sqrt_pos.mpr (magnetic_positive t)).ne').congr_deriv
  change _=2*(abs B/sqrt (M0 t))*V0 t
  have sq:=sq_sqrt (magnetic_positive t).le
  field_simp [(sqrt_pos.mpr (magnetic_positive t)).ne']
  linear_combination (norm:=ring_nf) (-4*abs B*V0 t)*sq
theorem P_jet (t:ℝ):HasDerivAt P (2*P t*A0 t) t:=by
  have c:Continuous A0:=continuous_iff_continuousAt.mpr (fun s=>(A0_jet s).continuousAt)
  have d:=intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t) c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  apply ((d.const_mul 2).exp).congr_deriv;unfold P;ring
theorem actual_Einstein {B:ℝ} (b:B≠0) (t:ℝ):
    einstein (P t) (W B t) B (A0 t) (V0 t) (deriv A0 t) (deriv V0 t):=by
  rw [reduced (P t) (W B t) B (A0 t) (V0 t) (deriv A0 t) (deriv V0 t) (exp_pos _) (W_pos b t),flux b,(A0_jet t).deriv,(everywhere t).2.deriv]
  exact ⟨on_constraint (show M0 t≤12 from (data.2.2 t).1.2.1),rfl,rfl⟩
theorem two_ends {B:ℝ} (b:B≠0):
    Tendsto M0 atBot (𝓝 12) ∧ Tendsto V0 atBot (𝓝 0) ∧ Tendsto A0 atBot (𝓝 (sqrt 3)) ∧
    Tendsto (W B) atBot (𝓝 (abs B/(2*sqrt 3))) ∧
    Tendsto M0 atTop (𝓝 0) ∧ Tendsto V0 atTop (𝓝 1) ∧ Tendsto A0 atTop (𝓝 1):=by
  have x:=data;have h:=mIR x.1 x.2.1 x.2.2;have n:base.1<12:=by rw [x.2.1];norm_num
  have r:sqrt (12:ℝ)=2*sqrt 3:=by rw [show (12:ℝ)=4*3 by norm_num,sqrt_mul (by norm_num)];norm_num
  exact ⟨h,vIR x.1 x.2.1 x.2.2,lower_slopes x.1 x.2.1 x.2.2,
    by unfold W;rw [←r];exact tendsto_const_nhds.div (by simpa [M0,Function.comp_def] using continuous_sqrt.continuousAt.tendsto.comp h) (by positivity),
    mass_UV x.1 n,vUV x.1 n,upper_slopes x.1 n⟩
#print axioms actual_Einstein
#print axioms two_ends
end AdS5CFT4.Gauge.MagneticWall.Flow
