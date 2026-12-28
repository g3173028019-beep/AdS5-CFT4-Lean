import AdS5CFT4.Gauge.MagneticHotIngoing
/-! # Physical directional DC viscosity on a general magnetic black brane
The minus sign is the outward-sign Brown–York choice of the preceding
longitudinal enthalpy calculation. These are exact stationary transport
coefficients; no exchange of real frequency and UV limits is presumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear
open MagneticHot Real Filter
open Channel
open scoped Topology
def sourceRate {m:Warp} (u:UV m) (c:Channel) (E:ℝ):=qUV c u/u.w*E/u.n
def stressShift {m:Warp} (u:UV m) (c:Channel) (G:ℝ) (H:ℝ→ℝ) (r:ℝ):=
  -(u.w/qUV c u)*exp (4*r)/(8*π*G)*radialK c m H r
def viscosity {m:Warp} (u:UV m) (c:Channel) (G:ℝ):=k c m 0/(16*π*G*u.z*(qUV c u)^2)
theorem stress_readout {m:Warp} {B:ℝ} (bg:OnShell m B) (u:UV m) (c:Channel) (G E:ℝ):
    Tendsto (stressShift u c G (profile c m E)) atTop (𝓝 (-(viscosity u c G)*sourceRate u c E)):=by
  have V:Tendsto (fun r=>volume4 m r/exp (4*r)) atTop (𝓝 (u.n*u.z*u.w^2)):=by
    apply ((u.lapse.mul u.longitudinal).mul (u.transverse.pow 2)).congr'
    exact Eventually.of_forall fun r=>by
      change m.n r/exp r*(m.z r/exp r)*(m.w r/exp r)^2=volume4 m r/exp (4*r)
      rw [show exp (4*r)=(exp r)^4 by rw [←Real.exp_nat_mul];norm_num];unfold volume4;ring
  have fc:0<qUV c u:=by cases c;exact u.zpos;exact u.wpos
  let J:=E*k c m 0
  have F:=((tendsto_const_nhds (x:=J)).div V (mul_pos (mul_pos u.npos u.zpos) (sq_pos_of_pos u.wpos)).ne').const_mul (-(u.w/qUV c u)/(16*π*G))
  have L:-(u.w/qUV c u)/(16*π*G)*(J/(u.n*u.z*u.w^2))= -(viscosity u c G)*sourceRate u c E:=by
    unfold viscosity sourceRate J
    by_cases z:G=0
    · simp [z]
    · field_simp [fc.ne',pi_ne_zero,z,u.zpos.ne',u.wpos.ne',u.npos.ne'] <;>ring
  rw [←L];apply F.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with r pr
  have h:=physical_momentum bg pr c (profile_jet bg pr c E).differentiableAt
  rw [profile_flux bg pr c E] at h
  change -(u.w/qUV c u)/(16*π*G)*(J/(volume4 m r/exp (4*r)))=stressShift u c G (profile c m E) r
  rw [show J=2*volume4 m r*radialK c m (profile c m E) r from h.symm]
  obtain ⟨n,z,w⟩:=bg.positive r pr
  have vp:0<volume4 m r:=mul_pos (mul_pos n z) (sq_pos_of_pos w)
  unfold stressShift;by_cases g:G=0
  · simp [g]
  · field_simp [g,pi_ne_zero,fc.ne',vp.ne',(exp_pos _).ne'] <;>ring

theorem directional_viscosities {m:Warp} {B G:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (b:B≠0) (g:0<G):
    viscosity u transverse G/entropy m u G=1/(4*π) ∧
    viscosity u parallel G/entropy m u G=(shape m 0/(u.z/u.w))^2/(4*π) ∧
    0<viscosity u parallel G ∧ viscosity u parallel G<viscosity u transverse G:=by
  obtain ⟨z,w,_⟩:=H.positive
  have ss:0<entropy m u G:=by unfold entropy;rw [harea H];exact div_pos (mul_pos z (sq_pos_of_pos w)) (by have:=u.zpos;have:=u.wpos;positivity)
  have t:viscosity u transverse G/entropy m u G=1/(4*π):=by
    unfold viscosity entropy;rw [harea H];simp [k,qUV];field_simp [pi_ne_zero,g.ne',u.zpos.ne',u.wpos.ne',z.ne',w.ne'] <;>ring
  have l:viscosity u parallel G/entropy m u G=(shape m 0/(u.z/u.w))^2/(4*π):=by
    unfold viscosity entropy;rw [harea H];simp [k,qUV,shape];field_simp [pi_ne_zero,g.ne',u.zpos.ne',u.wpos.ne',z.ne',w.ne'] <;>ring
  refine ⟨t,l,?_,?_⟩
  · unfold viscosity;change 0<m.z 0^3/(16*π*G*u.z*u.z^2);have:=u.zpos;positivity
  · apply (div_lt_div_iff_of_pos_right ss).mp;rw [l,t]
    exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (MagneticHot.directional bg H b u).2
#print axioms stress_readout
#print axioms directional_viscosities
end AdS5CFT4.Gauge.MagneticShear
