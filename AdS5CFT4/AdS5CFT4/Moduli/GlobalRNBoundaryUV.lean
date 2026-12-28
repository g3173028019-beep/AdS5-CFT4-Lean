import AdS5CFT4.Moduli.GlobalRNBoundary
import AdS5CFT4.Moduli.D3GlobalCasimirUV
/-! Charged boundary energy in the same actual local counterterm
scheme as neutral thermal AdS. The charge term at order r^-4 in
the metric must vanish from the UV energy rather than being simply
discarded. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Real Filter Set MeasureTheory
open scoped Topology

theorem cutoff_mass_limit(m a:ℝ):
    Tendsto (effectiveMass m a) atTop (𝓝 m):=by
  have x:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have h:=((x.pow 2).const_mul (qSq a)).const_sub m
  change Tendsto (fun r=>m-qSq a/r^2) atTop (𝓝 m)
  simpa [div_eq_mul_inv,inv_pow] using h

theorem charged_regular_limits {L:ℝ}(Lp:0<L)(m a:ℝ):
    Tendsto (fun r=>Global.Casimir.w L (effectiveMass m a r) r) atTop (𝓝 1) ∧
    Tendsto (fun r=>Global.Casimir.aReg L (effectiveMass m a r) r) atTop
      (𝓝 (Global.Casimir.commonLimit L m)) ∧
    ∀ᶠ r in atTop,0<lapse L m a r:=by
  have x:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have M:=cutoff_mass_limit m a
  have p:Tendsto (fun r:ℝ=>L^2/r^2) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,inv_pow] using (x.pow 2).const_mul (L^2)
  have q:Tendsto (fun r:ℝ=>L^2*effectiveMass m a r/r^4) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,inv_pow] using ((M.const_mul (L^2)).mul (x.pow 4))
  have arg:Tendsto (fun r=>Global.Casimir.warg L (effectiveMass m a r) r) atTop (𝓝 1):=by
    change Tendsto (fun r:ℝ=>1+L^2/r^2-L^2*effectiveMass m a r/r^4) atTop (𝓝 1)
    simpa using (p.const_add 1).sub q
  have W:Tendsto (fun r=>Global.Casimir.w L (effectiveMass m a r) r) atTop (𝓝 1):=by
    change Tendsto (fun r=>sqrt (Global.Casimir.warg L (effectiveMass m a r) r)) atTop (𝓝 1)
    simpa using arg.sqrt
  have U:Tendsto (fun r=>Global.Casimir.uQ L (effectiveMass m a r) r) atTop (𝓝 (L^2)):=by
    change Tendsto (fun r=>L^2-L^2*effectiveMass m a r/r^2) atTop (𝓝 (L^2))
    simpa [div_eq_mul_inv,inv_pow] using (((M.const_mul (L^2)).mul (x.pow 2)).const_sub (L^2))
  have A:Tendsto (fun r=>Global.Casimir.aReg L (effectiveMass m a r) r) atTop
      (𝓝 (Global.Casimir.commonLimit L m)):=by
    have H:=((U.pow 2).div (((W.const_add 1).pow 2).const_mul 2) (by norm_num)).add
      ((M.const_mul (L^2)).div_const 2)
    have e:(L^2)^2/(2*(1+1)^2)+L^2*m/2=Global.Casimir.commonLimit L m:=by unfold Global.Casimir.commonLimit;ring
    rw [e] at H
    exact H
  refine ⟨W,A,?_⟩
  filter_upwards [arg.eventually_const_lt zero_lt_one,eventually_gt_atTop (0:ℝ)] with r hr rp
  rw [actual_cutoff_lapse rp,Global.Casimir.lapse_prefactor Lp rp]
  exact mul_pos (by positivity) hr

theorem absolute_charged_energy_density {L G:ℝ}(Lp:0<L)(Gp:0<G)(m a:ℝ):
    Tendsto (fun r=>originalStress L m a G r Black.Bx.t Black.Bx.t) atTop
      (𝓝 (Global.Casimir.absoluteDensity L m G)):=by
  obtain ⟨W,A,P⟩:=charged_regular_limits Lp m a
  have H:=((W.pow 2).mul A).const_mul (3/(8*Real.pi*G*L^5))
  have e:3/(8*Real.pi*G*L^5)*(1^2*Global.Casimir.commonLimit L m)=Global.Casimir.absoluteDensity L m G:=by
    unfold Global.Casimir.commonLimit Global.Casimir.absoluteDensity Global.Casimir.massDensity Global.Casimir.vacuumDensity
    field_simp [Lp.ne',Gp.ne',Real.pi_ne_zero];ring
  rw [e] at H
  apply H.congr'
  filter_upwards [P,eventually_gt_atTop (0:ℝ)] with r fp rp
  rw [actual_time_matches Lp Gp rp fp,(Global.Casimir.exact_regular_stress Lp Gp rp ((actual_cutoff_lapse (L:=L) (m:=m) (a:=a) rp) ▸ fp)).1]
  ring

def absoluteEnergy(L G m:ℝ):ℝ:=∫ _:Global.S3,L^3*Global.Casimir.absoluteDensity L m G ∂Global.area3

theorem measured_absolute_energy {L G:ℝ}(Lp:0<L)(Gp:0<G)(m:ℝ):
    absoluteEnergy L G m=3*Real.pi*L^2/(32*G)+3*Real.pi*m/(8*G):=
  Global.Casimir.absolute_energy_actual Lp Gp m

def excessEnergy(L G H a:ℝ):ℝ:=absoluteEnergy L G (mass L H a)-absoluteEnergy L G 0

theorem relative_energy_exact {L G:ℝ}(Lp:0<L)(Gp:0<G)(H a:ℝ):
    excessEnergy L G H a=3*Real.pi*mass L H a/(8*G):=by
  rw [excessEnergy,measured_absolute_energy Lp Gp,measured_absolute_energy Lp Gp]
  ring

#print axioms charged_regular_limits
#print axioms absolute_charged_energy_density
#print axioms measured_absolute_energy
#print axioms relative_energy_exact
end AdS5CFT4.Moduli.Global.RN
