import AdS5CFT4.Gauge.EguchiBrownYork
import AdS5CFT4.Gauge.EguchiCap
/-! Actual conserved boundary energy of the AdS5 lens-space soliton.
Physical angular integration uses the standard round unit lens area
2π²/p (free order-p quotient of S³); the cutoff Berger volume contributes
r³√f, and the unit boundary time generator contributes √g.
No conjecture of global energy minimization is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.Eguchi
open Real Filter Set
open scoped Topology
def lensVolume(p:ℕ):ℝ:=2*π^2/p
def cutoffEnergy(L a G:ℝ)(p:ℕ)(r:ℝ):ℝ:=
    lensVolume p*sqrt (g L r)*r^3*sqrt (f a r)*BYdensity L a G r
def energyAtInfinity(L a G:ℝ)(p:ℕ):ℝ:=
    π*(3*L^4-4*a^4)/(32*G*L^2*p)
theorem UV_f_wbar(L a:ℝ):
    Tendsto (f a) atTop (𝓝 1)∧
    Tendsto (wbar L a) atTop (𝓝 1)∧
    Tendsto (fun r:ℝ=>L^2/r^2) atTop (𝓝 0):=by
  have x0:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have d2:Tendsto (fun r:ℝ=>L^2/r^2) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,inv_pow] using (x0.pow 2).const_mul (L^2)
  have d4:Tendsto (fun r:ℝ=>a^4/r^4) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,inv_pow] using (x0.pow 4).const_mul (a^4)
  have F:Tendsto (f a) atTop (𝓝 1):=by unfold f;simpa using d4.const_sub 1
  refine ⟨F,?_,d2⟩
  unfold wbar
  simpa using ((d2.const_add 1).mul F).sqrt
theorem UV_energyReg(L a G:ℝ):
    Tendsto (energyReg L a G) atTop (𝓝 ((3*L^4/8-a^4/2)/(8*π*G*L))):=by
  obtain ⟨F,W,D⟩:=UV_f_wbar L a
  have x0:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have d2:Tendsto (fun r:ℝ=>a^4/r^2) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,inv_pow] using (x0.pow 2).const_mul (a^4)
  have d4:Tendsto (fun r:ℝ=>L^2*a^4/r^4) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,inv_pow] using (x0.pow 4).const_mul (L^2*a^4)
  have Q:Tendsto (qReg L a) atTop (𝓝 (L^2/2)):=by
    have H:=((d2.const_sub (L^2)).sub d4).div (W.const_add 1) (by norm_num : (1:ℝ)+1≠0)
    have E:(L^2-0-0)/(1+1)=L^2/2:=by ring
    rw [E] at H
    exact H
  have A:Tendsto (aReg L a) atTop (𝓝 (L^4/8+a^4/2)):=by
    unfold aReg
    have H:=((Q.pow 2).div_const 2).add ((D.const_add 1).const_mul (a^4/2))
    convert H using 2 <;>ring
  have B:Tendsto (fun r:ℝ=>2*a^4*wbar L a r/f a r) atTop (𝓝 (2*a^4)):=by
    have H:=(W.const_mul (2*a^4)).div F one_ne_zero
    rw [mul_one,div_one] at H
    exact H
  have C:Tendsto (fun r:ℝ=>L^2*a^4/(2*r^2)) atTop (𝓝 0):=by
    have H:=d2.const_mul (L^2/2)
    convert H using 1
    · ext r;ring
    · simp
  unfold energyReg
  have H:=((A.const_mul 3).sub B |>.add C).div_const (8*π*G*L)
  convert H using 2 <;>ring
theorem actual_cutoff_energy {L a G r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r)(p:ℕ):
    cutoffEnergy L a G p r=lensVolume p/L*wbar L a r*energyReg L a G r:=by
  have R:=ap.trans rp
  have H:sqrt (g L r)*sqrt (f a r)=W L a r:=by
    unfold W
    rw [sqrt_mul (fpos ap rp).le,mul_comm]
  unfold cutoffEnergy
  calc
    _=lensVolume p*(sqrt (g L r)*sqrt (f a r))*r^3*BYdensity L a G r:=by ring
    _=_:=by rw [H,measured_W lp ap rp,←actual_energyReg lp ap rp];ring
theorem absolute_energy_limit {L a G:ℝ}(lp:0<L)(ap:0<a)(gp:0<G){p:ℕ}(pp:0<p):
    Tendsto (cutoffEnergy L a G p) atTop (𝓝 (energyAtInfinity L a G p)):=by
  have D:=((UV_f_wbar L a).2.1.const_mul (lensVolume p/L)).mul (UV_energyReg L a G)
  have P:0<(p:ℝ):=by exact_mod_cast pp
  have H:lensVolume p/L*1*((3*L^4/8-a^4/2)/(8*π*G*L))=energyAtInfinity L a G p:=by
    unfold lensVolume energyAtInfinity
    field_simp [lp.ne',gp.ne',P.ne',pi_ne_zero] <;>ring
  rw [H] at D
  apply D.congr'
  filter_upwards [eventually_gt_atTop a] with r rp
  exact (actual_cutoff_energy lp ap rp p).symm
theorem relative_lens_vacuum {L a G:ℝ}(lp:0<L)(gp:0<G){p:ℕ}(pp:0<p):
    energyAtInfinity L a G p-3*π*L^2/(32*G*p)= -π*a^4/(8*G*L^2*p):=by
  have P:0<(p:ℝ):=by exact_mod_cast pp
  unfold energyAtInfinity
  field_simp [lp.ne',gp.ne',P.ne'] <;>ring
theorem negative_physical_energy {L G:ℝ}(lp:0<L)(gp:0<G){p:ℕ}(pp:3≤p):
    energyAtInfinity L (physicalCap L p) G p<0:=by
  have P:(3:ℝ)≤p:=by exact_mod_cast pp
  have E:1<(p:ℝ)^2/4-1:=by nlinarith
  have A:(physicalCap L p)^4=L^4*((p:ℝ)^2/4-1)^2:=by
    unfold physicalCap
    rw [mul_pow,show (sqrt ((p:ℝ)^2/4-1))^4=((sqrt ((p:ℝ)^2/4-1))^2)^2 by ring,
      sq_sqrt (by linarith)]
  unfold energyAtInfinity
  rw [A]
  have F:0<L^4:=by positivity
  have H:1<((p:ℝ)^2/4-1)^2:=by nlinarith
  have K:0<L^4*(((p:ℝ)^2/4-1)^2-1):=mul_pos F (by linarith)
  apply div_neg_of_neg_of_pos
  · exact mul_neg_of_pos_of_neg pi_pos (by nlinarith)
  · positivity
#print axioms absolute_energy_limit
#print axioms relative_lens_vacuum
#print axioms negative_physical_energy
end AdS5CFT4.Gauge.Eguchi
