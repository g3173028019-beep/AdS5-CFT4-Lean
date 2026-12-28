import AdS5CFT4.Moduli.SU2MonopolePhaseHamiltonian
/-! Independent exact radial Julia–Zee dyon mass and its actual
small electric-to-magnetic charge expansion agree with the
phase-coordinate inertia. The comparison uses continuous
classical electric charge q before imposing any integer spectrum. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole.Phase
open Real Set Filter
open scoped Topology

def electricRatio(g2 q:ℝ):ℝ:=g2*q/(4*π)
def dyonC(g2 q:ℝ):ℝ:=1/sqrt (1+electricRatio g2 q^2)
def dyonS(g2 q:ℝ):ℝ:=electricRatio g2 q*dyonC g2 q

theorem dyon_circle(g2 q:ℝ):dyonC g2 q^2+dyonS g2 q^2=1:=by
  unfold dyonC dyonS
  let r:=electricRatio g2 q
  change (1/sqrt (1+r^2))^2+(r*(1/sqrt (1+r^2)))^2=1
  have h:0<1+r^2:=by positivity
  simp only [div_pow,one_pow,mul_pow,sq_sqrt h.le]
  field_simp [h.ne']
  <;>ring

theorem actual_continuous_dyon_mass {v:ℝ}(vp:0<v)(g2 q:ℝ):
    dyonMass v (dyonC g2 q) (dyonS g2 q) g2=
      mass v g2*sqrt (1+electricRatio g2 q^2):=by
  have hp:0<dyonC g2 q:=by unfold dyonC;positivity
  rw [reduced_dyon_mass vp hp (dyon_circle _ _),true_magnetic_mass vp]
  unfold dyonC
  rw [show g2*(1/sqrt (1+electricRatio g2 q^2))=g2/sqrt (1+electricRatio g2 q^2) by ring,div_div_eq_mul_div]
  ring

def massExcess(v g2 q:ℝ):ℝ:=dyonMass v (dyonC g2 q) (dyonS g2 q) g2-mass v g2

theorem actual_dyon_rationalized {v g2 q:ℝ}(vp:0<v)(qn:q≠0):
    massExcess v g2 q/q^2=
      mass v g2*(g2/(4*π))^2/(sqrt (1+electricRatio g2 q^2)+1):=by
  unfold massExcess
  rw [actual_continuous_dyon_mass vp]
  have hp:0≤1+electricRatio g2 q^2:=by positivity
  have hD:0<sqrt (1+electricRatio g2 q^2)+1:=by positivity
  have H:((sqrt (1+electricRatio g2 q^2))-1)*(sqrt (1+electricRatio g2 q^2)+1)=electricRatio g2 q^2:=by
    nlinarith [sq_sqrt hp]
  have K:sqrt (1+electricRatio g2 q^2)-1=
      electricRatio g2 q^2/(sqrt (1+electricRatio g2 q^2)+1):=
    (eq_div_iff hD.ne').mpr H
  rw [show mass v g2*sqrt (1+electricRatio g2 q^2)-mass v g2=
      mass v g2*(sqrt (1+electricRatio g2 q^2)-1) by ring,K]
  unfold electricRatio
  field_simp [Real.pi_ne_zero,qn,hD.ne']
  <;>ring

theorem actual_dyon_phase_limit {v g2:ℝ}(vp:0<v)(gp:0<g2):
    Tendsto (fun q=>massExcess v g2 q/q^2) (𝓝[≠] (0:ℝ))
      (𝓝 (1/(2*inertia v g2))) :=by
  have C:Continuous (fun q:ℝ=>mass v g2*(g2/(4*π))^2/
      (sqrt (1+electricRatio g2 q^2)+1)):=by
    have D:Continuous (fun q:ℝ=>sqrt (1+electricRatio g2 q^2)+1):=by
      apply (show Continuous (fun q:ℝ=>sqrt (1+electricRatio g2 q^2)) from ?_).add continuous_const
      unfold electricRatio
      fun_prop
    exact (continuous_const : Continuous (fun _:ℝ=>mass v g2*(g2/(4*π))^2)).div D
      (fun q=>(show 0<sqrt (1+electricRatio g2 q^2)+1 by positivity).ne')
  have L:=C.continuousAt (x:=0)
  have V:mass v g2*(g2/(4*π))^2/(sqrt (1+electricRatio g2 0^2)+1)=1/(2*inertia v g2):=by
    rw [true_magnetic_mass vp]
    unfold electricRatio inertia
    simp only [mul_zero,zero_div,zero_pow (by decide : 2≠0),add_zero,Real.sqrt_one]
    field_simp [Real.pi_ne_zero,gp.ne',vp.ne']
    <;>ring
  change Tendsto _ (𝓝 (0:ℝ)) (𝓝 (mass v g2*(g2/(4*π))^2/(sqrt (1+electricRatio g2 0^2)+1))) at L
  rw [V] at L
  apply (L.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (actual_dyon_rationalized vp (by simpa using hq)).symm

#print axioms actual_continuous_dyon_mass
#print axioms actual_dyon_phase_limit
end AdS5CFT4.Moduli.SU2Monopole.Phase
