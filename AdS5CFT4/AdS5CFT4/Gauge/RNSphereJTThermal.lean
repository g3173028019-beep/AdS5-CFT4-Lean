import AdS5CFT4.Gauge.RNSphereJTAttractor
/-! Independently normalize the fixed-charge JT coefficient from
the actual near-throat dilaton and GHY measure, and compare to
the genuine spherical RN5 low-temperature entropy derivative.
The standard classical JT boundary Schwarzian prescription
is an explicit physical input; no quantum JT partition claim. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNSphereJT
open Real Filter Set AdS5CFT4.Moduli
open scoped Topology

def temp(L a r:ℝ):ℝ:=(1+2*r^2/L^2-a^2/(3*r^4))/(2*π*r)
def entropy(G r:ℝ):ℝ:=π^2*r^3/(2*G)
def coeff(L G H:ℝ):ℝ:=3*π*H^2*radiusSq L H/(4*G)

theorem actual_T_normalization {L r:ℝ}(Lp:0<L)(rp:0<r)(a:ℝ):
    temp L a r=Charge.jetF L (Global.RN.mass L r a) a r/(4*π):=by
  rw [(Global.RN.charged_horizon Lp rp a).2.2]
  unfold temp Global.RN.qSq
  field_simp [Lp.ne',rp.ne',pi_ne_zero] <;>ring

theorem actual_entropy_measure(G r:ℝ):
    entropy G r=(2*π^2*r^3)/(4*G):=by
  unfold entropy
  by_cases g:G=0
  · simp [g]
  · field_simp [g] <;>ring

theorem actual_temp_zero {L H a:ℝ}(Lp:0<L)(Hp:0<H)
    (ex:a^2=3*H^4*(1+2*H^2/L^2)):temp L a H=0:=by
  rw [actual_T_normalization Lp Hp,(original_extremal_AdS2 Lp Hp ex).1]
  simp

theorem temp_jet {L H a:ℝ}(Lp:0<L)(Hp:0<H)
    (ex:a^2=3*H^4*(1+2*H^2/L^2)):
    HasDerivAt (temp L a) (1/(2*π*radiusSq L H)) H:=by
  unfold temp
  have N:=((((hasDerivAt_id' H).fun_pow 2).const_mul 2 |>.div_const (L^2)).const_add 1).sub
    ((hasDerivAt_const H (a^2)).div (((hasDerivAt_id' H).fun_pow 4).const_mul 3) (by positivity:3*H^4≠0))
  have D:HasDerivAt (fun h:ℝ=>2*π*h) (2*π) H:=by simpa using (hasDerivAt_id' H).const_mul (2*π)
  apply (N.div D (by positivity)).congr_deriv
  unfold radiusSq
  simp only [Pi.sub_apply,Pi.div_apply]
  rw [ex]
  field_simp [Lp.ne',Hp.ne',pi_ne_zero,show 4/H^2+12/L^2≠0 by positivity] <;>ring

theorem entropy_jet(G H:ℝ):HasDerivAt (entropy G) (3*π^2*H^2/(2*G)) H:=by
  unfold entropy
  exact (((hasDerivAt_id' H).fun_pow 3).const_mul (π^2) |>.div_const (2*G)).congr_deriv (by ring)

theorem coeff_positive {L G H:ℝ}(Lp:0<L)(Gp:0<G)(Hp:0<H):0<coeff L G H:=by
  unfold coeff;positivity [radiusSq_positive Lp Hp]

theorem true_fixed_charge_heat {L G H a:ℝ}(Lp:0<L)(Gp:0<G)(Hp:0<H)
    (ex:a^2=3*H^4*(1+2*H^2/L^2)):
    Tendsto (fun r=>(entropy G r-entropy G H)/temp L a r)
      (𝓝[>] H) (𝓝 (4*π^2*coeff L G H)):=by
  have A:=(entropy_jet G H).tendsto_slope
  have B:=(temp_jet Lp Hp ex).tendsto_slope
  have R:=radiusSq_positive Lp Hp
  have S:=(A.div B (by positivity:1/(2*π*radiusSq L H)≠0)).mono_left
    (nhdsWithin_mono _ (show Ioi H⊆({H}:Set ℝ)ᶜ from fun t ht=>ne_of_gt ht))
  have E:(3*π^2*H^2/(2*G))/(1/(2*π*radiusSq L H))=4*π^2*coeff L G H:=by
    unfold coeff
    field_simp [Gp.ne',pi_ne_zero,R.ne'] <;>ring
  rw [E] at S
  apply S.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi H)] with r hr
  have D:0<r-H:=sub_pos.mpr hr
  change slope (entropy G) H r / slope (temp L a) H r=_
  rw [slope_def_field,slope_def_field,actual_temp_zero Lp Hp ex,sub_zero]
  field_simp [D.ne'] <;>ring

theorem actual_throat_chart {L H z:ℝ}(Lp:0<L)(Hp:0<H)(zp:0<z):
    let R:=radiusSq L H
    HasDerivAt (fun z:ℝ=>R/z) (-R/z^2) z ∧
    -(R/z)^2/R= -R/z^2 ∧
    (R/(R/z)^2)*(-R/z^2)^2=R/z^2:=by
  intro R
  have rp:0<R:=radiusSq_positive Lp Hp
  refine ⟨?_,?_,?_⟩
  · apply ((hasDerivAt_const z R).div (hasDerivAt_id' z) zp.ne').congr_deriv
    simp
  · field_simp [rp.ne',zp.ne'] <;>ring
  · field_simp [rp.ne',zp.ne'] <;>ring

theorem actual_dilaton_throat(L H:ℝ){z:ℝ}(zp:0<z):
    HasDerivAt (fun e:ℝ=>(H+e*radiusSq L H/z)^3)
      (3*H^2*radiusSq L H/z) 0:=by
  have D:=(((hasDerivAt_id' (0:ℝ)).mul_const (radiusSq L H)).div_const z).const_add H
  apply (D.fun_pow 3).congr_deriv
  simp only [zero_mul,zero_div,add_zero]
  ring

theorem actual_renormalized_GHY_coefficient(L G H:ℝ):
    (2*π^2)/(8*π*G)*(3*H^2*radiusSq L H)=coeff L G H:=by
  unfold coeff
  by_cases G0:G=0
  · simp [G0]
  · field_simp [pi_ne_zero,G0] <;>ring

/-- Actual Euclidean topological action readout from standard
2d Gauss-Bonnet on the smooth selected bolt disk/cylinder.
Background Φ0=H³ is fixed by the original five-dimensional
area. -/
theorem topological_entropy_readout {G H chi curv boundary:ℝ}(Gp:0<G)
    (GB:curv+2*boundary=4*π*chi):
    -(2*π^2)/(16*π*G)*H^3*(curv+2*boundary)= -entropy G H*chi:=by
  rw [GB]
  unfold entropy
  field_simp [Gp.ne',pi_ne_zero] <;>ring

theorem actual_linear_boundary_jet(H v K counter:ℝ):
    HasDerivAt (fun e:ℝ=>2*(H+e*v)^3*(K-counter))
      (2*(3*H^2*v)*(K-counter)) 0:=by
  have D:=(((hasDerivAt_id' (0:ℝ)).mul_const v).const_add H).fun_pow 3
  apply ((D.const_mul 2).mul_const (K-counter)).congr_deriv
  simp only [zero_mul,add_zero]
  ring

#print axioms actual_T_normalization
#print axioms true_fixed_charge_heat
#print axioms actual_throat_chart
#print axioms actual_dilaton_throat
#print axioms actual_renormalized_GHY_coefficient
#print axioms topological_entropy_readout
#print axioms actual_linear_boundary_jet
end AdS5CFT4.Gauge.RNSphereJT
