import AdS5CFT4.Moduli.D3BlackDecouplingEinsteinFrame
/-! Quantitative second-order onset of the actual breathing
scalar stress. The exact fixed-flux potential gap factors
as a square; evaluate that same gap divided by e² (e=α′²).
The true radial scalar derivative squared likewise has a
finite coefficient. These are classical selected local
matter-source expansions, not a general metric at e². -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Decoupling
open Real Filter Set VolumeWarp
open scoped Topology
def radiusResponse(lam uH u e:ℝ):ℝ:=radiusPower (deformU lam uH u e)
theorem radius_response_jet {lam:ℝ}(lp:0<lam)(uH u:ℝ):
    HasDerivAt (radiusResponse lam uH u) (-8*leadingU lam uH u/3) 0:=by
  unfold radiusResponse radiusPower
  apply ((((true_deformU_jet lp uH u).const_mul (-8)).div_const 3).exp).congr_deriv
  rw [deformU_at_zero lp uH u]
  simp
theorem radiusResponse_zero {lam:ℝ}(lp:0<lam)(uH u:ℝ):radiusResponse lam uH u 0=1:=by
  unfold radiusResponse radiusPower
  simp [deformU_at_zero lp uH u]
theorem exact_radius_first_response {lam:ℝ}(lp:0<lam)(uH u:ℝ):
    Tendsto (fun e=>(radiusResponse lam uH u e-1)/e) (𝓝[>]0)
      (𝓝 (-8*leadingU lam uH u/3)):=by
  have L:=(radius_response_jet lp uH u).tendsto_slope_zero_right
  rw [radiusResponse_zero lp uH u] at L
  simp only [zero_add,smul_eq_mul] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with e ep
  simp [div_eq_mul_inv,mul_comm]
theorem actual_quadratic_potential_gap {lam:ℝ}(lp:0<lam)(uH u:ℝ):
    Tendsto (fun e=>(volumePotential (throatL lam) (deformU lam uH u e)-volumePotential (throatL lam) 0)/e^2)
      (𝓝[>]0) (𝓝 (1280/(3*(throatL lam)^2)*(leadingU lam uH u)^2)):=by
  have p:Tendsto (radiusResponse lam uH u) (𝓝[>]0) (𝓝 1):=by
    have E:=(radius_response_jet lp uH u).continuousAt.continuousWithinAt (s:=Ioi 0)
    change Tendsto _ _ (𝓝 (radiusResponse lam uH u 0)) at E
    rwa [radiusResponse_zero lp uH u] at E
  have G:Continuous (fun s:ℝ=>2*s^3+4*s^2+6*s+3):=by fun_prop
  have P:Tendsto (fun e=>2*(radiusResponse lam uH u e)^3+4*(radiusResponse lam uH u e)^2+
      6*radiusResponse lam uH u e+3) (𝓝[>]0) (𝓝 15):=by
    have C:=G.continuousAt.tendsto.comp p
    change Tendsto (fun e=>2*(radiusResponse lam uH u e)^3+4*(radiusResponse lam uH u e)^2+
      6*radiusResponse lam uH u e+3) (𝓝[>]0) (𝓝 (2*1^3+4*1^2+6*1+3)) at C
    rw [show (2:ℝ)*1^3+4*1^2+6*1+3=15 by norm_num] at C
    exact C
  have T:=(((exact_radius_first_response lp uH u).pow 2).const_mul (4/(throatL lam)^2)).mul P
  rw [show 4/(throatL lam)^2*(-8*leadingU lam uH u/3)^2*15=
      1280/(3*(throatL lam)^2)*(leadingU lam uH u)^2 by ring] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with e ep
  rw [exact_potential_gap]
  unfold radiusResponse
  ring
theorem actual_quadratic_gradient {lam:ℝ}(lp:0<lam)(uH u:ℝ):
    Tendsto (fun e=>(deformRadialU lam uH u e)^2/e^2) (𝓝[>]0) (𝓝 ((u^3/lam)^2)):=by
  have c:ContinuousAt (deformC lam uH) 0:=(true_deformC_jet lp uH).continuousAt
  have t:Tendsto (fun e=>e*u^4+deformC lam uH e) (𝓝[>]0) (𝓝 lam):=by
    have p:ContinuousAt (fun e=>e*u^4+deformC lam uH e) 0:=((continuous_id.mul continuous_const).continuousAt.add c)
    have v:=p.continuousWithinAt (s:=Ioi 0)
    change Tendsto _ _ (𝓝 (0*u^4+deformC lam uH 0)) at v
    simpa [deformC_at_zero lp uH] using v
  have D:=((tendsto_const_nhds (x:=u^3)).div t lp.ne').pow 2
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with e ep
  change 0<e at ep
  change _=(e*u^3/(e*u^4+deformC lam uH e))^2/e^2
  rw [show (e*u^3/(e*u^4+deformC lam uH e))^2=e^2*(u^3/(e*u^4+deformC lam uH e))^2 by ring]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 ep.ne')]
  rfl
#print axioms actual_quadratic_potential_gap
#print axioms actual_quadratic_gradient
end AdS5CFT4.Moduli.FullBlackD3.Decoupling
