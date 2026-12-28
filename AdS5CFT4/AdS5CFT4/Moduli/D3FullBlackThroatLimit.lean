import AdS5CFT4.Moduli.D3FullBlackHeatCapacity
/-! Exact thermodynamic comparison between the full asymptotically
flat D3 branch and the independently normalized decoupled AdS5
black throat, along the fixed RR charge trajectory κ→0⁺. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real Filter
open scoped Topology
theorem actual_area_T_ratio {C h:ℝ}(Cp:0<C)(hp:0<h):
    areaDensity C h/(hawkingT C h)^3=π^3*(h^4+C)^2:=by
  rw [actual_area_density Cp hp]
  unfold hawkingT
  have wp:0<sqrt (H C h):=sqrt_pos.mpr (Hpos Cp hp)
  calc _=π^3*h^8*sqrt (H C h)^4:=by
        rw [div_pow,one_pow]
        field_simp [pi_pos.ne',hp.ne',wp.ne'] <;>ring
    _=π^3*h^8*(H C h)^2:=by rw [show sqrt (H C h)^4=(sqrt (H C h)^2)^2 by ring,sq_sqrt (Hpos Cp hp).le]
    _=_:=by unfold H;field_simp [hp.ne'] <;>ring
theorem fixed_ratio {L k:ℝ}(lp:0<L)(kp:0<k):
    fixedArea L k/(fixedT L k)^3=π^3*L^8*(1+k):=by
  unfold fixedArea fixedT
  rw [actual_area_T_ratio (fixedC_pos lp kp) (fixedh_pos lp kp),fixedh_pow lp kp,
    show (k*fixedC L k+fixedC L k)^2=(fixedC L k)^2*(1+k)^2 by ring,
    fixedC_square lp kp]
  field_simp [show 1+k≠0 by positivity] <;>ring
theorem true_entropy_T_cubed {G L k:ℝ}(Gp:0<G)(lp:0<L)(kp:0<k):
    entropy G L k/(fixedT L k)^3=π^6*L^8/(4*G)*(1+k):=by
  unfold entropy
  rw [mul_div_assoc,fixed_ratio lp kp]
  ring
theorem quantized_ratio {gs α G L k r:ℝ}(gp:0<gs)(ap:0<α)(Gp:0<G)(lp:0<L)(kp:0<k)(rp:0<r)(N:ℕ)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G=(2*π)^7*gs^2*α^4):
    entropy G L k/(fixedT L k)^3=(π^2/2)*(N:ℝ)^2*(1+k):=by
  rw [true_entropy_T_cubed Gp lp kp]
  let G5:=G/(π^3*L^5)
  have g5p:0<G5:=by dsimp [G5];positivity
  have red:EHZeroModeMatches L G G5:=(EHZeroMode_iff_newton lp Gp g5p).mpr rfl
  have q:=D3_five_newton_factor gp ap lp Gp g5p rp N flux iib red
  dsimp [G5] at q
  field_simp [Gp.ne',lp.ne',pi_pos.ne'] at q
  have raw:π^4*L^8=2*G*(N:ℝ)^2:=by linarith only [q]
  calc _=(π^2/(4*G))*(π^4*L^8)*(1+k):=by ring
    _=_:=by rw [raw];field_simp [Gp.ne'] <;>ring
theorem true_throat_entropy_ratio_limit {gs α G L r:ℝ}(gp:0<gs)(ap:0<α)(Gp:0<G)(lp:0<L)(rp:0<r)(N:ℕ)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G=(2*π)^7*gs^2*α^4):
    Tendsto (fun k=>entropy G L k/(fixedT L k)^3) (𝓝[>] 0) (𝓝 ((π^2/2)*(N:ℝ)^2)):=by
  have l:Continuous (fun k:ℝ=>(π^2/2)*(N:ℝ)^2*(1+k)):=by fun_prop
  have J:=l.continuousAt (x:=(0:ℝ)) |>.continuousWithinAt (s:=Set.Ioi 0)
  simp only [ContinuousWithinAt,add_zero,mul_one] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with k kp
  exact (quantized_ratio gp ap Gp lp kp rp N flux iib).symm
#print axioms quantized_ratio
#print axioms true_throat_entropy_ratio_limit
end AdS5CFT4.Moduli.FullBlackD3
