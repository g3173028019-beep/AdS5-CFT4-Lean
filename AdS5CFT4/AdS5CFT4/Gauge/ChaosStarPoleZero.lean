import AdS5CFT4.Gauge.ChaosStarWronskian
import AdS5CFT4.Gauge.ChaosStarDirections
/-! # The two distinct, finite boundary pole/zero directions
A genuine global normalizable solution and a unit-source, zero finite
coefficient solution select inequivalent lines of the *physical*
horizon detuning row. The response is in the specified UV subtraction
scheme; contact terms can change the zero line, not the pole line. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Star
open Real Complex Set
open AdS5CFT4.Gauge.BulkSound
open AdS5CFT4.Gauge.VectorShear (zero)
def fixedContact:ℂ:=sol force 0 zero/profile zero
theorem force_bound:‖force‖≤1:=by
  apply (ContinuousMap.norm_le _ (by norm_num:(0:ℝ)≤1)).2;intro u
  have n:=u.property.1;have p:=u.property.2
  have lg:(u:ℝ)*Real.log (u:ℝ)≤0:=mul_nonpos_of_nonneg_of_nonpos n (Real.log_nonpos n p)
  have lb:=Real.self_sub_one_le_mul_log n
  have A:0≤(8*(u:ℝ)+1):=by positivity
  have B:(8*(u:ℝ)+1)≤9:=by linarith
  have lo:0≤ -8*(u:ℝ)^2+8*(u:ℝ)-(8*(u:ℝ)+1)*((u:ℝ)*Real.log (u:ℝ))+40:=by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos A lg,mul_nonneg n (sub_nonneg.mpr p)]
  have hi: -8*(u:ℝ)^2+8*(u:ℝ)-(8*(u:ℝ)+1)*((u:ℝ)*Real.log (u:ℝ))+40≤96*(1+(u:ℝ))^2:=by
    nlinarith [mul_nonneg A (show 0≤(u:ℝ)*Real.log (u:ℝ)+1 by linarith),sq_nonneg (u:ℝ)]
  change ‖(↑(forceR (u:ℝ)):ℂ)‖≤1;rw [Complex.norm_real,Real.norm_eq_abs,forceR,abs_of_nonneg (div_nonneg lo (by positivity))]
  exact (div_le_one (by positivity)).2 hi
theorem contact_bound:‖fixedContact‖≤1/2:=by
  have eq:sol force 0=primitive (leftOp force)+op (sol force 0):=by
    have H:=solve_law force 0
    rw [slope,rhs,map_sub,map_sub] at H;simpa [op,sub_eq_add_neg] using H
  have T:=norm_add_le (primitive (leftOp force)) (op (sol force 0));rw [←eq] at T
  have L:‖primitive (leftOp force)‖≤1/3:=by linarith [primitive_bound (leftOp force),left_bound force,force_bound]
  have B:‖sol force 0‖≤2/5:=by linarith [op_bound (sol force 0)]
  have N:4/5≤‖profile zero‖:=(lower zero).trans (Complex.re_le_norm _)
  unfold fixedContact;rw [norm_div];apply (div_le_iff₀ (norm_pos_iff.mpr nonzero_normal)).2
  linarith [(sol force 0).norm_coe_le_norm zero]
def hv (u:ℂ):=wave 1 0 1-u*wave 0 1 1
def hd (u:ℂ):=waveD 1 0 1-u*waveD 0 1 1
theorem N1:wave 0 1 1=1:=by simp [wave,soln]
theorem S1:wave 1 0 1=3/2:=by norm_num [wave,soln,seed]
theorem hv_nz:hv fixedContact≠0:=by
  rw [hv,S1,N1,mul_one,sub_ne_zero];intro e
  have h:=contact_bound;rw [←e] at h;norm_num at h
def poleSlope:ℂ:= -waveD 0 1 1
def zeroSlope:ℂ:= -hd fixedContact/hv fixedContact
theorem distinct_directions:poleSlope≠zeroSlope:=by
  have W:=horizon_transfer;rw [wr,N1,one_mul] at W
  intro e;rw [poleSlope,zeroSlope,eq_div_iff hv_nz] at e
  unfold hv hd at e;rw [N1,mul_one] at e
  apply nonzero_normal;linear_combination (-W-e)/2
theorem physical_lines :
   poleSlope*wave 0 1 1+waveD 0 1 1=0 ∧
   zeroSlope*hv fixedContact+hd fixedContact=0 ∧
   response 1 (-fixedContact)=0:=by
  refine ⟨by rw [poleSlope,N1];ring,by rw [zeroSlope,div_mul_cancel₀ _ hv_nz];ring,?_⟩
  rw [response_formula,fixedContact];field_simp [nonzero_normal];ring
#print axioms distinct_directions
#print axioms physical_lines
end AdS5CFT4.Gauge.Chaos.Star
