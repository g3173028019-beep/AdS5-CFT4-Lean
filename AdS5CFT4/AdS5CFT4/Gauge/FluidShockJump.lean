import AdS5CFT4.Gauge.FluidShockConservation
/-! Converse of Rankine–Hugoniot from the two true conserved
Landau stress fluxes of distinct ideal endpoint states. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidShock
open Real
theorem genuine_jump_roots {a b pa pb η F G:ℝ}(ha:0<a)(hab:a<b)(hb:b<1)(hF:0<F)
    (A:stress (wOf a) 0 pa η 1 0=F ∧ stress (wOf a) 0 pa η 1 1=G)
    (B:stress (wOf b) 0 pb η 1 0=F ∧ stress (wOf b) 0 pb η 1 1=G):
    a*b=1/3 ∧ G=F*momentumRatio a b ∧
      a<sqrt (1/3) ∧ sqrt (1/3)<b:=by
  have eA:drive F G a=0:=by
    have Z:η*0=drive F G a:=((flux_elimination ha (hab.trans hb)).mp A).2
    simpa using Z.symm
  have eB:drive F G b=0:=by
    have Z:η*0=drive F G b:=((flux_elimination (ha.trans hab) hb).mp B).2
    simpa using Z.symm
  have A':F*(1+3*a^2)-4*a*G=0:=by unfold drive at eA;field_simp [ha.ne'] at eA;linear_combination eA
  have B':F*(1+3*b^2)-4*b*G=0:=by unfold drive at eB;field_simp [(ha.trans hab).ne'] at eB;linear_combination eB
  have C:(a-b)*(3*F*(a+b)-4*G)=0:=by linear_combination A'-B'
  have E:3*F*(a+b)-4*G=0:=(mul_eq_zero.mp C).resolve_left (sub_ne_zero.mpr hab.ne)
  have P:G=F*momentumRatio a b:=by unfold momentumRatio;linarith only [E]
  rw [P] at A'
  have H:F*(1-3*(a*b))=0:=by unfold momentumRatio at A';linear_combination A'
  have R:a*b=1/3:=by linarith only [(mul_eq_zero.mp H).resolve_left hF.ne']
  have SQ:sqrt (1/3:ℝ)^2=1/3:=sq_sqrt (by norm_num)
  have S:0<sqrt (1/3:ℝ):=sqrt_pos.mpr (by norm_num)
  refine ⟨R,P,?_,?_⟩
  · by_contra! X
    have A0:=mul_nonneg (sub_nonneg.mpr X) (show 0≤a+sqrt (1/3) by positivity)
    have A1:=mul_pos ha (sub_pos.mpr hab)
    nlinarith only [A0,A1,R,SQ]
  · by_contra! X
    have A0:=mul_nonneg (sub_nonneg.mpr X) (show 0≤b+sqrt (1/3) by positivity [ha.trans hab])
    have A1:=mul_pos (ha.trans hab) (sub_pos.mpr hab)
    nlinarith only [A0,A1,R,SQ]
#print axioms genuine_jump_roots
end AdS5CFT4.Gauge.FluidShock
