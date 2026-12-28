import AdS5CFT4.Gauge.GlobalDiracFrame
/-! The physical Dirac warp term is A'/2A+3 B'/2B in the
global chart after multiplying the equation by the radial
coframe scale A. The original spinor rescaling A^(-1/2)B^(-3/2)
cancels it exactly and gives the ordinary radial norm with
the original constant-time volume A B³. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalDirac
open Real Set Filter
open scoped Topology

def weight(L ρ:ℝ):ℝ:=(A L ρ)^(-1/2:ℝ)*(B L ρ)^(-3/2:ℝ)
def warp(L ρ:ℝ):ℝ:=AD L ρ/(2*A L ρ)+3*BD L ρ/(2*B L ρ)
theorem weight_pos {L ρ:ℝ}(lp:0<L)(sp:0<sin ρ)(cp:0<cos ρ):0<weight L ρ:=by
  obtain ⟨a,b⟩:=frame_pos lp sp cp
  unfold weight
  positivity
theorem actual_warp_weight {L ρ:ℝ}(lp:0<L)(sp:0<sin ρ)(cp:0<cos ρ):
    HasDerivAt (weight L) (-warp L ρ*weight L ρ) ρ:=by
  obtain ⟨a,b⟩:=frame_pos lp sp cp
  have Ah:=(Real.hasDerivAt_rpow_const (p:=(-1/2:ℝ)) (Or.inl a.ne')).comp ρ (actual_A_jet (L:=L) cp)
  have Bh:=(Real.hasDerivAt_rpow_const (p:=(-3/2:ℝ)) (Or.inl b.ne')).comp ρ (actual_B_jet (L:=L) cp)
  have H:=Ah.fun_mul Bh
  convert H using 1
  · rfl
  · unfold warp weight
    simp only [Function.comp_apply]
    rw [Real.rpow_sub a,Real.rpow_sub b]
    simp only [Real.rpow_one]
    field_simp [a.ne',b.ne'] <;>ring

theorem warp_explicit {L ρ:ℝ}(lp:0<L)(sp:0<sin ρ)(cp:0<cos ρ):
    warp L ρ=2*sin ρ/cos ρ+3/2*cos ρ/sin ρ:=by
  unfold warp AD BD A B
  field_simp [lp.ne',sp.ne',cp.ne']
  have E:=sin_sq_add_cos_sq ρ
  linear_combination -3*E
theorem actual_angular_ratio {L ρ:ℝ}(lp:0<L)(sp:0<sin ρ)(cp:0<cos ρ):
    A L ρ/B L ρ=1/sin ρ:=by
  unfold A B
  field_simp [lp.ne',sp.ne',cp.ne']
theorem true_slice_norm {L ρ:ℝ}(lp:0<L)(sp:0<sin ρ)(cp:0<cos ρ):
    A L ρ*(B L ρ)^3*(weight L ρ)^2=1:=by
  obtain ⟨a,b⟩:=frame_pos lp sp cp
  have E:(A L ρ)^(-1/2:ℝ)*(A L ρ)^(-1/2:ℝ)=(A L ρ)⁻¹:=by
    rw [←Real.rpow_add a,show (-1/2:ℝ)+(-1/2)=-1 by norm_num,Real.rpow_neg_one]
  have J:(B L ρ)^(-3/2:ℝ)*(B L ρ)^(-3/2:ℝ)=((B L ρ)^3)⁻¹:=by
    rw [←Real.rpow_add b,show (-3/2:ℝ)+(-3/2)=-(3:ℝ) by norm_num,Real.rpow_neg b.le,
      show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  unfold weight
  calc
    _=(A L ρ*((A L ρ)^(-1/2:ℝ)*(A L ρ)^(-1/2:ℝ)))*
       ((B L ρ)^3*((B L ρ)^(-3/2:ℝ)*(B L ρ)^(-3/2:ℝ))):=by ring
    _=_:=by rw [E,J,mul_inv_cancel₀ a.ne',mul_inv_cancel₀ (pow_ne_zero _ b.ne'),one_mul]

#print axioms actual_warp_weight
#print axioms warp_explicit
#print axioms true_slice_norm
end AdS5CFT4.Gauge.GlobalDirac
