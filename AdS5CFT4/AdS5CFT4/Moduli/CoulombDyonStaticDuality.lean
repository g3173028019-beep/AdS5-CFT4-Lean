import AdS5CFT4.Moduli.CoulombDyonStaticForce
/-! Kinematical SL(2,Z) invariance of the actual two-charge
long-range force coefficient, with the canonical coupling
g²=2π/Im τ and fixed real displacement directions. Not a
nonperturbative S-duality of the spectrum or correlators. -/
noncomputable section
namespace AdS5CFT4.Moduli.DyonStatic
open Matrix UpperHalfPlane Complex Real
open scoped MatrixGroups UpperHalfPlane ComplexConjugate
def transformedCharge(M:SL(2,ℤ))(c:Charge):Charge:=
 ⟨M 0 0*c.p+M 0 1*c.q,M 1 0*c.p+M 1 1*c.q⟩
theorem period_transform(M:SL(2,ℤ))(c:Charge)(τ:ℍ):
 period (transformedCharge M c) (M•τ)=period c τ/denom M τ:=by
 exact transformed_period M c.p c.q τ
theorem actual_periodPair_transform(M:SL(2,ℤ))(c d:Charge)(τ:ℍ):
 periodPair (transformedCharge M c) (transformedCharge M d) (M•τ)=
 periodPair c d τ/Complex.normSq (denom M τ):=by
 unfold periodPair
 rw [period_transform,period_transform]
 simp only [map_div₀]
 rw [div_mul_div_comm,Complex.mul_conj,Complex.div_ofReal_re]
theorem actual_periodNorm_transform(M:SL(2,ℤ))(c d:Charge)(τ:ℍ):
 ‖period (transformedCharge M c) (M•τ)‖*‖period (transformedCharge M d) (M•τ)‖=
  ‖period c τ‖*‖period d τ‖/Complex.normSq (denom M τ):=by
 rw [period_transform,period_transform,norm_div,norm_div,Complex.normSq_eq_norm_sq]
 ring
theorem actual_charge_coefficient_duality(M:SL(2,ℤ))(c d:Charge)(τ:ℍ)(θ:ℝ)
 (g g':ℝ)(hg:g^2=2*π/τ.im)(hg':(g')^2=2*π/(M•τ:ℍ).im):
 (g')^2*(periodPair (transformedCharge M c) (transformedCharge M d) (M•τ)-
  ‖period (transformedCharge M c) (M•τ)‖*‖period (transformedCharge M d) (M•τ)‖*θ)=
 g^2*(periodPair c d τ-‖period c τ‖*‖period d τ‖*θ):=by
 have H:Complex.normSq (denom M τ)≠0:=(Complex.normSq_pos.mpr (denom_ne_zero _ _)).ne'
 rw [hg,hg',actual_periodPair_transform,actual_periodNorm_transform,ModularGroup.im_smul_eq_div_normSq]
 field_simp [H,τ.im_pos.ne']
 <;>ring
theorem actual_phase_duality(M:SL(2,ℤ))(c d:Charge)(τ:ℍ)
 (hc:c.p≠0∨c.q≠0)(hd:d.p≠0∨d.q≠0):
 phaseCos (transformedCharge M c) (transformedCharge M d) (M•τ)=phaseCos c d τ:=by
 have H:Complex.normSq (denom M τ)≠0:=(Complex.normSq_pos.mpr (denom_ne_zero _ _)).ne'
 have P:‖period c τ‖≠0:=(norm_pos_iff.mpr (period_nonzero c τ hc)).ne'
 have Q:‖period d τ‖≠0:=(norm_pos_iff.mpr (period_nonzero d τ hd)).ne'
 unfold phaseCos
 rw [actual_periodPair_transform,actual_periodNorm_transform]
 field_simp [H,P,Q]
 <;>ring
#print axioms actual_charge_coefficient_duality
#print axioms actual_phase_duality
end AdS5CFT4.Moduli.DyonStatic
