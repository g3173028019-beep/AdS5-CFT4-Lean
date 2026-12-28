import AdS5CFT4.Protected.TauMarginalDictionary
/-! Place the independently derived free SU(N) separated-point
response and quantized tree AdS response in the same physical
four-vector coordinates. The exact +1 color difference is a
controlled selected-sector comparison, not a quantum correction
from a proven string-loop calculation. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau
open AdS5CFT4.Protected.Witten
open AdS5CFT4.Protected.TwoFormFree
open AdS5CFT4.Gauge.FreeVector Complex Real Filter
open scoped Topology
theorem original_separated_free(N:ℕ)(hN:0<N)(b:ℝ)(hb:b≠0){x y:E4}(hxy:x≠y):
 complexCorr N b (displacement x y)=3*((N:ℂ)^2-1)/(2*(π:ℂ)^4*(b:ℂ)^2*(dist x y:ℂ)^8) ∧
 sameCorr N b (displacement x y)=0:=by
 have H:rSquare (displacement x y)≠0:=by rw [radius_original];exact pow_ne_zero _ (dist_pos.mpr hxy).ne'
 obtain ⟨A,B⟩:=free_zamolodchikov N hN b hb (displacement x y) H
 rw [radius_original] at A
 push_cast at A
 rw [←pow_mul (dist x y:ℂ) 2 4] at A
 exact ⟨A,B⟩
theorem original_tree_free_difference{gs α L G10 G5 b r:ℝ}
 (hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hb:0<b)(hr:0<r)(N:ℕ)(hN:0<N)
 (quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5)
 {x y:E4}(hxy:x≠y):
 scalarResponseCoefficient L G10 b 0/(2*dist x y^8)-(complexCorr N b (displacement x y)).re=
 3/(2*π^4*b^2*dist x y^8):=by
 rw [(original_separated_free N hN b hb.ne' hxy).1,
   marginal_real_coefficient hg ha hL h10 h5 hb hr N quantized iib eh]
 have E:3*((N:ℂ)^2-1)/(2*(π:ℂ)^4*(b:ℂ)^2*(dist x y:ℂ)^8)=
  ((3*((N:ℝ)^2-1)/(2*π^4*b^2*dist x y^8):ℝ):ℂ):=by push_cast;rfl
 rw [E,Complex.ofReal_re]
 field_simp [Real.pi_ne_zero,hb.ne',(dist_pos.mpr hxy).ne'] <;>ring
end AdS5CFT4.Protected.Tau
#print axioms AdS5CFT4.Protected.Tau.original_separated_free
#print axioms AdS5CFT4.Protected.Tau.original_tree_free_difference
