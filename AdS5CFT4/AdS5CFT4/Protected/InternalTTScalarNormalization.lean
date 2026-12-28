import AdS5CFT4.Protected.InternalTTScalarMoments
/-! True angular Hilbert norms of both scalar waves and the
internal TT tensor as an ambient tangent tensor. Their
independent measured values fix the normalized trilinear
angular coefficient. Overall five-dimensional canonical field
normalizations are separate from this angular sewing. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT.Cubic
open Complex Real MeasureTheory Finset
open RoundFive InternalTwo
open AdS5CFT4.Protected.KK.ThreeForm

def scalarNorm(c:Pol)(k:ℕ):ℝ:=∫s:RoundFive.S,normSq (harmonic c k (sphereCart s)) ∂angular
def tensorNorm:ℝ:=∫s:RoundFive.S,∑i:Axis,∑j:Axis,normSq (V (sphereCart s) i*V (sphereCart s) j) ∂angular

theorem measured_scalar_norm_A:scalarNorm ac6 2=π^3/6:=by
 unfold scalarNorm harmonic
 simp_rw [ac_read,A_global,map_pow normSq,normSq_conj]
 have E:=measured_two_plane_moment 2 0
 simp at E
 norm_num at E ⊢
 linarith

theorem measured_scalar_norm_B:scalarNorm bc6 2=π^3/6:=by
 unfold scalarNorm harmonic
 simp_rw [bc_read,B_global,map_pow normSq,normSq_conj]
 have E:=measured_two_plane_moment 0 2
 simp at E
 norm_num at E ⊢
 linarith

lemma int_plane(r t:ℕ):Integrable (fun s:RoundFive.S=>normSq (s.val 0)^r*normSq (s.val 1)^t) angular:=by
 letI:CompactSpace RoundFive.S:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:RoundFive.T) 1)
 have C:Continuous (fun s:RoundFive.S=>normSq (s.val 0)^r*normSq (s.val 1)^t):=by fun_prop
 exact C.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem measured_tensor_norm:tensorNorm=2*π^3:=by
 unfold tensorNorm
 simp_rw [actual_tensor_hermitian_norm,A_global,B_global]
 have E(s:RoundFive.S):4*(normSq (s.val 0)+normSq (s.val 1))^2=
  4*(normSq (s.val 0)^2*normSq (s.val 1)^0)+8*(normSq (s.val 0)^1*normSq (s.val 1)^1)+
    4*(normSq (s.val 0)^0*normSq (s.val 1)^2):=by simp;ring
 simp_rw [E]
 have J:=integral_add (((int_plane 2 0).const_mul 4).add ((int_plane 1 1).const_mul 8)) ((int_plane 0 2).const_mul 4)
 simp only [Pi.add_apply] at J
 rw [J,integral_add ((int_plane 2 0).const_mul 4) ((int_plane 1 1).const_mul 8),
     integral_const_mul,integral_const_mul,integral_const_mul,
     measured_two_plane_moment,measured_two_plane_moment,measured_two_plane_moment]
 norm_num;ring

def normalizedVertex:ℂ:=
 (∫s:RoundFive.S,angularVertex 2 2 (sphereCart s) ∂angular)/
  (√(tensorNorm)*√(scalarNorm ac6 2)*√(scalarNorm bc6 2):ℝ)

theorem actual_normalized_vertex:normalizedVertex=((-8/√(2*π^3):ℝ):ℂ):=by
 unfold normalizedVertex
 rw [measured_degree_two_vertex,measured_tensor_norm,measured_scalar_norm_A,measured_scalar_norm_B]
 have E:√(2*π^3)*√(π^3/6)*√(π^3/6)=√(2*π^3)*(π^3/6):=by
   rw [mul_assoc,←pow_two,Real.sq_sqrt (by positivity)]
 rw [E]
 push_cast
 have H:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 have J:(√(2*π^3):ℂ)≠0:=by exact_mod_cast (show √(2*π^3)≠0 by positivity)
 field_simp [H,J] <;>ring

#print axioms measured_scalar_norm_A
#print axioms measured_scalar_norm_B
#print axioms measured_tensor_norm
#print axioms actual_normalized_vertex
end AdS5CFT4.Protected.KK.InternalTT.Cubic
