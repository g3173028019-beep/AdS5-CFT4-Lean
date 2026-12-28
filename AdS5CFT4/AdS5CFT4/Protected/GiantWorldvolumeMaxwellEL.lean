import AdS5CFT4.Protected.GiantWorldvolumeGaugeAction
import AdS5CFT4.Protected.GiantWorldvolumeCoexact
import AdS5CFT4.Protected.GiantWorldvolumeFixedCharge

/-! Actual local Maxwell quadratic momenta, positive Hamiltonian,
and the intrinsic spatial differential operator. In the genuine
unit round S³ frame, exterior dA has the actual bracket term
−2ε_ijk A_k; its codifferential is the square of the true curl
operator (sign of ⋆ irrelevant). Thus the temporal gauge
Euler equation for the DBI-derived U(1) quadratic is
Ä+δdA=0, with original Gauss constraint div Ȧ=0. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open AdS4CFT3.OneLoop.Frame
open Real Complex Finset Matrix
open scoped Quaternion Classical

def gaugeDot(x y:Fin 3→ℝ):ℝ:=∑i:Fin 3,x i*y i

theorem actual_maxwell_variation(E B dE dB:Fin 3→ℝ):
 HasDerivAt (fun t:ℝ=>gaugeQuadratic (fun i=>E i+t*dE i) (fun i=>B i+t*dB i))
  (gaugeDot E dE-gaugeDot B dB) 0:=by
 have M(v w:Fin 3→ℝ):HasDerivAt (fun t:ℝ=>sq3 (fun i=>v i+t*w i)) (2*gaugeDot v w) 0:=by
  have H:=((affine_square_deriv (v 0) (w 0)).add (affine_square_deriv (v 1) (w 1))).add (affine_square_deriv (v 2) (w 2))
  apply H.congr_deriv
  simp [gaugeDot,Fin.sum_univ_three];ring
 have H:=((M E dE).sub (M B dB)).div_const 2
 apply H.congr_deriv
 ring

def electricWork(E B:Fin 3→ℝ):ℝ:=deriv (fun t:ℝ=>gaugeQuadratic (fun i=>E i+t*E i) B) 0

theorem actual_electric_work(E B:Fin 3→ℝ):electricWork E B=sq3 E:=by
 have H:=(actual_maxwell_variation E B E (fun _=>0)).deriv
 unfold electricWork
 simpa [gaugeDot,Fin.sum_univ_three,sq3,pow_two] using H

def gaugeEnergy(E B:Fin 3→ℝ):ℝ:=electricWork E B-gaugeQuadratic E B

theorem actual_gauge_energy(E B:Fin 3→ℝ):gaugeEnergy E B=(sq3 E+sq3 B)/2:=by
 rw [gaugeEnergy,actual_electric_work,gaugeQuadratic]
 ring

theorem gauge_energy_positive(E B:Fin 3→ℝ)(h:(∃i,E i≠0)∨(∃i,B i≠0)):0<gaugeEnergy E B:=by
 rw [actual_gauge_energy]
 rcases h with ⟨i,hi⟩|⟨i,hi⟩ <;>fin_cases i <;>simp at hi <;>unfold sq3 <;>nlinarith [sq_nonneg (E 0),sq_nonneg (E 1),sq_nonneg (E 2),sq_nonneg (B 0),sq_nonneg (B 1),sq_nonneg (B 2),sq_pos_of_ne_zero hi]

/-- Spatial exterior derivative in the actual geometric frame;
Γ and bracket are previously established in RoundThreeFrame, and
`actual_bodyCurl` identified its cyclic components with the actual
exterior derivative of the reconstructed one-form. -/
def bodyExterior(A:VecField):TwoBody:=fun i j q=>
 E i (A j) q-E j (A i) q-(∑k:Fin 3,2*(eps i j k:ℂ)*A k q)

theorem actual_exterior_hodge(A:VecField):bodyExterior A=hodgeBody (scaleVec (-1) (bodyCurl A)):=by
 funext i j q
 fin_cases i <;>fin_cases j <;>simp [bodyExterior,hodgeBody,scaleVec,bodyCurl,cartCurl,eps,Fin.sum_univ_three] <;>ring

theorem actual_deltaExterior_curlSquare(A:VecField)(hC:∀i q,DifferentiableAt ℝ ((bodyCurl A) i) q):
 bodyCodiff (bodyExterior A)=bodyCurl (bodyCurl A):=by
 have H(i:Fin 3)(q:H):DifferentiableAt ℝ (scaleVec (-1) (bodyCurl A) i) q:=(hC i q).const_mul _
 rw [actual_exterior_hodge,actual_codiff_hodge _ H,actual_curl_scale _ _ hC]
 funext i q;unfold scaleVec;ring

#print axioms actual_maxwell_variation
#print axioms actual_gauge_energy
#print axioms actual_exterior_hodge
#print axioms actual_deltaExterior_curlSquare
end AdS5CFT4.Protected.GiantFluct
