import AdS5CFT4.Protected.InternalTTScalarVertex
/-! Ordinary compact S5 moments for two distinct complex planes.
The mixed positive moment and holomorphic zero are derived from
actual polar Gaussian disintegration; no discrete angular
selection rule or fictitious independent six coordinate measure. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT.Cubic
open Complex Real MeasureTheory Finset
open RoundFive InternalTwo
open AdS5CFT4.Protected.KK.ThreeForm
open scoped ComplexConjugate

def exponent(r t:ℕ):Ex:=Finsupp.single (0:Fin 3) r+Finsupp.single 1 t
lemma ex_degree(r t:ℕ):deg (exponent r t)=r+t:=by
 simp [deg,exponent,Fin.sum_univ_three,Finsupp.single_apply]
lemma ex_mult(r t:ℕ):Gaussian.multiplicity (exponent r t)=r.factorial*t.factorial:=by
 simp [Gaussian.multiplicity,exponent,Fin.prod_univ_three,Finsupp.single_apply]
lemma wave_ex(r t:ℕ)(x:RoundFive.T):
 Gaussian.wave (exponent r t) (fun i=>x i)=x 0^r*x 1^t:=by
 simp [Gaussian.wave,exponent,Fin.prod_univ_three,Finsupp.single_apply]
lemma pair_ex(r t:ℕ)(x:RoundFive.T):
 flatPair (exponent r t) (exponent r t) x=
  ((normSq (x 0)^r*normSq (x 1)^t:ℝ):ℂ):=by
 unfold flatPair
 rw [wave_ex,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,
   normSq_eq_conj_mul_self,normSq_eq_conj_mul_self,map_mul,map_pow,map_pow,mul_pow,mul_pow]
 ring

theorem measured_two_plane_moment(r t:ℕ):
 (∫s:RoundFive.S,normSq (s.val 0)^r*normSq (s.val 1)^t ∂angular)=
 2*π^3*(r.factorial:ℝ)*t.factorial/(r+t+2).factorial:=by
 have E:=coordinate_pair (n:=r+t) (exponent r t) (exponent r t)
    (by rw [ex_degree];omega)
 rw [if_pos rfl,ex_mult] at E
 unfold mean at E
 simp_rw [pair_ex,integral_complex_ofReal] at E
 apply Complex.ofReal_injective
 push_cast
 have H:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 have J:((r+t+2).factorial:ℂ)≠0:=by positivity
 field_simp [H,J] at E ⊢
 push_cast at E
 linear_combination E

theorem measured_holomorphic_zero:
 (∫s:RoundFive.S,s.val 0*s.val 1 ∂angular)=0:=by
 have Ne:exponent 0 0≠exponent 1 1:=by
   intro h
   have E:=congrArg (fun f:Ex=>f 0) h
   norm_num [exponent,Finsupp.single_apply] at E
 have E:=coordinate_pair (n:=1) (exponent 0 0) (exponent 1 1)
   (by rw [ex_degree,ex_degree] <;>norm_num)
 rw [if_neg Ne,mul_zero] at E
 unfold mean flatPair at E
 simp_rw [wave_ex] at E
 simp only [pow_zero,mul_one,map_one,one_mul,pow_one] at E
 exact (mul_eq_zero.mp E).resolve_left (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast Real.pi_ne_zero)))

lemma A_global(s:RoundFive.S):A (sphereCart s)=s.val 0:=by
 rw [a_read]
 unfold sphereCart RoundFive.real6
 simp
 simpa [mul_comm] using Complex.re_add_im (s.val 0)
lemma B_global(s:RoundFive.S):B (sphereCart s)=s.val 1:=by
 rw [b_read]
 unfold sphereCart RoundFive.real6
 simp
 simpa [mul_comm] using Complex.re_add_im (s.val 1)

theorem measured_degree_two_vertex:
 (∫s:RoundFive.S,angularVertex 2 2 (sphereCart s) ∂angular)=-(4/3:ℂ)*(π:ℂ)^3:=by
 simp_rw [actual_degree_two_vertex,A_global,B_global]
 rw [integral_const_mul,integral_complex_ofReal]
 have E:=measured_two_plane_moment 1 1
 norm_num at E
 rw [E];push_cast;ring

theorem measured_degree_one_vertex:
 (∫s:RoundFive.S,angularVertex 1 1 (sphereCart s) ∂angular)=0:=by
 simp_rw [actual_degree_one_vertex,A_global,B_global,mul_assoc]
 rw [integral_const_mul,measured_holomorphic_zero,mul_zero]

#print axioms measured_two_plane_moment
#print axioms measured_degree_two_vertex
#print axioms measured_degree_one_vertex
end AdS5CFT4.Protected.KK.InternalTT.Cubic
