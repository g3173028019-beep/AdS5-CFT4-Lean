import AdS5CFT4.SUSY.Konishi84MeasuredNorm
/-! The selected coincident 20'-scalar bilinear product in the 84
color channel. This is an unnormalized local color inner product
of literal normal-ordered trace polynomials, not a full separated
spacetime OPE coefficient. The one-loop protected subtraction and
actual K84 norm give its nonzero component along the Konishi
descendant and the subtraction of the protected direction. -/
noncomputable section
namespace AdS5CFT4.SUSY.Konishi84
open MvPolynomial Finset
open AdS5CFT4.Perturbative Quarter AdS5CFT4.Protected
open AdS5CFT4.Protected.Gaussian (inner)
open scoped ComplexConjugate
def centeredPair(N:ℕ)(f g:Bool):TwoPol N:=
 obs [f,g]-C ((N:ℂ)⁻¹)*obs [f]*obs [g]
def coincident84(N:ℕ):TwoPol N:=
 centeredPair N false false*centeredPair N true true-(centeredPair N false true)^2
theorem coincident_decomposition(N:ℕ):
 coincident84 N=physicalP N+C (2*(N:ℂ)⁻¹)*K84 N:=by
 unfold coincident84 centeredPair physicalP K84
 simp [pC,traces,Fin.sum_univ_succ,map_neg,map_mul,pow_two]
 simp only [map_ofNat]
 ring
theorem coincident_overlap(N:ℕ)(hN:N≠0):
 inner (coincident84 N) (K84 N)=6*(N:ℂ)*((N:ℂ)^2-1):=by
 rw [coincident_decomposition,BargmannTransport.inner_add_left,protected_orthogonal84,zero_add,
   ←BargmannTransport.inner_conj,PPWave.gram_scalar_right,map_mul,BargmannTransport.inner_conj,K84_norm]
 have H:(N:ℂ)≠0:=by exact_mod_cast hN
 simp [map_mul,map_inv₀,Complex.conj_natCast]
 rw [show (starRingEnd ℂ) (2:ℂ)=2 from map_ofNat _ _]
 field_simp [H]
 ring
theorem projected_color_strength(N:ℕ)(hN:N≠0):
 inner (C (2*(N:ℂ)⁻¹)*K84 N) (C (2*(N:ℂ)⁻¹)*K84 N)=12*((N:ℂ)^2-1):=by
 rw [←BargmannTransport.inner_conj,PPWave.gram_scalar_right,map_mul,BargmannTransport.inner_conj,
   PPWave.gram_scalar_right,K84_norm]
 have H:(N:ℂ)≠0:=by exact_mod_cast hN
 simp [map_mul,map_inv₀,Complex.conj_natCast]
 rw [show (starRingEnd ℂ) (2:ℂ)=2 from map_ofNat _ _]
 field_simp [H]
 ring
theorem unique_color_subtraction(N:ℕ)(hn:1<N)(c:ℂ):
 Gaussian.inner (coincident84 N-(C c:TwoPol N)*K84 N) (K84 N)=0↔c=2*(N:ℂ)⁻¹:=by
 rw [BargmannTransport.inner_sub_left,coincident_overlap N (by omega),←BargmannTransport.inner_conj,
   PPWave.gram_scalar_right,map_mul,BargmannTransport.inner_conj,K84_norm]
 have hn' :(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have H:((N:ℂ)^2-1)≠0:=by
  have V:(1:ℝ)<N:=by exact_mod_cast hn
  exact_mod_cast (show ((N:ℝ)^2-1)≠0 by nlinarith)
 constructor
 · intro E
   have K0:(3*(N:ℂ)^2*((N:ℂ)^2-1))≠0:=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn')) H
   have E':star c=2*(N:ℂ)⁻¹:=by
    apply mul_right_cancel₀ K0
    calc _=6*(N:ℂ)*((N:ℂ)^2-1):=(sub_eq_zero.mp E).symm
         _=_:=by field_simp [hn'];ring
   have F:=congrArg (starRingEnd ℂ) E'
   simpa [map_mul,map_inv₀,Complex.conj_natCast,show (starRingEnd ℂ) (2:ℂ)=2 from map_ofNat _ _] using F
 · intro E
   rw [E]
   simp [map_mul,map_inv₀,Complex.conj_natCast]
   rw [show (starRingEnd ℂ) (2:ℂ)=2 from map_ofNat _ _]
   field_simp [hn']
   ring
#print axioms coincident_decomposition
#print axioms coincident_overlap
#print axioms projected_color_strength
#print axioms unique_color_subtraction
end AdS5CFT4.SUSY.Konishi84
