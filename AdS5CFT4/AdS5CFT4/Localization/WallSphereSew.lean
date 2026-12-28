import AdS5CFT4.Localization.WallSphereMeasure
/-! # Closed S⁴ sewing of two Dirichlet states, with the actual S wall
Positive imaginary couplings are first kept independent. We retain the
complex conjugation and the original boundary gauge density inside the
ordinary integral; its positivity falls out only after evaluation. -/
open Real Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.WallSphereSew
open WallCartan WallHyper WallRootLimit WallGaussianPair WallHemisphere WallObservable WallSphereMeasure
def sewn {n:ℕ}(l r:C n→ℂ):ℂ:=(∫x:C n,(rad x)^2*conj (r x)*l x)/(n.factorial:ℂ)
def Z(n:ℕ)(b:ℝ):ℝ:=I n b/(n.factorial:ℝ)
theorem Zpos {n:ℕ}{b:ℝ}(B:0< b):0< Z n b:=div_pos (WallSphereMeasure.pos B) (by exact_mod_cast Nat.factorial_pos n)
theorem Wreal {n:ℕ}(a:ℝ)(x:C n):W (a:ℂ) x=(Real.exp (-π*a*‖x‖^2):ℝ):=by
  unfold W;rw [Complex.ofReal_exp];congr 1;push_cast;ring
theorem pair_point {n:ℕ}(l r:ℝ)(x:C n):
    (rad x)^2*conj (hemisphere (r:ℂ) x)*hemisphere (l:ℂ) x=(f (l+r) x:ℝ):=by
  by_cases X:Function.Injective (coord x)
  · have D:rad x≠0:=by unfold rad;exact_mod_cast Δ_nonzero X
    have R:conj (rad x)=rad x:=by simp [rad]
    have P:conj (poly x)*poly x=(‖poly x‖^2:ℝ):=by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    unfold hemisphere classFn packet f
    rw [Wreal,Wreal,map_div₀,map_mul,R,Complex.conj_ofReal]
    have E:Real.exp (-π*(l+r)*‖x‖^2)=Real.exp (-π*l*‖x‖^2)*Real.exp (-π*r*‖x‖^2):=by rw [←exp_add];congr 1;ring
    rw [E,Complex.ofReal_mul,Complex.ofReal_mul,←P];field_simp [D] <;> ring
  · have R:rad x=0:=by unfold rad;exact_mod_cast Δ_zero X
    simp [R,f,p_zero X]
theorem pair {n:ℕ}(l r:ℝ):sewn (hemisphere (l:ℂ):C n→ℂ) (hemisphere (r:ℂ))=(Z n (l+r):ℝ):=by
  unfold sewn Z I;simp_rw [pair_point,Complex.ofReal_div];rw [integral_complex_ofReal];norm_cast
theorem realweight {n:ℕ}{l:ℝ}(L:0< l):
    (((l:ℂ)⁻¹)^(((n:ℂ)^2-1)/2):ℂ)=((l^(-d n):ℝ):ℂ):=by
  rw [show ((n:ℂ)^2-1)/2=((d n:ℝ):ℂ) by unfold d;push_cast;rfl,←Complex.ofReal_inv,←Complex.ofReal_cpow (inv_pos.mpr L).le]
  rw [Real.inv_rpow L.le,Real.rpow_neg L.le]
theorem with_wall {n:ℕ}(N:0< n){l:ℝ}(L:0< l)(r:ℝ):
    sewn (S (hemisphere (l:ℂ)):C n→ℂ) (hemisphere (r:ℂ))=
      ((l^(-d n)*Z n (l⁻¹+r):ℝ):ℂ):=by
  have E(x:C n):(rad x)^2*conj (hemisphere (r:ℂ) x)*(S (hemisphere (l:ℂ)) x)=
      ((l^(-d n):ℝ):ℂ)*((rad x)^2*conj (hemisphere (r:ℂ) x)*hemisphere ((l⁻¹:ℝ):ℂ) x):=by
    by_cases X:Function.Injective (coord x)
    · rw [gauss_glue N (show 0<(l:ℂ).re from L) x X,realweight L,Complex.ofReal_inv];ring
    · have R:rad x=0:=by unfold rad;exact_mod_cast Δ_zero X
      simp [R]
  change (∫x:C n,_)/(n.factorial:ℂ)=_
  simp_rw [E,integral_const_mul];rw [Complex.ofReal_mul,←pair];unfold sewn;ring
theorem logZ {n:ℕ}(N:0< n){a:ℝ}(A:0< a):
  Real.log (Z n a)= -d n*Real.log a+Real.log (Z n 1):=by
  have E:Z n a=a^(-d n)*Z n 1:=by unfold Z;rw [scaling N A];ring
  rw [E,log_mul (rpow_pos_of_pos A _).ne' (Zpos (by norm_num:(0:ℝ)<1)).ne',log_rpow A (-(d n))]
#print axioms with_wall
end AdS5CFT4.Localization.WallSphereSew
