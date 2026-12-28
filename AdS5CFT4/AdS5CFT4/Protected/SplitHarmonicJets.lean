import AdS5CFT4.Protected.SplitHarmonicAngular

/-! Actual first and second coordinate derivatives of the
principal-series angular profile. The exponent is complex
but the differentiation variables u,t are genuine real
coordinates. No formal differentiation of a divergent
boundary integral occurs here. -/
noncomputable section
namespace AdS5CFT4.Protected.SplitH
open Real Complex Set Filter
open scoped Topology

def B(u t:ℝ):ℝ:=Real.sinh u+Real.cosh u*t
def ratio(u t:ℝ):ℝ:=B u t/D u t
def angPrime(ν u t:ℝ):ℂ:=-plus ν*(ratio u t:ℂ)*angular ν u t
def angSecond(ν u t:ℝ):ℂ:=plus ν*((plus ν+1)*(ratio u t:ℂ)^2-1)*angular ν u t
lemma D_jet(u t:ℝ):HasDerivAt (fun x:ℝ=>D x t) (B u t) u:=by
  have H:=(Real.hasDerivAt_cosh u).add ((Real.hasDerivAt_sinh u).mul_const t)
  exact H
lemma B_jet(u t:ℝ):HasDerivAt (fun x:ℝ=>B x t) (D u t) u:=by
  exact (Real.hasDerivAt_sinh u).add ((Real.hasDerivAt_cosh u).mul_const t)
lemma D_tjet(u t:ℝ):HasDerivAt (D u) (Real.sinh u) t:=by
  have H:=((hasDerivAt_id t).const_mul (Real.sinh u)).const_add (Real.cosh u)
  convert H using 1 <;> first | rfl | (ext y;rfl) | simp [id_eq,mul_one]
lemma ratio_jet(u t:ℝ)(ht:‖t‖≤1):
    HasDerivAt (fun x:ℝ=>ratio x t) (1-ratio u t^2) u:=by
  have H:=(B_jet u t).div (D_jet u t) (D_pos u t ht).ne'
  convert H using 1
  · ext y;rfl
  · unfold ratio
    field_simp [(D_pos u t ht).ne'] <;> ring
theorem angular_prime(ν u t:ℝ)(ht:‖t‖≤1):
    HasDerivAt (fun x:ℝ=>angular ν x t) (angPrime ν u t) u:=by
  have H:=(((D_jet u t).log (D_pos u t ht).ne').ofReal_comp.const_mul (-plus ν)).cexp
  convert H using 1
  · rfl
  · unfold angPrime angular ratio;push_cast;ring
theorem angular_second(ν u t:ℝ)(ht:‖t‖≤1):
    HasDerivAt (fun x:ℝ=>angPrime ν x t) (angSecond ν u t) u:=by
  have H:=((ratio_jet u t ht).ofReal_comp.const_mul (-plus ν)).mul (angular_prime ν u t ht)
  convert H using 1
  · rfl
  · unfold angSecond angPrime
    push_cast;ring
lemma angular_t_deriv(ν u t:ℝ)(ht:‖t‖≤1):
    HasDerivAt (angular ν u) (-plus ν*(Real.sinh u/D u t:ℝ)*angular ν u t) t:=by
  have H:=(((D_tjet u t).log (D_pos u t ht).ne').ofReal_comp.const_mul (-plus ν)).cexp
  convert H using 1
  · rfl
  · unfold angular;ring
lemma Bsq(u t:ℝ):B u t^2=D u t^2-(1-t^2):=by
  unfold B D
  have H:=Real.cosh_sq_sub_sinh_sq u
  linear_combination (t^2-1)*H
lemma crossHyp(u t:ℝ):
    Real.sinh u*D u t-Real.cosh u*B u t= -t:=by
  unfold B D
  linear_combination -t*Real.cosh_sq_sub_sinh_sq u
#print axioms angular_prime
#print axioms angular_second
#print axioms angular_t_deriv
end AdS5CFT4.Protected.SplitH
