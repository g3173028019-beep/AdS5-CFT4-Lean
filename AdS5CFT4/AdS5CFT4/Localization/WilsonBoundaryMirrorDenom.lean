import AdS5CFT4.Localization.WilsonBoundaryMirrorSheets
/-! The physical integer mirror charge gives an actual zero in both
continued sinh factors at zero rapidity. Their product is exactly
a positive real density off that endpoint. -/
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing

lemma sinh_shift_nat(z:ℂ)(a:ℕ):Complex.sinh (z+π*(a:ℂ)*I)=(-1:ℂ)^a*Complex.sinh z:=by
  have E:Complex.exp (π*(a:ℂ)*I)=(-1:ℂ)^a:=by
    rw [show π*(a:ℂ)*I=(π*I)*(a:ℂ) by ring,Complex.exp_mul_natCast,Complex.exp_pi_mul_I]
  have H:((-1:ℂ)^a)^2=1:=by rw [←pow_mul];simp [mul_comm a 2,pow_mul]
  have R:((-1:ℂ)^a)⁻¹=(-1:ℂ)^a:=by
    apply (mul_right_cancel₀ (pow_ne_zero _ (by norm_num: (-1:ℂ)≠0)))
    rw [inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)),←pow_two,H]
  unfold Complex.sinh
  rw [show -(z+π*(a:ℂ)*I)= -z+ -(π*(a:ℂ)*I) by ring,Complex.exp_add,Complex.exp_add,
      Complex.exp_neg (π*(a:ℂ)*I),E,R]
  ring
lemma sinh_shift_nat_neg(z:ℂ)(a:ℕ):Complex.sinh (z-π*(a:ℂ)*I)=(-1:ℂ)^a*Complex.sinh z:=by
  rw [show z-π*(a:ℂ)*I= -(-z+π*(a:ℂ)*I) by ring,Complex.sinh_neg,sinh_shift_nat,Complex.sinh_neg]
  ring

lemma scaledW {g:ℝ}(G:g≠0)(a u:ℝ):
    2*π*(g:ℂ)*mirrorW g a u=(2*π*u:ℝ)+I*(π*a:ℝ):=by
  unfold mirrorW
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr G] <;> ring
lemma scaledW_conj {g:ℝ}(G:g≠0)(a u:ℝ):
    2*π*(g:ℂ)*conj (mirrorW g a u)=(2*π*u:ℝ)-I*(π*a:ℝ):=by
  have E:=congrArg (fun z:ℂ=>conj z) (scaledW G a u)
  simpa [map_mul,map_add,map_ofNat,Complex.conj_I,Complex.conj_ofReal,neg_mul,sub_eq_add_neg] using E

def denom(a:ℕ)(u:ℝ):ℝ:=Real.sinh (2*π*u)^2/((2*π*u)^2+(π*a)^2)
lemma denom_pos(a:ℕ){u:ℝ}(U:u≠0):0<denom a u:=by
  unfold denom
  have E:2*π*u≠0:=mul_ne_zero (by positivity:0<2*π).ne' U
  exact div_pos (sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr E)) (by positivity [sq_pos_of_ne_zero E])

lemma sinhc_product(a:ℕ){u:ℝ}(U:u≠0):
    sincH ((2*π*u:ℝ)+I*(π*a:ℝ))*sincH ((2*π*u:ℝ)-I*(π*a:ℝ))=(denom a u:ℂ):=by
  have E:2*π*u≠0:=mul_ne_zero (by positivity:0<2*π).ne' U
  have P:((2*π*u:ℝ):ℂ)+I*((π*a:ℝ):ℂ)≠0:=by
    intro H
    have J:=congrArg Complex.re H
    simp at J
    exact U J
  have M:((2*π*u:ℝ):ℂ)-I*((π*a:ℝ):ℂ)≠0:=by
    intro H
    have J:=congrArg Complex.re H
    simp at J
    exact U J
  unfold sincH
  rw [if_neg P,if_neg M]
  push_cast at *
  rw [show (2*(π:ℂ)*u)+I*((π:ℂ)*a)=2*π*u+π*a*I by ring,
    show (2*(π:ℂ)*u)-I*((π:ℂ)*a)=2*π*u-π*a*I by ring,
    sinh_shift_nat,sinh_shift_nat_neg,div_mul_div_comm]
  have H:((-1:ℂ)^a)*((-1:ℂ)^a)=1:=by rw [←mul_pow];norm_num
  have J:(π:ℂ)*a*I*((π:ℂ)*a*I)= -(π*a)^2:=by
    rw [show (π:ℂ)*a*I*(π*a*I)=(π*a)^2*(Complex.I)^2 by ring,Complex.I_sq]
    ring
  rw [show ((-1:ℂ)^a*Complex.sinh (2*π*u))*((-1)^a*Complex.sinh (2*π*u))=
      ((-1:ℂ)^a*(-1)^a)*Complex.sinh (2*π*u)^2 by ring,H,one_mul,
    show (2*(π:ℂ)*u+π*a*I)*(2*π*u-π*a*I)=(2*π*u)^2-(π*a*I*(π*a*I)) by ring,J,sub_neg_eq_add]
  unfold denom
  push_cast
  rfl

theorem measured_denom {g:ℝ}(G:0<g)(a:ℕ)(A:0<a):
    ∀ᶠ u in 𝓝[≠] (0:ℝ),S g (mirrorPlus g a u)*S g (mirrorMinus g a u)=(denom a u:ℂ):=by
  have R:= (sheets G (by exact_mod_cast A:0<(a:ℝ))).filter_mono (nhdsWithin_le_nhds (s:={0}ᶜ))
  filter_upwards [R,self_mem_nhdsWithin] with u U V
  have V':u≠0:=V
  unfold S
  rw [U.2.2.1,U.2.2.2,scaledW G.ne',scaledW_conj G.ne']
  exact sinhc_product a V'

#print axioms measured_denom
#print axioms denom_pos
end AdS5CFT4.Localization.BoundaryDressing
