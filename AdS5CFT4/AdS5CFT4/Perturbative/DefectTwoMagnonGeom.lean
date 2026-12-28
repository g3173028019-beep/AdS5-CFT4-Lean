import AdS5CFT4.Perturbative.DefectTwoMagnonNormalized
import Mathlib.Algebra.Ring.GeomSum

/-! Actual two-impurity coordinate-wave sums over the two
Cartan weights in an adjacent Nahm matrix edge. The geometric
identity does not divide by either real Cartan eigenvalue, so
odd k and the zero weight are treated without a workaround. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTwoMagnon
open Finset Complex
open AdS5CFT4.Perturbative.BMN.TwoLoop (modeF phase_pow)
open AdS5CFT4.Localization.RankJumpNahm (t)

def gapGeom(J:ℕ)(z:ℂ)(a b:ℝ):ℂ:=
  ∑r:Fin (J+1),modeF z r*(b:ℂ)^(r:ℕ)*(a:ℂ)^(J-(r:ℕ))

theorem geom_mixed(J:ℕ)(z a b:ℂ)(P:z^(J+1)=1)(D:a-z*b≠0):
    (∑r:Fin (J+1),(z*b)^(r:ℕ)*a^(J-(r:ℕ)))=(a^(J+1)-b^(J+1))/(a-z*b):=by
  have E:=geom_sum₂_mul (z*b) a (J+1)
  rw [show J+1-1=J by omega,mul_pow,P,one_mul] at E
  rw [Fin.sum_univ_eq_sum_range (fun r:ℕ=>(z*b)^r*a^(J-r)) (J+1)]
  apply (eq_div_iff D).mpr
  linear_combination -E

theorem gap_geom_exact(J:ℕ)(z:ℂ)(Z:z≠0)(P:z^(J+1)=1)(a b:ℝ)
    (D:(a:ℂ)-z*(b:ℂ)≠0)(E:(a:ℂ)-z⁻¹*(b:ℂ)≠0):
    gapGeom J z a b=((a:ℂ)^(J+1)-(b:ℂ)^(J+1))*
      (1/((a:ℂ)-z*(b:ℂ))+z⁻¹/((a:ℂ)-z⁻¹*(b:ℂ))):=by
  have Pinv:(z⁻¹)^(J+1)=1:=by rw [inv_pow,P,inv_one]
  unfold gapGeom
  have H:(∑r:Fin (J+1),modeF z r*(b:ℂ)^(r:ℕ)*(a:ℂ)^(J-(r:ℕ)))=
      (∑r:Fin (J+1),(z*(b:ℂ))^(r:ℕ)*(a:ℂ)^(J-(r:ℕ)))+
       z⁻¹*(∑r:Fin (J+1),(z⁻¹*(b:ℂ))^(r:ℕ)*(a:ℂ)^(J-(r:ℕ))):=by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro r _
    rw [phase_pow Z,mul_pow,mul_pow]
    ring
  rw [H,geom_mixed J z _ _ P D,geom_mixed J z⁻¹ _ _ Pinv E]
  ring

def pairedDen(u a b:ℝ):ℝ:=u^2*(a-b)^2+(a+b)^2/4

theorem rapidity_gap_geom(J:ℕ)(u:ℝ)(U:u≠0)(P:zRap u^(J+1)=1)(a b:ℝ)(AB:a≠b):
    gapGeom J (zRap u) a b=
      ((a:ℂ)^(J+1)-(b:ℂ)^(J+1))*(2*(u:ℂ)*((u:ℂ)-I/2)*((a:ℂ)-(b:ℂ)))/(pairedDen u a b:ℂ):=by
  have D:(u:ℂ)-I/2≠0:=by intro E;have T:=congrArg im E;norm_num at T
  have C:(u:ℂ)+I/2≠0:=by intro E;have T:=congrArg im E;norm_num at T
  have Z:zRap u≠0:=div_ne_zero C D
  have M:(u:ℂ)*((a:ℂ)-(b:ℂ))-I*((a:ℂ)+(b:ℂ))/2≠0:=by
    intro H
    have T:=congrArg re H
    simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] at T
    rcases T with T|T
    · exact U T
    · exact (sub_ne_zero.mpr AB) T
  have N:(u:ℂ)*((a:ℂ)-(b:ℂ))+I*((a:ℂ)+(b:ℂ))/2≠0:=by
    intro H
    have T:=congrArg re H
    simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] at T
    rcases T with T|T
    · exact U T
    · exact (sub_ne_zero.mpr AB) T
  have E:(a:ℂ)-zRap u*(b:ℂ)=((u:ℂ)*((a:ℂ)-(b:ℂ))-I*((a:ℂ)+(b:ℂ))/2)/((u:ℂ)-I/2):=by
    apply (eq_div_iff D).mpr
    calc _=(a:ℂ)*((u:ℂ)-I/2)-(b:ℂ)*(((u:ℂ)+I/2)/((u:ℂ)-I/2)*((u:ℂ)-I/2)):=by unfold zRap;ring
         _=_:=by rw [div_mul_cancel₀ _ D];ring
  have F:(a:ℂ)-(zRap u)⁻¹*(b:ℂ)=((u:ℂ)*((a:ℂ)-(b:ℂ))+I*((a:ℂ)+(b:ℂ))/2)/((u:ℂ)+I/2):=by
    unfold zRap
    rw [inv_div]
    apply (eq_div_iff C).mpr
    calc _=(a:ℂ)*((u:ℂ)+I/2)-(b:ℂ)*(((u:ℂ)-I/2)/((u:ℂ)+I/2)*((u:ℂ)+I/2)):=by ring
         _=_:=by rw [div_mul_cancel₀ _ C];ring
  rw [gap_geom_exact J _ Z P a b (by rw [E];exact div_ne_zero M D) (by rw [F];exact div_ne_zero N C),E,F]
  have L:0<pairedDen u a b:=by
    unfold pairedDen
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero U) (sq_pos_of_ne_zero (sub_ne_zero.mpr AB))) (by positivity)
  have R:(pairedDen u a b:ℂ)≠0:=ofReal_ne_zero.mpr L.ne'
  have K:((u:ℂ)*((a:ℂ)-(b:ℂ))-I*((a:ℂ)+(b:ℂ))/2)*
      ((u:ℂ)*((a:ℂ)-(b:ℂ))+I*((a:ℂ)+(b:ℂ))/2)=(pairedDen u a b:ℂ):=by
    unfold pairedDen
    push_cast
    rw [show ((u:ℂ)*((a:ℂ)-(b:ℂ))-I*((a:ℂ)+(b:ℂ))/2)*((u:ℂ)*((a:ℂ)-(b:ℂ))+I*((a:ℂ)+(b:ℂ))/2)=
      (u:ℂ)^2*((a:ℂ)-(b:ℂ))^2-I^2*((a:ℂ)+(b:ℂ))^2/4 by ring,I_sq]
    ring
  have B:(1/(((u:ℂ)*((a:ℂ)-(b:ℂ))-I*((a:ℂ)+(b:ℂ))/2)/((u:ℂ)-I/2))+
      (zRap u)⁻¹/(((u:ℂ)*((a:ℂ)-(b:ℂ))+I*((a:ℂ)+(b:ℂ))/2)/((u:ℂ)+I/2)))=
      2*(u:ℂ)*((u:ℂ)-I/2)*((a:ℂ)-(b:ℂ))/(pairedDen u a b:ℂ):=by
    rw [←K]
    unfold zRap
    rw [one_div,inv_div,inv_div,div_div_eq_mul_div,div_mul_cancel₀ _ C,div_add_div _ _ M N]
    congr 1
    ring
  rw [B]
  ring

#print axioms gap_geom_exact
#print axioms rapidity_gap_geom
end AdS5CFT4.Perturbative.DefectTwoMagnon
