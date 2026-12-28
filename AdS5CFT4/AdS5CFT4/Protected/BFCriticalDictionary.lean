import AdS5CFT4.Protected.BFSourceResponse
import AdS5CFT4.Protected.ScalarPoissonEquation
import AdS5CFT4.Protected.ContactMellinAmplitude

/-! # The Δ=2 stress-multiplet scalar leg at the critical AdS₅ mass
The same one scalar field supplies the literal nonhomogeneous critical KG
equation, true z² log(1/z) boundary source, and separated-point two-point
flux. The normalized scalar unit contact at four such legs is not the
full N=4 stress-multiplet correlator. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BF
open Real MeasureTheory
def normC := 1/(2*π^2)

theorem actual_BF (z:ℝ) {q:ℝ} (hq : 0≤q) :
    propagator z q=genK normC 2 z q := by
  have h : 0≤q+z^2:=by positivity
  rw [propagator,genK,rpow_two,rpow_neg h,rpow_two,add_comm q]
  unfold normC;rw [inv_pow];ring

def BFbox (z:ℝ) (x y:E4) := z^2*(deriv (deriv (fun t=>propagator t (dist x y^2))) z +
  ∑ i : Fin 4,deriv (deriv (fun t=>propagator z (dist (x+step i t) y^2))) 0)-
  3*z*deriv (fun t=>propagator t (dist x y^2)) z

theorem critical_KG {z:ℝ} (hz:0<z) (x y:E4) :
    BFbox z x y= -4*propagator z (dist x y^2) := by
  unfold BFbox;simp_rw [actual_BF _ (sq_nonneg _)]
  change kleinGordon_gen normC 2 z x y=_
  rw [bulk_equation_gen normC hz];ring

def criticalContact (g:ℝ) (x y w v:E4) (P:Contact.Point 4) :=
  g*P.1^(-(5:ℝ))*propagator P.1 (dist P.2 x^2)*propagator P.1 (dist P.2 y^2)*
    propagator P.1 (dist P.2 w^2)*propagator P.1 (dist P.2 v^2)

theorem four_legs (g:ℝ) (x y w v:E4) :
    (∫ P,criticalContact g x y w v P ∂(Contact.halfSpace 4))=g*normC^4*Contact.Four.D 2 x y w v := by
  have e (P:Contact.Point 4) (a:E4) : propagator P.1 (dist P.2 a^2)=normC*Contact.Kraw 2 P.1 P.2 a := by
    unfold propagator normC Contact.Kraw;rw [rpow_two,div_pow,add_comm (P.1^2),inv_pow];ring
  unfold Contact.Four.D;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with P
  unfold criticalContact Contact.Four.density;simp_rw [e];ring

end AdS5CFT4.Protected.Witten.BF
#print axioms AdS5CFT4.Protected.Witten.BF.critical_KG
#print axioms AdS5CFT4.Protected.Witten.BF.four_legs
