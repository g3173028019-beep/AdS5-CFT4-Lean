import AdS5CFT4.Protected.BFSixStarTriangle
import AdS5CFT4.Protected.DerivativeContactKernel

/-! # Fully evaluated Newton solution for the pair of BF exchange external legs
The auxiliary radial plane lifts the BF homogeneous exponent z² and produces
a six-dimensional Newton integral. Its sphere flux fixes 1/(4π³), rather
than choosing a constant to fit its Mellin pole. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open Real MeasureTheory Filter Contact Four
open scoped Topology
def lift6 (z:ℝ) (u:E4) : E6 := WithLp.toLp 2 ![z,0,u 0,u 1,u 2,u 3]

lemma lift_dist (z t:ℝ) (u v:E4) : dist (lift6 z u) (lift6 t v)^2=(z-t)^2+dist u v^2 := by
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
  simp [lift6,Fin.sum_univ_succ]
  <;> ring

def newton (r:ℝ) := (4*π^3*r^4)⁻¹
lemma newton_deriv {r:ℝ} (hr:0<r): HasDerivAt newton (-(π^3*r^5)⁻¹) r := by
  have hp:=(((hasDerivAt_pow 4 r).const_mul (4*π^3)).inv (by positivity))
  unfold newton;apply hp.congr_deriv;norm_num;field_simp [hr.ne',pi_ne_zero] <;> ring
theorem outward_flux {r:ℝ} (hr:0<r) : -(π^3*r^5)*deriv newton r=1 := by
  rw [(newton_deriv hr).deriv];field_simp [hr.ne',pi_ne_zero]

def liftedExchange (z:ℝ) (u a b:E4) := z^2*
  (∫ Y:E6,newton (dist Y (lift6 z u))*
    (1/(dist Y (lift6 0 a)^4*dist Y (lift6 0 b)^4)))

def solution (z:ℝ) (u a b:E4) := Kraw 1 z u a*Kraw 1 z u b/(4*dist a b^2)

theorem evaluate_lifted {z:ℝ} (hz:0<z) (u:E4) {a b:E4} (hab:a≠b) :
    liftedExchange z u a b=solution z u a b := by
  have H1 (x:E4):lift6 z u≠lift6 0 x:=by
    intro h;have e:=lift_dist z 0 u x;rw [h,dist_self] at e;nlinarith [sq_nonneg (dist u x)]
  have H2:lift6 0 a≠lift6 0 b:=by
    intro h;have e:=lift_dist 0 0 a b;rw [h,dist_self] at e;nlinarith [sq_pos_of_pos (dist_pos.mpr hab)]
  have F (Y:E6):newton (dist Y (lift6 z u))*(1/(dist Y (lift6 0 a)^4*dist Y (lift6 0 b)^4))=
      (4*π^3)⁻¹*triple (lift6 z u) (lift6 0 a) (lift6 0 b) Y := by
    unfold newton triple;simp only [one_div,mul_inv_rev];ring
  unfold liftedExchange;simp_rw [F];rw [integral_const_mul,star_triangle (H1 a) H2 (H1 b).symm,
    edges,lift_dist,lift_dist,lift_dist,solution,Kraw,Kraw,rpow_one,rpow_one,dist_comm b u]
  simp only [sub_zero,sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_add,zero_sub,even_two.neg_pow]
  have A:0<z^2+dist u a^2:=by positivity
  have B:0<z^2+dist u b^2:=by positivity
  field_simp [A.ne',B.ne',add_comm (dist u a^2) (z^2),add_comm (dist u b^2) (z^2),
    (dist_pos.mpr hab).ne',pi_ne_zero] <;> ring

/-- No external logarithmic source is fed into this internal exchange:
away from the two designated boundary insertions the ordinary z²
response has an explicitly finite limit. -/
theorem response_at_boundary (u:E4) {a b:E4} (hab:a≠b) (ha:u≠a) (hb:u≠b) :
    Tendsto (fun z=>liftedExchange z u a b/z^2) (𝓝[>] (0:ℝ))
      (𝓝 (1/(4*dist a b^2*dist u a^2*dist u b^2))) := by
  let f:=fun z:ℝ=>1/(4*dist a b^2*(dist u a^2+z^2)*(dist u b^2+z^2))
  have C:ContinuousAt f 0:=by unfold f;fun_prop (disch:=norm_num [(dist_pos.mpr hab).ne',(dist_pos.mpr ha).ne',(dist_pos.mpr hb).ne'])
  have E : (fun z=>liftedExchange z u a b/z^2) =ᶠ[𝓝[>] (0:ℝ)] f := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    change 0<z at hz;rw [evaluate_lifted hz u hab,solution,Kraw,Kraw,rpow_one,rpow_one]
    unfold f;field_simp [hz.ne',(dist_pos.mpr hab).ne',show dist u a^2+z^2≠0 by positivity,show dist u b^2+z^2≠0 by positivity] <;> ring
  simpa [f] using (C.tendsto.mono_left nhdsWithin_le_nhds).congr' E.symm

end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.evaluate_lifted
