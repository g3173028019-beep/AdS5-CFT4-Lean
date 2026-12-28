import AdS5CFT4.Protected.BFExchangePolarFubini
import AdS5CFT4.Protected.BFExchangeEquation
import AdS5CFT4.Protected.BFExchangeMellinPole

/-! # The projected Newton solution is an actual two-Witten-vertex BF scalar exchange
Disintegrate the four boundary coordinates and the auxiliary radial plane.
The angular integral defines a symmetric positive Euclidean bulk Green
kernel. Its convolution uses the *AdS₅ invariant volume z'⁻⁵*, precisely two
dimension-two bare legs and no contact ansatz. At a coincident diagonal
only the integral's a.e. representative is used. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open Real MeasureTheory Set Filter Contact Four
def gap (z r:ℝ) (u v:E4) (θ:ℝ):=r^2+z^2-2*r*z*cos θ+dist v u^2
def green (z:ℝ) (u:E4) (r:ℝ) (v:E4):=
  (z*r)^2/(4*π^3)*(∫ θ,((gap z r u v θ)^2)⁻¹ ∂angles)

theorem green_symmetric (z r:ℝ) (u v:E4) : green z u r v=green r v z u := by
  have eq (θ:ℝ):gap z r u v θ=gap r z v u θ:=by unfold gap;rw [dist_comm v u];ring
  unfold green;simp_rw [eq];rw [mul_comm z r]

def newtonDensity (z:ℝ) (u a b:E4) (Y:E6) :=newton (dist Y (lift6 z u))*
  (1/(dist Y (lift6 0 a)^4*dist Y (lift6 0 b)^4))
def sourcePair (a b:E4) (P:Point 4) := P.1^(-(5:ℝ))*Kraw 2 P.1 P.2 a*Kraw 2 P.1 P.2 b

lemma as_star (z:ℝ) (u a b:E4) (Y:E6) : newtonDensity z u a b Y=(4*π^3)⁻¹*triple (lift6 z u) (lift6 0 a) (lift6 0 b) Y := by
  unfold newtonDensity newton triple;simp only [one_div,mul_inv_rev];ring

private lemma fiber {z r:ℝ} (hz:0<z) (hr:0<r) (u v a b:E4) (θ:ℝ) :
    z^2*pj (newtonDensity z u a b) v (r,θ)=
      (sourcePair a b (r,v)*((z*r)^2/(4*π^3)))*((gap z r u v θ)^2)⁻¹ := by
  let Y:=zip6 (r*cos θ,r*sin θ) v
  have E (t:ℝ) (w:E4) : dist Y (lift6 t w)^4=(r^2+t^2-2*r*t*cos θ+dist v w^2)^2 := by
    rw [show dist Y (lift6 t w)^4=(dist Y (lift6 t w)^2)^2 by ring,polar_lift]
  rw [pj,zipM_eval];change z^2*(r*newtonDensity z u a b Y)=_
  rw [newtonDensity,newton,E,E,E];unfold sourcePair Kraw;dsimp only
  rw [rpow_two,rpow_two,rpow_neg hr.le,rpow_ofNat];simp only [zero_pow (by decide:(2:ℕ)≠0),add_zero,mul_zero,zero_mul,sub_zero]
  change z^2*(r*((4*π^3*(gap z r u v θ)^2)⁻¹*(1/((r^2+dist v a^2)^2*(r^2+dist v b^2)^2))))=_
  simp only [one_div,div_eq_mul_inv,mul_inv_rev,mul_pow,inv_pow,add_comm (dist v a^2) (r^2),add_comm (dist v b^2) (r^2)]
  field_simp [hr.ne'] <;> ring

theorem bulk_green_convolution {z:ℝ} (hz:0<z) (u:E4) {a b:E4} (hab:a≠b) :
    (∫ P,green z u P.1 P.2*sourcePair a b P ∂halfSpace 4)=liftedExchange z u a b := by
  let f:=newtonDensity z u a b
  have H1 (x:E4):lift6 z u≠lift6 0 x:=by intro H;have d:=lift_dist z 0 u x;rw [H,dist_self] at d;nlinarith [sq_nonneg (dist u x)]
  have H2:lift6 0 a≠lift6 0 b:=by intro H;have d:=lift_dist 0 0 a b;rw [H,dist_self] at d;nlinarith [sq_pos_of_pos (dist_pos.mpr hab)]
  have H:Integrable f:=((star_integrable (H1 a) H2 (H1 b).symm).const_mul ((4*π^3)⁻¹)).congr (Eventually.of_forall (fun Y=>(as_star z u a b Y).symm))
  have pos:∀ᵐ Y:E6,0<f Y:=by
    filter_upwards [volume.ae_ne (lift6 z u),volume.ae_ne (lift6 0 a),volume.ae_ne (lift6 0 b)] with Y h1 h2 h3
    have d1:=dist_pos.mpr h1;have d2:=dist_pos.mpr h2;have d3:=dist_pos.mpr h3
    unfold f newtonDensity newton;positivity
  have O:=polar_order f (by unfold f newtonDensity newton;fun_prop) H (fun Y=>by unfold f newtonDensity newton;positivity) pos
  change _=z^2*(∫ Y,f Y);rw [O,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Derivative.positive_height] with P hr
  have R:=integral_congr_ae (μ:=angles) (Eventually.of_forall (fun θ=>fiber hz hr u P.2 a b θ))
  rw [integral_const_mul,integral_const_mul] at R
  unfold green;change _=z^2*∫ θ,pj (newtonDensity z u a b) P.2 (P.1,θ) ∂angles
  rw [R];ring

theorem two_vertex {a b c e:E4} (h:separated a b c e) :
    (∫ P:Point 4,sourcePair a c P*(∫ Q:Point 4,green P.1 P.2 Q.1 Q.2*sourcePair b e Q ∂halfSpace 4) ∂halfSpace 4)=
     exchangeDiagram a b c e := by
  unfold exchangeDiagram;apply integral_congr_ae
  filter_upwards [Derivative.positive_height] with P hp
  rw [bulk_green_convolution hp P.2 h.2.2.2.2.1];rfl
end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.two_vertex
