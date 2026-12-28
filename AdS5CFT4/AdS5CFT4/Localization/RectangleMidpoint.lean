import AdS5CFT4.Localization.InstantonRectangleResidue
/-! Arbitrary mixed rectangular color residue: the physical strip
separating upper and lower poles admits a real midpoint chart.
This begins the collision-safe mathematical readout of the supplied
rectangular-orbit formula, without claiming the original regulator
calculation for general mixed diagram. -/
noncomputable section
open Real Complex
namespace AdS5CFT4.Localization.RectangleMidpoint
open InstantonRectangle
def width(p q:ℝ):ℝ:=(p+q)/2
def strength(p q:ℝ):ℝ:=p*q
def chart(p q x:ℝ):ℂ:=(x:ℂ)-I*((p+q-2:ℝ):ℂ)/2
def lorentz(A x:ℝ):ℝ:=1/(x^2+A^2)
def realEdge(A B x:ℝ):ℝ:=1-B*lorentz A x
theorem width_pos {p q:ℝ}(P:0<p)(Q:0<q):0<width p q:=by unfold width;positivity
theorem strength_le(p q:ℝ):strength p q≤(width p q)^2:=by
  unfold strength width
  nlinarith [sq_nonneg (p-q)]
theorem realEdge_range {A B:ℝ}(Z:0<A)(B0:0≤B)(B1:B≤A^2)(x:ℝ):
    0≤realEdge A B x ∧ realEdge A B x≤1:=by
  unfold realEdge lorentz
  have D:0<x^2+A^2:=by positivity
  rw [mul_one_div]
  constructor
  · exact sub_nonneg.mpr ((div_le_one D).mpr (B1.trans (by linarith [sq_nonneg x])))
  · exact sub_le_self _ (div_nonneg B0 D.le)
theorem midpoint_denom(p q x:ℝ):
    (chart p q x-I)*(chart p q x+I*((p:ℂ)+q-1))=
      ((x^2+(width p q)^2:ℝ):ℂ):=by
  unfold chart width
  push_cast
  ring_nf
  norm_num [I_sq]
theorem chart_edge {p q:ℝ}(P:0<p)(Q:0<q)(x:ℝ):
    edge p q (chart p q x)=(realEdge (width p q) (strength p q) x:ℝ):=by
  have A:=width_pos P Q
  have D:((x^2+(width p q)^2:ℝ):ℂ)≠0:=by exact_mod_cast (show x^2+(width p q)^2≠0 by positivity)
  have J:(chart p q x+I*((p:ℂ)-1))*(chart p q x+I*((q:ℂ)-1))=
      ((x^2+(width p q)^2-p*q:ℝ):ℂ):=by
    unfold chart width
    push_cast
    ring_nf
    norm_num [I_sq]
  unfold edge
  rw [midpoint_denom,J]
  unfold realEdge strength lorentz
  have K:(x^2+(width p q)^2:ℝ)≠0:=by positivity
  have E:(x^2+(width p q)^2-p*q)/(x^2+(width p q)^2)=1-p*q*(1/(x^2+(width p q)^2)):=by
    field_simp [K]
  exact_mod_cast E
theorem chart_simple {p q:ℝ}(P:0<p)(Q:0<q)(x:ℝ):
    (I*simple p q (chart p q x)).re=width p q*(lorentz (width p q) x)^2:=by
  have A:=width_pos P Q
  have D:0<x^2+(width p q)^2:=by positivity
  have H:chart p q x+I*((p:ℂ)+q-1)=(x:ℂ)+I*(width p q:ℂ):=by unfold chart width;push_cast;ring
  have F:chart p q x-I=(x:ℂ)-I*(width p q:ℂ):=by unfold chart width;push_cast;ring
  unfold simple
  rw [H,F]
  have E:((x:ℂ)-I*(width p q:ℂ))*(((x:ℂ)+I*(width p q:ℂ))^2)=
      ((x^2+(width p q)^2:ℝ):ℂ)*((x:ℂ)+I*(width p q:ℂ)):=by push_cast;ring_nf;norm_num [I_sq]
  rw [E]
  have V:((x:ℂ)+I*(width p q:ℂ))≠0:=by
    intro V;have J:=congrArg Complex.im V;simp [mul_im] at J;exact A.ne' J
  have W:((x^2+(width p q)^2:ℝ):ℂ)≠0:=by exact_mod_cast D.ne'
  rw [show I*(1/(((x^2+(width p q)^2:ℝ):ℂ)*((x:ℂ)+I*(width p q:ℂ))))=
      (I*((x:ℂ)-I*(width p q:ℂ)))/(((x^2+(width p q)^2:ℝ):ℂ)^2) by
    field_simp [W,V]
    push_cast
    ring_nf
    norm_num [I_sq]]
  simp [Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,lorentz,pow_succ]
  field_simp [D.ne'] <;>ring
#print axioms chart_edge
#print axioms chart_simple
end AdS5CFT4.Localization.RectangleMidpoint
