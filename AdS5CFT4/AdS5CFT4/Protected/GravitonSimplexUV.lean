import AdS5CFT4.Protected.MarkedMellinMoment
/-! # General six-edge conformal measure on the genuine projective simplex
To resolve products of two *different* distance insertions one must keep
all six Schwinger fractions independent. The five physical positive
coordinates have affine denominators, so their five beta integrals determine
the true joint moments, rather than assuming a Mack polynomial. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.Simplex
open Real Set Filter MeasureTheory Contact Four Mellin
/-- Weights of ab,ac,ae,bc,be,ce, in this order. -/
structure Wt where
  a:ℝ
  b:ℝ
  c:ℝ
  d:ℝ
  e:ℝ
  f:ℝ
  ha:0<a
  hb:0<b
  hc:0<c
  hd:0<d
  he:0<e
  hf:0<f
def Wt.l (w:Wt):=w.a+w.b+w.d+w.f
def Wt.total (w:Wt):=w.c+(w.e+w.l)
lemma lp (w:Wt):0<w.l:=by unfold Wt.l;positivity [w.ha,w.hb,w.hd,w.hf]
lemma tp (w:Wt):0<w.total:=by unfold Wt.total;positivity [w.hc,w.he,lp w]
def pref (w:Wt) (x y z:ℝ):=y^(w.a+w.d+w.e-1)*z^(w.b+w.d+w.f-1)*x^(w.c+w.e+w.f-1)
def raw (w:Wt) (p:Shape) (uv:Pair):=pref w p.2.2 p.1 p.2.1*uv.1^(w.e-1)*uv.2^(w.c-1)*
  (Mellin.Q uv.1 uv.2 p.2.2 p.1 p.2.1)^(-w.total)
def cUV (w:Wt):=beta w.c (w.e+w.l)*beta w.e w.l
def residual (w:Wt) (x y z:ℝ):=y^(w.a+w.d-1)*z^(w.b+w.d+w.f-1)*x^(w.f-1)*(Mellin.P x y z)^(-w.l)
private def mid (w:Wt) (x y z U:ℝ):=pref w x y z*x^(-w.c)*beta w.c (w.e+w.l)*
  (U^(w.e-1)*(Mellin.P x y z+x*y*U)^(-(w.e+w.l)))
private lemma integV (w:Wt) {x y z u:ℝ} (hx:0<x) (hy:0<y) (hz:0<z) (hu:0<u):
    (∫ v,raw w (y,(z,x)) (u,v) ∂rayMeasure)=mid w x y z u:=by
  have e (v:ℝ):raw w (y,(z,x)) (u,v)=(pref w x y z*u^(w.e-1))*
    (v^(w.c-1)*((Mellin.P x y z+x*y*u)+x*v)^(-(w.c+(w.e+w.l)))):=by
    unfold raw Wt.total Mellin.Q Mellin.P;dsimp;rw [show u*x*y+v*x+x*z+y*z+y+z=x*z+y*z+y+z+x*y*u+x*v by ring];ring
  simp_rw [e];rw [integral_const_mul,affine_beta (by unfold Mellin.P;positivity) hx w.hc (add_pos w.he (lp w))];unfold mid;ring
private lemma integU (w:Wt) {x y z:ℝ} (hx:0<x) (hy:0<y) (hz:0<z):
    (∫ u,mid w x y z u ∂rayMeasure)=cUV w*residual w x y z:=by
  unfold mid;rw [integral_const_mul,affine_beta (by unfold Mellin.P;positivity) (mul_pos hx hy) w.he (lp w),mul_rpow hx.le hy.le]
  have X:x^(w.c+w.e+w.f-1)*x^(-w.c)*x^(-w.e)=x^(w.f-1):=by rw [←rpow_add hx,←rpow_add hx];congr 1;ring
  have Y:y^(w.a+w.d+w.e-1)*y^(-w.e)=y^(w.a+w.d-1):=by rw [←rpow_add hy];congr 1;ring
  unfold cUV residual pref;rw [←X,←Y];ring
lemma cUVpos (w:Wt):0<cUV w:=mul_pos (beta_pos w.hc (add_pos w.he (lp w))) (beta_pos w.he (lp w))
theorem pair (w:Wt) {x y z:ℝ} (hx:0<x) (hy:0<y) (hz:0<z):
    (∫ uv,raw w (y,(z,x)) uv ∂pairs)=cUV w*residual w x y z:=by
  apply pair_eval (F:=fun u v=>raw w (y,(z,x)) (u,v)) (G:=mid w x y z)
  · unfold Function.uncurry raw pref Mellin.Q;fun_prop
  · intro u hu v hv;unfold raw pref Mellin.Q;dsimp;positivity
  · intro u hu;exact integV w hx hy hz hu
  · intro u hu;unfold mid pref Mellin.P;positivity [beta_pos w.hc (add_pos w.he (lp w))]
  · exact integU w hx hy hz
  · unfold residual Mellin.P;positivity [cUVpos w]
end AdS5CFT4.Protected.Witten.Graviton.Simplex
#print axioms AdS5CFT4.Protected.Witten.Graviton.Simplex.pair
