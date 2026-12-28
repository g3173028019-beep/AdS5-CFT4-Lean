import AdS5CFT4.Gauge.RNChaosKruskal
/-! Genuine Lorentzian time/null coordinate derivatives in the charged
chart. The physical canonical electric potential is transformed as a
two-form independently. Its Kruskal UV-slot remains finite at the
outer positive-temperature horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNChaos
open Real
def kruskalU(e ξ:ℝ):ℝ:= -exp (-kap e*ξ)
def kruskalV(e ξ:ℝ):ℝ:=exp (kap e*ξ)
theorem Ujet(e ξ:ℝ):HasDerivAt (kruskalU e) (-kap e*kruskalU e ξ) ξ:=by
  unfold kruskalU
  apply (((hasDerivAt_id' ξ).const_mul (-kap e)).exp.neg).congr_deriv
  ring
theorem Vjet(e ξ:ℝ):HasDerivAt (kruskalV e) (kap e*kruskalV e ξ) ξ:=by
  unfold kruskalV
  apply (((hasDerivAt_id' ξ).const_mul (kap e)).exp).congr_deriv
  ring
theorem true_UV_product {e u:ℝ}(ep:e<2)(up:1<u)(t:ℝ):
    kruskalU e (t-tortoise e u)*kruskalV e (t+tortoise e u)=rho e u:=by
  rw [(true_chart ep up).1]
  unfold kruskalU kruskalV
  rw [neg_mul,←exp_add]
  congr 2;ring
theorem actual_U_path {e v du dt:ℝ}{u t:ℝ→ℝ}(ep:e<2)(up:1<u v)
    (R:HasDerivAt u du v)(T:HasDerivAt t dt v):
    HasDerivAt (fun x=>kruskalU e (t x-tortoise e (u x)))
      (-kap e*kruskalU e (t v-tortoise e (u v))*(dt-du/lapse e (u v))) v:=by
  apply ((Ujet e (t v-tortoise e (u v))).comp v (T.fun_sub ((tortoise_jet ep up).comp v R))).congr_deriv
  ring
theorem actual_V_path {e v du dt:ℝ}{u t:ℝ→ℝ}(ep:e<2)(up:1<u v)
    (R:HasDerivAt u du v)(T:HasDerivAt t dt v):
    HasDerivAt (fun x=>kruskalV e (t x+tortoise e (u x)))
      (kap e*kruskalV e (t v+tortoise e (u v))*(dt+du/lapse e (u v))) v:=by
  apply ((Vjet e (t v+tortoise e (u v))).comp v (T.fun_add ((tortoise_jet ep up).comp v R))).congr_deriv
  ring
theorem original_kruskal_metric {e v du dt:ℝ}{u t:ℝ→ℝ}(ep:e<2)(up:1<u v)
    (R:HasDerivAt u du v)(T:HasDerivAt t dt v):
    2*coef e (u v)*(deriv (fun x=>kruskalU e (t x-tortoise e (u x))) v)*
      (deriv (fun x=>kruskalV e (t x+tortoise e (u x))) v)=
       -(lapse e (u v))*dt^2+du^2/lapse e (u v):=by
  rw [(actual_U_path ep up R T).deriv,(actual_V_path ep up R T).deriv]
  calc
    _= -(2*(kap e)^2*(kruskalU e (t v-tortoise e (u v))*kruskalV e (t v+tortoise e (u v)))*coef e (u v))*
        (dt-du/lapse e (u v))*(dt+du/lapse e (u v)):=by ring
    _=_:=by rw [true_UV_product ep up,(true_chart ep up).2];field_simp [(exterior_lapse ep up).ne'];ring
def electricPotential(Q u:ℝ):ℝ:=Q*(1-1/u^2)
def electricD(Q u:ℝ):ℝ:=2*Q/u^3
theorem electric_jet(Q:ℝ){u:ℝ}(up:0<u):HasDerivAt (electricPotential Q) (electricD Q u) u:=by
  unfold electricPotential electricD
  apply (((hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_const u (1:ℝ)).div (hasDerivAt_pow 2 u) (pow_ne_zero _ up.ne'))).const_mul Q).congr_deriv
  field_simp [up.ne'];ring
theorem electric_form_pullback {e u:ℝ}(ep:e<2)(up:1<u)(Q t v w V W:ℝ):
    electricD Q u*coef e u*
      ((-kap e*kruskalU e (t-tortoise e u)*(v-w/lapse e u))*
       (kap e*kruskalV e (t+tortoise e u)*(V+W/lapse e u))-
       (-kap e*kruskalU e (t-tortoise e u)*(V-W/lapse e u))*
       (kap e*kruskalV e (t+tortoise e u)*(v+w/lapse e u)))=
         electricD Q u*(w*V-v*W):=by
  calc
    _=electricD Q u*(2*(kap e)^2*(kruskalU e (t-tortoise e u)*kruskalV e (t+tortoise e u))*coef e u)*
        (w*V-v*W)/lapse e u:=by ring
    _=_:=by rw [true_UV_product ep up,(true_chart ep up).2];field_simp [(exterior_lapse ep up).ne']
theorem affine_boost_V(e ξ τ:ℝ):kruskalV e (ξ+τ)=exp (kap e*τ)*kruskalV e ξ:=by
  unfold kruskalV;rw [mul_add,exp_add];ring
#print axioms original_kruskal_metric
#print axioms electric_form_pullback
#print axioms affine_boost_V
end AdS5CFT4.Gauge.RNChaos
