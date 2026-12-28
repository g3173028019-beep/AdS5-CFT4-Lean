import AdS5CFT4.Protected.GravitonSimplexUV
/-! # Exact five-variable physical Mellin moment for six independent edge weights
The final three ordinary beta integrals cancel every intermediate Gamma
normalization. Positive convergence is proved on the whole cone. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.Simplex
open Real Set Filter MeasureTheory Contact Four Mellin
def cx (w:Wt):=beta w.f (w.a+w.b+w.d)
def cz (w:Wt):=beta (w.b+w.d) w.a
def cy (w:Wt):=beta w.d w.b
private def remZ (w:Wt) (y z:ℝ):=cx w*y^(w.a+w.d-1)*(z^(w.b+w.d-1)*(y+(1+y)*z)^(-(w.a+w.b+w.d)))
private def remY (w:Wt) (y:ℝ):=cx w*cz w*(y^(w.d-1)*(1+y)^(-(w.b+w.d)))
lemma xp (w:Wt):0<cx w:=beta_pos w.hf (by positivity [w.ha,w.hb,w.hd])
lemma zp (w:Wt):0<cz w:=beta_pos (add_pos w.hb w.hd) w.ha
lemma yp (w:Wt):0<cy w:=beta_pos w.hd w.hb
private lemma integX (w:Wt) {y z:ℝ} (hy:0<y) (hz:0<z):
    (∫ x,residual w x y z ∂rayMeasure)=remZ w y z:=by
  have e (x:ℝ):residual w x y z=(y^(w.a+w.d-1)*z^(w.b+w.d+w.f-1))*
    (x^(w.f-1)*((y+(1+y)*z)+z*x)^(-(w.f+(w.a+w.b+w.d)))):=by
    unfold residual Mellin.P Wt.l;rw [show x*z+y*z+y+z=y+(1+y)*z+z*x by ring,show w.a+w.b+w.d+w.f=w.f+(w.a+w.b+w.d) by ring];ring
  simp_rw [e];rw [integral_const_mul,affine_beta (by positivity) hz w.hf (by positivity [w.ha,w.hb,w.hd])]
  have Z:z^(w.b+w.d+w.f-1)*z^(-w.f)=z^(w.b+w.d-1):=by rw [←rpow_add hz];congr 1;ring
  unfold remZ cx;rw [←Z];ring
private lemma integZ (w:Wt) {y:ℝ} (hy:0<y):(∫ z,remZ w y z ∂rayMeasure)=remY w y:=by
  unfold remZ;rw [integral_const_mul,show w.a+w.b+w.d=(w.b+w.d)+w.a by ring,
    affine_beta hy (by positivity) (add_pos w.hb w.hd) w.ha]
  have Y:y^(w.a+w.d-1)*y^(-w.a)=y^(w.d-1):=by rw [←rpow_add hy];congr 1;ring
  unfold remY cz;rw [←Y];ring
private lemma integY (w:Wt):(∫ y,remY w y ∂rayMeasure)=cx w*cz w*cy w:=by
  unfold remY cy;rw [integral_const_mul];congr 1
  simpa only [ray,add_comm w.b w.d] using beta_ray w.hd w.hb
private lemma evalZX (w:Wt) {y:ℝ} (hy:0<y):
    (∫ p:Pair,residual w p.2 y p.1 ∂pairs)=remY w y:=by
  apply pair_eval (F:=fun z x=>residual w x y z) (G:=remZ w y)
  · unfold Function.uncurry residual Mellin.P;fun_prop
  · intro z hz x hx;unfold residual Mellin.P;positivity
  · intro z hz;exact integX w hy hz
  · intro z hz;unfold remZ;positivity [xp w]
  · exact integZ w hy
  · unfold remY;positivity [xp w,zp w]
theorem triple (w:Wt):
    (∫ p:Shape,residual w p.2.2 p.1 p.2.1 ∂triples)=cx w*cz w*cy w:=by
  let F:=fun (y:ℝ) (p:Pair)=>residual w p.2 y p.1
  have hp:=uv_positive
  have hr:∀ᵐ y:ℝ ∂rayMeasure,0<y:=ae_restrict_mem measurableSet_Ioi
  have ee:(fun y=>∫ p,F y p ∂pairs)=ᵐ[rayMeasure] remY w:=hr.mono (fun y hy=>evalZX w hy)
  have H:Integrable (Function.uncurry F) triples:=by
    apply positive_fubini
    · unfold Function.uncurry F residual Mellin.P;fun_prop
    · filter_upwards [hr] with y hy;filter_upwards [hp] with p he;rcases he with ⟨hz,hx⟩;unfold F residual Mellin.P;positivity
    · filter_upwards [hr,ee] with y hy h;rw [h];unfold remY;positivity [xp w,zp w]
    · rw [integral_congr_ae ee,integY];positivity [xp w,zp w,yp w]
  change (∫ T,Function.uncurry F T ∂triples)=_;rw [integral_prod _ H];exact (integral_congr_ae ee).trans (integY w)
def G (w:Wt):=Gamma w.a*Gamma w.b*Gamma w.c*Gamma w.d*Gamma w.e*Gamma w.f/Gamma w.total
lemma beta_chain (w:Wt):cUV w*(cx w*cz w*cy w)=G w:=by
  have A:0<Gamma (w.e+w.l):=Gamma_pos_of_pos (add_pos w.he (lp w))
  have B:0<Gamma w.l:=Gamma_pos_of_pos (lp w)
  have C:0<Gamma (w.a+w.b+w.d):=Gamma_pos_of_pos (by positivity [w.ha,w.hb,w.hd])
  have D:0<Gamma (w.b+w.d):=Gamma_pos_of_pos (add_pos w.hb w.hd)
  have E:0<Gamma w.total:=Gamma_pos_of_pos (tp w)
  unfold cUV cx cz cy beta G
  rw [show w.f+(w.a+w.b+w.d)=w.l by unfold Wt.l;ring,show w.b+w.d+w.a=w.a+w.b+w.d by ring,add_comm w.d w.b,show w.c+(w.e+w.l)=w.total by rfl]
  field_simp [A.ne',B.ne',C.ne',D.ne',E.ne'] <;> ring
lemma Gpos (w:Wt):0 < G w:=by rw [←beta_chain];positivity [cUVpos w,xp w,zp w,yp w]
lemma jointL1 (w:Wt):Integrable (Function.uncurry (raw w)) (triples.prod pairs):=by
  have eq:(fun p:Shape=>∫ uv,raw w p uv ∂pairs)=ᵐ[triples] (fun p=>cUV w*residual w p.2.2 p.1 p.2.1):=
    cone_ae.mono (fun p h=>pair w h.2.2 h.1 h.2.1)
  apply positive_fubini
  · unfold Function.uncurry raw pref Mellin.Q;fun_prop
  · filter_upwards [cone_ae] with p h;have hy:0<p.1:=h.1;have hz:0<p.2.1:=h.2.1;have hx:0<p.2.2:=h.2.2;filter_upwards [uv_positive] with uv huv;rcases huv with ⟨hu,hv⟩;unfold raw pref Mellin.Q;positivity
  · filter_upwards [cone_ae,eq] with p h H;have hy:0<p.1:=h.1;have hz:0<p.2.1:=h.2.1;have hx:0<p.2.2:=h.2.2;rw [H];unfold residual Mellin.P;positivity [cUVpos w]
  · rw [integral_congr_ae eq,integral_const_mul,triple,beta_chain];exact Gpos w
theorem simplex_moment (w:Wt):(∫ T,Function.uncurry (raw w) T ∂(triples.prod pairs))=G w:=by
  rw [integral_prod _ (jointL1 w)]
  rw [←beta_chain,←triple,←integral_const_mul]
  exact integral_congr_ae (cone_ae.mono (fun p h=>pair w h.2.2 h.1 h.2.1))
end AdS5CFT4.Protected.Witten.Graviton.Simplex
#print axioms AdS5CFT4.Protected.Witten.Graviton.Simplex.simplex_moment
