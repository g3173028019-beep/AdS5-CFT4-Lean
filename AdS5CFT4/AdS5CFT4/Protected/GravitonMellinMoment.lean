import AdS5CFT4.Protected.GravitonCrossShape
/-! # Positive real Mellin transform of the five independently integrable Einstein terms
D_{2121} is less symmetric than the equal-weight contact integral: the
six edge exponents are k,s,t,t,s−1,k. This is the origin of the massless
single-trace pole. The contracted second moments supply its spin. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real MeasureTheory Set Filter Contact Four Mellin Simplex
def weights (s t:ℝ) (hs:1<s) (ht:0<t) (h:s+t<2):Wt where
  a:=2-s-t
  b:=s
  c:=t
  d:=t
  e:=s-1
  f:=2-s-t
  ha:=by linarith
  hb:=by linarith
  hc:=ht
  hd:=ht
  he:=by linarith
  hf:=by linarith
def extWeight (s t:ℝ) (uv:Pair):=uv.1^(s-1)*uv.2^(t-1)
def gamma6 (s t:ℝ):=Gamma s^2*Gamma t^2*Gamma (2-s-t)^2
lemma true_raw {s t:ℝ} (hs:1<s) (ht:0<t) (h:s+t<2) {p:Shape} {uv:Pair}
    (U:0<uv.1) (V:0<uv.2) (hp:p∈cone):
    raw (weights s t hs ht h) p uv=extWeight s t uv*Pattern.base uv p:=by
  have hx:0<p.2.2:=hp.2.2;have hy:0<p.1:=hp.1;have hz:0<p.2.1:=hp.2.1
  have q:0<Mellin.Q uv.1 uv.2 p.2.2 p.1 p.2.1:=by unfold Mellin.Q;positivity
  unfold raw pref weights Wt.total Wt.l extWeight Pattern.base;dsimp only
  rw [show 2-s-t+t+(s-1)-1=0 by ring,show s+t+(2-s-t)-1=1 by ring,show t+(s-1)+(2-s-t)-1=0 by ring,
    show t+(s-1+(2-s-t+s+t+(2-s-t)))=3 by ring,rpow_sub_one U.ne']
  norm_num [Real.rpow_neg_eq_inv_rpow];ring
lemma weights_total {s t:ℝ} (hs:1<s) (ht:0<t) (h:s+t<2):(weights s t hs ht h).total=3:=by unfold weights Wt.total Wt.l;dsimp;ring
lemma Gphysical {s t:ℝ} (hs:1<s) (ht:0<t) (h:s+t<2):G (weights s t hs ht h)=gamma6 s t/(2*(s-1)):=by
  unfold G gamma6;rw [weights_total];simp only [weights]
  have H:=Gamma_add_one (show s-1≠0 by linarith);rw [sub_add_cancel] at H
  norm_num [Real.Gamma_nat_eq_factorial]
  rw [H];field_simp [show s-1≠0 by linarith] <;> ring
namespace Pattern
def joint (g:Pattern) (s t:ℝ) (p:Shape) (uv:Pair):=
  extWeight s t uv*((g.left.frac p uv*g.right.frac p uv)*base uv p)
def coeff (g:Pattern) (w:Wt):=Edge.index w g.left*Edge.index w g.right
lemma joint_mass (g:Pattern) {s t:ℝ} (hs:1<s) (ht:0<t) (h:s+t<2):
    (∫ T,Function.uncurry (g.joint s t) T ∂(triples.prod pairs))=
      g.coeff (weights s t hs ht h)/12*(gamma6 s t/(2*(s-1))):=by
  let w:=weights s t hs ht h
  have C:∀ᵐ T:Shape×Pair ∂(triples.prod pairs),T.1∈cone:=Measure.quasiMeasurePreserving_fst.ae cone_ae
  have R:∀ᵐ T:Shape×Pair ∂(triples.prod pairs),0<T.2.1∧0<T.2.2:=Measure.quasiMeasurePreserving_snd.ae uv_positive
  have E:Function.uncurry (g.joint s t)=ᵐ[triples.prod pairs] (fun T:Shape×Pair=>(g.left.frac T.1 T.2*g.right.frac T.1 T.2)*raw w T.1 T.2):=by
    filter_upwards [C,R] with T hc hr;rw [true_raw hs ht h hr.1 hr.2 hc];unfold Function.uncurry joint;ring
  rw [integral_congr_ae E,Edge.two_edges w g.left g.right g.distinct,weights_total,Gphysical];unfold coeff w;ring
lemma index_pos (w:Wt) (i:Edge):0 < Edge.index w i:=by cases i <;> first|exact w.ha|exact w.hb|exact w.hc|exact w.hd|exact w.he|exact w.hf
lemma joint_L1 (g:Pattern) {s t:ℝ} (hs:1<s) (ht:0<t) (h:s+t<2):
    Integrable (Function.uncurry (g.joint s t)) (triples.prod pairs):=by
  apply Integrable.of_integral_ne_zero;rw [joint_mass g hs ht h]
  have A:=index_pos (weights s t hs ht h) g.left;have B:=index_pos (weights s t hs ht h) g.right
  have C:=Gamma_pos_of_pos (show 0<s by linarith);have F:=Gamma_pos_of_pos ht;have K:=Gamma_pos_of_pos (show 0<2-s-t by linarith)
  have S:0<s-1:=sub_pos.mpr hs
  unfold coeff gamma6;exact (mul_pos (div_pos (mul_pos A B) (by norm_num)) (div_pos (mul_pos (mul_pos (sq_pos_of_pos C) (sq_pos_of_pos F)) (sq_pos_of_pos K)) (mul_pos (by norm_num) S))).ne'
lemma opened_cross (g:Pattern) (s t:ℝ) (uv:Pair):
    (∫ p,g.joint s t p uv ∂triples)=extWeight s t uv*g.cross uv:=by unfold joint cross;rw [integral_const_mul]
lemma transform_L1 (g:Pattern) {s t:ℝ} (hs:1<s) (ht:0<t) (h:s+t<2):
    Integrable (fun uv=>extWeight s t uv*g.cross uv) pairs:=by
  have R:= (joint_L1 g hs ht h).integral_prod_right
  change Integrable (fun uv=>∫ p,g.joint s t p uv ∂triples) pairs at R
  simpa only [opened_cross] using R
theorem moment_of_external_legs (g:Pattern) {s t:ℝ} (hs:1<s) (ht:0<t) (h:s+t<2):
    (∫ uv,extWeight s t uv*g.cross uv ∂pairs)=g.coeff (weights s t hs ht h)/12*(gamma6 s t/(2*(s-1))):=by
  rw [←joint_mass g hs ht h,integral_prod _ (joint_L1 g hs ht h)]
  change _=∫ p,∫ uv,g.joint s t p uv ∂pairs ∂triples
  rw [integral_integral_swap (joint_L1 g hs ht h)]
  simp_rw [opened_cross]
end Pattern
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.Pattern.moment_of_external_legs
