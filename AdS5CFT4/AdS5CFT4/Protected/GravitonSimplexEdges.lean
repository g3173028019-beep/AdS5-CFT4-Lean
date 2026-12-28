import AdS5CFT4.Protected.GravitonSimplexMoment
/-! # True second moments of any pair of Schwinger distance fractions
A coincident edge raises its own Gamma weight; distinct edges pick up the
product of their independent weights. These are consequences of the exact
five-variable integral, not of a Dirichlet-distribution assumption. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.Simplex
open Real Set Filter MeasureTheory Contact Four Mellin
inductive Edge | ab | ac | ae | bc | be | ce deriving DecidableEq
namespace Edge
def index (w:Wt):Edge→ℝ | .ab=>w.a | .ac=>w.b | .ae=>w.c | .bc=>w.d | .be=>w.e | .ce=>w.f
def bump (w:Wt):Edge→Wt
  | .ab=>{w with a:=w.a+1,ha:=by linarith [w.ha]}
  | .ac=>{w with b:=w.b+1,hb:=by linarith [w.hb]}
  | .ae=>{w with c:=w.c+1,hc:=by linarith [w.hc]}
  | .bc=>{w with d:=w.d+1,hd:=by linarith [w.hd]}
  | .be=>{w with e:=w.e+1,he:=by linarith [w.he]}
  | .ce=>{w with f:=w.f+1,hf:=by linarith [w.hf]}
def mono (U V x y z:ℝ):Edge→ℝ | .ab=>y | .ac=>z | .ae=>V*x | .bc=>y*z | .be=>U*x*y | .ce=>x*z
def frac (i:Edge) (a:Shape) (uv:Pair):=mono uv.1 uv.2 a.2.2 a.1 a.2.1 i/Mellin.Q uv.1 uv.2 a.2.2 a.1 a.2.1
lemma total_inc (w:Wt) (i:Edge):(bump w i).total=w.total+1:=by cases i <;> unfold bump Wt.total Wt.l <;> dsimp <;> ring
lemma index_inc {i j:Edge} (h:i≠j) (w:Wt):index (bump w i) j=index w j:=by cases i <;> cases j <;> first|rfl|contradiction
lemma Ginc (w:Wt) (i:Edge):G (bump w i)=index w i/w.total*G w:=by
  unfold G;rw [total_inc,Gamma_add_one (tp w).ne']
  cases i <;> simp only [bump,index] <;>
    rw [Gamma_add_one (by first|exact w.ha.ne'|exact w.hb.ne'|exact w.hc.ne'|exact w.hd.ne'|exact w.he.ne'|exact w.hf.ne')] <;> ring
private def numerator (w:Wt) (x y z U V:ℝ):=y^w.a*z^w.b*(V*x)^w.c*(y*z)^w.d*(U*x*y)^w.e*(x*z)^w.f
private lemma expandRaw (w:Wt) {a:Shape} {uv:Pair} (ha:a∈cone) (hu:0<uv.1) (hv:0<uv.2):
    raw w a uv=numerator w a.2.2 a.1 a.2.1 uv.1 uv.2*
      (Mellin.Q uv.1 uv.2 a.2.2 a.1 a.2.1)^(-w.total)/(a.1*a.2.1*a.2.2*uv.1*uv.2):=by
  have hy:0<a.1:=ha.1;have hz:0<a.2.1:=ha.2.1;have hx:0<a.2.2:=ha.2.2
  unfold raw pref numerator
  simp only [rpow_sub_one hx.ne',rpow_sub_one hy.ne',rpow_sub_one hz.ne',rpow_sub_one hu.ne',rpow_sub_one hv.ne',
    rpow_add hx,rpow_add hy,rpow_add hz,mul_rpow hx.le hz.le,mul_rpow hu.le hx.le,mul_rpow hv.le hx.le,mul_rpow hy.le hz.le,mul_rpow (mul_nonneg hu.le hx.le) hy.le]
  ring
private lemma num_inc (w:Wt) (i:Edge) {a:Shape} {uv:Pair} (ha:a∈cone) (hu:0<uv.1) (hv:0<uv.2):
    numerator (bump w i) a.2.2 a.1 a.2.1 uv.1 uv.2=mono uv.1 uv.2 a.2.2 a.1 a.2.1 i*numerator w a.2.2 a.1 a.2.1 uv.1 uv.2:=by
  have hy:0<a.1:=ha.1;have hz:0<a.2.1:=ha.2.1;have hx:0<a.2.2:=ha.2.2
  cases i <;> simp only [bump,mono,numerator] <;> rw [rpow_add_one (by positivity)] <;> ring
lemma raw_inc (w:Wt) (i:Edge) {a:Shape} {uv:Pair} (ha:a∈cone) (hu:0<uv.1) (hv:0<uv.2):
    raw (bump w i) a uv=frac i a uv*raw w a uv:=by
  have hy:0<a.1:=ha.1;have hz:0<a.2.1:=ha.2.1;have hx:0<a.2.2:=ha.2.2
  have Q:0<Mellin.Q uv.1 uv.2 a.2.2 a.1 a.2.1:=by unfold Mellin.Q;positivity
  rw [expandRaw (bump w i) ha hu hv,expandRaw w ha hu hv,num_inc w i ha hu hv,total_inc,show -(w.total+1)= -w.total-1 by ring,rpow_sub_one Q.ne'];unfold frac;ring
theorem two_edges (w:Wt) (i j:Edge) (h:i≠j):
    (∫ T:Shape×Pair,(frac i T.1 T.2*frac j T.1 T.2)*raw w T.1 T.2 ∂(triples.prod pairs))=
      index w i*index w j/(w.total*(w.total+1))*G w:=by
  have C:∀ᵐ T:Shape×Pair ∂(triples.prod pairs),T.1∈cone:=Measure.quasiMeasurePreserving_fst.ae cone_ae
  have R:∀ᵐ T:Shape×Pair ∂(triples.prod pairs),0<T.2.1∧0<T.2.2:=Measure.quasiMeasurePreserving_snd.ae uv_positive
  have eq:(fun T:Shape×Pair=>(frac i T.1 T.2*frac j T.1 T.2)*raw w T.1 T.2)=ᵐ[triples.prod pairs] Function.uncurry (raw (bump (bump w i) j)):=by
    filter_upwards [C,R] with T hc hr;unfold Function.uncurry;rw [raw_inc _ j hc hr.1 hr.2,raw_inc w i hc hr.1 hr.2];ring
  rw [integral_congr_ae eq,simplex_moment,Ginc,Ginc,index_inc h,total_inc];field_simp [(tp w).ne',show w.total+1≠0 by linarith [tp w]] <;> ring
end Edge
end AdS5CFT4.Protected.Witten.Graviton.Simplex
#print axioms AdS5CFT4.Protected.Witten.Graviton.Simplex.Edge.two_edges
