import AdS5CFT4.Moduli.HMRebuiltGrowth
/-! Reconstructed single-sided static strip on the neutral black brane,
occluding the UV at a fixed physical inverse radius ε. Its width and
area are from the original spatial NG/RT graph, not guessed via
thermodynamics. The actual turning singularity is resolved by x=a−y². -/
noncomputable section
namespace AdS5CFT4.Moduli.HM.Strip
open Real Set Filter MeasureTheory
open scoped Topology Interval
def sf(x:ℝ):ℝ:=1-x^4
def graphLag(x p:ℝ):ℝ:=sqrt (1/sf x+p^2)/x^3
def stripSlope(a x:ℝ):ℝ:=x^3/(sqrt (sf x)*sqrt (a^6-x^6))
theorem momentum {x:ℝ}(hp:0<x)(h:x<1)(p:ℝ):
    HasDerivAt (graphLag x) (p/(x^3*sqrt (1/sf x+p^2))) p:=by
  have f:0<sf x:=sub_pos.mpr (pow_lt_one₀ hp.le h (by decide))
  have u:0<1/sf x+p^2:=by positivity
  apply ((((hasDerivAt_pow 2 p).const_add (1/sf x)).sqrt u.ne').div_const (x^3)).congr_deriv
  dsimp [graphLag];field_simp [(sqrt_pos.mpr u).ne',hp.ne'] <;>ring
theorem actual_spatial_graph {a x:ℝ}(hx:0<x)(xa:x<a)(a1:a<1):
    deriv (graphLag x) (stripSlope a x)=1/a^3 ∧ graphLag x (stripSlope a x)=a^3/(x^3*sqrt (sf x)*sqrt (a^6-x^6)):=by
  have ap:=hx.trans xa
  have xp:=xa.trans a1
  have f:0<sf x:=sub_pos.mpr (pow_lt_one₀ hx.le xp (by decide))
  have d:0<a^6-x^6:=sub_pos.mpr (pow_lt_pow_left₀ xa hx.le (by decide))
  have B:sqrt (1/sf x+(stripSlope a x)^2)=a^3/(sqrt (sf x)*sqrt (a^6-x^6)):=by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    unfold stripSlope;rw [div_pow,div_pow,mul_pow,sq_sqrt f.le,sq_sqrt d.le]
    field_simp [f.ne',d.ne'] <;>ring
  constructor
  · rw [(momentum hx xp _).deriv,B,stripSlope]
    field_simp [(sqrt_pos.mpr f).ne',(sqrt_pos.mpr d).ne',ap.ne',hx.ne'] <;>ring
  · unfold graphLag;rw [B];field_simp [hx.ne',(sqrt_pos.mpr f).ne',(sqrt_pos.mpr d).ne'] <;>ring
def depthS(a y:ℝ):ℝ:=a-y^2
def poly(a x:ℝ):ℝ:=a^5+a^4*x+a^3*x^2+a^2*x^3+a*x^4+x^5
def cap(a ε:ℝ):ℝ:=sqrt (a-ε)
def wd(a y:ℝ):ℝ:=2*depthS a y^3/(sqrt (sf (depthS a y))*sqrt (poly a (depthS a y)))
def ad(a y:ℝ):ℝ:=2*a^3/(depthS a y^3*sqrt (sf (depthS a y))*sqrt (poly a (depthS a y)))
def halfWidth(a ε:ℝ):ℝ:=∫y in (0:ℝ)..cap a ε,wd a y
def halfArea(a ε:ℝ):ℝ:=∫y in (0:ℝ)..cap a ε,ad a y
theorem physical_root {a ε y:ℝ}(ep:0<ε)(ae:ε<a)(a1:a<1)(hy:y∈Icc 0 (cap a ε)):
    ε≤depthS a y ∧ depthS a y≤a ∧ 0<sf (depthS a y) ∧ 0<poly a (depthS a y):=by
  have c:0≤cap a ε:=sqrt_nonneg _
  have d:cap a ε^2=a-ε:=sq_sqrt (sub_nonneg.mpr ae.le)
  have hy2:=pow_le_pow_left₀ hy.1 hy.2 2
  have e:ε≤depthS a y:=by unfold depthS;linarith
  have xa:depthS a y≤a:=by unfold depthS;linarith [sq_nonneg y]
  refine ⟨e,xa,?_,?_⟩
  · unfold sf;exact sub_pos.mpr (pow_lt_one₀ (ep.trans_le e).le (xa.trans_lt a1) (by decide))
  · unfold poly;positivity [ep.trans ae,ep.trans_le e]
theorem root_poly(a y:ℝ):a^6-(depthS a y)^6=y^2*poly a (depthS a y):=by unfold depthS poly;ring
theorem original_density {a ε y:ℝ}(ep:0<ε)(ae:ε<a)(a1:a<1)(hy:0<y)(H:0<y ∧ y≤cap a ε):
    2*y*stripSlope a (depthS a y)=wd a y ∧
    2*y*graphLag (depthS a y) (stripSlope a (depthS a y))=ad a y:=by
  have P:=physical_root ep ae a1 ⟨hy.le,H.2⟩
  have xa:depthS a y<a:=by unfold depthS;linarith [sq_pos_of_pos hy]
  have x:=ep.trans_le P.1
  have B:=actual_spatial_graph x xa a1
  have root:sqrt (a^6-depthS a y^6)=y*sqrt (poly a (depthS a y)):=by
    rw [root_poly,sqrt_mul (sq_nonneg _),sqrt_sq hy.le]
  constructor
  · rw [stripSlope,root,wd]
    field_simp [hy.ne',(sqrt_pos.mpr P.2.2.1).ne',(sqrt_pos.mpr P.2.2.2).ne'] <;>ring
  · rw [B.2,root,ad]
    field_simp [hy.ne',x.ne',(sqrt_pos.mpr P.2.2.1).ne',(sqrt_pos.mpr P.2.2.2).ne'] <;>ring
theorem width_cont {a ε:ℝ}(ep:0<ε)(ae:ε<a)(a1:a<1):
    ContinuousOn (wd a) (Icc 0 (cap a ε)):=by
  have D:Continuous (depthS a):=by unfold depthS;fun_prop
  have F:Continuous (fun y=>sqrt (sf (depthS a y))):=by unfold sf depthS;fun_prop
  have P:Continuous (fun y=>sqrt (poly a (depthS a y))):=by unfold poly depthS;fun_prop
  unfold wd;exact ((D.pow 3).const_mul 2).continuousOn.div (F.mul P).continuousOn
    (fun y hy=>mul_ne_zero (sqrt_pos.mpr (physical_root ep ae a1 hy).2.2.1).ne' (sqrt_pos.mpr (physical_root ep ae a1 hy).2.2.2).ne')
theorem area_cont {a ε:ℝ}(ep:0<ε)(ae:ε<a)(a1:a<1):
    ContinuousOn (ad a) (Icc 0 (cap a ε)):=by
  have D:Continuous (depthS a):=by unfold depthS;fun_prop
  have F:Continuous (fun y=>sqrt (sf (depthS a y))):=by unfold sf depthS;fun_prop
  have P:Continuous (fun y=>sqrt (poly a (depthS a y))):=by unfold poly depthS;fun_prop
  unfold ad;exact continuousOn_const.div (((D.pow 3).mul F).mul P).continuousOn
    (fun y hy=>by
      change depthS a y^3*sqrt (sf (depthS a y))*sqrt (poly a (depthS a y))≠0
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (ep.trans_le (physical_root ep ae a1 hy).1).ne') (sqrt_pos.mpr (physical_root ep ae a1 hy).2.2.1).ne') (sqrt_pos.mpr (physical_root ep ae a1 hy).2.2.2).ne')
#print axioms actual_spatial_graph
#print axioms original_density
end AdS5CFT4.Moduli.HM.Strip
