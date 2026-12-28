import AdS5CFT4.Gauge.VaidyaCurvature
import AdS5CFT4.Moduli.D3ChargedSolution
/-! Actual charged planar Vaidya: independently variable signed electric
flux a(v) and canonical mass m(v). Mixed time/radial derivatives of
the *original* RN lapse are derived below. Reuse only the generic
5d EF coordinate contraction tables at arbitrary F,F_v,F_r. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVaidya
open Real AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Charge
open AdS5CFT4.Gauge.Vaidya Ix
abbrev Time:=ℝ→ℝ
def f(L:ℝ)(m a:Time)(t r:ℝ):ℝ:=blackF L (m t) (a t) r
def fr(L:ℝ)(m a:Time)(t r:ℝ):ℝ:=jetF L (m t) (a t) r
def frr(L:ℝ)(m a:Time)(t r:ℝ):ℝ:=jetFF L (m t) (a t) r
def fv(a dm da r:ℝ):ℝ:= -dm/r^2+2*a*da/(3*r^4)
def fvr(a dm da r:ℝ):ℝ:=2*dm/r^3-8*a*da/(3*r^5)
theorem real_r(L:ℝ)(m a:Time)(t:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (f L m a t) (fr L m a t r) r:=blackF_jet L _ _ rp
theorem real_rr(L:ℝ)(m a:Time)(t:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (fr L m a t) (frr L m a t r) r:=blackF_jet2 L _ _ rp
theorem real_v {L t r dm da:ℝ}{m a:Time}(M:HasDerivAt m dm t)(A:HasDerivAt a da t)(rp:0<r):
    HasDerivAt (fun s=>f L m a s r) (fv (a t) dm da r) t:=by
  unfold f blackF fv
  apply (((M.div_const (r^2)).const_sub (r^2/L^2)).fun_add ((A.pow 2).div_const (3*r^4))).congr_deriv
  field_simp [rp.ne'];ring
theorem real_rv {L t r dm da:ℝ}{m a:Time}(M:HasDerivAt m dm t)(A:HasDerivAt a da t)(rp:0<r):
    HasDerivAt (fun s=>fr L m a s r) (fvr (a t) dm da r) t:=by
  unfold fr jetF fvr
  apply ((((M.const_mul 2).div_const (r^3)).const_add (2*r/L^2)).fun_sub (((A.pow 2).const_mul 4).div_const (3*r^5))).congr_deriv
  field_simp [rp.ne'];ring
theorem real_vr(a dm da:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (fv a dm da) (fvr a dm da r) r:=by
  unfold fv fvr
  apply (((hasDerivAt_const r (-dm)).div ((hasDerivAt_id' r).pow 2) (pow_ne_zero _ rp.ne')).fun_add
    ((hasDerivAt_const r (2*a*da)).div (((hasDerivAt_id' r).pow 4).const_mul 3) (show 3*r^4≠0 by positivity))).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [rp.ne'];ring
def g(L:ℝ)(m a:Time)(t r:ℝ)(i j:Ix):ℝ:=metric L r (f L m a t r) i j
def gi(L:ℝ)(m a:Time)(t r:ℝ)(i j:Ix):ℝ:=inverse L r (f L m a t r) i j
theorem true_dg {L t r dm da:ℝ}{m a:Time}(M:HasDerivAt m dm t)(A:HasDerivAt a da t)
    (rp:0<r)(q i j:Ix):
    coordD (fun s u=>g L m a s u i j) t r q=
      dMetricTable L r (fv (a t) dm da r) (fr L m a t r) q i j:=by
  cases q with
  | v=>
    cases i <;>cases j <;>simp [coordD,g,metric,dMetricTable,(real_v (L:=L) M A rp).deriv]
    all_goals try split_ifs <;> simp
  | r=>exact genuine_dmetric (real_r L m a t rp) L i j
  | x i=>simp [coordD,dMetricTable]
def realGamma(L:ℝ)(m a:Time)(t r:ℝ)(k i j:Ix):ℝ:=
  sum5 (fun p=>gi L m a t r k p/2*
    (coordD (fun s u=>g L m a s u p j) t r i+
     coordD (fun s u=>g L m a s u p i) t r j-
     coordD (fun s u=>g L m a s u i j) t r p))
def conn(L:ℝ)(m a dm da:Time)(t r:ℝ)(k i j:Ix):ℝ:=
  coeff L r (f L m a t r) (fv (a t) (dm t) (da t) r) (fr L m a t r) k i j
theorem true_gamma {L t r:ℝ}{m a dm da:Time}(M:HasDerivAt m (dm t) t)(A:HasDerivAt a (da t) t)
    (lp:0<L)(rp:0<r)(k i j:Ix):
    realGamma L m a t r k i j=conn L m a dm da t r k i j:=by
  unfold realGamma gi conn
  simp_rw [true_dg M A rp]
  cases k <;>cases i <;>cases j <;>
    simp [coeff,dMetricTable,metricJet,inverse,sum5,ite_mul,mul_ite,Fin.sum_univ_three]
  all_goals repeat' split_ifs at *
  all_goals try simp_all
  all_goals field_simp [lp.ne',rp.ne'] <;>ring
#print axioms real_v
#print axioms true_gamma
end AdS5CFT4.Gauge.RNVaidya
