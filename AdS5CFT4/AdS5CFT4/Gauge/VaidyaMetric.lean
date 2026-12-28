import AdS5CFT4.Moduli.D3BlackRicci
/-! Genuine time-dependent ingoing 5d planar AdS-Vaidya. Reuse the
checked D3 EF metric and matrix inverse (three transverse directions,
radius L). The actual advanced-time derivative, absent in the
stationary geometry, is independently added and all original
Christoffels are derived. 4/3 Vaidya uses two transverse directions
and a different lapse power; its physical contractions are not imported. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya
open Real AdS5CFT4.Moduli.Black
open Ix
def f (L m r:ℝ):ℝ:=(r^2-m/r^2)/L^2
def fr (L m r:ℝ):ℝ:=(2*r+2*m/r^3)/L^2
def frr (L m r:ℝ):ℝ:=(2-6*m/r^4)/L^2
def fv (L d r:ℝ):ℝ:= -d/(L^2*r^2)
def fvr (L d r:ℝ):ℝ:=2*d/(L^2*r^3)
theorem f_r (L m:ℝ) {r:ℝ} (hr:0<r):HasDerivAt (f L m) (fr L m r) r:=by
  unfold f fr
  apply ((((hasDerivAt_id' r).pow 2).fun_sub
    ((hasDerivAt_const r m).fun_div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 hr.ne'))).div_const (L^2)).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [hr.ne'] <;>ring
theorem f_rr (L m:ℝ) {r:ℝ} (hr:0<r):HasDerivAt (fr L m) (frr L m r) r:=by
  unfold fr frr
  apply ((((hasDerivAt_id' r).const_mul 2).fun_add
    ((hasDerivAt_const r (2*m)).fun_div ((hasDerivAt_id' r).pow 3) (pow_ne_zero 3 hr.ne'))).div_const (L^2)).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [hr.ne'] <;>ring
theorem f_v {m:ℝ→ℝ} {t d:ℝ} (D:HasDerivAt m d t) {L r:ℝ} (hl:0<L) (hr:0<r):
    HasDerivAt (fun s=>f L (m s) r) (fv L d r) t:=by
  unfold f fv
  apply (((D.div_const (r^2)).const_sub (r^2)).div_const (L^2)).congr_deriv
  field_simp [hl.ne',hr.ne'] <;>ring
theorem f_vr (L d:ℝ) {r:ℝ} (hl:0<L) (hr:0<r):HasDerivAt (fv L d) (fvr L d r) r:=by
  unfold fv fvr
  apply ((hasDerivAt_const r (-d)).fun_div (((hasDerivAt_id' r).pow 2).const_mul (L^2))
    (show L^2*r^2≠0 by positivity)).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [hl.ne',hr.ne'] <;>ring
theorem f_rv {m:ℝ→ℝ} {t d:ℝ} (D:HasDerivAt m d t) {L r:ℝ} (hl:0<L) (hr:0<r):
    HasDerivAt (fun s=>fr L (m s) r) (fvr L d r) t:=by
  unfold fr fvr
  apply ((((D.const_mul 2).div_const (r^3)).const_add (2*r)).div_const (L^2)).congr_deriv
  field_simp [hl.ne',hr.ne'] <;>ring
def coordD (p:ℝ→ℝ→ℝ) (t r:ℝ):Ix→ℝ
  | v=>deriv (fun w=>p w r) t
  | Ix.r=>deriv (p t) r
  | x _=>deriv (fun _:ℝ=>p t r) 0
def dynamicMetric (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (a b:Ix):ℝ:=metric L r (f L (m t) r) a b
def dynamicInverse (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (a b:Ix):ℝ:=inverse L r (f L (m t) r) a b
def dMetricTable (L r dfv dfr:ℝ) (q a b:Ix):ℝ:=
  match q with
  | v=>if a=v ∧ b=v then -dfv else 0
  | Ix.r=>metricJet L r dfr a b
  | x _=>0
theorem actual_dmetric {L r t:ℝ} (hl:0<L) (hr:0<r) {m:ℝ→ℝ} {d:ℝ}
    (D:HasDerivAt m d t) (q a b:Ix):
    coordD (fun s u=>dynamicMetric L m s u a b) t r q=
      dMetricTable L r (fv L d r) (fr L (m t) r) q a b:=by
  cases q with
  | v=>
    cases a <;>cases b <;>simp [coordD,dynamicMetric,metric,dMetricTable,(f_v D hl hr).deriv]
    all_goals try split_ifs <;> simp
  | r=>
    exact genuine_dmetric (f_r L (m t) hr) L a b
  | x i=>simp [coordD,dMetricTable]
def actualConnection (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (k a b:Ix):ℝ:=
  sum5 (fun p=>dynamicInverse L m t r k p/2*
    (coordD (fun s u=>dynamicMetric L m s u p b) t r a+
     coordD (fun s u=>dynamicMetric L m s u p a) t r b-
     coordD (fun s u=>dynamicMetric L m s u a b) t r p))
def coeff (L r F Fv Fr:ℝ):Ix→Ix→Ix→ℝ
  | v,v,v=>Fr/2
  | Ix.r,v,v=>(F*Fr-Fv)/2
  | Ix.r,v,Ix.r | Ix.r,Ix.r,v=>-Fr/2
  | v,x i,x j=>if i=j then -r/L^2 else 0
  | Ix.r,x i,x j=>if i=j then -F*r/L^2 else 0
  | x i,Ix.r,x j | x i,x j,Ix.r=>if i=j then 1/r else 0
  | _,_,_=>0
def connection (L:ℝ) (m d:ℝ→ℝ) (t r:ℝ):Ix→Ix→Ix→ℝ:=
  coeff L r (f L (m t) r) (fv L (d t) r) (fr L (m t) r)
theorem actual_connection {L r t:ℝ} (hl:0<L) (hr:0<r) {m d:ℝ→ℝ}
    (D:HasDerivAt m (d t) t) (k a b:Ix):
    actualConnection L m t r k a b=connection L m d t r k a b:=by
  unfold actualConnection dynamicInverse connection
  simp_rw [actual_dmetric hl hr D]
  cases k <;>cases a <;>cases b <;>
    simp [coeff,dMetricTable,metricJet,inverse,sum5,ite_mul,mul_ite,ite_div,Fin.sum_univ_three]
  all_goals repeat' split_ifs at *
  all_goals try simp_all
  all_goals field_simp [hl.ne',hr.ne'] <;>ring
#print axioms actual_dmetric
#print axioms actual_connection
end AdS5CFT4.Gauge.Vaidya
