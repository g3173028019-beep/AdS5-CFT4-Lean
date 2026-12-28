import AdS5CFT4.Gauge.RNVaidyaMetric
/-! Actual time-dependent charged Ricci, using the same generic
quadratic contractions and the true new mixed jets. Einstein and
electric stresses agree with static RN at each time except a null
dust residual −3F_v/(2r); this can be signed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVaidya
open Real AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Charge
open AdS5CFT4.Gauge.Vaidya Ix
def connDiv(L:ℝ)(m a dm da:Time)(t r:ℝ)(i j:Ix):ℝ:=
  sum5 (fun k=>coordD (fun s u=>conn L m a dm da s u k i j) t r k)
theorem divergence {L t r:ℝ}{m a dm da:Time}(M:HasDerivAt m (dm t) t)(A:HasDerivAt a (da t) t)
    (rp:0<r)(i j:Ix):
    connDiv L m a dm da t r i j=divTable L r (f L m a t r) (fr L m a t r) (frr L m a t r) i j:=by
  have F:=real_r L m a t rp
  have D:=real_rr L m a t rp
  have V:=real_rv (L:=L) M A rp
  have R:=real_vr (a t) (dm t) (da t) rp
  have V1:deriv (fun s=>fr L m a s r/2) t=fvr (a t) (dm t) (da t) r/2:=(V.div_const 2).deriv
  have R1:deriv (fun u=>(f L m a t u*fr L m a t u-fv (a t) (dm t) (da t) u)/2) r=
      ((fr L m a t r)^2+f L m a t r*frr L m a t r-fvr (a t) (dm t) (da t) r)/2:=by
    apply HasDerivAt.deriv
    apply (((F.fun_mul D).fun_sub R).div_const 2).congr_deriv;ring
  have D1:deriv (fun u=> -fr L m a t u/2) r= -frr L m a t r/2:=(D.neg.div_const 2).deriv
  have U:deriv (fun u=> -f L m a t u*u/L^2) r= -(fr L m a t r*r+f L m a t r)/L^2:=by
    apply HasDerivAt.deriv
    apply ((F.neg.fun_mul (hasDerivAt_id' r)).div_const (L^2)).congr_deriv
    simp only [Pi.neg_apply];ring
  cases i <;>cases j <;>simp [connDiv,sum5,coordD,conn,coeff,divTable,V1,R1,D1,U]
  all_goals try split_ifs
  all_goals simp_all <;>ring
theorem conn_trace(L:ℝ)(m a dm da:Time)(t r:ℝ)(i:Ix):
    sum5 (fun k=>conn L m a dm da t r k i k)=if i=Ix.r then 3/r else 0:=by
  cases i <;>simp [sum5,conn,coeff] <;>ring
def Ricci(L:ℝ)(m a:Time)(t r:ℝ)(i j:Ix):ℝ:=
  sum5 (fun k=>coordD (fun s u=>realGamma L m a s u k i j) t r k)-
    coordD (fun s u=>sum5 (fun k=>realGamma L m a s u k i k)) t r j+
    quadratic (realGamma L m a t r) i j
def extra(a dm da r:ℝ)(i j:Ix):ℝ:=if i=v ∧ j=v then -3*fv a dm da r/(2*r) else 0
theorem true_ricci {L t r:ℝ}{m a dm da:Time}
    (M:∀s,HasDerivAt m (dm s) s)(A:∀s,HasDerivAt a (da s) s)
    (lp:0<L)(rp:0<r)(i j:Ix):
    Ricci L m a t r i j=
      ricciComp L r (f L m a t r) (fr L m a t r) (frr L m a t r) i j+
      extra (a t) (dm t) (da t) r i j:=by
  have G:realGamma L m a t r=conn L m a dm da t r:=by
    funext k i j;exact true_gamma (M t) (A t) lp rp k i j
  have E(k:Ix):coordD (fun s u=>realGamma L m a s u k i j) t r k=
      coordD (fun s u=>conn L m a dm da s u k i j) t r k:=
    coord_congr rp (fun s u up=>true_gamma (M s) (A s) lp up k i j) k
  have T:coordD (fun s u=>sum5 (fun k=>realGamma L m a s u k i k)) t r j=
      coordD (fun _ u=>if i=Ix.r then 3/u else 0) t r j:=by
    apply coord_congr rp
    intro s u up
    simp_rw [true_gamma (M s) (A s) lp up]
    exact conn_trace L m a dm da s u i
  have H:deriv (fun u:ℝ=>3/u) r= -3/r^2:=by
    apply HasDerivAt.deriv
    apply ((hasDerivAt_const r (3:ℝ)).div (hasDerivAt_id' r) rp.ne').congr_deriv;ring
  unfold Ricci
  simp_rw [E]
  rw [T,G]
  change connDiv L m a dm da t r i j-coordD (fun _ u=>if i=Ix.r then 3/u else 0) t r j+
    quadratic (conn L m a dm da t r) i j=_
  rw [divergence (M t) (A t) rp]
  unfold conn
  rw [quadratic_components lp rp]
  cases i <;>cases j <;>simp [divTable,quadTable,ricciComp,extra,coordD,H]
  all_goals try split_ifs
  all_goals simp_all <;>ring
theorem true_Einstein {L t r:ℝ}{m a dm da:Time}
    (M:∀s,HasDerivAt m (dm s) s)(A:∀s,HasDerivAt a (da s) s)
    (lp:0<L)(rp:0<r)(i j:Ix):
    Ricci L m a t r i j=(-4/L^2)*g L m a t r i j+
      source L r (f L m a t r) (electric (fluxE (a t) r)) i j+
      extra (a t) (dm t) (da t) r i j:=by
  rw [true_ricci M A lp rp]
  have S:=charged_Einstein lp rp (1:ℝ) (m t) (a t) i j
  rw [genuine_ricci lp rp (fun _ up=>blackF_jet L (m t) (a t) up) (blackF_jet2 L (m t) (a t) rp),
    show exF (phi 1 (a t)) r=electric (fluxE (a t) r) by funext u v;exact exterior_electric (electric_gauge 1 (a t) rp) u v] at S
  change _+_=_
  rw [show ricciComp L r (f L m a t r) (fr L m a t r) (frr L m a t r) i j=
      (-4/L^2)*g L m a t r i j+source L r (f L m a t r) (electric (fluxE (a t) r)) i j from S]
#print axioms true_ricci
#print axioms true_Einstein
end AdS5CFT4.Gauge.RNVaidya
