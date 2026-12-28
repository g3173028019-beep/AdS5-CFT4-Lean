import AdS5CFT4.Gauge.VaidyaMetric
/-! Actual 5d time-dependent Ricci source from all original derivatives
and both quadratic contractions. The v-r mixed jets cancel in the
connection divergence. The extra null-dust term is precisely
3 m'(v)/(2 L² r³) dv⊗dv, not inherited from the 4d calculation. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya
open Real Set Filter AdS5CFT4.Moduli.Black Ix
open scoped Topology
def connDiv (L:ℝ) (m d:ℝ→ℝ) (t r:ℝ) (a b:Ix):ℝ:=
  sum5 (fun k=>coordD (fun s u=>connection L m d s u k a b) t r k)
def divTable (L r F Fr Frr:ℝ):Ix→Ix→ℝ
  | v,v=>(Fr^2+F*Frr)/2
  | Ix.r,v | v,Ix.r=>-Frr/2
  | x i,x j=>if i=j then -(Fr*r+F)/L^2 else 0
  | _,_=>0
theorem connection_divergence {L r t:ℝ} (hl:0<L) (hr:0<r) {m d:ℝ→ℝ}
    (D:HasDerivAt m (d t) t) (a b:Ix):
    connDiv L m d t r a b=divTable L r (f L (m t) r) (fr L (m t) r) (frr L (m t) r) a b:=by
  have A:=f_r L (m t) hr
  have B:=f_rr L (m t) hr
  have C:=f_vr L (d t) hl hr
  have E:=f_rv D hl hr
  have V:deriv (fun s=>fr L (m s) r/2) t=fvr L (d t) r/2:=(E.div_const 2).deriv
  have R:deriv (fun u=>(f L (m t) u*fr L (m t) u-fv L (d t) u)/2) r=
    ((fr L (m t) r)^2+f L (m t) r*frr L (m t) r-fvr L (d t) r)/2:=by
    apply HasDerivAt.deriv
    apply (((A.fun_mul B).fun_sub C).div_const 2).congr_deriv
    ring
  have T:deriv (fun u=> -fr L (m t) u/2) r= -frr L (m t) r/2:=(B.neg.div_const 2).deriv
  have U:deriv (fun u=> -f L (m t) u*u/L^2) r= -(fr L (m t) r*r+f L (m t) r)/L^2:=by
    apply HasDerivAt.deriv
    apply ((A.neg.fun_mul (hasDerivAt_id' r)).div_const (L^2)).congr_deriv
    simp only [Pi.neg_apply]
    ring
  cases a <;>cases b <;>simp [connDiv,sum5,coordD,connection,coeff,divTable,V,R,T,U]
  all_goals try split_ifs
  all_goals simp_all <;>ring
def connTrace (L:ℝ) (m d:ℝ→ℝ) (t r:ℝ) (a:Ix):ℝ:=
  sum5 (fun k=>connection L m d t r k a k)
theorem traceTable (L:ℝ) (m d:ℝ→ℝ) (t r:ℝ) (a:Ix):
    connTrace L m d t r a=if a=Ix.r then 3/r else 0:=by
  cases a <;>simp [connTrace,sum5,connection,coeff] <;>ring
theorem trace_derivative (L:ℝ) (m d:ℝ→ℝ) (t:ℝ) {r:ℝ} (hr:0<r) (a b:Ix):
    coordD (fun s u=>connTrace L m d s u a) t r b=
      if a=Ix.r ∧ b=Ix.r then -3/r^2 else 0:=by
  have H:deriv (fun u:ℝ=>3/u) r= -3/r^2:=by
    apply HasDerivAt.deriv
    apply ((hasDerivAt_const r (3:ℝ)).fun_div (hasDerivAt_id' r) hr.ne').congr_deriv
    ring
  simp_rw [traceTable]
  cases a <;>cases b <;>simp [coordD,H]
def quadratic (g:Ix→Ix→Ix→ℝ) (a b:Ix):ℝ:=
  sum5 (fun k=>sum5 (fun l=>g k k l*g l a b-g k b l*g l a k))
def quadTable (L r F Fv Fr:ℝ):Ix→Ix→ℝ
  | v,v=>3*(F*Fr-Fv)/(2*r)-Fr^2/2
  | Ix.r,v | v,Ix.r=> -3*Fr/(2*r)
  | Ix.r,Ix.r=> -3/r^2
  | x i,x j=>if i=j then -F/L^2 else 0
  | _,_=>0
theorem quadratic_components {L r:ℝ} (hl:0<L) (hr:0<r) (F Fv Fr:ℝ) (a b:Ix):
    quadratic (coeff L r F Fv Fr) a b=quadTable L r F Fv Fr a b:=by
  cases a <;>cases b <;>
    simp [quadratic,sum5,coeff,quadTable,ite_mul,mul_ite,ite_div]
  all_goals repeat' split_ifs at *
  all_goals try simp_all
  all_goals field_simp [hl.ne',hr.ne'] <;>ring
def actualRicci (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (a b:Ix):ℝ:=
  sum5 (fun k=>coordD (fun s u=>actualConnection L m s u k a b) t r k)-
    coordD (fun s u=>sum5 (fun k=>actualConnection L m s u k a k)) t r b+
    quadratic (actualConnection L m t r) a b
theorem coord_congr {P Q:ℝ→ℝ→ℝ} {t r:ℝ} (hr:0<r)
    (H:∀s:ℝ,∀u>0,P s u=Q s u) (a:Ix):
    coordD P t r a=coordD Q t r a:=by
  cases a with
  | v=>unfold coordD;rw [show (fun s=>P s r)=(fun s=>Q s r) from funext (fun s=>H s r hr)]
  | r=>
    have E:(P t)=ᶠ[𝓝 r](Q t):=by filter_upwards [eventually_gt_nhds hr] with u hu;exact H t u hu
    exact E.deriv_eq
  | x i=>simp [coordD]
theorem actualRicci_table {L r t:ℝ} (hl:0<L) (hr:0<r) {m d:ℝ→ℝ}
    (D:∀s:ℝ,HasDerivAt m (d s) s) (a b:Ix):
    actualRicci L m t r a b=divTable L r (f L (m t) r) (fr L (m t) r) (frr L (m t) r) a b-
      (if a=Ix.r ∧ b=Ix.r then -3/r^2 else 0)+
      quadTable L r (f L (m t) r) (fv L (d t) r) (fr L (m t) r) a b:=by
  have Q:actualConnection L m t r=connection L m d t r:=by
    funext k a b;exact actual_connection hl hr (D t) k a b
  have E(k:Ix):coordD (fun s u=>actualConnection L m s u k a b) t r k=
      coordD (fun s u=>connection L m d s u k a b) t r k:=
    coord_congr hr (fun s u hu=>actual_connection hl hu (D s) k a b) k
  have T:coordD (fun s u=>sum5 (fun k=>actualConnection L m s u k a k)) t r b=
      coordD (fun s u=>connTrace L m d s u a) t r b:=by
    apply coord_congr hr
    intro s u hu
    unfold connTrace
    simp_rw [actual_connection hl hu (D s)]
  unfold actualRicci
  simp_rw [E]
  rw [T,Q,trace_derivative L m d t hr]
  change connDiv L m d t r a b-(if a=Ix.r ∧ b=Ix.r then -3/r^2 else 0)+quadratic (connection L m d t r) a b=_
  rw [connection_divergence hl hr (D t)]
  unfold connection
  rw [quadratic_components hl hr]
def nullSource (L d r:ℝ) (a b:Ix):ℝ:=if a=v ∧ b=v then 3*d/(2*L^2*r^3) else 0
theorem actual_Einstein_source {L r t:ℝ} (hl:0<L) (hr:0<r) {m d:ℝ→ℝ}
    (D:∀s:ℝ,HasDerivAt m (d s) s) (a b:Ix):
    actualRicci L m t r a b+4/L^2*dynamicMetric L m t r a b=nullSource L (d t) r a b:=by
  rw [actualRicci_table hl hr D]
  cases a <;>cases b <;>simp [divTable,quadTable,dynamicMetric,metric,nullSource,f,fr,frr,fv]
  all_goals try split_ifs
  all_goals try simp_all
  all_goals field_simp [hl.ne',hr.ne'] <;>ring
#print axioms actualRicci_table
#print axioms actual_Einstein_source
end AdS5CFT4.Gauge.Vaidya
