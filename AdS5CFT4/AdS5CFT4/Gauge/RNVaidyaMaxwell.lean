import AdS5CFT4.Gauge.RNVaidyaMetric
/-! Genuine Maxwell external current for the same time-dependent
charged metric. The physical potential b(v)−a(v)/r² has arbitrary
boundary pure electric gauge offset; dA and current are independent
of that offset. Chern–Simons vanishes in this selected electric
sector. The density source is purely radial. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVaidya
open Real AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Charge
open AdS5CFT4.Gauge.Vaidya Ix
open scoped Topology
def Afield(b a:Time)(t r:ℝ):Ix→ℝ | v=>b t-a t/r^2 | _=>0
def realF(b a:Time)(t r:ℝ)(i j:Ix):ℝ:=
  coordD (fun s u=>Afield b a s u j) t r i-
    coordD (fun s u=>Afield b a s u i) t r j
theorem true_field (b a:Time)(t:ℝ){r:ℝ}(rp:0<r)(i j:Ix):
    realF b a t r i j=electric (fluxE (a t) r) i j:=by
  have D:HasDerivAt (fun u=>b t-a t/u^2) (fluxE (a t) r) r:=by
    apply ((hasDerivAt_const r (b t)).sub ((hasDerivAt_const r (a t)).div
      ((hasDerivAt_id' r).pow 2) (pow_ne_zero _ rp.ne'))).congr_deriv
    unfold fluxE;simp only [Pi.pow_apply];field_simp [rp.ne'];ring
  cases i <;>cases j <;>simp [realF,Afield,electric,coordD,D.deriv]
def densitized(L:ℝ)(m b a:Time)(t r:ℝ)(i j:Ix):ℝ:=
  fiveVol L r (f L m a t r)*raised L r (f L m a t r) (realF b a t r) i j
theorem true_density {L r:ℝ}(lp:0<L)(rp:0<r)(m b a:Time)(t:ℝ)(i j:Ix):
    densitized L m b a t r i j=electric (-2*a t/L^3) i j:=by
  unfold densitized
  rw [fiveVol_eq lp rp,show realF b a t r=electric (fluxE (a t) r) by funext i j;exact true_field b a t rp i j,pure_raised]
  cases i <;>cases j <;>simp [electric,fluxE]
  all_goals field_simp [lp.ne',rp.ne'] <;>ring
def divF(L:ℝ)(m b a:Time)(t r:ℝ)(j:Ix):ℝ:=
  sum5 (fun i=>coordD (fun s u=>densitized L m b a s u i j) t r i)
theorem true_current {L t r da:ℝ}{a:Time}(A:HasDerivAt a da t)
    (lp:0<L)(rp:0<r)(m b:Time)(j:Ix):
    RNVaidya.divF L m b a t r j=if j=Ix.r then 2*da/L^3 else 0:=by
  have E(i:Ix):coordD (fun s u=>densitized L m b a s u i j) t r i=
      coordD (fun s _=>electric (-2*a s/L^3) i j) t r i:=
    coord_congr rp (fun s u up=>true_density lp up m b a s i j) i
  have D:deriv (fun s=> -(-(2:ℝ)*a s/L^3)) t=2*da/L^3:=by
    apply HasDerivAt.deriv
    apply ((A.const_mul (-2)).div_const (L^3)).neg.congr_deriv;ring
  unfold RNVaidya.divF
  simp_rw [E]
  cases j <;>simp [coordD,sum5,electric,D,A.deriv]
  all_goals ring
def externalJ(da r:ℝ):Ix→ℝ | Ix.r=>2*da/r^3 | _=>0
theorem physical_current {L t r da:ℝ}{a:Time}(A:HasDerivAt a da t)
    (lp:0<L)(rp:0<r)(m b:Time)(j:Ix):
    RNVaidya.divF L m b a t r j=(r/L)^3*externalJ da r j:=by
  rw [true_current A lp rp m b]
  cases j <;>simp [externalJ]
  field_simp [lp.ne',rp.ne']
theorem current_conserved {L t r:ℝ}(lp:0<L)(rp:0<r)(da:Time):
    sum5 (fun i=>coordD (fun s u=>(u/L)^3*externalJ (da s) u i) t r i)=0:=by
  have E: (fun u=>(u/L)^3*externalJ (da t) u Ix.r)=ᶠ[𝓝 r] (fun _=>2*da t/L^3):=by
    filter_upwards [eventually_gt_nhds rp] with u up
    simp [externalJ];field_simp [lp.ne',up.ne']
  simp [sum5,coordD,externalJ] at *
  exact E.deriv_eq.trans (deriv_const _ _)
#print axioms true_field
#print axioms true_current
#print axioms physical_current
#print axioms current_conserved
end AdS5CFT4.Gauge.RNVaidya
