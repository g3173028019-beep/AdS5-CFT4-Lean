import AdS5CFT4.Moduli.D3BlackRicci

/-! # Actual EF curvature of the longitudinal magnetic BTZ factor
The (v,r,z) metric block and its connection are shared with the planar
D3 EF calculus. But the Ricci trace runs over three indices only:
inheriting the five-dimensional Ricci formula here would be incorrect.
The radius ℓ and the horizon radius H are initially independent. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticBTZ
open AdS5CFT4.Moduli Black Filter Set
open scoped BigOperators Topology
abbrev J:=Fin 3
def chart : J→Ix:=![.v,.r,.x 0]
def f (ℓ H r:ℝ):=(r^2-H^2)/ℓ^2
def d (ℓ r:ℝ):=2*r/ℓ^2
def g (ℓ H r:ℝ) (i j:J):=metric ℓ r (f ℓ H r) (chart i) (chart j)
def gi (ℓ H r:ℝ) (i j:J):=inverse ℓ r (f ℓ H r) (chart i) (chart j)
def dx (i:J) (u:ℝ→ℝ) (r:ℝ):=if i=1 then deriv u r else 0
def C (ℓ H r:ℝ) (k i j:J):=∑q:J,gi ℓ H r k q/2*
  (dx i (fun t=>g ℓ H t q j) r+dx j (fun t=>g ℓ H t q i) r-dx q (fun t=>g ℓ H t i j) r)
def ric (ℓ H r:ℝ) (i j:J):=∑k:J,(dx k (fun t=>C ℓ H t k i j) r-dx j (fun t=>C ℓ H t k i k) r+
  ∑l:J,(C ℓ H r k k l*C ℓ H r l i j-C ℓ H r k j l*C ℓ H r l k i))

theorem f_jet (ℓ H r:ℝ):HasDerivAt (f ℓ H) (d ℓ r) r:=by
  apply ((((hasDerivAt_id' r).pow 2).sub_const (H^2)).div_const (ℓ^2)).congr_deriv;unfold d;ring
theorem d_jet (ℓ r:ℝ):HasDerivAt (d ℓ) (2/ℓ^2) r:=by
  apply (((hasDerivAt_id' r).const_mul 2).div_const (ℓ^2)).congr_deriv;ring
theorem inv_actual {ℓ r:ℝ} (hℓ:0<ℓ) (hr:0<r) (H:ℝ) (i j:J):∑k:J,gi ℓ H r i k*g ℓ H r k j=if i=j then 1 else 0:=by
  fin_cases i <;> fin_cases j <;> norm_num [gi,g,chart,Fin.sum_univ_three,inverse,metric,hℓ.ne',hr.ne'] <;>field_simp <;>ring
private theorem dir (i:J) (F:ℝ→ℝ) (r:ℝ):dx i F r=coordPartial (chart i) F r:=by fin_cases i <;>simp [chart,coordPartial,dx]
theorem restricted_connection (ℓ H r:ℝ) (k i j:J):
    C ℓ H r k i j=christoffel ℓ (f ℓ H) r (chart k) (chart i) (chart j):=by
  unfold C christoffel gi g;simp only [dir];fin_cases k <;> simp [sum5,Fin.sum_univ_three,chart,inverse]
theorem connection_coeff {ℓ r:ℝ} (p:0<ℓ) (q:0<r) (H:ℝ) (k i j:J):
    C ℓ H r k i j=symbols ℓ r (f ℓ H r) (d ℓ r) (chart k) (chart i) (chart j):=by
  rw [restricted_connection,christoffel_components p q (f_jet ℓ H r)]
theorem connection_d {ℓ r:ℝ} (p:0<ℓ) (q:0<r) (H:ℝ) (k i j:J):
    deriv (fun t=>C ℓ H t k i j) r=symbolsJet ℓ r (f ℓ H r) (d ℓ r) (2/ℓ^2) (chart k) (chart i) (chart j):=by
  simp_rw [restricted_connection]
  exact coordinate_connection_deriv p q (fun t _=>f_jet ℓ H t) (d_jet ℓ r) ..
theorem ricci3 {ℓ r:ℝ} (p:0<ℓ) (q:0<r) (H:ℝ) (i j:J):
    ric ℓ H r i j=(-2/ℓ^2)*g ℓ H r i j:=by
  unfold ric dx;simp_rw [connection_d p q,connection_coeff p q]
  fin_cases i <;> fin_cases j <;> norm_num [symbolsJet,symbols,g,chart,Fin.sum_univ_three,metric,f,d] <;>
    field_simp [p.ne',q.ne'] <;>ring
#print axioms restricted_connection
#print axioms ricci3
end AdS5CFT4.Gauge.MagneticBTZ
