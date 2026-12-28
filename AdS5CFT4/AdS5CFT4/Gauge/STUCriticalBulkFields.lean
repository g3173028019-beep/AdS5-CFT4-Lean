import AdS5CFT4.Gauge.STUCriticalBulkPath
import AdS5CFT4.Moduli.STUScalarEquations
/-! Selected single-charge STU exact fields on horizon-fixed exterior
R=r−h. Bind all smooth EF metric factors, Cartan scalar logarithms
and electric perturbation directly to the independently checked
original three-charge solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real AdS5CFT4.Moduli.STU
def H0(q r:ℝ):ℝ:=1+q/r^2
def spatial0(q r:ℝ):ℝ:=r^2*(H0 q r)^(1/3:ℝ)
def cross0(q r:ℝ):ℝ:=(H0 q r)^(-1/6:ℝ)
def lapse0(q M r:ℝ):ℝ:=(r^2*H0 q r-M/r^2)*(H0 q r)^(-2/3:ℝ)
def chargeFactor(i:Fin 3):ℝ:=if i=0 then -2/3 else 1/3
def scalar0(q r:ℝ)(i:Fin 3):ℝ:=chargeFactor i*log (H0 q r)
def electro0(h x r:ℝ):ℝ:=h^3*x*root x*(1/(h^2+h^2*x^2)-1/(r^2+h^2*x^2))
theorem H0_pos{q r:ℝ}(qp:0≤q)(rp:0<r):0<H0 q r:=by unfold H0;positivity
theorem actual_single_P {h x r:ℝ}(rp:0<r):
    P (oneCharge h x) r=r^6*H0 (h^2*x^2) r:=by
  unfold P B H0 oneCharge
  norm_num
  field_simp [rp.ne']
  <;>ring
theorem actual_single_D {h x r:ℝ} (rp:0<r):
    D (oneCharge h x) (h^4*(1+x^2)) r=r^2*(r^2-h^2)*(r^2+h^2+h^2*x^2):=by
  unfold D P B oneCharge
  norm_num
  ring
theorem actual_single_root {h x r:ℝ}(rp:0<r):
    rootP (oneCharge h x) r=r*(H0 (h^2*x^2) r)^(1/6:ℝ):=by
  have H:=H0_pos (by positivity:0≤h^2*x^2) rp
  unfold rootP
  rw [actual_single_P rp,log_mul (pow_ne_zero _ rp.ne') H.ne',log_pow,rpow_def_of_pos H]
  push_cast
  have E:(6*log r+log (H0 (h^2*x^2) r))/6=log r+log (H0 (h^2*x^2) r)*(1/6):=by ring
  rw [E,exp_add,exp_log rp]
theorem actual_single_EF {h x r:ℝ}(rp:0<r):
    xEF (oneCharge h x) 1 r=spatial0 (h^2*x^2) r∧
    cEF (oneCharge h x) r=cross0 (h^2*x^2) r∧
    fEF (oneCharge h x) (h^4*(1+x^2)) 1 r=lapse0 (h^2*x^2) (h^4*(1+x^2)) r:=by
  have H:=H0_pos (by positivity:0≤h^2*x^2) rp
  have R:(H0 (h^2*x^2) r)^(1/6:ℝ)≠0:=(rpow_pos_of_pos H _).ne'
  have E2:((H0 (h^2*x^2) r)^(1/6:ℝ))^2=(H0 (h^2*x^2) r)^(1/3:ℝ):=by
    rw [←rpow_two,←rpow_mul H.le];congr 1 <;>ring
  have E4:((H0 (h^2*x^2) r)^(1/6:ℝ))^4=(H0 (h^2*x^2) r)^(2/3:ℝ):=by
    rw [show ((H0 (h^2*x^2) r)^(1/6:ℝ))^4=(((H0 (h^2*x^2) r)^(1/6:ℝ))^2)^2 by ring,E2,←rpow_two,←rpow_mul H.le];congr 1 <;>ring
  constructor
  · unfold xEF spatial0;rw [actual_single_root rp,mul_pow,E2];norm_num
  constructor
  · unfold cEF cross0
    rw [actual_single_root rp,show (-1/6:ℝ)= -(1/6) by ring,rpow_neg H.le]
    field_simp [rp.ne',R]
  · unfold fEF lapse0 D
    rw [actual_single_root rp,mul_pow,E4,actual_single_P rp]
    norm_num
    rw [rpow_neg H.le]
    field_simp [rp.ne',(rpow_pos_of_pos H (2/3:ℝ)).ne']
    <;>ring
theorem actual_single_scalar {h x r:ℝ}(rp:0<r)(i:Fin 3):
    lX (oneCharge h x) i r=scalar0 (h^2*x^2) r i:=by
  have H:=H0_pos (by positivity:0≤h^2*x^2) rp
  have B0:B (oneCharge h x) r 0=r^2*H0 (h^2*x^2) r:=by
    unfold B oneCharge H0
    norm_num
    field_simp [rp.ne']
    <;>ring
  have B1:B (oneCharge h x) r 1=r^2:=by simp [B,oneCharge]
  have B2:B (oneCharge h x) r 2=r^2:=by simp [B,oneCharge]
  unfold lX scalar0
  rw [actual_single_P rp,log_mul (pow_ne_zero _ rp.ne') H.ne',log_pow]
  fin_cases i <;> simp [B0,B1,B2,chargeFactor]
  all_goals (try rw [log_mul (pow_ne_zero _ rp.ne') H.ne',log_pow]) <;>ring
theorem actual_single_A {h x r:ℝ}(hp:0<h)(xp:0<x):
    A0 (oneCharge h x) (h^4*(1+x^2)) 1 h 0 r=electro0 h x r∧
    A0 (oneCharge h x) (h^4*(1+x^2)) 1 h 1 r=0∧A0 (oneCharge h x) (h^4*(1+x^2)) 1 h 2 r=0:=by
  have H:=single_horizon hp xp
  have E:sqrt (h^4*(1+x^2)*(oneCharge h x) 0)=h^3*x*root x:=by
    rw [←H.1];exact H.2.2
  unfold A0 electro0 w B
  rw [E]
  norm_num [oneCharge]
theorem actual_path_exterior {T R x:ℝ}(tp:0<T)(Rp:0<R):
    0<rPath T R x∧0<D (oneCharge (hPath T x) x) (MPath T x) (rPath T R x):=by
  have hp:=hPath_pos tp x
  have rp:0<rPath T R x:=by unfold rPath;positivity
  refine ⟨rp,?_⟩
  unfold MPath
  rw [actual_single_D rp]
  have D:0<rPath T R x^2-hPath T x^2:=by unfold rPath;nlinarith
  positivity
#print axioms actual_single_EF
#print axioms actual_single_scalar
#print axioms actual_single_A
#print axioms actual_path_exterior
end AdS5CFT4.Gauge.STUCritical
