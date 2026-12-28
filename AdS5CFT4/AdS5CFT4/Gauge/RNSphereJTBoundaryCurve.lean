import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! Euclidean AdS₂ with physical radius² R. Actual local
Christoffel, normalized tangent/outward normal, and traced
geodesic curvature of a boundary curve (t(u),z(u)). The local
curve jets are ordinary derivatives, not a presumed Schwarzian. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNSphereJT
open Real Finset
open scoped BigOperators
abbrev I2:=Fin 2
def eMetric(R z:ℝ)(i j:I2):ℝ:=if i=j then R/z^2 else 0
def eInv(R z:ℝ)(i j:I2):ℝ:=if i=j then z^2/R else 0
def eD(R z:ℝ)(a i j:I2):ℝ:=if a=1∧i=j then -2*R/z^3 else 0
def eConn(R z:ℝ)(k i j:I2):ℝ:=
  ∑a:I2,eInv R z k a*(eD R z i j a+eD R z j i a-eD R z a i j)/2

theorem actual_metric_jet(R:ℝ){z:ℝ}(zp:0<z)(i j:I2):
    HasDerivAt (fun z=>eMetric R z i j) (eD R z 1 i j) z:=by
  by_cases E:i=j
  · simp only [eMetric,eD,E,true_and,if_true]
    apply ((hasDerivAt_const z R).div ((hasDerivAt_id' z).fun_pow 2) (by positivity)).congr_deriv
    field_simp [zp.ne'] <;>ring
  · simp [eMetric,eD,E]
    exact hasDerivAt_const z (0:ℝ)

def eCoeff(z:ℝ)(k i j:I2):ℝ:=
  if k=0∧i≠j then -1/z else if k=1∧i=0∧j=0 then 1/z
  else if k=1∧i=1∧j=1 then -1/z else 0

theorem actual_eConnection {R z:ℝ}(Rp:0<R)(zp:0<z)(k i j:I2):
    eConn R z k i j=eCoeff z k i j:=by
  fin_cases k <;>fin_cases i <;>fin_cases j <;>norm_num [eConn,eInv,eD,eCoeff,Fin.sum_univ_two] <;>
    field_simp [Rp.ne',zp.ne'] <;>ring

def speed(p q:ℝ):ℝ:=sqrt (p^2+q^2)
def factor(R z p q:ℝ):ℝ:=z/(sqrt R*speed p q)
def tangent(R z p q:ℝ)(i:I2):ℝ:=factor R z p q*![p,q] i
def normal(R z p q:ℝ)(i:I2):ℝ:=factor R z p q*![q,-p] i
def dot(R z:ℝ)(v w:I2→ℝ):ℝ:=∑i:I2,∑j:I2,eMetric R z i j*v i*w j

theorem speed_positive {p q:ℝ}(pp:0<p):0<speed p q:=sqrt_pos.mpr (by positivity)

theorem factor_square {R z p q:ℝ}(Rp:0<R)(zp:0<z)(pp:0<p):
    R/z^2*(factor R z p q)^2=1/(speed p q)^2:=by
  have S:=speed_positive (q:=q) pp
  have r:=sqrt_pos.mpr Rp
  unfold factor
  field_simp [zp.ne',r.ne',S.ne']
  rw [sq_sqrt Rp.le]

theorem actual_orthonormal {R z p q:ℝ}(Rp:0<R)(zp:0<z)(pp:0<p):
    dot R z (normal R z p q) (normal R z p q)=1 ∧
    dot R z (tangent R z p q) (tangent R z p q)=1 ∧
    dot R z (normal R z p q) (tangent R z p q)=0:=by
  have S:=speed_positive (q:=q) pp
  have V:(speed p q)^2=p^2+q^2:=sq_sqrt (by positivity)
  have K:=factor_square (q:=q) Rp zp pp
  constructor
  · calc
      _=R/z^2*(factor R z p q)^2*(p^2+q^2):=by norm_num [dot,eMetric,normal,Fin.sum_univ_two];ring
      _=1:=by rw [K,←V];field_simp [S.ne']
  · constructor
    · calc
        _=R/z^2*(factor R z p q)^2*(p^2+q^2):=by norm_num [dot,eMetric,tangent,Fin.sum_univ_two];ring
        _=1:=by rw [K,←V];field_simp [S.ne']
    · norm_num [dot,eMetric,normal,tangent,Fin.sum_univ_two]
      ring

def acceleration(R z p q a b:ℝ)(i:I2):ℝ:=
  ![a,b] i+∑j:I2,∑k:I2,eConn R z i j k*![p,q] j*![p,q] k

theorem actual_acceleration {R z:ℝ}(Rp:0<R)(zp:0<z)(p q a b:ℝ):
    acceleration R z p q a b 0=a-2*p*q/z ∧
    acceleration R z p q a b 1=b+(p^2-q^2)/z:=by
  simp_rw [acceleration,actual_eConnection Rp zp]
  constructor <;>norm_num [eCoeff,Fin.sum_univ_two] <;>ring

def extrinsic(R z p q a b:ℝ):ℝ:=
  -(factor R z p q)^2*dot R z (normal R z p q) (acceleration R z p q a b)

theorem actual_extrinsic {R z p:ℝ}(Rp:0<R)(zp:0<z)(pp:0<p)(q a b:ℝ):
    sqrt R*extrinsic R z p q a b=p/speed p q+z*(p*b-q*a)/(speed p q)^3:=by
  have S:=speed_positive (q:=q) pp
  have V:(speed p q)^2=p^2+q^2:=sq_sqrt (by positivity)
  have r:=sqrt_pos.mpr Rp
  have N:sqrt R*factor R z p q=z/speed p q:=by
    unfold factor;field_simp [r.ne',S.ne']
  calc
    _= -(R/z^2*(factor R z p q)^2)*(sqrt R*factor R z p q)*
      (q*acceleration R z p q a b 0-p*acceleration R z p q a b 1):=by
        unfold extrinsic dot normal
        norm_num [eMetric,Fin.sum_univ_two]
        ring
    _= (p*(p^2+q^2)+z*(p*b-q*a))/(speed p q)^3:=by
      rw [factor_square Rp zp pp,N,(actual_acceleration Rp zp p q a b).1,
        (actual_acceleration Rp zp p q a b).2]
      field_simp [zp.ne',S.ne'] <;>ring
    _=_:=by rw [←V];field_simp [S.ne'] <;>ring

#print axioms actual_eConnection
#print axioms actual_orthonormal
#print axioms actual_acceleration
#print axioms actual_extrinsic
end AdS5CFT4.Gauge.RNSphereJT
