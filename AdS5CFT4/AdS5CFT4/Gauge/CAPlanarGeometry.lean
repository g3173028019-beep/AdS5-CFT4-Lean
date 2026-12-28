import AdS5CFT4.Moduli.D3BlackEinstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Selected late-time WDW action geometry. Use the already verified
actual neutral D3 metric and Ricci, not an invented independent lapse.
The Lorentzian gravitational null-boundary action prescription is an
external input (Carmi et al. arXiv:1709.10184, Sec.2 and App.E). -/
noncomputable section
namespace AdS5CFT4.Gauge.CAPlanar
open Real Matrix Finset
open AdS5CFT4.Moduli.Black
open scoped BigOperators
abbrev F:=lapse
abbrev FD:=lapseD
abbrev V5:=Fin 5→ℝ

def diag (L r f:ℝ):V5:=![ -f,1/f,r^2/L^2,r^2/L^2,r^2/L^2]
def oppositeDiag (L r f:ℝ):V5:=![ -1/f,f,L^2/r^2,L^2/r^2,L^2/r^2]
def staticMetric (L r f:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=diagonal (diag L r f)
def staticInverse (L r f:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=diagonal (oppositeDiag L r f)
def vol5 (L r:ℝ):ℝ:=r^3/L^3

theorem true_static_pullback {L r f:ℝ}(fn:f≠0)(a b:ℝ)(x:Fin 3→ℝ):
    let V:Ix→ℝ:=fun i=>match i with
      | .v=>a+b/f
      | .r=>b
      | .x j=>x j
    sum5 (fun i=>sum5 (fun j=>metric L r f i j*V i*V j))=
      -f*a^2+b^2/f+(r^2/L^2)*(∑j:Fin 3,(x j)^2):=by
  dsimp
  simp [sum5,metric,Fin.sum_univ_three]
  field_simp [fn]
  ring

theorem actual_static_inverse {L r f:ℝ}(Lp:0<L)(rp:0<r)(fn:f≠0):
    staticMetric L r f * staticInverse L r f = 1:=by
  rw [staticMetric,staticInverse,diagonal_mul_diagonal,←diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num [diag,oppositeDiag] <;> field_simp [Lp.ne',rp.ne',fn]

theorem actual_lorentz_volume {L r f:ℝ}(Lp:0<L)(rp:0<r)(fn:f≠0):
    sqrt (-(staticMetric L r f).det)=vol5 L r:=by
  rw [staticMetric,det_diagonal]
  norm_num [diag,Fin.prod_univ_succ]
  unfold vol5
  rw [←sqrt_sq (show 0≤r^3/L^3 by positivity)]
  congr 1
  field_simp [fn,Lp.ne']

def actualScalar (L H r:ℝ):ℝ:=
  sum5 (fun i=>sum5 (fun j=>inverse L r (F L H r) i j*ricci L (F L H) r i j))

theorem actual_R5 {L r:ℝ}(Lp:0<L)(rp:0<r)(H:ℝ):actualScalar L H r= -20/L^2:=by
  unfold actualScalar
  simp only [black_membrane_Einstein Lp rp H]
  simp [sum5,inverse,metric,Fin.sum_univ_three]
  field_simp [Lp.ne',rp.ne']
  ring

theorem EH_density {L r:ℝ}(Lp:0<L)(rp:0<r)(H G:ℝ):
    vol5 L r*(actualScalar L H r+12/L^2)/(16*π*G)=(-r^3)/(2*π*G*L^5):=by
  rw [actual_R5 Lp rp H]
  unfold vol5
  ring

theorem f_inside {L H r:ℝ}(Lp:0<L)(rp:0<r)(hr:r<H):F L H r<0:=by
  have h4:r^4<H^4:=pow_lt_pow_left₀ hr rp.le (by decide)
  unfold F lapse
  apply div_neg_of_neg_of_pos _ (by positivity)
  apply sub_neg.mpr
  apply (lt_div_iff₀ (by positivity)).mpr
  nlinarith

theorem f_at_horizon {L H:ℝ}(Lp:0<L)(Hp:0<H):F L H H=0 ∧ FD L H H=4*H/L^2:=by
  constructor <;> simp only [F,FD,lapse,lapseD] <;> field_simp [Lp.ne',Hp.ne'] <;>ring

#print axioms true_static_pullback
#print axioms actual_static_inverse
#print axioms actual_lorentz_volume
#print axioms actual_R5
#print axioms EH_density
end AdS5CFT4.Gauge.CAPlanar
