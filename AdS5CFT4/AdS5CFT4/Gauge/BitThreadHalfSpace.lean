import AdS5CFT4.Gauge.BitThreadBallMetric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Actual half-space calibration and direct equal regulated flux integrals
per unit transverse coordinate area. The plane x=0 reaches z=∞. -/
noncomputable section
namespace AdS5CFT4.Gauge.BitThread.Half
open Real Set Filter MeasureTheory
open scoped Topology
def v (L z x:ℝ):X4:=![ -x*z^4/(L*(x^2+z^2)^2), z^5/(L*(x^2+z^2)^2),0,0]
def jz (L z x:ℝ):ℝ:= -L^3*x/(x^2+z^2)^2
def jx (L z x:ℝ):ℝ:= L^3*z/(x^2+z^2)^2

theorem actual_density {L z:ℝ}(Lp:0<L)(zp:0<z)(x:ℝ):
    volume L z*v L z x 0=jz L z x ∧ volume L z*v L z x 1=jx L z x:=by
  constructor <;> norm_num [volume,v,jz,jx] <;>field_simp [Lp.ne',zp.ne',show x^2+z^2≠0 by positivity]

theorem actual_norm_half {L z:ℝ}(Lp:0<L)(zp:0<z)(x:ℝ):
    normSq L z (v L z x)=z^6/(x^2+z^2)^3:=by
  rw [actual_norm]
  norm_num [v,Fin.sum_univ_succ]
  field_simp [Lp.ne',zp.ne',show x^2+z^2≠0 by positivity]

theorem bound {L z:ℝ}(Lp:0<L)(zp:0<z)(x:ℝ):
    normSq L z (v L z x)≤1:=by
  rw [actual_norm_half Lp zp x,div_le_iff₀ (by positivity)]
  calc
    z^6=(z^2)^3:=by ring
    _≤(x^2+z^2)^3:=pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) 3
    _=1*(x^2+z^2)^3:=by ring

theorem actual_jets {z:ℝ}(zp:0<z)(L x:ℝ):
    HasDerivAt (fun s=>jz L s x) (4*L^3*x*z/(x^2+z^2)^3) z ∧
    HasDerivAt (fun s=>jx L z s) (-4*L^3*x*z/(x^2+z^2)^3) x:=by
  have P:x^2+z^2≠0:=by positivity
  constructor
  · have D:=(((hasDerivAt_id' z).fun_pow 2).const_add (x^2)).fun_pow 2
    apply ((hasDerivAt_const z (-L^3*x)).div D (pow_ne_zero 2 P)).congr_deriv
    field_simp [P];ring
  · have D:=(((hasDerivAt_id' x).fun_pow 2).add_const (z^2)).fun_pow 2
    apply ((hasDerivAt_const x (L^3*z)).div D (pow_ne_zero 2 P)).congr_deriv
    field_simp [P];ring

theorem plane_calibration {L z:ℝ}(Lp:0<L)(zp:0<z):
    normSq L z (v L z 0)=1 ∧ jx L z 0=L^3/z^3:=by
  rw [actual_norm_half Lp zp 0]
  norm_num [jx]
  constructor <;> field_simp [zp.ne']

def diskPrimitive (L e x:ℝ):ℝ:= -L^3/(2*(x^2+e^2))

theorem bottom_primitive {e:ℝ}(ep:0<e)(L x:ℝ):
    HasDerivAt (diskPrimitive L e) (-jz L e x) x:=by
  have D:=(((hasDerivAt_id' x).fun_pow 2).add_const (e^2)).const_mul 2
  unfold diskPrimitive jz
  apply ((hasDerivAt_const x (-L^3)).div D (by positivity:2*(x^2+e^2)≠0)).congr_deriv
  field_simp [show x^2+e^2≠0 by positivity];ring

theorem bottom_limit {e:ℝ}(ep:0<e)(L:ℝ):Tendsto (diskPrimitive L e) atTop (𝓝 0):=by
  have h:Tendsto (fun x:ℝ=>2*(x^2+e^2)) atTop atTop:=
    (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop (n:=2) (by decide))).const_mul_atTop (by norm_num)
  exact tendsto_const_nhds.div_atTop h

theorem bottom_flux {L e:ℝ}(Lp:0<L)(ep:0<e):
    (∫x in Ioi 0,-jz L e x)=L^3/(2*e^2):=by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _=>bottom_primitive ep L x)
    (fun x hx=>by unfold jz; have h:0≤x:=hx.le; rw [show -(-L^3*x/(x^2+e^2)^2)=L^3*x/(x^2+e^2)^2 by ring]; positivity) (bottom_limit ep L)]
  norm_num [diskPrimitive]; ring

theorem plane_flux {L e:ℝ}(Lp:0<L)(ep:0<e):
    (∫z in Ioi e, L^3/z^3)=L^3/(2*e^2):=by
  have Eq:∀z∈Ioi e,(L^3/z^3)=L^3*z^(-3:ℝ):=by
    intro z hz
    have zp:0<z:=ep.trans hz
    rw [rpow_neg zp.le,show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast,div_eq_mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioi Eq,integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num:(-3:ℝ)< -1) ep]
  rw [show (-3:ℝ)+1= -2 by norm_num,rpow_neg ep.le,show (2:ℝ)=(2:ℕ) by norm_num,rpow_natCast]
  field_simp [ep.ne']

theorem same_regulated_flux {L e:ℝ}(Lp:0<L)(ep:0<e):
    (∫z in Ioi e,L^3/z^3)=(∫x in Ioi 0,-jz L e x):=by rw [plane_flux Lp ep,bottom_flux Lp ep]

#print axioms actual_density
#print axioms actual_norm_half
#print axioms actual_jets
#print axioms same_regulated_flux
end AdS5CFT4.Gauge.BitThread.Half
