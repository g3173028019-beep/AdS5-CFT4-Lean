import AdS5CFT4.Moduli.D3ProbeQuartic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
namespace AdS5CFT4.Moduli.SO5D3Probe
open Real Matrix Finset Filter Set
open scoped BigOperators Topology Matrix
/-- Historical actual SO5 critical model: Delta=a(1+2cos²theta), 3a⁶=1,
ell²=2L²/(3a²), electric magnitude 6a²/L.
Positive D3 RR orientation fixed by the round-branch no-force. -/
def Delta(a θ:ℝ):ℝ:=a*(1+2*cos θ^2)
def c(A L l:ℝ):ℝ:=6*A^2*l/(4*L)
def C4(a L l r:ℝ):ℝ:=c a L l*(r/l)^4
lemma delta_pos {a:ℝ}(ap:0<a)(θ:ℝ):0<Delta a θ:=by unfold Delta;positivity
lemma actual_c4_jet(a:ℝ){L l:ℝ}(Lp:0<L)(lp:0<l)(r:ℝ):
 HasDerivAt (C4 a L l) (6*a^2/L*(r/l)^3) r:=by
 unfold C4
 apply ((((hasDerivAt_id' r).div_const l).pow 4).const_mul (c a L l)).congr_deriv
 unfold c;field_simp [lp.ne',Lp.ne'] <;>ring_nf <;>field_simp [lp.ne'] <;>ring
lemma critical_c {a L l:ℝ}(ap:0<a)(Lp:0<L)(lp:0<l)(rad:l^2=2*L^2/(3*a^2)):
 c a L l=a*sqrt (3/2):=by
 apply (sq_eq_sq₀ (by unfold c;positivity) (by positivity)).mp
 rw [mul_pow,sq_sqrt (by norm_num:0≤(3/2:ℝ))]
 unfold c
 have E:3*a^2*l^2=2*L^2:=by field_simp [ap.ne'] at rad;nlinarith
 field_simp [Lp.ne']
 linear_combination 24*E
/-- Genuine parallel induced worldvolume metric of AdS5 Poincare metric,
warped by sqrt Delta, with one transverse radial velocity v. -/
def gram(δ l r v:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=diagonal ![sqrt δ*(-(r/l)^2+(l/r)^2*v^2),sqrt δ*(r/l)^2,sqrt δ*(r/l)^2,sqrt δ*(r/l)^2]
lemma actual_det {δ l r:ℝ}(dp:0<δ)(lp:0<l)(rp:0<r)(v:ℝ):
 -(gram δ l r v).det=δ^2*(r/l)^8*(1-l^4*v^2/r^4):=by
 simp [gram,Matrix.det_diagonal,Fin.prod_univ_succ]
 have D:(sqrt δ)^2=δ:=sq_sqrt dp.le
 rw [←D]
 simp only [Real.sqrt_sq (sqrt_nonneg δ)]
 field_simp [lp.ne',rp.ne'] <;>ring

def lag(T δ c l r v:ℝ):ℝ:=T*((c*(r/l)^4)-sqrt (-(gram δ l r v).det))
lemma actual_lag {δ l r:ℝ}(dp:0<δ)(lp:0<l)(rp:0<r)(T c v:ℝ)(tim:0≤1-l^4*v^2/r^4):
 lag T δ c l r v=T*(r/l)^4*(c-δ*sqrt (1-l^4*v^2/r^4)):=by
 unfold lag
 rw [actual_det dp lp rp,Real.sqrt_mul (by positivity:0≤δ^2*(r/l)^8),show δ^2*(r/l)^8=(δ*(r/l)^4)^2 by ring,Real.sqrt_sq (by positivity)]
 ring

def staticEnergy(T a L l r θ:ℝ):ℝ:=T*(Delta a θ-c a L l)*(r/l)^4
lemma actual_static_E {a L l r:ℝ}(ap:0<a)(lp:0<l)(rp:0<r)(T θ:ℝ):
 -lag T (Delta a θ) (c a L l) l r 0=staticEnergy T a L l r θ:=by
 rw [actual_lag (delta_pos ap θ) lp rp T (c a L l) 0 (by norm_num)]
 unfold staticEnergy;norm_num;ring
theorem brane_jet_band {T a L l r:ℝ}(Tp:0<T)(ap:0<a)(Lp:0<L)(lp:0<l)(rp:0<r)(rad:l^2=2*L^2/(3*a^2))(θ:ℝ):
 staticEnergy T a L l r θ<0↔cos θ^2<(sqrt (3/2)-1)/2:=by
 unfold staticEnergy Delta
 rw [critical_c ap Lp lp rad,show T*(a*(1+2*cos θ^2)-a*sqrt (3/2))*(r/l)^4=(T*a*(r/l)^4)*(1+2*cos θ^2-sqrt (3/2)) by ring]
 constructor <;>intro H
 · have P:0<T*a*(r/l)^4:=by positivity
   by_contra hn
   push_neg at hn
   have E:=mul_nonneg P.le (show 0≤1+2*cos θ^2-sqrt (3/2) by linarith)
   linarith
 · apply mul_neg_of_pos_of_neg (by positivity)
   linarith
lemma actual_radial_force(T a L l θ:ℝ){r:ℝ}(lp:0<l):
 HasDerivAt (fun x=>staticEnergy T a L l x θ) (4*T*(Delta a θ-c a L l)*r^3/l^4) r:=by
 unfold staticEnergy
 apply ((((hasDerivAt_id' r).div_const l).pow 4).const_mul (T*(Delta a θ-c a L l))).congr_deriv
 field_simp [lp.ne'] <;>ring_nf <;>field_simp [lp.ne'] <;>ring
lemma actual_angular_force(T a L l r θ:ℝ):
 HasDerivAt (staticEnergy T a L l r) (-4*T*a*sin θ*cos θ*(r/l)^4) θ:=by
 unfold staticEnergy Delta
 have D:=((((hasDerivAt_cos θ).pow 2).const_mul 2).const_add 1).const_mul a
 apply (((D.sub_const (c a L l)).const_mul T).mul_const ((r/l)^4)).congr_deriv
 ring
lemma outward_force {T a L l r θ:ℝ}(Tp:0<T)(ap:0<a)(Lp:0<L)(lp:0<l)(rp:0<r)(rad:l^2=2*L^2/(3*a^2))
 (band:cos θ^2<(sqrt (3/2)-1)/2):0< -deriv (fun x=>staticEnergy T a L l x θ) r:=by
 rw [(actual_radial_force T a L l θ lp).deriv,critical_c ap Lp lp rad]
 unfold Delta
 have C:a*(1+2*cos θ^2)-a*sqrt (3/2)<0:=by
   rw [←mul_sub];exact mul_neg_of_pos_of_neg ap (by linarith)
 have H:0<4*T*r^3/l^4:=by positivity
 rw [show -(4*T*(a*(1+2*cos θ^2)-a*sqrt (3/2))*r^3/l^4)=-(4*T*r^3/l^4*(a*(1+2*cos θ^2)-a*sqrt (3/2))) by ring]
 exact neg_pos.mpr (mul_neg_of_pos_of_neg H C)
lemma equator_angular_min(T a L l r θ:ℝ)(Tp:0<T)(ap:0<a):
 staticEnergy T a L l r (π/2)≤staticEnergy T a L l r θ:=by
 unfold staticEnergy Delta
 rw [cos_pi_div_two,zero_pow (by norm_num:2≠0),mul_zero,add_zero]
 have H:0≤(2*T*a*(r/l)^4)*cos θ^2:=mul_nonneg (by positivity) (sq_nonneg _)
 nlinarith [H]
lemma equator_proper_jet {T a L l:ℝ}(Tp:0<T)(ap:0<a)(Lp:0<L)(lp:0<l)(rad:l^2=2*L^2/(3*a^2)):
 Tendsto (fun r:ℝ=>staticEnergy T a L l r (π/2)) atTop atBot:=by
 have P:1<sqrt (3/2):=by rw [←Real.sqrt_one];exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
 have C:T*(a-a*sqrt (3/2))<0:=mul_neg_of_pos_of_neg Tp (by nlinarith [mul_pos ap (sub_pos.mpr P)])
 have H:Tendsto (fun r:ℝ=>r/l) atTop atTop:=by simpa [div_eq_mul_inv,mul_comm] using (tendsto_id.const_mul_atTop (inv_pos.mpr lp))
 unfold staticEnergy Delta
 rw [critical_c ap Lp lp rad,cos_pi_div_two]
 simp only [zero_pow (by norm_num:2≠0),mul_zero,add_zero,mul_one]
 exact ((tendsto_pow_atTop (by norm_num:4≠(0:ℕ))).comp H).const_mul_atTop_of_neg C
#print axioms actual_c4_jet
#print axioms actual_det
#print axioms actual_static_E
#print axioms brane_jet_band
#print axioms outward_force
#print axioms equator_angular_min
#print axioms equator_proper_jet
end AdS5CFT4.Moduli.SO5D3Probe
