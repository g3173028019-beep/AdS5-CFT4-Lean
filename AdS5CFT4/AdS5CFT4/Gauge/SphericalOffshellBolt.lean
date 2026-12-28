import AdS5CFT4.Gauge.SphericalBoltZeroMode
/-! Genuine smooth fixed-period Euclidean off-shell family, not
a conical defect. K=2π/β is fixed independently of h. The radial
lapse is N=c(s)√f, s=r²−h², with c(0)=K/κ(h) and c→1 at infinity.
The same Cartesian disk is regular for every positive h; only when
K=κ(h) does the lapse reduce to the Einstein saddle. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalOffshell
open Real Filter Set
open AdS5CFT4.Moduli.Global (F mass)
open AdS5CFT4.Gauge.SphericalBolt (A B Ccoef D kappa kappa_pos radius r_sq actual_disk_pullback A_B A_pos B_pos)
open scoped Topology
def c0(L h K:ℝ):ℝ:=K/kappa L h
def factor(c s:ℝ):ℝ:=1+(c-1)/(1+s)^3
def slope(c s:ℝ):ℝ:=(1-c)*(3+3*s+s^2)/(1+s)^3
def ratio(c s:ℝ):ℝ:=factor c s/c
theorem factor_pos {c s:ℝ}(cp:0<c)(sp:0≤s):0<factor c s:=by
  have P:0<1+s:=by positivity
  have Q:1≤(1+s)^3:=by nlinarith [sq_nonneg s, mul_nonneg (sq_nonneg s) sp]
  have R:0<1/(1+s)^3:=by positivity
  have S:1/(1+s)^3≤1:=(div_le_one (by positivity)).mpr Q
  have E:factor c s=(1-1/(1+s)^3)+c*(1/(1+s)^3):=by unfold factor;ring
  rw [E]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr S) (mul_pos cp R)
theorem factor_bolt(c:ℝ):factor c 0=c:=by unfold factor;norm_num
theorem actual_factor_difference {c s:ℝ}(sp:0≤s):factor c s-c=s*slope c s:=by
  unfold factor slope
  field_simp [show 1+s≠0 by positivity];ring
theorem actual_ratio_difference {c s:ℝ}(cp:0<c)(sp:0≤s):
    ratio c s^2-1=s*(slope c s/c*(ratio c s+1)):=by
  have E:=actual_factor_difference (c:=c) sp
  have P:ratio c s-1=s*(slope c s/c):=by unfold ratio;field_simp [cp.ne'];linear_combination E
  calc _=(ratio c s-1)*(ratio c s+1):=by ring
    _=_:=by rw [P];ring
def newB(L h K s:ℝ):ℝ:=B L h s*(ratio (c0 L h K) s)^2
def newC(L h K s:ℝ):ℝ:=Ccoef L h s-
  B L h s*(slope (c0 L h K) s/(c0 L h K)*(ratio (c0 L h K) s+1))
theorem actual_new_disk_balance {L h K s:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(sp:0≤s):
    newB L h K s+s*newC L h K s=A L h s:=by
  have cp:0<c0 L h K:=div_pos kp (kappa_pos lp hp)
  unfold newB newC
  have R:=actual_ratio_difference cp sp
  linear_combination B L h s*R+(A_B lp hp sp)
def lapse(L h K u:ℝ):ℝ:=
  factor (c0 L h K) (u^2-h^2)*Real.sqrt (F L (mass L h) u)
theorem actual_lapse_pullback {L h K ρ:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(rp:0<ρ):
    lapse L h K (radius h (ρ^2))^2/K^2=ρ^2*newB L h K (ρ^2):=by
  have Fp:0<F L (mass L h) (radius h (ρ^2)):=by
    rw [AdS5CFT4.Gauge.SphericalBolt.actual_f lp hp (sq_nonneg ρ)]
    have E:=AdS5CFT4.Gauge.SphericalBolt.d_pos lp h
    positivity
  unfold lapse newB ratio c0
  rw [r_sq hp (sq_nonneg ρ),add_sub_cancel_left, mul_pow,Real.sq_sqrt Fp.le]
  have E: F L (mass L h) (radius h (ρ^2))/(kappa L h)^2=ρ^2*B L h (ρ^2):=
    (actual_disk_pullback lp hp rp).2
  field_simp [kp.ne',(kappa_pos lp hp).ne'] at E ⊢
  linear_combination (factor (K/kappa L h) (ρ^2))^2*E
def newCart(L h K x y U V:ℝ):ℝ:=
  newB L h K (x^2+y^2)*(U^2+V^2)+newC L h K (x^2+y^2)*(x*U+y*V)^2
theorem actual_new_cart_polar {L h K ρ:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(θ U V:ℝ):
    newCart L h K (ρ*cos θ) (ρ*sin θ) (cos θ*U-ρ*sin θ*V) (sin θ*U+ρ*cos θ*V)=
      A L h (ρ^2)*U^2+ρ^2*newB L h K (ρ^2)*V^2:=by
  have I:=Real.cos_sq_add_sin_sq θ
  have E:(ρ*cos θ)^2+(ρ*sin θ)^2=ρ^2:=by linear_combination ρ^2*I
  have E1:(cos θ*U-ρ*sin θ*V)^2+(sin θ*U+ρ*cos θ*V)^2=U^2+ρ^2*V^2:=by
    linear_combination (U^2+ρ^2*V^2)*I
  have E2:ρ*cos θ*(cos θ*U-ρ*sin θ*V)+ρ*sin θ*(sin θ*U+ρ*cos θ*V)=ρ*U:=by
    linear_combination ρ*U*I
  unfold newCart
  rw [E,E1,E2]
  linear_combination U^2*(actual_new_disk_balance lp hp kp (sq_nonneg ρ))
theorem actual_bolt_no_cone {L h K:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(U V:ℝ):
    newCart L h K 0 0 U V=A L h 0*(U^2+V^2):=by
  have E:=actual_new_disk_balance lp hp kp (s:=0) (by norm_num)
  simp only [zero_mul,add_zero] at E
  simp [newCart,E]
theorem actual_Bnew_pos {L h K s:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(sp:0≤s):0<newB L h K s:=by
  have c:0<c0 L h K:=div_pos kp (kappa_pos lp hp)
  have R:0<ratio (c0 L h K) s:=div_pos (factor_pos c sp) c
  exact mul_pos (B_pos lp hp sp) (sq_pos_of_pos R)
theorem exact_saddle_member {L h:ℝ}(lp:0<L)(hp:0<h)(u:ℝ):lapse L h (kappa L h) u=Real.sqrt (F L (mass L h) u):=by
  simp [lapse,c0,(kappa_pos lp hp).ne',factor]
#print axioms actual_lapse_pullback
#print axioms actual_new_cart_polar
#print axioms actual_bolt_no_cone
#print axioms exact_saddle_member
end AdS5CFT4.Gauge.SphericalOffshell
