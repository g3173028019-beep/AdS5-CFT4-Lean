import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
/-! Actual neutral AdS5 black D3 scalar-helicity KI operator.
The literal KI polynomial, initial S-deformation and weight are
the earlier historical KIScalarPotential/Canonical algebra,
extracted into a minimal independently checked dependency leaf
because the archived cold transitive graph contains 90 leaves.
NEW: a positive supersolution of the *original deformed*
canonical spatial expression for every m=k²>0. This removes the
previous restricted m>2 sufficient condition. The original KI
gauge-invariant mode reduction is a physical literature input. -/
noncomputable section
namespace AdS5CFT4.Gauge.KIAll
open Real Complex Set Filter
def exterior:Set ℝ:=Ioo 0 1
abbrev UP := ℂ × ℂ
def black(u:ℝ):ℝ:=1-u^4
def df(u:ℝ):ℝ:= -4*u^3
theorem bpos {u:ℝ}(h:u∈Ico 0 1):0<black u:=
  sub_pos.mpr (pow_lt_one₀ h.1 h.2 (by norm_num))
theorem black_jet(u:ℝ):HasDerivAt black (df u) u:=by
  convert ((hasDerivAt_pow 4 u).const_sub 1) using 1
  · rfl
  · norm_num [df]
def H(m u:ℝ):ℝ:=m+6*u^2
def x(u:ℝ):ℝ:=u^2
def y(u:ℝ):ℝ:= -1/u^2
/-- Exactly U_- /64 specialized from the original charged expression. -/
def polynomial(m u:ℝ):ℝ:=
  (-135*x u^2+27*m*x u+m^2/4)*y u+
    81*x u^3+39*m*x u^2+9*m^2*x u/4+m^3
def potential(m u:ℝ):ℝ:=black u*polynomial m u/H m u^2
def g(m u:ℝ):ℝ:=1/(2*u)-12*u/H m u
def dg(m u:ℝ):ℝ:= -1/(2*u^2)-12/H m u+144*u^2/H m u^2
def S(m u:ℝ):ℝ:=black u*g m u
def Sd(m u:ℝ):ℝ:=df u*g m u+black u*dg m u
def eff(m u:ℝ):ℝ:=black u*m*(m-2*u^2)/H m u
theorem H_pos {m u:ℝ}(hm:0<m):0<H m u:=by unfold H;positivity
theorem H_jet(m u:ℝ):HasDerivAt (H m) (12*u) u:=by
  unfold H
  convert (((hasDerivAt_pow 2 u).const_mul 6).const_add m) using 1 <;>ring
theorem g_jet {m u:ℝ}(hm:0<m)(hu:0<u):HasDerivAt (g m) (dg m u) u:=by
  have N:2*u≠0:=by positivity
  have D:=((hasDerivAt_id' u).const_mul 2)
  have E:=((hasDerivAt_const u (1:ℝ)).div D N)
  have F:=(((hasDerivAt_id' u).const_mul 12).div (H_jet m u) (H_pos (u:=u) hm).ne')
  apply (E.sub F).congr_deriv
  unfold dg
  field_simp [hu.ne',(H_pos (u:=u) hm).ne'];ring
theorem S_jet {m u:ℝ}(hm:0<m)(hu:0<u):HasDerivAt (S m) (Sd m u) u:=
  (black_jet u).fun_mul (g_jet hm hu)
theorem true_S_deformation {m u:ℝ}(hm:0<m)(hu:0<u):
    potential m u-black u*Sd m u-S m u^2=eff m u:=by
  unfold potential polynomial x y Sd S eff g dg
  have N: H m u≠0:=(H_pos hm).ne'
  field_simp [N,hu.ne']
  unfold H black df
  ring
def weight(m u:ℝ):ℝ:=u/H m u^2
def p(m u:ℝ):ℝ:=black u*weight m u
def b(m u:ℝ):ℝ:=weight m u/black u
def c(m u:ℝ):ℝ:=weight m u*m*(m-2*u^2)/H m u
def dw(m u:ℝ):ℝ:=(H m u-24*u^2)/H m u^3
def dp(m u:ℝ):ℝ:=df u*weight m u+black u*dw m u
theorem weight_pos {m u:ℝ}(hm:0<m)(hu:0<u):0<weight m u:=div_pos hu (sq_pos_of_pos (H_pos hm))
theorem p_pos {m u:ℝ}(hm:0<m)(hu:u∈exterior):0<p m u:=mul_pos (bpos ⟨hu.1.le,hu.2⟩) (weight_pos hm hu.1)
theorem weight_jet {m u:ℝ}(hm:0<m):
    HasDerivAt (weight m) (dw m u) u:=by
  apply ((hasDerivAt_id' u).div ((H_jet m u).pow 2) (pow_ne_zero _ (H_pos hm).ne')).congr_deriv
  unfold dw
  simp only [Pi.pow_apply]
  field_simp [(H_pos (u:=u) hm).ne']
  ring
theorem p_jet {m u:ℝ}(hm:0<m):
    HasDerivAt (p m) (dp m u) u:=(black_jet u).fun_mul (weight_jet hm)
def v(m u:ℝ):ℝ:=1+m*u^2/4
def dv(m u:ℝ):ℝ:=m*u/2
theorem v_pos {m:ℝ}(hm:0<m)(u:ℝ):0<v m u:=by unfold v;positivity
theorem v_jet(m u:ℝ):HasDerivAt (v m) (dv m u) u:=by
  unfold v dv
  convert ((((hasDerivAt_pow 2 u).const_mul m).div_const 4).const_add 1) using 1 <;>norm_num <;>ring
theorem dv_jet(m u:ℝ):HasDerivAt (dv m) (m/2) u:=by
  unfold dv
  convert ((hasDerivAt_id' u).const_mul m).div_const 2 using 1 <;>ring
def pv(m u:ℝ):ℝ:=p m u*dv m u
def dpv(m u:ℝ):ℝ:=dp m u*dv m u+p m u*(m/2)
theorem pv_jet {m u:ℝ}(hm:0<m):HasDerivAt (pv m) (dpv m u) u:=(p_jet hm).fun_mul (dv_jet m u)
def residual(m u:ℝ):ℝ:=c m u*v m u-dpv m u
theorem residual_exact {m u:ℝ}(hm:0<m):
    residual m u=m*u^3*(m^2+10*m*u^2+24*u^4+16)/(4*H m u^3):=by
  have N: H m u≠0:=(H_pos hm).ne'
  unfold residual c v dpv dp p dv df weight dw black
  field_simp [N]
  unfold H
  ring
theorem positive_residual {m u:ℝ}(hm:0<m)(hu:0<u):0<residual m u:=by
  rw [residual_exact hm]
  have P:=H_pos (u:=u) hm
  positivity
def pn(m u:ℝ):ℝ:=p m u*v m u^2
def bn(m u:ℝ):ℝ:=b m u*v m u^2
def cn(m u:ℝ):ℝ:=v m u*residual m u
theorem all_positive_weights {m u:ℝ}(hm:0<m)(hu:u∈exterior):
    0<pn m u ∧ 0<bn m u ∧ 0<cn m u:=by
  have P:=p_pos hm hu
  have B:=div_pos (weight_pos hm hu.1) (bpos ⟨hu.1.le,hu.2⟩)
  have V:=v_pos hm u
  have R:=positive_residual hm hu.1
  unfold pn bn cn
  exact ⟨mul_pos P (sq_pos_of_pos V),mul_pos B (sq_pos_of_pos V),mul_pos V R⟩
#print axioms true_S_deformation
#print axioms residual_exact
#print axioms all_positive_weights
end AdS5CFT4.Gauge.KIAll
