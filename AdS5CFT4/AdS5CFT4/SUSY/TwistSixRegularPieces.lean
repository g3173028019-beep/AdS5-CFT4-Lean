import AdS5CFT4.SUSY.TwistSixLogPackets
import AdS5CFT4.SUSY.TwistFourQuantumBlock
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Single-log, analytic and dilogarithmic parts at the opposite lightcone
Euler reflection is the previously proved Euclidean box identity. This
prevents a dilogarithm at argument 1−V or the scalar ancestor from
being silently discarded as if it were an analytic function at V=0. -/
open Real Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.MixedCut
open BoxPoly OneLoopLC PositiveBlock

def center:ℝ:=(eu (1/2)).re

theorem dil_reflect {V:ℝ}(v:0<V)(h:V<1):
    dil (1-V)=center-dil V-log V*log (1-V):=by
  have G:=euler_global (z:=(V:ℂ)) (Or.inl (Or.inr ⟨v,h⟩))
  have A:‖(V:ℂ)‖<1:=by simpa [Complex.norm_real,abs_of_pos v] using h
  have B:‖((1-V:ℝ):ℂ)‖<1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr h)];linarith
  unfold ge at G
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,(in_disk A).1,(in_disk B).1,←Complex.ofReal_log v.le,←Complex.ofReal_log (sub_pos.mpr h).le,←Complex.ofReal_mul] at G
  have R:=congrArg Complex.re G;simp only [Complex.add_re,Complex.ofReal_re] at R
  unfold dil center;linear_combination R

theorem dil_analytic:AnalyticAt ℝ dil 0:=by
  have G:AnalyticAt ℂ gl ((0:ℝ):ℂ):=by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [((isOpen_lt Complex.continuous_re (continuous_const (y:=(1:ℝ)))).mem_nhds (by norm_num:((0:ℝ):ℂ).re<1))] with y P
    exact gl_diff (Or.inr P)
  apply G.re_ofReal.congr
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num:0<(1:ℝ))] with x hx
  have H:‖(x:ℂ)‖<1:=by simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real] using hx
  unfold dil;rw [(in_disk H).1]

def A (z:ℝ):= -585*z^3+5400*z^2-11070*z+6300
def B (z:ℝ):=501*z^3-2556*z^2+2556*z
def R (z:ℝ):= -1080*z^3+6480*z^2-6480*z
def subtract (j:ℕ)(a b c z:ℝ):=z^(8-j)*(a*pfx c2 j z+b*pfx c1 j z+c*pfx cD j z)
def S (z:ℝ):= -(subtract 5 (-585) 501 (-1080) z+subtract 6 5400 (-2556) 6480 z+
  subtract 7 (-11070) 2556 (-6480) z+subtract 8 6300 0 0 z)

theorem primary_form {V:ℝ}(v:0<V)(h:V<1):
    sum6 (1-V)=(A (1-V)*(log V)^2+(-B (1-V)-R (1-V)*log (1-V))*log V+
    (S (1-V)+R (1-V)*(center-dil V)))/(1-V)^8:=by
  let z:=1-V
  have P:0<z:=sub_pos.mpr h
  have t:=represented P.le (by dsimp [z];linarith)
  have r:=dil_reflect v h
  change dil z=_ at r;change sum6 z=_/(z^8)
  apply (eq_div_iff (pow_ne_zero 8 P.ne')).mpr
  have M:closed6 z=A z*(L z)^2+B z*L z+R z*dil z+S z:=by
    norm_num [closed6,tail,A,B,R,S,subtract];ring
  have Lz:L z= -log V:=by simp [L,z]
  rw [mul_comm,t,M,Lz,r];unfold z;ring

theorem pfx_an (m:ℕ→ℝ)(j:ℕ)(z:ℝ):AnalyticAt ℝ (pfx m j) z:=by
  unfold pfx OneLoopLC.seq;fun_prop

theorem primary_regular:
    AnalyticAt ℝ (fun V↦(-B (1-V)-R (1-V)*log (1-V))/(1-V)^8) 0 ∧
    AnalyticAt ℝ (fun V↦(S (1-V)+R (1-V)*(center-dil V))/(1-V)^8) 0:=by
  constructor
  · unfold B R;fun_prop (disch:=norm_num)
  · have D:=dil_analytic
    unfold S subtract R pfx OneLoopLC.seq
    fun_prop (disch:=first | exact dil_analytic | apply pfx_an | norm_num)

theorem low_coeff (n:ℕ):coeff 3 n=30*(1/(n+3:ℝ)-6/(n+4:ℝ)+6/(n+5:ℝ)):=by
  induction n with
  | zero=>norm_num [coeff]
  | succ n ih=>rw [coeff,ih];unfold step;push_cast;field_simp;ring

def lowlog (z:ℝ):= -30*(z^2-6*z+6)
def lowsub (z:ℝ):=30*(-z^2*pfx c1 3 z+6*z*pfx c1 4 z-6*pfx c1 5 z)

theorem low_form {V:ℝ}(v:0<V)(h:V<1):
    MixedDesc.f (1-V)=(lowlog (1-V)*log V+lowsub (1-V))/(1-V)^5:=by
  let z:=1-V
  have P:0<z:=sub_pos.mpr h
  have D:z<1:=by dsimp [z];linarith
  have T:=real_sum (h:=3) (by norm_num) P.le D
  have W:=lin P.le D
  have P3:=((shifted_tail W 3).mul_left (z^2))
  have P4:=((shifted_tail W 4).mul_left (6*z))
  have P5:=((shifted_tail W 5).mul_left 6)
  change MixedDesc.f z=_/z^5
  rw [MixedDesc.f_agree P.le D];apply (eq_div_iff (pow_ne_zero 5 P.ne')).mpr
  have C:=(((P3.sub P4).add P5).mul_left 30)
  have E:z^5*series 3 z=30*(z^2*(L z-pfx c1 3 z)-6*z*(L z-pfx c1 4 z)+6*(L z-pfx c1 5 z)):=by
    apply (T.mul_left (z^5)).unique;apply C.congr_fun
    intro n;rw [low_coeff];unfold c1;push_cast;rw [pow_add,pow_add,pow_add];ring
  rw [mul_comm,E,show L z= -log V by simp [L,z]]
  change _=lowlog z*log V+lowsub z;unfold lowlog lowsub;ring

#print axioms primary_form
#print axioms primary_regular
#print axioms low_form
end AdS5CFT4.SUSY.MixedCut
