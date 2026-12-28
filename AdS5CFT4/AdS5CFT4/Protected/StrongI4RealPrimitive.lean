import AdS5CFT4.Perturbative.TwistTwoLadderLightcone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Real kernel left by the selected supergravity I4 Mellin
contour, following 2412.00249 Eq.(24b) and (133). The reduction
of the Mellin contour to this literal log kernel is independent
analytic input here; this file verifies the actual primitive and
its sign, not the contour deformation. -/
noncomputable section
namespace AdS5CFT4.Protected.StrongI4
open Real Set Filter MeasureTheory
open scoped Topology
open AdS5CFT4.Perturbative.KonishiLadder

def F (x:ℝ):ℝ:= -log (1-x)/x-log x/(1-x)
def G (x:ℝ):ℝ:=((1+x)*log x+2*(1-x))/(1-x)^2
def density (x:ℝ):ℝ:= -F x*G x/2
def h (x:ℝ):ℝ:=log x/(1-x)
def P (x:ℝ):ℝ:=(1+h x)*log (1-x)+x*(h x)^2/2+x*h x
def L (x:ℝ):ℝ:=Li 3 x-log x*Li 2 x
def primitive (x:ℝ):ℝ:=(L x-L (1-x))/2+P x
lemma log_one_sub_jet {x:ℝ}(hx:x<1):HasDerivAt (fun t:ℝ=>log (1-t)) (-1/(1-x)) x:=by
  convert (Real.hasDerivAt_log (show 1-x≠0 by linarith)).comp x ((hasDerivAt_id x).const_sub 1) using 1 <;> first | rfl | (simp <;> ring)
lemma h_jet {x:ℝ}(hx:0<x)(h1:x<1):HasDerivAt h (((1-x)/x+log x)/(1-x)^2) x:=by
  convert (Real.hasDerivAt_log hx.ne').div ((hasDerivAt_id x).const_sub 1) (show 1-x≠0 by linarith) using 1 <;> first | rfl | (simp <;> ring)
lemma L_jet {x:ℝ}(hx:0<x)(h1:x<1):HasDerivAt L (log x*log (1-x)/x) x:=by
  have X:|x|<1:=by rwa [abs_of_pos hx]
  have A:=actual_li_derivative 2 X
  have B:=(Real.hasDerivAt_log hx.ne').mul (actual_li_derivative 1 X)
  convert A.sub B using 1
  · rfl
  · rw [li_factor 2 X,d_one_log X hx.ne']
    field_simp [hx.ne'] <;>ring
lemma P_jet {x:ℝ}(hx:0<x)(h1:x<1):HasDerivAt P
 (density x-log x*log (1-x)*(1/x+1/(1-x))/2) x:=by
  have A:=((h_jet hx h1).const_add 1).mul (log_one_sub_jet h1)
  have B:=((hasDerivAt_id x).mul ((h_jet hx h1).pow 2)).div_const 2
  have C:=(hasDerivAt_id x).mul (h_jet hx h1)
  convert (A.add B).add C using 1
  · rfl
  · unfold density F G h
    simp only [id_eq,Nat.cast_ofNat,pow_one,Pi.pow_apply]
    field_simp [hx.ne',show 1-x≠0 by linarith] <;>ring_nf
    field_simp [show 1-x≠0 by linarith] <;>ring

theorem actual_primitive {x:ℝ}(hx:0<x)(h1:x<1):HasDerivAt primitive (density x) x:=by
  have A:=L_jet hx h1
  have B:=(L_jet (show 0<1-x by linarith) (show 1-x<1 by linarith)).comp x ((hasDerivAt_id x).const_sub 1)
  convert ((A.sub B).div_const 2).add (P_jet hx h1) using 1
  · rfl
  · simp only [sub_sub_cancel,id_eq]
    ring

def logGap (x:ℝ):ℝ:=log x-2*(x-1)/(x+1)
lemma logGap_jet {x:ℝ}(hp:0<x):HasDerivAt logGap ((x-1)^2/(x*(x+1)^2)) x:=by
  have A:=(((hasDerivAt_id x).sub_const 1).const_mul 2).div ((hasDerivAt_id x).add_const 1) (by change x+1≠0;positivity)
  convert (Real.hasDerivAt_log hp.ne').sub A using 1
  · rfl
  · simp only [id_eq]
    field_simp [hp.ne',show x+1≠0 by positivity] <;>ring
lemma log_bound {x:ℝ}(hx:0<x)(h1:x<1):log x≤2*(x-1)/(x+1):=by
  have M:MonotoneOn logGap (Icc x 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro y hy;exact (logGap_jet (hx.trans_le hy.1)).continuousAt.continuousWithinAt
    · intro y hy;exact (logGap_jet (hx.trans_le (interior_subset hy).1)).differentiableAt.differentiableWithinAt
    · intro y hy;have yp:0<y:=hx.trans_le (interior_subset hy).1;rw [(logGap_jet yp).deriv];positivity
  have E:=M (show x∈Icc x 1 from ⟨le_rfl,h1.le⟩) (show (1:ℝ)∈Icc x 1 from ⟨h1.le,le_rfl⟩) h1.le
  unfold logGap at E;norm_num at E;linarith

theorem density_nonneg {x:ℝ}(hx:0<x)(h1:x<1):0≤density x:=by
  have h':0<1-x:=by linarith
  have B:=log_bound hx h1
  have E: (1+x)*log x≤ -2*(1-x):=by
    have J:=mul_le_mul_of_nonneg_left B (show 0≤1+x by positivity)
    have Q:(1+x)*(2*(x-1)/(x+1))= -2*(1-x):=by field_simp [show x+1≠0 by positivity] <;>ring
    rwa [Q] at J
  have A:0≤F x:=by
    unfold F
    have X:log x≤0:=log_nonpos hx.le h1.le
    have Y:log (1-x)≤0:=log_nonpos h'.le (by linarith)
    exact sub_nonneg.mpr (le_trans (div_nonpos_of_nonpos_of_nonneg X h'.le) (div_nonneg (neg_nonneg.mpr Y) hx.le))
  have C:G x≤0:=by unfold G;exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  unfold density
  exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr A) C) (by norm_num)
#print axioms actual_primitive
#print axioms density_nonneg
end AdS5CFT4.Protected.StrongI4
