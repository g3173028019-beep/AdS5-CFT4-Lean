import AdS5CFT4.SUSY.FreeLegendreRecurrence
import AdS5CFT4.SUSY.StressLogContinuation

/-! # Exact monodromy of every conserved twist-two current
Normalize the Legendre-Q wave by A_l=(2l+1)!/(l!)². The log discontinuity
is exactly the first-kind Legendre polynomial; this follows from the same
recursion as the true Gauss waves, not extrapolating the stress block. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.FreeCurrents
open StressRegge StressChiral TwistFour

def w (z L:ℂ):ℕ→ℂ
 | 0=> -L
 | 1=> -(2/z-1)*L-2
 | l+2=>((2*l+3)*(2/z-1)*w z L (l+1)-(l+1)*w z L l)/(l+2)
def pl {K:Type*}[Field K](x:K):ℕ→K
 | 0=>1
 | 1=>x
 | l+2=>((2*l+3)*x*pl x (l+1)-(l+1)*pl x l)/(l+2)

theorem original {z:ℂ}(h:‖z‖<1)(n:z≠0)(l:ℕ):q l z=w z (Complex.log (1-z)) l:=by
  induction l using Nat.twoStepInduction with
  | zero=>have H:=chiral1 h;simpa [q,Fg,w,A,fac,ha1,L] using H
  | one=>
    have H:=chiral2 h
    norm_num [q,Fg,w,A,fac,ha2,L] at H ⊢
    field_simp [n];linear_combination 2*H
  | more l t u=>
    have K:=wave_rec h n l;rw [t,u] at K;rw [w]
    apply (eq_div_iff (by exact_mod_cast (show ((l:ℝ)+2)≠0 by positivity))).mpr;linear_combination K

theorem shift_w (z L c:ℂ)(l:ℕ):w z (L+c) l-w z L l= -c*pl (2/z-1) l:=by
  induction l using Nat.twoStepInduction with
  | zero=>simp [w,pl]
  | one=>simp [w,pl];ring
  | more l H K=>
    simp only [w,pl];have n:((l:ℂ)+2)≠0:=by exact_mod_cast (show ((l:ℝ)+2)≠0 by positivity)
    field_simp [n];linear_combination (2*l+3)*(2/z-1)*K-(l+1)*H

theorem poly_real (x:ℝ)(l:ℕ):((pl x l:ℝ):ℂ)=pl (x:ℂ) l:=by
  induction l using Nat.twoStepInduction with
  | zero=>simp [pl]
  | one=>simp [pl]
  | more l h k=>simp only [pl];push_cast;rw [h,k]

theorem positive (x:ℝ)(p:1≤x)(l:ℕ):1≤pl x l ∧ pl x l≤pl x (l+1):=by
  induction l with
  | zero=>simpa [pl] using p
  | succ l H=>
    refine ⟨H.1.trans H.2,?_⟩;rw [show l+1+1=l+2 by omega,pl]
    apply (le_div_iff₀ (by positivity)).mpr
    have U:=mul_nonneg (sub_nonneg.mpr p) (show 0≤pl x (l+1) by linarith [H.1,H.2])
    have V:=mul_nonneg (show (0:ℝ)≤2*l+3 by positivity) U
    have W:=mul_nonneg (show (0:ℝ)≤l+1 by positivity) (sub_nonneg.mpr H.2)
    linarith only [V,W]

theorem analytic {a:ℂ}{L:ℂ→ℂ}(p:a≠0)(h:AnalyticAt ℂ L a)(l:ℕ):
    AnalyticAt ℂ (fun z↦w z (L z) l) a:=by
  induction l using Nat.twoStepInduction with
  | zero=>simp only [w];fun_prop
  | one=>simp only [w];fun_prop (disch:=assumption)
  | more l t u=>simp only [w];fun_prop (disch:=first | assumption | exact_mod_cast (show ((l:ℝ)+2)≠0 by positivity))

theorem chart {r:ℝ}(p:0<r)(h:r<1)(t:ℝ)(l:ℕ):
    AnalyticAt ℂ (fun z↦w z (localLog r t z) l) (path r t) ∧
      ∀ᶠ u in 𝓝 t,w (path r u) (localLog r t (path r u)) l=w (path r u) (lift r u) l:=by
  refine ⟨analytic (avoids p h t).1 (chart_an p h t) l,?_⟩
  have C:ContinuousAt (fun u:ℝ↦|u-t|) t:=by fun_prop
  filter_upwards [C.eventually_lt continuousAt_const (show |t-t|<π by simpa using pi_pos)] with u a
  rw [chart_path p t u a]

theorem cut (r:ℝ)(l:ℕ):
    w (path r (2*π)) (lift r (2*π)) l-w (path r 0) (lift r 0) l=
      -(2*(π:ℂ)*Complex.I)*pl ((2:ℂ)/(1-(r:ℂ))-1) l:=by
  rw [(turns r).1,(turns r).2.1,(turns r).2.2.1,(turns r).2.2.2,shift_w]

#print axioms original
#print axioms cut
#print axioms chart
#print axioms positive
end AdS5CFT4.SUSY.FreeCurrents
