import AdS5CFT4.Moduli.FullD3NullGeometry
/-! Unique exterior maximum of the actual radial null potential
in the full asymptotically flat nonextremal D3 geometry. The
radius is not the planar throat black-film photon structure. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Null
open Real Filter Set FullBlackD3
open scoped Topology

def vX(B C x:ℝ):ℝ:=(x^2-B)/(x*(x^2+C))
def polynomial(B C s:ℝ):ℝ:= -s^2+(C+3*B)*s+B*C
def vXD(B C x:ℝ):ℝ:=polynomial B C (x^2)/(x^2*(x^2+C)^2)

theorem potential_exact {B C r:ℝ}(Cp:0<C)(rp:0<r):
    potential B C r=vX B C (r^2):=by
  unfold potential F S vX
  have hp:=H_pos Cp rp
  have sp:=sqrt_pos.mpr hp
  rw [show blackf B r / sqrt (H C r) / (r^2*sqrt (H C r)) = blackf B r/(sqrt (H C r)*(r^2*sqrt (H C r))) by ring]
  rw [show sqrt (H C r)*(r^2*sqrt (H C r))=r^2*H C r by
    rw [←mul_assoc,mul_comm (sqrt (H C r)) (r^2),mul_assoc,←pow_two,sq_sqrt hp.le]]
  unfold H blackf
  field_simp [rp.ne',show r^4+C≠0 by positivity] <;>ring

theorem vX_deriv {C x:ℝ}(Cp:0<C)(xp:0<x)(B:ℝ):HasDerivAt (vX B C) (vXD B C x) x:=by
  have X:=hasDerivAt_id' x
  have N:HasDerivAt (fun t:ℝ=>t^2-B) (2*x) x:=by simpa using (X.pow 2).sub_const B
  have D:HasDerivAt (fun t:ℝ=>t*(t^2+C)) (3*x^2+C) x:=by
    convert X.fun_mul ((X.pow 2).add_const C) using 1 <;>simp <;>ring
  apply (N.fun_div D (by positivity)).congr_deriv
  unfold vXD polynomial
  field_simp [xp.ne',show x^2+C≠0 by positivity] <;>ring

def potentialD(B C r:ℝ):ℝ:=2*r*vXD B C (r^2)
theorem potential_deriv {C r:ℝ}(Cp:0<C)(rp:0<r)(B:ℝ):
    HasDerivAt (potential B C) (potentialD B C r) r:=by
  have H:HasDerivAt (fun t:ℝ=>vX B C (t^2)) (vXD B C (r^2)*(2*r)) r:=by
    simpa [Function.comp_def,Pi.pow_apply] using (vX_deriv Cp (sq_pos_of_pos rp) B).comp r ((hasDerivAt_id' r).pow 2)
  apply (H.congr_deriv (by unfold potentialD;ring)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds rp] with t T
  exact potential_exact Cp T

def disc(B C:ℝ):ℝ:=(C+3*B)^2+4*B*C
def critS(B C:ℝ):ℝ:=(C+3*B+sqrt (disc B C))/2
def otherS(B C:ℝ):ℝ:=(C+3*B-sqrt (disc B C))/2
def critR(B C:ℝ):ℝ:=sqrt (sqrt (critS B C))

theorem roots_data {B C:ℝ}(Bp:0≤B)(Cp:0<C):
    B<critS B C ∧ otherS B C≤0 ∧ 0<disc B C:=by
  have H:0<C+3*B:=by linarith
  have D:0<disc B C:=by unfold disc;positivity
  have E:C+3*B≤sqrt (disc B C):=(le_sqrt H.le D.le).2 (by unfold disc;nlinarith [mul_nonneg Bp Cp.le])
  unfold critS otherS
  exact ⟨by linarith,by linarith,D⟩

theorem polynomial_factor {B C:ℝ}(Bp:0≤B)(Cp:0<C)(s:ℝ):
    polynomial B C s=(critS B C-s)*(s-otherS B C):=by
  have D:=sq_sqrt (roots_data Bp Cp).2.2.le
  unfold disc at D
  unfold polynomial critS otherS disc
  nlinarith

theorem critical_admissible {B C:ℝ}(Bp:0≤B)(Cp:0<C):
    admissible B (critR B C) ∧ (critR B C)^4=critS B C:=by
  have S:=roots_data Bp Cp
  have P:0<critS B C:=Bp.trans_lt S.1
  have E:(critR B C)^4=critS B C:=by
    unfold critR
    rw [show ∀x:ℝ,x^4=(x^2)^2 by intro x;ring,sq_sqrt (sqrt_nonneg _),sq_sqrt P.le]
  exact ⟨⟨sqrt_pos.mpr (sqrt_pos.mpr P),E ▸ S.1⟩,E⟩

theorem derivative_sign {B C r:ℝ}(Bp:0≤B)(Cp:0<C)(rp:0<r):
    (0<potentialD B C r↔r<critR B C) ∧
    (potentialD B C r=0↔r=critR B C) ∧
    (potentialD B C r<0↔critR B C<r):=by
  have R:=critical_admissible Bp Cp
  have S:=roots_data Bp Cp
  have P:0<r^4-otherS B C:=by nlinarith [pow_pos rp 4,S.2.1]
  have D:0<(r^2)^2*((r^2)^2+C)^2:=by positivity
  unfold potentialD vXD
  rw [show (r^2)^2=r^4 by ring,polynomial_factor Bp Cp]
  have E:2*r*((critS B C-r^4)*(r^4-otherS B C)/(r^4*(r^4+C)^2))=
      (critS B C-r^4)*(2*r*(r^4-otherS B C)/(r^4*(r^4+C)^2)):=by ring
  rw [E]
  have W:0<2*r*(r^4-otherS B C)/(r^4*(r^4+C)^2):=by positivity
  have N:((critS B C-r^4)*(2*r*(r^4-otherS B C)/(r^4*(r^4+C)^2))<0)↔critS B C-r^4<0:=by
    constructor
    · intro H
      by_contra! Q
      exact (not_lt_of_ge (mul_nonneg Q W.le)) H
    · intro H;exact mul_neg_of_neg_of_pos H W
  rw [mul_pos_iff_of_pos_right W,mul_eq_zero,or_iff_left W.ne',N,sub_pos,sub_eq_zero,sub_neg,←R.2]
  have Q:0<critR B C:=R.1.1
  constructor
  · exact (pow_lt_pow_iff_left₀ rp.le Q.le (by decide:4≠0))
  · constructor
    · exact (pow_left_inj₀ Q.le rp.le (by decide:4≠0)).trans eq_comm
    · exact pow_lt_pow_iff_left₀ Q.le rp.le (by decide:4≠0)

theorem positive_potential {B C r:ℝ}(Cp:0<C)(hp:admissible B r):0<potential B C r:=div_pos (F_pos Cp hp) (S_pos Cp hp.1)

#print axioms potential_exact
#print axioms potential_deriv
#print axioms critical_admissible
#print axioms derivative_sign
end AdS5CFT4.Moduli.FullBlackD3.Null
