import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! A nonproportional exact SU(3) mass-deformed Nahm trajectory.
The two tau polynomials satisfy the open-chain Toda relations.
The two off-diagonal ladder amplitudes are genuinely different
functions, not independent proportional block logistic kinks.
Dimensionless variable s=log r, r>0. -/
noncomputable section
namespace AdS5CFT4.SUSY.PWMM.Instanton

def u (r:ℝ):ℝ:=r^2/2+r
def v (r:ℝ):ℝ:=u r+1
def p (r:ℝ):ℝ:=r+1
def a (r:ℝ):ℝ:=r*Real.sqrt (v r)/u r
def b (r:ℝ):ℝ:=r*Real.sqrt (u r)/v r
def d₁ (r:ℝ):ℝ:=r*p r/(2*u r)
def d₃ (r:ℝ):ℝ:=-r*p r/(2*v r)
def d₂ (r:ℝ):ℝ:=-d₁ r-d₃ r

lemma up {r:ℝ} (H:0<r):0<u r:=by unfold u;positivity
lemma vp {r:ℝ} (H:0<r):0<v r:=by unfold v;have:=up H;positivity

lemma u_deriv (r:ℝ):HasDerivAt u (p r) r:=by
  unfold u p
  convert ((hasDerivAt_id r).pow 2 |>.div_const 2).add (hasDerivAt_id r) using 1
  · rfl
  · simp
lemma v_deriv (r:ℝ):HasDerivAt v (p r) r:= (u_deriv r).add_const 1
lemma p_deriv (r:ℝ):HasDerivAt p 1 r:= (hasDerivAt_id r).add_const 1

theorem tau_identity (r:ℝ):p r^2-u r=v r ∧ p r^2-v r=u r:=by
  unfold p v u
  constructor <;>ring

theorem ladder_a {r:ℝ} (H:0<r):
    HasDerivAt a (a r*(1-d₁ r+d₂ r)/r) r := by
  have U:0<u r:=up H
  have V:0<v r:=vp H
  have W:0<Real.sqrt (v r):=Real.sqrt_pos.2 V
  have E:=((hasDerivAt_id r).mul ((v_deriv r).sqrt V.ne')).div (u_deriv r) U.ne'
  convert E using 1
  · rfl
  unfold a d₂ d₁ d₃
  simp only [id_eq,Pi.mul_apply]
  have K:=Real.sq_sqrt V.le
  field_simp [U.ne',V.ne',W.ne',H.ne']
  ring_nf
  rw [K]
  ring

theorem ladder_b {r:ℝ} (H:0<r):
    HasDerivAt b (b r*(1-d₂ r+d₃ r)/r) r := by
  have U:0<u r:=up H
  have V:0<v r:=vp H
  have W:0<Real.sqrt (u r):=Real.sqrt_pos.2 U
  have E:=((hasDerivAt_id r).mul ((u_deriv r).sqrt U.ne')).div (v_deriv r) V.ne'
  convert E using 1
  · rfl
  unfold b d₂ d₁ d₃
  simp only [id_eq,Pi.mul_apply]
  have K:=Real.sq_sqrt U.le
  field_simp [U.ne',V.ne',W.ne',H.ne']
  ring_nf
  rw [K]
  ring

theorem cartan₁ {r:ℝ} (H:0<r):
    HasDerivAt d₁ ((d₁ r-a r^2/2)/r) r := by
  have U:0<u r:=up H
  have E:=((hasDerivAt_id r).mul (p_deriv r)).div ((u_deriv r).const_mul 2) (by positivity)
  convert E using 1
  · rfl
  unfold d₁ a
  simp only [id_eq,Pi.mul_apply]
  rw [show (r*Real.sqrt (v r)/u r)^2=r^2*v r/u r^2 by
    rw [div_pow,mul_pow,Real.sq_sqrt (vp H).le]]
  field_simp [U.ne',H.ne']
  unfold p v u
  ring

theorem cartan₃ {r:ℝ} (H:0<r):
    HasDerivAt d₃ ((d₃ r+b r^2/2)/r) r := by
  have V:0<v r:=vp H
  have E:=((hasDerivAt_id r).mul (p_deriv r)).neg.div ((v_deriv r).const_mul 2) (by positivity)
  convert E using 1
  · funext x;simp [d₃]
  unfold d₃ b
  simp only [id_eq,Pi.mul_apply,Pi.neg_apply]
  rw [show (r*Real.sqrt (u r)/v r)^2=r^2*u r/v r^2 by
    rw [div_pow,mul_pow,Real.sq_sqrt (up H).le]]
  field_simp [V.ne',H.ne']
  unfold p v u
  ring

theorem cartan₂ {r:ℝ} (H:0<r):
    HasDerivAt d₂ ((d₂ r+(a r^2-b r^2)/2)/r) r := by
  convert (cartan₁ H).neg.sub (cartan₃ H) using 1
  · rfl
  unfold d₂
  field_simp [H.ne']
  ring

#print axioms tau_identity
#print axioms ladder_a
#print axioms ladder_b
#print axioms cartan₁
#print axioms cartan₂
#print axioms cartan₃
end AdS5CFT4.SUSY.PWMM.Instanton
