import AdS5CFT4.SUSY.DilogEulerGerm
import AdS5CFT4.Perturbative.NMHVDilogReflection

/-! Real germ and actual holomorphic logarithmic cover of the physical
one-loop K^u_11=Li₂(1−1/u) (1609.00669v2 Eq.8,14). On |1/u|<1
the true dilogarithm series and principal log(1−1/u) are single valued;
only the covering coordinate τ=log(1/u) changes on a circuit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HexagonSteinmann
open Real Complex Set
open AdS5CFT4.SUSY.BoxPoly (Li₂ dLi)
open AdS5CFT4.Perturbative.NMHV.Dilog (D D_series actual_Euler_reflection)
set_option backward.isDefEq.respectTransparency false

def branch(τ:ℂ):ℂ:=((π^2/6:ℝ):ℂ)-Li₂ (Complex.exp τ)-τ*Complex.log (1-Complex.exp τ)

def halfPlane:Set ℂ:={τ|τ.re<0}

def period:ℂ:=2*π*I

theorem Li_real {x:ℝ}(A:0≤x)(B:x≤1):Li₂ (x:ℂ)=(D x:ℂ):=by
  unfold Li₂
  rw [D_series A B,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  unfold NMHV.Dilog.moment NMHV.Dilog.k
  push_cast
  rfl

theorem canonical_germ {x:ℝ}(A:0<x)(B:x<1):
    branch (Real.log x:ℂ)=(D (1-x):ℂ):=by
  unfold branch
  rw [←Complex.ofReal_exp,Real.exp_log A,Li_real A.le B.le,
    show (1:ℂ)-(x:ℂ)=((1-x:ℝ):ℂ) by push_cast;rfl,←Complex.ofReal_log (sub_nonneg.mpr B.le),
    ←Complex.ofReal_mul,←Complex.ofReal_sub,←Complex.ofReal_sub]
  congr 1
  have E:=actual_Euler_reflection A B
  linarith

theorem exp_chart {τ:ℂ}(T:τ.re<0):
    ‖Complex.exp τ‖<1 ∧ Complex.exp τ≠0 ∧ 1-Complex.exp τ∈Complex.slitPlane:=by
  have E:‖Complex.exp τ‖<1:=by rw [Complex.norm_exp];exact Real.exp_lt_one_iff.mpr T
  have R:(Complex.exp τ).re≤‖Complex.exp τ‖:=Complex.re_le_norm _
  exact ⟨E,Complex.exp_ne_zero _,Complex.mem_slitPlane_iff.mpr
    (Or.inl (by simp only [Complex.sub_re,Complex.one_re];linarith))⟩

theorem branch_jet {τ:ℂ}(T:τ.re<0):
    HasDerivAt branch (τ*Complex.exp τ/(1-Complex.exp τ)) τ:=by
  obtain ⟨A,B,C⟩:=exp_chart T
  have W:1-Complex.exp τ≠0:=Complex.slitPlane_ne_zero C
  have E:=Complex.hasDerivAt_exp τ
  have L:= (dLi A B).comp τ E
  have M:HasDerivAt (fun z:ℂ=>Complex.log (1-Complex.exp z))
      (-Complex.exp τ/(1-Complex.exp τ)) τ:=by
    simpa only [mul_neg,div_eq_mul_inv,mul_comm] using (E.const_sub 1).clog C
  unfold branch
  apply ((L.const_sub (((π^2/6:ℝ):ℂ))).sub ((hasDerivAt_id τ).mul M)).congr_deriv
  simp only [id_eq]
  field_simp [B,W] <;>ring

theorem branch_holomorphic:DifferentiableOn ℂ branch halfPlane:=by
  intro τ T
  exact (branch_jet T).differentiableAt.differentiableWithinAt

theorem exp_period(τ:ℂ):Complex.exp (τ+period)=Complex.exp τ:=by
  exact Complex.exp_periodic τ

theorem lifted_circuit(τ:ℂ)(T:τ.re<0)(s:ℝ):τ+(s:ℂ)*period∈halfPlane:=by
  have P:period.re=0:=by unfold period; simp [Complex.mul_re]
  change (τ+(s:ℂ)*period).re<0
  simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,P,mul_zero,zero_mul,sub_zero,add_zero] using T

theorem branch_step(τ:ℂ):
    branch (τ+period)-branch τ= -period*Complex.log (1-Complex.exp τ):=by
  unfold branch
  rw [exp_period]
  ring

theorem increment_invariant(τ:ℂ):
    Complex.log (1-Complex.exp (τ+period))=Complex.log (1-Complex.exp τ):=by rw [exp_period]

#print axioms canonical_germ
#print axioms branch_holomorphic
#print axioms branch_step
end AdS5CFT4.Perturbative.HexagonSteinmann
