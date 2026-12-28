import AdS5CFT4.Perturbative.QSCSmallSpinMuFullShift
import AdS5CFT4.Perturbative.QSCShortCutAnalytic
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The explicit NLO upper-half-plane representative is genuinely
holomorphic, not just a pointwise solution of a shift relation.
Compact local bounds on the actual physical inverse-coordinate
series justify differentiation of the harmonic-subtracted series.
This is not an analytic continuation across the first cut. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex Filter Set Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def upper:Set ℂ:={u|1<u.im}

theorem upper_open:IsOpen upper:=isOpen_lt continuous_const Complex.continuous_im

theorem upper_slit{g:ℝ}{u:ℂ}(U:0<u.im):u∈AdS5CFT4.Perturbative.QSC.ShortCut.slit g:=by
  intro H
  exact U.ne' H.1

theorem physical_exterior_eq(g:ℝ)(G:0<g){u:ℂ}(U:0<u.im):
    exterior g u=AdS5CFT4.Perturbative.QSC.ShortCut.exterior g u:=by
  have A:=exterior_spec g u G U
  have B:=AdS5CFT4.Perturbative.QSC.ShortCut.exterior_spec g u G (upper_slit U)
  apply AdS5CFT4.Perturbative.QSC.ShortCut.exterior_unique g G A.1 B.1
  exact A.2.trans B.2.symm

theorem invX_differentiableAt(g:ℝ)(G:0<g){u:ℂ}(U:0<u.im):DifferentiableAt ℂ (invX g) u:=by
  have H:∀ᶠ v in 𝓝 u,0<v.im:=(isOpen_lt continuous_const Complex.continuous_im).mem_nhds U
  have E:(invX g)=ᶠ[𝓝 u] fun v=>(AdS5CFT4.Perturbative.QSC.ShortCut.exterior g v)⁻¹:=by
    filter_upwards [H] with v V
    unfold invX
    rw [physical_exterior_eq g G V]
  have D:=(AdS5CFT4.Perturbative.QSC.ShortCut.exterior_derivative g G (upper_slit U)).differentiableAt.inv
    (AdS5CFT4.Perturbative.QSC.ShortCut.exterior_ne g u G (upper_slit U))
  exact D.congr_of_eventuallyEq E

theorem raised_diff(g:ℝ)(G:0<g)(n:ℕ){u:ℂ}(U:u∈upper):
    DifferentiableAt ℂ (fun v=>invX g (raised v n)) u:=by
  have A:DifferentiableAt ℂ (fun v:ℂ=>raised v n) u:=by
    unfold raised;fun_prop
  have D:DifferentiableAt ℂ (invX g) (raised u n):=invX_differentiableAt g G (raised_pos u U.le n)
  exact DifferentiableAt.comp (f:=fun v:ℂ=>raised v n) (g:=invX g) u D A

theorem harmonic_term_diff(g:ℝ)(G:0<g)(n:ℕ){u:ℂ}(U:u∈upper):
    DifferentiableAt ℂ (fun v=>harmonicTerm g v n) u:=by
  unfold harmonicTerm
  exact (raised_diff g G n U).sub_const _

theorem tail_term_diff(g:ℝ)(G:0<g)(F:ℂ→ℂ)(D:Differentiable ℂ F)(n:ℕ){u:ℂ}(U:u∈upper):
    DifferentiableAt ℂ (fun v=>tailTerm g F v n) u:=by
  have A:=raised_diff g G n U
  exact (A.pow 2).mul ((D (invX g (raised u n))).comp u A)

theorem harmonic_inverse_holomorphic(g:ℝ)(G:0<g):
    DifferentiableOn ℂ (harmonicInverse g) upper:=by
  intro u U
  let R:ℝ:=‖u‖+1
  let V:=upper∩ball (0:ℂ) R
  have VO:IsOpen V:=upper_open.inter isOpen_ball
  have UV:u∈V:=⟨U,by simp [R,mem_ball,dist_zero_right]⟩
  have H:Summable (fun n:ℕ=>(2*g^2+g*(1+R))/((n:ℝ)+1)^2):=by
    have A:Summable (fun n:ℕ=>1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by decide)
    simpa only [Nat.cast_add,Nat.cast_one,mul_one_div] using
      (((summable_nat_add_iff 1).2 A).mul_left (2*g^2+g*(1+R)))
  have L:DifferentiableOn ℂ (harmonicInverse g) V:=by
    unfold harmonicInverse
    apply DifferentiableOn.neg
    apply Complex.differentiableOn_tsum_of_summable_norm H
      (U:=V) (fun n v vv=>(harmonic_term_diff g G n vv.1).differentiableWithinAt) VO
    intro n v vv
    have A:‖I-v‖≤1+R:=by
      calc
       _≤‖I‖+‖v‖:=norm_sub_le _ _
       _≤_:=by rw [norm_I];gcongr;exact (by simpa [mem_ball,dist_zero_right] using vv.2 : ‖v‖<R).le
    exact (harmonic_term_bound g G v vv.1.le n).trans (by gcongr)
  exact ((L u UV).differentiableAt (VO.mem_nhds UV)).differentiableWithinAt

theorem tail_inverse_holomorphic(g:ℝ)(G:0<g)(F:ℂ→ℂ)(D:Differentiable ℂ F):
    DifferentiableOn ℂ (tailInverse g F) upper:=by
  obtain ⟨M,B⟩:=(isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn D.continuous.continuousOn
  have P:0≤M:=le_trans (norm_nonneg _) (B 0 (by simp))
  have A:Summable (fun n:ℕ=>1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by decide)
  have H:Summable (fun n:ℕ=>(4*g^2*M)/((n:ℝ)+1)^2):=by
    simpa only [Nat.cast_add,Nat.cast_one,mul_one_div] using
      (((summable_nat_add_iff 1).2 A).mul_left (4*g^2*M))
  unfold tailInverse
  apply DifferentiableOn.neg
  apply Complex.differentiableOn_tsum_of_summable_norm H
    (fun n u U=>(tail_term_diff g G F D n U).differentiableWithinAt) upper_open
  intro n u U
  let w:=invX g (raised u n)
  have V:=invX_raised_bound g G u U.le n
  have W:‖w‖≤1:=invX_le_one g G _ (raised_pos u U.le n)
  have R:‖F w‖≤M:=B _ (by simpa [mem_closedBall,dist_zero_right] using W)
  change ‖w^2*F w‖≤_
  rw [norm_mul,norm_pow]
  calc
    _≤(2*g/((n:ℝ)+1))^2*M:=by gcongr
    _=_:=by field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring

#print axioms harmonic_inverse_holomorphic
#print axioms tail_inverse_holomorphic
end AdS5CFT4.Perturbative.QSC.SmallSpin
