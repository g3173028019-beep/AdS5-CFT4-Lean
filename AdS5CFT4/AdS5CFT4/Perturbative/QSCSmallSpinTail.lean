import AdS5CFT4.Perturbative.QSCSmallSpinLaurentOdd
/-! Actual finite Laurent-head subtraction and regular entire
tail at the inverse Zhukovsky coordinate. Its nonzero constant
coefficient gives the controlled physical large-u asymptotics. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex Set Metric Finset Filter
open scoped Topology

def oddHead(c:ℝ)(j:ℕ)(w:ℂ):ℂ:=∑ k ∈ range j,Icoeff c (2*k+1)*w^(2*k+1)
def oddTail(c:ℝ)(j:ℕ)(w:ℂ):ℂ:=∑'k:ℕ,Icoeff c (2*(k+j)+1)*w^(2*(k+j)+1)
def tailRegular(c:ℝ)(j:ℕ)(w:ℂ):ℂ:=∑'k:ℕ,Icoeff c (2*(k+j)+1)*w^(2*k)

theorem head_tail(c:ℝ)(j:ℕ)(w:ℂ)(C:0<c):
    oddPlus c w=oddHead c j w+oddTail c j w:=by
  unfold oddPlus oddHead oddTail
  exact ((odd_abs c w C).of_norm.sum_add_tsum_nat_add j).symm

theorem oddTail_factored(c:ℝ)(j:ℕ)(w:ℂ):
    oddTail c j w=w^(2*j+1)*tailRegular c j w:=by
  unfold oddTail tailRegular
  rw [←tsum_mul_left]
  apply tsum_congr
  intro k
  rw [show 2*(k+j)+1=(2*j+1)+2*k by omega,pow_add]
  ring

theorem tailRegular_abs(c:ℝ)(j:ℕ)(w:ℂ)(C:0<c):
    Summable (fun k:ℕ=>‖Icoeff c (2*(k+j)+1)*w^(2*k)‖):=by
  by_cases Z:w=0
  · subst w
    have E:(fun k:ℕ=>‖Icoeff c (2*(k+j)+1)*(0:ℂ)^(2*k)‖)=
        fun k:ℕ=>if k=0 then ‖Icoeff c (2*j+1)‖ else 0:=by
      funext k
      by_cases K:k=0
      · subst k;simp
      · simp [K,show 2*k≠0 by omega]
    rw [E]
    exact (hasSum_ite_eq _ _).summable
  · have A:Summable (fun k:ℕ=>‖Icoeff c (2*(k+j)+1)*w^(2*(k+j)+1)‖):=
      (odd_abs c w C).comp_injective (i:=fun k:ℕ=>k+j) (by intro a b E;dsimp at E;omega)
    have B:=A.div_const ‖w^(2*j+1)‖
    apply B.congr
    intro k
    rw [show 2*(k+j)+1=2*k+(2*j+1) by omega,pow_add,←mul_assoc,norm_mul,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (pow_ne_zero _ Z))]

theorem tailRegular_entire(c:ℝ)(j:ℕ)(C:0<c):Differentiable ℂ (tailRegular c j):=by
  intro z
  let R:ℝ:=‖z‖+1
  have RP:0<R:=by dsimp [R];positivity
  let U:Set ℂ:=ball 0 R
  have M:z∈U:=by dsimp [U,R];rw [mem_ball,dist_zero_right];linarith
  have A:Summable (fun k:ℕ=>‖Icoeff c (2*(k+j)+1)*(R:ℂ)^(2*k)‖):=tailRegular_abs c j R C
  have H:DifferentiableOn ℂ (tailRegular c j) U:=by
    unfold tailRegular
    apply Complex.differentiableOn_tsum_of_summable_norm A
    · intro k;exact ((differentiable_const (Icoeff c (2*(k+j)+1))).mul (differentiable_id.pow _)).differentiableOn
    · exact isOpen_ball
    · intro k w W
      rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos RP]
      have B:‖w‖<R:=by simpa [U,mem_ball,dist_zero_right] using W
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) B.le _) (norm_nonneg _)
  exact (H z M).differentiableAt (isOpen_ball.mem_nhds M)

theorem tailRegular_zero(c:ℝ)(j:ℕ):tailRegular c j 0=Icoeff c (2*j+1):=by
  unfold tailRegular
  have E:(fun k:ℕ=>Icoeff c (2*(k+j)+1)*(0:ℂ)^(2*k))=
      fun k:ℕ=>if k=0 then Icoeff c (2*j+1) else 0:=by
    funext k
    by_cases K:k=0
    · subst k;simp
    · simp [K,show 2*k≠0 by omega]
  rw [E,tsum_ite_eq]

theorem tail_atZero(c:ℝ)(j:ℕ)(C:0<c):
    Tendsto (tailRegular c j) (𝓝 0) (𝓝 (Icoeff c (2*j+1))):=by
  simpa only [tailRegular_zero] using (tailRegular_entire c j C 0).continuousAt.tendsto

#print axioms head_tail
#print axioms tail_atZero
end AdS5CFT4.Perturbative.QSC.SmallSpin
