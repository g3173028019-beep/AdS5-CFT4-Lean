import AdS5CFT4.Perturbative.QSCSmallSpinLaurentBessel
import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Actual odd Laurent projections of sinh(2pi u) at finite g.
Both positive and negative projections converge absolutely,
and the positive projection is entire in the uniformizing
coordinate by genuine local uniform convergence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex Set Metric
open scoped Topology

def fullPlus(c:ℝ)(z:ℂ):ℂ:=∑'k:ℕ,Icoeff c k*z^k
def oddPlus(c:ℝ)(z:ℂ):ℂ:=∑'k:ℕ,Icoeff c (2*k+1)*z^(2*k+1)
def oddMinus(c:ℝ)(z:ℂ):ℂ:=oddPlus c z⁻¹

theorem odd_abs(c:ℝ)(z:ℂ)(C:0<c):Summable (fun k:ℕ=>‖Icoeff c (2*k+1)*z^(2*k+1)‖):=by
  by_cases Z:z=0
  · subst z
    have E:(fun k:ℕ=>‖Icoeff c (2*k+1)*(0:ℂ)^(2*k+1)‖)=fun _=>0:=by
      funext k
      simp [show 2*k+1≠0 by omega]
    rw [E]
    exact summable_zero
  · exact (positive_abs c z C Z).comp_injective (i:=fun k:ℕ=>2*k+1) (by intro a b E;dsimp at E;omega)

theorem sym_generation(c:ℝ)(z:ℂ)(C:0<c)(Z:z≠0):
    Complex.exp ((c:ℂ)*(z+z⁻¹))=fullPlus c z+fullPlus c z⁻¹-Icoeff c 0:=by
  rw [laurent_generation c z C Z]
  have A:Summable (fun k:ℕ=>Icoeff c k*(z⁻¹)^k):=(positive_abs c z⁻¹ C (inv_ne_zero Z)).of_norm
  have B:=A.tsum_eq_zero_add
  simp only [pow_zero,mul_one] at B
  unfold fullPlus
  rw [B]
  ring

def evenPlus(c:ℝ)(z:ℂ):ℂ:=∑'k:ℕ,Icoeff c (2*k)*z^(2*k)

theorem fullPlus_split(c:ℝ)(z:ℂ)(C:0<c)(Z:z≠0):
    fullPlus c z=evenPlus c z+oddPlus c z:=by
  have A:Summable (fun k:ℕ=>Icoeff c (2*k)*z^(2*k)):=
    (positive_abs c z C Z).of_norm.comp_injective (i:=fun k:ℕ=>2*k) (by intro a b E;dsimp at E;omega)
  exact (tsum_even_add_odd A (odd_abs c z C).of_norm).symm

theorem evenPlus_neg(c:ℝ)(z:ℂ):evenPlus c (-z)=evenPlus c z:=by
  apply tsum_congr
  intro k
  rw [((show Even (2*k) from ⟨k,by omega⟩)).neg_pow]

theorem oddPlus_neg(c:ℝ)(z:ℂ):oddPlus c (-z)= -oddPlus c z:=by
  unfold oddPlus
  rw [←tsum_neg]
  apply tsum_congr
  intro k
  rw [((show Odd (2*k+1) from ⟨k,rfl⟩)).neg_pow]
  ring

theorem full_reflect(c:ℝ)(z:ℂ)(C:0<c)(Z:z≠0):
    fullPlus c z-fullPlus c (-z)=2*oddPlus c z:=by
  rw [fullPlus_split c z C Z,fullPlus_split c (-z) C (neg_ne_zero.mpr Z),
    evenPlus_neg,oddPlus_neg]
  ring

theorem sinh_projection(c:ℝ)(z:ℂ)(C:0<c)(Z:z≠0):
    Complex.sinh ((c:ℂ)*(z+z⁻¹))=oddPlus c z+oddMinus c z:=by
  unfold Complex.sinh oddMinus
  rw [sym_generation c z C Z,show -((c:ℂ)*(z+z⁻¹))=(c:ℂ)*((-z)+(-z)⁻¹) by simp;ring]
  rw [sym_generation c (-z) C (neg_ne_zero.mpr Z),inv_neg]
  have A:=full_reflect c z C Z
  have B:=full_reflect c z⁻¹ C (inv_ne_zero Z)
  linear_combination A/2+B/2

theorem oddPlus_entire(c:ℝ)(C:0<c):Differentiable ℂ (oddPlus c):=by
  intro z
  let R:ℝ:=‖z‖+1
  have RP:0<R:=by dsimp [R];positivity
  let U:Set ℂ:=ball 0 R
  have M:z∈U:=by dsimp [U,R];rw [mem_ball,dist_zero_right];linarith
  have A:Summable (fun k:ℕ=>‖Icoeff c (2*k+1)*(R:ℂ)^(2*k+1)‖):=odd_abs c R C
  have H:DifferentiableOn ℂ (oddPlus c) U:=by
    unfold oddPlus
    apply Complex.differentiableOn_tsum_of_summable_norm A
    · intro k; exact ((differentiable_const (Icoeff c (2*k+1))).mul (differentiable_id.pow _)).differentiableOn
    · exact isOpen_ball
    · intro k w W
      rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos RP]
      have B:‖w‖<R:=by simpa [U,mem_ball,dist_zero_right] using W
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) B.le _) (norm_nonneg _)
  exact (H z M).differentiableAt (isOpen_ball.mem_nhds M)

#print axioms sinh_projection
#print axioms oddPlus_entire
end AdS5CFT4.Perturbative.QSC.SmallSpin
