import AdS5CFT4.Localization.MovingBarnesRiemann
import Mathlib.MeasureTheory.Constructions.Polish.Basic
/-! Minimal pure analytic extraction of the original Matsubara
bounds from DGWThreeMassModes and MassStrongPlanar, with no rank
model imported. Original J remains exactly MassLaplacianKernel.J.
The old source definitions have not been modified. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.MovingBarnes
open MassKernel MassLaplacianKernel
theorem term_abs(j:ℕ)(x:ℝ):|term j x|≤3*x^2/(p j)^3:=by
  have P:=p_pos j
  have Q:0<p j^2+x^2:=by positivity
  unfold term
  rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0≤3*p j^3*x^2),
    abs_of_pos (pow_pos Q 4)]
  have B:|p j^2-x^2|≤p j^2+x^2:=abs_le.2 ⟨by nlinarith only [sq_nonneg (p j)],by nlinarith only [sq_nonneg x]⟩
  calc
    _≤3*p j^3*x^2*(p j^2+x^2)/(p j^2+x^2)^4:=by gcongr
    _=3*x^2*(p j^3/(p j^2+x^2)^3):=by field_simp [Q.ne']
    _≤3*x^2*(1/p j^3):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_div_iff₀ (pow_pos Q _) (pow_pos P _)).2
      have h:=pow_le_pow_left₀ (sq_nonneg (p j)) (le_add_of_nonneg_right (sq_nonneg x)) 3
      convert h using 1 <;>ring
    _=_:=by ring

theorem J_abs(x:ℝ):|J x|≤3*x^2*moment 3:=by
  let a:=fun j:ℕ↦3*x^2*(1/p j^3)
  have S:HasSum a (3*x^2*moment 3):=(sum_moment (by decide:1 < 3)).hasSum.mul_left _
  have H:=as_sum x
  have L:=hasSum_le (f:=fun j↦-a j) (g:=fun j↦term j x)
    (fun j↦(abs_le.mp (show |term j x|≤a j by convert term_abs j x using 1;unfold a;ring)).1) S.neg H
  have R:=hasSum_le (f:=fun j↦term j x) (g:=a)
    (fun j↦(abs_le.mp (show |term j x|≤a j by convert term_abs j x using 1;unfold a;ring)).2) H S
  exact abs_le.2 ⟨L,R⟩
theorem J_measurable:Measurable J:=by
  have E:J=fun x:ℝ↦∑'j:ℕ,term j x:=funext fun x↦(as_sum x).tsum_eq.symm
  rw [E]
  apply Measurable.tsum
  intro j
  unfold term
  fun_prop
theorem J_zero:J 0=0:=by rw [←(as_sum 0).tsum_eq];simp [term]


theorem J_even(x:ℝ):J (-x)=J x:=by
  rw [←(as_sum (-x)).tsum_eq,←(as_sum x).tsum_eq]
  congr 1
  funext j
  simp [term]
theorem J_abs_argument(x:ℝ):J |x|=J x:=by
  by_cases H:0 ≤ x
  · rw [abs_of_nonneg H]
  · rw [abs_of_neg (lt_of_not_ge H),J_even]

theorem J_uniform_bound(x:ℝ):|J x|≤193+3*MassKernel.moment 3:=by
  have M:0 ≤ MassKernel.moment 3:=tsum_nonneg (fun j↦by have H:=p_pos j;positivity)
  by_cases H:|x|≤1
  · have B: x^2≤1:=by
      have L:=pow_le_pow_left₀ (abs_nonneg x) H 2
      simpa [sq_abs] using L
    apply (J_abs x).trans
    nlinarith only [mul_nonneg M (sub_nonneg.mpr B)]
  · have X:1 < |x| :=lt_of_not_ge H
    let h:= (|x|)⁻¹
    have P:0 < h:=by unfold h;positivity
    have Q:h≤1:=by unfold h;exact inv_le_one_of_one_le₀ X.le
    have E:1/h=|x|:=by unfold h;rw [one_div,inv_inv]
    have A:=true_strong_error h P
    rw [E,J_abs_argument] at A
    have B:96*h*(1+h)≤192:=by
      calc 96*h*(1+h)≤(96:ℝ)*1*(1+1):=by gcongr
           _=_:=by norm_num
    have C:=abs_le.mp (A.trans B)
    exact abs_le.2 ⟨by linarith,by linarith⟩


theorem uniform_far(ε:ℝ)(E:0<ε):∃R>0,∀x,R≤|x|→|J x-1/4|<ε:=by
  have H:=Metric.tendsto_nhds.mp J_positive_infty ε E
  obtain ⟨R,A⟩:=eventually_atTop.1 H
  refine ⟨max 1 R,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro x hx
  have V:=A |x| ((le_max_right _ _).trans hx)
  simpa [Real.dist_eq,J_abs_argument] using V
#print axioms J_measurable
#print axioms J_uniform_bound
#print axioms uniform_far
end AdS5CFT4.Localization.MovingBarnes
