import AdS5CFT4.Perturbative.QSCSmallSpinHarmonicInverse
import AdS5CFT4.Perturbative.QSCSmallSpinMuSources

/-! Actual convergent shift inverse for the remaining measured
twist-two NLO QSC sources. The Bessel tails are entire in the
inverse coordinate, hence bounded on the actual unit disk. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex Filter Metric
set_option backward.isDefEq.respectTransparency false

theorem regB_cont(c:ℝ)(C:0<c):Continuous (regB c):=by
  unfold regB
  exact continuous_const.add ((continuous_id.pow 2).mul (tailRegular_entire c 1 C).continuous)

theorem Arem_cont(c:ℝ)(C:0<c):Continuous (Arem c):=by
  unfold Arem
  exact continuous_id.mul ((tailRegular_entire c 2 C).continuous.add (regB_cont c C))

theorem Brem_cont(c:ℝ)(C:0<c):Continuous (Brem c):=by
  unfold Brem
  exact (continuous_const.mul continuous_id).mul (tailRegular_entire c 1 C).continuous

theorem Crem_cont(c:ℝ)(C:0<c):Continuous (Crem c):=by
  unfold Crem
  exact ((continuous_id.pow 2).mul (((regB_cont c C).pow 2).sub
    ((tailRegular_entire c 1 C).continuous.pow 2))).add (continuous_const.mul (regB_cont c C))

theorem Drem_cont(c:ℝ)(C:0<c):Continuous (Drem c):=by
  unfold Drem
  exact continuous_id.mul ((tailRegular_entire c 2 C).continuous.sub (regB_cont c C))

def tailTerm(g:ℝ)(F:ℂ→ℂ)(u:ℂ)(n:ℕ):ℂ:=
  let w:=invX g (raised u n)
  w^2*F w

theorem tail_term_summable(g:ℝ)(G:0<g)(F:ℂ→ℂ)(C:Continuous F)(u:ℂ)(U:1≤u.im):
    Summable (fun n=>‖tailTerm g F u n‖):=by
  obtain ⟨M,B⟩:=(isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn C.continuousOn
  have P:0≤M:=le_trans (norm_nonneg _) (B 0 (by simp))
  have A:Summable (fun n:ℕ=>1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by decide)
  have H:Summable (fun n:ℕ=>(4*g^2*M)/((n:ℝ)+1)^2):=by
    simpa only [Nat.cast_add,Nat.cast_one,mul_one_div] using
      (((summable_nat_add_iff 1).2 A).mul_left (4*g^2*M))
  apply H.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro n
  let w:=invX g (raised u n)
  have V:=invX_raised_bound g G u U n
  have W:‖w‖≤1:=invX_le_one g G _ (raised_pos u U n)
  have R:‖F w‖≤M:=B _ (by simpa [mem_closedBall,dist_zero_right] using W)
  change ‖w^2*F w‖≤_
  rw [norm_mul,norm_pow]
  calc
    _≤(2*g/((n:ℝ)+1))^2*M:=by gcongr
    _=_:=by field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring

def tailInverse(g:ℝ)(F:ℂ→ℂ)(u:ℂ):ℂ:= -(∑'n,tailTerm g F u n)

theorem tail_inverse_shift(g:ℝ)(G:0<g)(F:ℂ→ℂ)(C:Continuous F)(u:ℂ)(U:1≤u.im):
    tailInverse g F (u+I)-tailInverse g F u=(invX g u)^2*F (invX g u):=by
  have U':1≤(u+I).im:=by simp [Complex.add_im];linarith
  have E:∀n:ℕ,tailTerm g F u (n+1)=tailTerm g F (u+I) n:=by
    intro n
    unfold tailTerm
    rw [raised_add]
  have H:tailTerm g F u 0=(invX g u)^2*F (invX g u):=by simp [tailTerm,raised]
  unfold tailInverse
  rw [(tail_term_summable g G F C u U).of_norm.tsum_eq_zero_add,H]
  simp_rw [E]
  ring

#print axioms tail_term_summable
#print axioms tail_inverse_shift
end AdS5CFT4.Perturbative.QSC.SmallSpin
