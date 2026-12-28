import AdS5CFT4.Perturbative.HexagonSteinmannChannels

/-! Selected actual overlapping discontinuity of the quadratic
exponentiated one-loop term. The two-loop BDS-like coefficient
E^(2)=R_6^(2)−2ζ₂ E^(1)+(E^(1))²/2 from Eq.13 must cancel this
if it obeys Steinmann. This is an independent necessary compensation,
not a derivation of the full two-loop remainder or all-order causality. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HexagonSteinmann
open Real Complex
set_option backward.isDefEq.respectTransparency false

theorem square_cross(f:ℂ→ℂ→ℂ)(B C:ℂ)
    (H:discC (discB f) B C=0):
    discC (discB (fun b c=> (f b c)^2/2)) B C=discB f B C*discC f B C:=by
  have E:f (B+period) (C+period)=f (B+period) C+f B (C+period)-f B C:=by
    unfold discC discB at H
    linear_combination H
  unfold discC discB
  dsimp only
  rw [E]
  ring

def coeffTwo(R F:ℂ→ℂ→ℂ)(B C:ℂ):ℂ:=
  R B C-(((2*(π^2/6):ℝ):ℂ))*F B C+(F B C)^2/2

theorem required_compensation(R:ℂ→ℂ→ℂ)(cu cv cw A B C:ℂ)
    (H:discC (discB (coeffTwo R (Eone cu cv cw A))) B C=0):
    discC (discB R) B C= -(discB (Eone cu cv cw A) B C*discC (Eone cu cv cw A) B C):=by
  have V:=actual_steinmann_BC cu cv cw A B C
  have W:=square_cross (Eone cu cv cw A) B C V
  unfold coeffTwo at H
  unfold discC discB at H V W ⊢
  dsimp only at H V W ⊢
  linear_combination H-W+(((2*(π^2/6):ℝ):ℂ))*V

def sample:ℂ→ℂ→ℂ:=Eone 0 0 0 (-1)

theorem sample_discB:discB sample (-1) (-1)= -2*period*ell (-2):=by
  unfold sample
  rw [discB_one]
  norm_num [varg,warg]
  ring

theorem sample_discC:discC sample (-1) (-1)= -2*period*ell (-2):=by
  unfold sample
  rw [discC_one]
  norm_num [uarg,warg]
  ring

theorem ell_sample_nonzero:ell (-2)≠0:=by
  have P:0<Real.exp (-2):=Real.exp_pos _
  have Q:Real.exp (-2)<1:=Real.exp_lt_one_iff.mpr (by norm_num)
  have R:0<1-Real.exp (-2):=sub_pos.mpr Q
  have L:Real.log (1-Real.exp (-2))<0:=Real.log_neg R (by linarith)
  unfold ell
  rw [show (-2:ℂ)=((-2:ℝ):ℂ) by norm_num,←Complex.ofReal_exp,
    show (1:ℂ)-(Real.exp (-2):ℂ)=((1-Real.exp (-2):ℝ):ℂ) by push_cast;rfl,
    ←Complex.ofReal_log R.le]
  exact Complex.ofReal_ne_zero.mpr L.ne

theorem period_nonzero:period≠0:=by
  unfold period
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero

/-- At the selected real chart point the one-loop square alone is not
a Steinmann function. This uses actual nonzero branch increments. -/
theorem actual_square_violation:
    discC (discB (fun b c=>(sample b c)^2/2)) (-1) (-1)≠0:=by
  rw [square_cross sample (-1) (-1) (actual_steinmann_BC 0 0 0 (-1) (-1) (-1)),sample_discB,sample_discC]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) period_nonzero) ell_sample_nonzero)
    (mul_ne_zero (mul_ne_zero (by norm_num) period_nonzero) ell_sample_nonzero)

theorem actual_nonzero_remainder_requirement(R:ℂ→ℂ→ℂ)
    (H:discC (discB (coeffTwo R sample)) (-1) (-1)=0):
    discC (discB R) (-1) (-1)≠0:=by
  rw [required_compensation R 0 0 0 (-1) (-1) (-1) H]
  change -(discB sample (-1) (-1)*discC sample (-1) (-1))≠0
  rw [←square_cross sample (-1) (-1) (actual_steinmann_BC 0 0 0 (-1) (-1) (-1))]
  exact neg_ne_zero.mpr actual_square_violation

#print axioms actual_square_violation
#print axioms required_compensation
#print axioms actual_nonzero_remainder_requirement
end AdS5CFT4.Perturbative.HexagonSteinmann
