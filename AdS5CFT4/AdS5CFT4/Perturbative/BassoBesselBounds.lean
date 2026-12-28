import AdS5CFT4.Perturbative.BassoBesselContour
/-! # Uniform semiclassical control of the exact slope recurrence
A backward-invariant interval for the genuine positive Bessel ratio.
Its base at arbitrarily high order follows from the actual series, not a
boundary condition on a continued fraction. The resulting additive error
on the total slope is ≤1/J, uniformly in the coupling. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Basso
open Real
open AdS5CFT4.Localization.ChiralBesselRecurrence
set_option linter.unusedSimpArgs false
def v (J:ℕ) (L:ℝ):=L*bessel (J+1) L/bessel J L
def h (L x:ℝ):=√(x^2+L^2)-x
theorem hpos {L:ℝ} (LL:0<L) {x:ℝ} (X:0≤x):0<h L x:=by
  have R:=Real.sq_sqrt (by positivity: 0≤x^2+L^2)
  have P:=Real.sqrt_nonneg (x^2+L^2);unfold h
  by_contra! F;nlinarith [sq_le_sq₀ P X |>.mpr (by linarith:√(x^2+L^2)≤x)]
theorem hroot {L:ℝ} (LL:0<L) {x:ℝ} (X:0≤x): h L x=L^2/(2*x+h L x):=by
  apply (eq_div_iff (show 2*x+h L x≠0 by positivity [hpos LL X])).mpr
  unfold h;nlinarith [Real.sq_sqrt (by positivity:0≤x^2+L^2)]
theorem h_lip {x y:ℝ} (X:0≤x) (Y:x≤y) (L:ℝ): h L x-h L y≤y-x:=by
  have Q: x^2+L^2≤y^2+L^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr Y) (show 0≤y+x by linarith)]
  unfold h;linarith [Real.sqrt_le_sqrt Q]
theorem vpos (j:ℕ) {L:ℝ} (LL:0<L):0<v j L:=div_pos (mul_pos LL (first_term_pos _ LL)) (first_term_pos _ LL)
theorem v_step (j:ℕ) {L:ℝ} (LL:0<L):v j L=L^2/(2*(j+1)+v (j+1) L):=by
  have K:=mode_rec j (show 0<L^2/4 by positivity)
  rw [show L^2/4=(L/2)^2 by ring,Real.sqrt_sq (by positivity:0≤L/2)] at K
  change _=AdS5CFT4.Localization.ChiralEdgeLimit.edgeI _ _-_ at K
  rw [←show L^2/4=(L/2)^2 by ring] at K
  change bessel (j+2) L=bessel j L-((j:ℝ)+1)/(L/2)*bessel (j+1) L at K
  have T:=vpos (j+1) LL
  apply (eq_div_iff (by positivity)).mpr
  unfold v
  field_simp [LL.ne',(first_term_pos (j+1) LL).ne',(first_term_pos j LL).ne'] at K ⊢
  linear_combination K

theorem coarse (j:ℕ) {L:ℝ} (LL:0<L):v j L≤L^2/(2*(j+1)):=by
  rw [v_step _ LL]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity);linarith [vpos (j+1) LL]

theorem tail_upper (j:ℕ) {L:ℝ} (LL:0<L) (Y:L^2≤j):v j L≤h L j:=by
  apply (coarse _ LL).trans
  rw [hroot LL (Nat.cast_nonneg j)]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [hpos LL (Nat.cast_nonneg j)])
  have M:√((j:ℝ)^2+L^2)≤j+2:=(sqrt_le_iff).mpr ⟨by positivity,by nlinarith [Nat.cast_nonneg (α:=ℝ) j]⟩
  unfold h;linarith

theorem branch_lower (j:ℕ) {L:ℝ} (LL:0<L) (U:v (j+1) L≤h L (j+1)): h L (j+1)≤v j L:=by
  rw [hroot LL (by positivity:0≤(j:ℝ)+1),v_step j LL]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [vpos (j+1) LL]);linarith

theorem bounds (j:ℕ) {L:ℝ} (LL:0<L):h L (j+1)≤v j L ∧ v j L≤h L j:=by
  obtain ⟨M,HM⟩:=exists_nat_ge (L^2+j)
  have JM:j≤M:=by exact_mod_cast (show (j:ℝ)≤M by linarith [sq_nonneg L])
  have U:L^2≤(M:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) j]
  clear HM
  induction JM using Nat.decreasingInduction with
  | self =>
    have W:=tail_upper (M+1) LL (by push_cast;linarith);push_cast at W
    exact ⟨branch_lower _ LL W,tail_upper _ LL U⟩
  | of_succ k _ H =>
    push_cast at H
    refine ⟨branch_lower k LL H.2,?_⟩
    rw [v_step k LL,hroot LL (Nat.cast_nonneg k)]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [hpos LL (Nat.cast_nonneg k)])
    have E:=h_lip (Nat.cast_nonneg k) (show (k:ℝ)≤k+1+1 by linarith) L
    linarith [H.1]

theorem uniform_error (j:ℕ) {L:ℝ} (LL:0<L):
    0≤h L j-v j L ∧ h L j-v j L≤1:=by
  obtain ⟨A,B⟩:=bounds j LL;refine ⟨sub_nonneg.mpr B,?_⟩
  linarith [h_lip (Nat.cast_nonneg j) (show (j:ℝ)≤j+1 by linarith) L]
end AdS5CFT4.Perturbative.Basso
#print axioms AdS5CFT4.Perturbative.Basso.uniform_error
