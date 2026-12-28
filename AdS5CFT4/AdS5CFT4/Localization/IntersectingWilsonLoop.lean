import AdS5CFT4.Localization.IntersectingWilsonContinuity
import AdS5CFT4.Localization.DefectResponse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! The supplied physical loop equation is Giombi--Komatsu
arXiv:2003.04460 §3.2.1 (3.28): for normalized traces its
coefficient is −4πg² with g=√λ/(4π), as follows by dividing the
unnormalized equation by N. Equation (3.29) prints g without
the square; (3.30) has the squared coefficient. Along fixed
sum A₁+A₂=2h, d=A₁−A₂, the actual d derivative therefore
equals −λ/(8π) times the reconnected pair. The physical
coalescence gives the doubly-wound ordinary circle.
The following constructs the unique continuous characteristic
solution from the genuine pair Gaussian integral and actual
finite-rank circular Laguerre observable. -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.IntersectingWilson
open SphereBridge

def wound(N:ℕ)(A h lam:ℝ):ℝ:=circleU N (16*lam*h*(A-h)/A^2)
def crossed(N:ℕ)(A h lam g d:ℝ):ℝ:=
    wound N A h lam-lam/(2*A)*∫s in 0..d,pair N A h g s
lemma normalization{N:ℕ}(N0:0<N)(g u:ℝ):
    (-4*π*g^2/(N:ℝ))*((N:ℝ)^2*u)/(N:ℝ)= -4*π*g^2*u:=by
  have E:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  field_simp [E]
lemma physical_coefficient(g:ℝ):-(4*π*g)^2/(2*(4*π))=-(4*π*g^2)/2:=by
  field_simp [pi_ne_zero]
theorem actual_diagonal(N:ℕ){A h lam:ℝ}(L:0≤lam)(H:0≤h)(J:h≤A)(g:ℝ):
    crossed N A h lam g 0=sourceLoop N (16*lam*h*(A-h)/A^2/(4*N)):=by
  simp [crossed,wound,circleU_eq _ (by positivity:0≤16*lam*h*(A-h)/A^2)]
theorem primitive_i(N:ℕ)[NeZero N]{A h g d:ℝ}(A0:0<A)(D:0≤d)(E:d≤maxSeparate A h):
    IntervalIntegrable (pair N A h g) volume 0 d:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le D]
  exact (moving_pair_continuous N A0).mono (Icc_subset_Icc le_rfl E)
theorem crossed_cont(N:ℕ)[NeZero N]{A h lam g:ℝ}(A0:0<A)(H:0≤h)(J:h≤A):
    ContinuousOn (crossed N A h lam g) (Icc 0 (maxSeparate A h)):=by
  have D:0≤maxSeparate A h:=by unfold maxSeparate;exact mul_nonneg (by norm_num) (le_min H (sub_nonneg.mpr J))
  have I:=intervalIntegral.continuousOn_primitive_interval'
    (primitive_i N (g:=g) A0 D le_rfl) (a:=0) left_mem_uIcc
  rw [uIcc_of_le D] at I
  unfold crossed
  exact continuousOn_const.sub (I.const_mul _)
theorem crossed_D(N:ℕ)[NeZero N]{A h lam g d:ℝ}(A0:0<A)(D:0<d)(E:d<maxSeparate A h):
    HasDerivAt (crossed N A h lam g) (-(lam/(2*A))*pair N A h g d) d:=by
  have C:ContinuousAt (pair N A h g) d:=
    (moving_pair_continuous N A0 d ⟨D.le,E.le⟩).continuousAt (Icc_mem_nhds D E)
  have F:=intervalIntegral.integral_hasDerivAt_right (primitive_i N A0 D.le E.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo ((moving_pair_continuous N (g:=g) A0).mono Ioo_subset_Icc_self) d ⟨D,E⟩) C
  have G:=((F.const_mul (lam/(2*A))).const_sub (wound N A h lam))
  convert G using 1
  · rfl
  · ring
/-- A supplied one-crossing loop obeying the source PDE on this
characteristic and the genuine coalescent boundary has no freedom. -/
theorem unique_crossed(N:ℕ)[NeZero N]{A h lam g:ℝ}(A0:0<A)(H:0≤h)(J:h≤A)
    (F:ℝ→ℝ)(C:ContinuousOn F (Icc 0 (maxSeparate A h)))
    (D:∀d∈Ioo 0 (maxSeparate A h),HasDerivAt F (-(lam/(2*A))*pair N A h g d) d)
    (B:F 0=wound N A h lam):
    EqOn F (crossed N A h lam g) (Icc 0 (maxSeparate A h)):=by
  intro d R
  by_cases Z:d=0
  · subst d;simpa [crossed] using B
  have P:0<d:=lt_of_le_of_ne R.1 (Ne.symm Z)
  let f:=F-crossed N A h lam g
  have Cf:ContinuousOn f (Icc 0 d):=(C.sub (crossed_cont N A0 H J)).mono (Icc_subset_Icc le_rfl R.2)
  have Df:∀x∈Ioo 0 d,HasDerivAt f 0 x:=by
    intro x X
    have E:=D x ⟨X.1,X.2.trans_le R.2⟩
    have W:=crossed_D N (lam:=lam) (g:=g) A0 X.1 (X.2.trans_le R.2)
    simpa using E.sub W
  obtain ⟨c,Cc,Hc⟩:=exists_hasDerivAt_eq_slope f (fun _↦0) P Cf Df
  have E:f d=f 0:=by
    have T: d-(0:ℝ)≠0:=by linarith
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp Hc.symm).resolve_right T)
  have F0:f 0=0:=by simp [f,crossed,B]
  exact sub_eq_zero.mp (E.trans F0)

theorem strictly_decreases(N:ℕ)[NeZero N]{A h lam g:ℝ}(A0:0<A)(H:0≤h)(J:h≤A)(Lam:0<lam):
    StrictAntiOn (crossed N A h lam g) (Icc 0 (maxSeparate A h)):=by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (crossed_cont N A0 H J)
  rw [interior_Icc]
  intro d D
  rw [(crossed_D N A0 D.1 D.2).deriv]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos Lam (by positivity))) (pair_pos N A h g d)
#print axioms actual_diagonal
#print axioms crossed_D
#print axioms unique_crossed
#print axioms strictly_decreases
end AdS5CFT4.Localization.IntersectingWilson
