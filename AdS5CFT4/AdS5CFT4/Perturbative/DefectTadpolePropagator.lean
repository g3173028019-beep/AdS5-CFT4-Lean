import Mathlib

/-! The actual coincident off-diagonal scalar propagator combination
in planar rank-jump D3-D5, starting with the dimensionally-regularized
propagator jet in arXiv:1611.04603 Eq.(5.3) and the color projectors
Eq.(4.33),(4.35). The regulated Bessel integral evaluation and
projector origin are physical inputs, the weighted combination,
digamma shifts, and cancellation are not. k≥2 avoids the lower
exceptional mass branch. Remove the common gYM²/(32π² z²). -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectKonishi
open Complex

def propJet(a:ℂ)(common:ℂ):ℂ :=
  a*(a-1)*(2*(common+digamma a)-1)-1

def realA(k:ℝ):ℂ := ((k+1)/2:ℝ)

def diagProp(k:ℝ)(common:ℂ):ℂ :=
  ((realA k)*propJet (realA k-1) common+
    (realA k-1)*propJet (realA k+1) common)/(k:ℂ)-propJet (realA k) common

def skewProp(k:ℝ)(common:ℂ):ℂ :=
  (propJet (realA k-1) common-propJet (realA k+1) common)/(k:ℂ)

theorem realA_re(k:ℝ):(realA k).re=(k+1)/2:=by simp [realA]
theorem realA_prev_re(k:ℝ):(realA k-1).re=(k-1)/2:=by simp [realA];ring

theorem prev_nonpole(k:ℝ)(hk:2≤k):∀n:ℕ,realA k-1≠-(n:ℂ):=by
  intro n E
  have J:=congrArg Complex.re E
  simp only [realA_prev_re,neg_re,natCast_re] at J
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem center_nonpole(k:ℝ)(hk:2≤k):∀n:ℕ,realA k≠-(n:ℂ):=by
  intro n E
  have J:=congrArg Complex.re E
  simp only [realA_re,neg_re,natCast_re] at J
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem prev_digamma(k:ℝ)(hk:2≤k):
    digamma (realA k-1)=digamma (realA k)-(realA k-1)⁻¹:=by
  have H:=digamma_apply_add_one (realA k-1) (prev_nonpole k hk)
  rw [sub_add_cancel] at H
  linear_combination -H

theorem next_digamma(k:ℝ)(hk:2≤k):
    digamma (realA k+1)=digamma (realA k)+(realA k)⁻¹:=
  digamma_apply_add_one _ (center_nonpole k hk)

private theorem shifted_prop_combo (a c d:ℂ) (A:a≠0)(P:a-1≠0)(K:2*a-1≠0) :
    let m:= (a-1)*(a-2)*(2*(c+d-(a-1)⁻¹)-1)-1
    let z:= a*(a-1)*(2*(c+d)-1)-1
    let p:= (a+1)*a*(2*(c+d+a⁻¹)-1)-1
    (a*m+(a-1)*p)/(2*a-1)-z=2 ∧ (m-p)/(2*a-1) = -4*(c+d) := by
  dsimp
  constructor
  · apply (sub_eq_iff_eq_add).mpr
    apply (div_eq_iff K).mpr
    field_simp [A,P] <;> ring
  · apply (div_eq_iff K).mpr
    field_simp [A,P] <;> ring

theorem actual_prop_combinations(k:ℝ)(hk:2≤k)(common:ℂ):
    diagProp k common=2 ∧
    skewProp k common= -4*(common+digamma (realA k)):=by
  have A:realA k≠0:=by simpa only [Nat.cast_zero,neg_zero] using center_nonpole k hk 0
  have P:realA k-1≠0:=by simpa only [Nat.cast_zero,neg_zero] using prev_nonpole k hk 0
  have C:(k:ℂ)=2*realA k-1:=by unfold realA;push_cast;ring
  have S:2*realA k-1≠0:=by rw [←C];exact_mod_cast (show k≠0 by linarith)
  have H:=shifted_prop_combo (realA k) common (digamma (realA k)) A P S
  dsimp at H
  unfold diagProp skewProp propJet
  rw [prev_digamma k hk,next_digamma k hk,C]
  constructor
  · convert H.1 using 1 <;> ring
  · convert H.2 using 1 <;> ring

#print axioms actual_prop_combinations
end AdS5CFT4.Perturbative.DefectKonishi
