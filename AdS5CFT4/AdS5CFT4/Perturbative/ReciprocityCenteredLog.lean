import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Controlled centered logarithm deficit.
With y=n+1 and z=1/(2y), the exact increment entering the harmonic
number centered at j=n+1/2 is log((y+1/2)/(y−1/2))−1/y.
Derive its two coefficients and a uniform seventh-order remainder using
real derivative monotonicity, not formal Euler–Maclaurin truncation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Reciprocity
open Real Set
set_option linter.unusedSimpArgs false

def centerRem (z : ℝ) := Real.log (1+z)-Real.log (1-z)-2*z-2*z^3/3-2*z^5/5

theorem center_jet (z : ℝ) (h0:0≤z) (h1:z≤1/2) :
    HasDerivAt centerRem (2*z^6/(1-z^2)) z := by
  have a:0<1+z:=by linarith
  have b:0<1-z:=by linarith
  have H:=(((Real.hasDerivAt_log a.ne').comp z ((hasDerivAt_id z).const_add 1)).sub
    ((Real.hasDerivAt_log b.ne').comp z ((hasDerivAt_id z).const_sub 1))).sub
    ((hasDerivAt_id z).const_mul 2)
  have J:=(H.sub (((hasDerivAt_id z).pow 3).const_mul (2/3))).sub
    (((hasDerivAt_id z).pow 5).const_mul (2/5))
  convert J using 1
  · funext x;simp [centerRem];ring
  · field_simp [a.ne',b.ne',show 1-z^2≠0 by nlinarith [mul_pos a b]]
    simp only [id_eq]
    ring

theorem center_rem_bound (z : ℝ) (h0:0≤z) (h1:z≤1/2) :
    0≤centerRem z ∧ centerRem z≤8/21*z^7 := by
  have D (x:ℝ) (h:x∈Icc (0:ℝ) (1/2)):=center_jet x h.1 h.2
  have M : MonotoneOn centerRem (Icc (0:ℝ) (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x h=>(D x h).continuousAt.continuousWithinAt
    · exact fun x h=>(D x (interior_subset h)).differentiableAt.differentiableWithinAt
    · intro x h
      have t:=interior_subset h
      rw [(D x t).deriv]
      exact div_nonneg (by positivity [t.1]) (by nlinarith [t.1,t.2,mul_le_mul t.2 t.2 t.1 (by norm_num)])
  let E:=fun x:ℝ=>(8/21)*x^7-centerRem x
  have J (x:ℝ) (h:x∈Icc (0:ℝ) (1/2)) :
      HasDerivAt E ((8/3)*x^6-2*x^6/(1-x^2)) x:=by
    convert (((hasDerivAt_id x).pow 7).const_mul (8/21)).sub (D x h) using 1 <;>
      (try funext t) <;> simp [E] <;> ring
  have N : MonotoneOn E (Icc (0:ℝ) (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x h=>(J x h).continuousAt.continuousWithinAt
    · exact fun x h=>(J x (interior_subset h)).differentiableAt.differentiableWithinAt
    · intro x h
      have t:=interior_subset h
      have ds: (3:ℝ)/4≤1-x^2:=by nlinarith [mul_le_mul t.2 t.2 t.1 (by norm_num)]
      rw [(J x t).deriv,sub_nonneg]
      apply (div_le_iff₀ (by linarith :0<1-x^2)).mpr
      nlinarith [mul_le_mul_of_nonneg_left ds (show 0≤(8/3:ℝ)*x^6 by positivity)]
  have a:=M ⟨le_rfl,by norm_num⟩ ⟨h0,h1⟩ h0
  have b:=N ⟨le_rfl,by norm_num⟩ ⟨h0,h1⟩ h0
  norm_num [centerRem] at a
  simp [E,centerRem] at b
  exact ⟨by unfold centerRem;linarith [a],by unfold centerRem;linarith [b]⟩

def gap (y : ℝ) := Real.log (y+1/2)-Real.log (y-1/2)-1/y
def shortStep (y : ℝ) := 1/(12*y^3)+1/(80*y^5)

theorem exact_center_gap (y:ℝ) (hy:1≤y) :
    gap y-shortStep y=centerRem (1/(2*y)) := by
  have hp:0<y:=by linarith
  have e0:y+1/2=y*(1+1/(2*y)):=by field_simp [hp.ne'] <;> ring
  have e1:y-1/2=y*(1-1/(2*y)):=by field_simp [hp.ne'] <;> ring
  have a:0<1+1/(2*y):=by positivity
  have b:0<1-1/(2*y):=by
    rw [sub_pos];exact (div_lt_one (by positivity)).mpr (by linarith)
  unfold gap shortStep centerRem
  rw [e0,e1,Real.log_mul hp.ne' a.ne',Real.log_mul hp.ne' b.ne']
  field_simp [hp.ne']
  ring

theorem gap_bound (y:ℝ) (hy:1≤y) :
    0≤gap y-shortStep y ∧ gap y-shortStep y≤1/(336*y^7) := by
  have hp:0<y:=by linarith
  have b:1/(2*y)≤1/2:=(div_le_iff₀ (by positivity)).mpr (by linarith)
  have B:=center_rem_bound (1/(2*y)) (by positivity) b
  rw [exact_center_gap y hy]
  exact ⟨B.1,B.2.trans_eq (by field_simp [hp.ne'] <;> ring)⟩

end AdS5CFT4.Perturbative.Reciprocity
#print axioms AdS5CFT4.Perturbative.Reciprocity.gap_bound
