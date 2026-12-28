import AdS5CFT4.Perturbative.CoulombForwardBoxBranch

/-! Restored after the second workspace reset: uniform absolute bound on
the imaginary boundary limit, using the regular physical denominator at
the small-x end rather than the singular expression for the log row.
No substitution through the log branch cut is made. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombForward
open Real Complex Set MeasureTheory Filter
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

abbrev μ:Measure ℝ:=volume.restrict (Ioo 0 1)

theorem row_norm_bound (M s e x d:ℝ)(X:x∈Ioo (0:ℝ) 1)(P:0<d)
    (B:∀ y∈Icc (0:ℝ) (1-x),d ≤ ‖D M e (s*x) y‖):
    ‖row M s e x‖ ≤ 1/d^2:=by
  have L:0 ≤ 1-x:=by linarith [X.2]
  have U:1-x ≤ 1:=by linarith [X.1]
  have E:‖∫ y in (0:ℝ)..(1-x),integrand M e (s*x) (1-x) y‖≤(1/d^2)*|1-x-0|:=by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y Y
    rw [uIoc_of_le L] at Y
    have Y':y∈Icc (0:ℝ) (1-x):=⟨Y.1.le,Y.2⟩
    unfold integrand
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr Y.2)]
    have DN:0<‖D M e (s*x) y‖:=P.trans_le (B y Y')
    have H:0 ≤ 1-x-y:=by linarith [Y.2]
    calc
      _ ≤ 1/‖D M e (s*x) y‖^2:=by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        linarith [X.1,Y.1]
      _ ≤ 1/d^2:=one_div_le_one_div_of_le (sq_pos_of_pos P)
        (pow_le_pow_left₀ P.le (B y Y') 2)
  unfold row
  rw [sub_zero,abs_of_nonneg L] at E
  refine E.trans ?_
  exact mul_le_of_le_one_right (by positivity) U

theorem whole_row_bound (M s e x:ℝ)(E:0<e)(X:x∈Ioo (0:ℝ) 1):
    ‖row M s e x‖ ≤ 1/e^2:=by
  apply row_norm_bound M s e x e X E
  intro y _
  simpa [D_im,abs_of_pos E] using Complex.abs_im_le_norm (D M e (s*x) y)

theorem small_row_bound (M s e x:ℝ)(P:0<M)(S:0<s)
    (X:x∈Ioo (0:ℝ) 1)(H:x ≤ M/(2*s)):
    ‖row M s e x‖ ≤ 1/(M/2)^2:=by
  apply row_norm_bound M s e x (M/2) X (by positivity)
  intro y Y
  have A:y ≤ 1:=by linarith [Y.2,X.1]
  have F:s*x*y ≤ s*x:=by
    simpa using mul_le_mul_of_nonneg_left A (mul_nonneg S.le X.1.le)
  have G:s*x ≤ M/2:=by
    have R: x*(2*s) ≤ M:=(le_div_iff₀ (by positivity)).mp H
    nlinarith only [R]
  have J:(D M e (s*x) y).re=M-s*x*y:=by simp [D,massA]
  have Q:0 ≤ M-s*x*y:=by linarith
  have A':M/2 ≤ M-s*x*y:=by linarith
  exact A'.trans (by simpa [J,abs_of_nonneg Q] using Complex.abs_re_le_norm (D M e (s*x) y))

def delta(M s:ℝ):ℝ:=min (1/2) (M/(2*s))
def cap(M s:ℝ):ℝ:=1/(M/2)^2+1/(s*delta M s*M)+2*Real.pi/(s*delta M s)^2

theorem delta_pos{M s:ℝ}(P:0<M)(S:0<s):0<delta M s:=by unfold delta;positivity

theorem uniform_im_bound(M s e x:ℝ)(P:0<M)(S:0<s)(E:0<e)(X:x∈Ioo (0:ℝ) 1):
    |(row M s e x).im|≤cap M s:=by
  have d0:=delta_pos P S
  have H0:0 ≤ 1/(s*delta M s*M):=by positivity
  have K0:0≤2*Real.pi/(s*delta M s)^2:=by positivity
  by_cases H:x≤delta M s
  · exact (Complex.abs_im_le_norm _).trans
      ((small_row_bound M s e x P S X (H.trans (min_le_right _ _))).trans (by unfold cap;linarith))
  · have A:0<s*delta M s:=mul_pos S d0
    have B:s*delta M s ≤ s*x:=mul_le_mul_of_nonneg_left (le_of_not_ge H) S.le
    have C:0<s*x:=mul_pos S X.1
    have R: e/(M^2+e^2) ≤ 1/M:=by
      apply (div_le_div_iff₀ (by positivity) P).mpr
      nlinarith [sq_nonneg (M-e)]
    have R0:0≤e/(M^2+e^2):=by positivity
    have L:0 ≤ 1-x:=by linarith [X.2]
    have U:1-x ≤ 1:=by linarith [X.1]
    have T:(1-x)/(s*x) ≤ 1/(s*delta M s):=
      (div_le_div_of_nonneg_right U C.le).trans (one_div_le_one_div_of_le A B)
    have Z:|(massA (M-s*x*(1-x)) e).arg-(massA M e).arg|≤2*Real.pi:=by
      calc
        _ ≤ |(massA (M-s*x*(1-x)) e).arg|+|(massA M e).arg|:=abs_sub _ _
        _ ≤ Real.pi+Real.pi:=add_le_add (Complex.abs_arg_le_pi _) (Complex.abs_arg_le_pi _)
        _=2*Real.pi:=by ring
    rw [row_im M s e x E S X.1]
    calc
      _ ≤ |-(1-x)/(s*x)*(e/(M^2+e^2))|+
            |((massA (M-s*x*(1-x)) e).arg-(massA M e).arg)/(s*x)^2|:=abs_sub _ _
      _ = (1-x)/(s*x)*(e/(M^2+e^2))+
            |(massA (M-s*x*(1-x)) e).arg-(massA M e).arg|/(s*x)^2:=by
        simp only [abs_mul,abs_div,abs_neg,abs_of_nonneg L,abs_of_pos C,abs_of_nonneg R0,
          abs_of_nonneg (sq_nonneg (s*x))]
      _ ≤ (1/(s*delta M s))*(1/M)+2*Real.pi/(s*delta M s)^2:=by
        apply add_le_add
        · exact mul_le_mul T R R0 (by positivity)
        · exact (div_le_div_of_nonneg_right Z (sq_nonneg _)).trans
            (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos A)
              (pow_le_pow_left₀ A.le B 2))
      _ ≤ cap M s:=by
        unfold cap
        rw [one_div_mul_one_div]
        have J:0 ≤ 1/(M/2)^2:=by positivity
        linarith

#print axioms whole_row_bound
#print axioms uniform_im_bound
end AdS5CFT4.Perturbative.CoulombForward
