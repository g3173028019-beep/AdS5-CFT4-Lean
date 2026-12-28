import AdS5CFT4.Moduli.D3ShellMean

/-! Differentiate the *actual* averaged multicentre harmonic function at
every non-source sphere. This gives the enclosed source sum in the
singlet radial derivative. No arbitrary differentiability at a source
radius or identification with a smooth whole-geometry 5d truncation. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators

theorem one_shell_jet {r d:ℝ}(rp:0<r)(rd:r≠d)(Q:ℝ):
    HasDerivAt (fun s:ℝ=>Q/(max s d)^4)
      (if d<r then -4*Q/r^5 else 0) r:=by
  rcases lt_or_gt_of_ne rd with h|h
  · rw [if_neg (not_lt_of_ge h.le)]
    apply (hasDerivAt_const r (Q/d^4)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with s hs
    rw [max_eq_right hs.le]
  · rw [if_pos h]
    have L:= (hasDerivAt_const r Q).div (hasDerivAt_pow 4 r) (pow_ne_zero _ rp.ne')
    have L':HasDerivAt (fun s:ℝ=>Q/s^4) (-4*Q/r^5) r:=by
      apply L.congr_deriv
      field_simp [rp.ne'] <;>ring
    apply L'.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with s hs
    rw [max_eq_left hs.le]

theorem actual_mean_radial_derivative {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
    {r:ℝ}(rp:0<r)(reg:∀a,r≠‖P a‖):
    HasDerivAt (fun s:ℝ=>∫ω:FiveSphere,multiWarp h P Q (s • ω.val) ∂sphereMeasure)
      ((-4*Real.pi^3/r^5)*(∑a:Fin K,if ‖P a‖<r then Q a else 0)) r:=by
  have L:HasDerivAt (fun s:ℝ=>Real.pi^3*(h+∑a:Fin K,Q a/(max s ‖P a‖)^4))
      (Real.pi^3*(∑a:Fin K,if ‖P a‖<r then -4*Q a/r^5 else 0)) r:=
    ((HasDerivAt.fun_sum (u:=univ) (fun a _=>one_shell_jet rp (reg a) (Q a))).const_add h).const_mul _
  have L':HasDerivAt (fun s:ℝ=>Real.pi^3*(h+∑a:Fin K,Q a/(max s ‖P a‖)^4))
      ((-4*Real.pi^3/r^5)*(∑a:Fin K,if ‖P a‖<r then Q a else 0)) r:=by
    apply L.congr_deriv
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro a _
    split_ifs <;>ring
  apply L'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds rp] with s sp
  exact (actual_multicentre_shell_mean h P Q sp).2

#print axioms actual_mean_radial_derivative
end AdS5CFT4.Moduli.Multi.Shell
