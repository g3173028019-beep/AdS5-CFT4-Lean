import AdS5CFT4.Localization.ChiralBesselRecurrence
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Actual all-order scaled Bessel series of the Basso slope.
The derivative and first two positive discrete moments are
independently derived by factorial shifts and local uniform
absolute convergence, not assigned probability moments. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Basso
open Real Filter Set
open scoped Topology
open AdS5CFT4.Localization.ChiralBesselRecurrence AdS5CFT4.Localization.WilsonChiralBessel

theorem thick_pos(J:ℕ){u:ℝ}(U:0≤u):0<thick J u:=by
  unfold thick
  exact (summable_a J U).tsum_pos (fun k=>by unfold a;positivity) 0 (by unfold a;positivity)

theorem first_moment_shift(J n:ℕ)(u:ℝ):
    ((n:ℝ)+1)*a J (n+1) u=u*a (J+1) n u:=by
  unfold a
  rw [Nat.factorial_succ n,show n+1+J=n+(J+1) by omega,pow_succ]
  push_cast
  field_simp (disch:=positivity)
  <;> ring

theorem first_moment_summable(J:ℕ){u:ℝ}(U:0≤u):
    Summable (fun n:ℕ=>(n:ℝ)*a J n u):=by
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add,Nat.cast_one,first_moment_shift] using (summable_a (J+1) U).mul_left u

theorem first_moment_sum(J:ℕ){u:ℝ}(U:0≤u):
    ∑'n:ℕ,(n:ℝ)*a J n u=u*thick (J+1) u:=by
  rw [(first_moment_summable J U).tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_mul,zero_add,Nat.cast_add,Nat.cast_one,first_moment_shift,tsum_mul_left]
  rfl

theorem second_moment_shift(J n:ℕ)(u:ℝ):
    ((n:ℝ)+1)^2*a J (n+1) u=u*((n:ℝ)*a (J+1) n u+a (J+1) n u):=by
  rw [pow_two,mul_assoc,first_moment_shift]
  ring

theorem second_moment_summable(J:ℕ){u:ℝ}(U:0≤u):
    Summable (fun n:ℕ=>(n:ℝ)^2*a J n u):=by
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add,Nat.cast_one,second_moment_shift] using
    ((first_moment_summable (J+1) U).add (summable_a (J+1) U)).mul_left u

theorem second_moment_sum(J:ℕ){u:ℝ}(U:0≤u):
    ∑'n:ℕ,(n:ℝ)^2*a J n u=u^2*thick (J+2) u+u*thick (J+1) u:=by
  rw [(second_moment_summable J U).tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_pow (by decide:2≠0),zero_mul,zero_add,Nat.cast_add,Nat.cast_one,second_moment_shift,tsum_mul_left]
  rw [(first_moment_summable (J+1) U).tsum_add (summable_a (J+1) U),first_moment_sum (J+1) U]
  change u*(u*thick (J+2) u+thick (J+1) u)=_
  ring

theorem thick_jet(J:ℕ){u:ℝ}(U:0<u):HasDerivAt (thick J) (thick (J+1) u) u:=by
  let R:=u+1
  have R0:0<R:=by unfold R;linarith
  have P:u∈Ioo (0:ℝ) R:=⟨U,by unfold R;linarith⟩
  have A:=hasDerivAt_tsum_of_isPreconnected
    (g:=fun (n:ℕ) y=>a J (n+1) y)
    (g':=fun (n:ℕ) y=>a (J+1) n y)
    (Real.summable_pow_div_factorial R) isOpen_Ioo isPreconnected_Ioo
    (by
      intro n y _
      unfold a
      have D:=((hasDerivAt_id' y).pow (n+1)).div_const (((n+1).factorial:ℝ)*(n+1+J).factorial)
      apply D.congr_deriv
      rw [Nat.add_sub_cancel,Nat.factorial_succ n,show n+1+J=n+(J+1) by omega]
      push_cast
      field_simp (disch:=positivity)
      <;> ring)
    (by
      intro n y Y
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold a;positivity [Y.1.le])]
      unfold a
      apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ Y.1.le Y.2.le n) (by positivity)).trans
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos (n+(J+1))))
    P ((summable_nat_add_iff 1).2 (summable_a J U.le)) P
  have E:HasDerivAt (fun y=>a J 0 u+∑'n,a J (n+1) y) (thick (J+1) u) u:=
    A.const_add _
  apply E.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds U] with y Y
  change thick J y=_
  rw [show thick J y=∑'n,a J n y by rfl,(summable_a J Y.le).tsum_eq_zero_add]
  simp [a]

#print axioms thick_jet
#print axioms first_moment_sum
#print axioms second_moment_sum
end AdS5CFT4.Perturbative.Basso
