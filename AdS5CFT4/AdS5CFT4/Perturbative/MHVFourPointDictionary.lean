import AdS5CFT4.Perturbative.MHVInfraredLogs

/-! # A three-computation four-point dictionary, at its respective orders

The weak amplitude is computed from its own massive four-propagator loop;
its subtractions are precisely the standard independent invariant logs.
The weak Wilson observable is a separate pair of gluon exchanges, and the
strong string observable is the actual radially regulated spacelike worldsheet. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp
open Real Filter NullCusp Radial Box Box.Triangle
open scoped Topology

theorem gluon_wilson_string {a b : ℝ} (P : 0<a) (B : |b|<1) (lam tau : ℝ) :
    let h:=log (T a b/S a b)
    Tendsto (fun m=>lam/(8*π^2)*(standard (S a b) (T a b) m-standard 1 1 m))
         (𝓝[>] 0) (𝓝 (lam/(16*π^2)*h^2)) ∧
    Tendsto (fun N : ℕ=>weakShape (lam/N) (Cf N) h) atTop (𝓝 (lam/(16*π^2)*h^2)) ∧
    Tendsto (actionDiff tau (dplus a b) (dminus a b)) atTop (𝓝 (tau/(8*π)*h^2)) :=by
  refine ⟨?_,independent_shape P B lam tau⟩
  have S0 : 0<S a b:=by
    have : 0<1+b:=by linarith [(abs_lt.mp B).1]
    unfold S;positivity
  have T0 : 0<T a b:=by
    have : 0<1-b:=by linarith [(abs_lt.mp B).2]
    unfold T;positivity
  have H:=((physical_IR _ _ S0 T0).sub (physical_IR 1 1 (by norm_num) (by norm_num))).const_mul (lam/(8*π^2))
  rw [show (1:ℝ)+1=2 by norm_num,finite_box_shape S0 T0,show lam/(8*π^2)*(log (T a b/S a b)^2/2)=lam/(16*π^2)*log (T a b/S a b)^2 by ring] at H
  exact H
end AdS5CFT4.Perturbative.FourCusp
#print axioms AdS5CFT4.Perturbative.FourCusp.gluon_wilson_string
