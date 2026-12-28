import AdS5CFT4.Moduli.CoulombKineticPath
/-! Explicit binding of the fixed-time least action to the original
matrix kinetic trace on these actual labelled vacuum paths, rather
than a postulated Euclidean action formula. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombKinetic
open Matrix Set CoulombDistance
open scoped BigOperators

theorem actual_action_eq {N:ℕ}{g T:ℝ}(hg:g≠0)(x y:Positions N)(σ:Equiv.Perm (Fin N))
    (P:Lift T x y σ):
    (∫t in 0..T,energy g (P.position t) (P.velocity t) 0 0)=action g T P.velocity:=by
  unfold action
  apply intervalIntegral.integral_congr
  intro t _
  exact (lift_actual_vacuum T g x y σ P t hg).2.2

theorem original_matrix_path_minimum {N:ℕ}{g T:ℝ}(hg:g≠0)(Tp:0<T)(x y:Positions N):
    ∃σ:Equiv.Perm (Fin N),
      (∀U:UnitaryColor N,permCost x y σ≤gaugeCost (diagonalScalars x) (diagonalScalars y) U) ∧
      IsLeast {e:ℝ|∃(τ:Equiv.Perm (Fin N))(P:Lift T x y τ),
        e=∫t in 0..T,energy g (P.position t) (P.velocity t) 0 0}
        (permCost x y σ/(2*g^2*T)):=by
  obtain ⟨σ,hu,H⟩:=true_path_minimum Tp g x y
  refine ⟨σ,hu,?_⟩
  simpa only [actual_action_eq hg x y] using H

#print axioms original_matrix_path_minimum
end AdS5CFT4.Moduli.CoulombKinetic
