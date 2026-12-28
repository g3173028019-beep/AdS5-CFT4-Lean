import AdS5CFT4.Localization.CuspLadderDarbouxComplete
import AdS5CFT4.Localization.CuspLadderDarbouxGroundLine
/-! Negative bound-state energies are simple on the genuine real
wave class. Away from the lowest factor kernel, raising after lowering
is scalar multiplication, so the exact downward induction preserves
the one-dimensional eigenspace rather than merely producing its label. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.LadderSpectrum
open AdS5CFT4.Perturbative.CuspLadder

lemma restore_lower{v E:ℝ}(V:0 ≤ v)(F:Wave v E)(x:ℝ):
    raiseFun (lowerWave V F) x=(E+v^2/4)*F.f x:=by
  unfold raiseFun lowerWave lowerJet
  rw [show v-1+1=v by ring]
  ring

lemma raise_proportional{v E:ℝ}(F G:Wave v E)(c:ℝ)(H:∀ x,G.f x=c*F.f x):
    ∀ x,raiseFun G x=c*raiseFun F x:=by
  intro x
  have E0:G.f=fun y=>c*F.f y:=funext H
  have J:= (G.jet x).deriv
  have L:=((F.jet x).const_mul c).deriv
  rw [E0,L] at J
  unfold raiseFun
  rw [H x,←J]
  ring

lemma ground_proportional(v:ℝ)(V:0 < v)(F G:Wave v (-(v^2/4)))(X:F.Nonzero)(Y:G.Nonzero):
    ∃ c:ℝ,c≠0 ∧ ∀ x,G.f x=c*F.f x:=by
  have A:=negative_ground_line v V F X
  have B:=negative_ground_line v V G Y
  have N:F.f 0≠0:=by
    obtain ⟨x,H⟩:=X
    intro Z;exact H (by rw [A x,Z,zero_mul])
  have M:G.f 0≠0:=by
    obtain ⟨x,H⟩:=Y
    intro Z;exact H (by rw [B x,Z,zero_mul])
  refine ⟨G.f 0/F.f 0,div_ne_zero M N,?_⟩
  intro x
  rw [A x,B x]
  field_simp [N]

lemma simple_aux(n:ℕ){v E:ℝ}(B:v ≤ (n:ℝ))(L:-1 < v)(N:E < 0)
    (F G:Wave v E)(X:F.Nonzero)(Y:G.Nonzero):
    ∃ c:ℝ,c≠0 ∧ ∀ x,G.f x=c*F.f x:=by
  induction n generalizing v E with
  | zero =>
      have R:v ≤ 0:=by exact_mod_cast B
      exact False.elim (repulsive_no_negative L.le R N F X)
  | succ n ih =>
      by_cases Q:v ≤ 0
      · exact False.elim (repulsive_no_negative L.le Q N F X)
      have V:0 < v:=lt_of_not_ge Q
      by_cases C:E= -(v^2/4)
      · subst E
        exact ground_proportional v V F G X Y
      have X':(lowerWave V.le F).Nonzero:=by
        by_contra H
        exact C (lower_zero_energy V.le F X H)
      have Y':(lowerWave V.le G).Nonzero:=by
        by_contra H
        exact C (lower_zero_energy V.le G Y H)
      have B':v-1 ≤ (n:ℝ):=by rw [Nat.cast_succ] at B;linarith
      have L':-1 < v-1:=by linarith
      obtain ⟨c,C0,H⟩:=ih B' L' N (lowerWave V.le F) (lowerWave V.le G) X' Y'
      refine ⟨c,C0,?_⟩
      intro x
      have A:=raise_proportional (lowerWave V.le F) (lowerWave V.le G) c H x
      rw [restore_lower V.le G x,restore_lower V.le F x,←mul_assoc,mul_comm c (E+v^2/4),mul_assoc] at A
      have D:E+v^2/4≠0:=by intro Z;apply C;linarith
      exact mul_left_cancel₀ D A

theorem actual_negative_simple{v E:ℝ}(V:0 < v)(N:E < 0)
    (F G:Wave v E)(X:F.Nonzero)(Y:G.Nonzero):
    ∃ c:ℝ,c≠0 ∧ ∀ x,G.f x=c*F.f x:=by
  obtain ⟨n,B⟩:=exists_nat_gt v
  exact simple_aux n B.le (by linarith) N F G X Y

#print axioms actual_negative_simple
end AdS5CFT4.Localization.LadderSpectrum
