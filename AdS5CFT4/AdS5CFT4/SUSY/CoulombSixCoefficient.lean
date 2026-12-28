import AdS5CFT4.SUSY.CoulombSixAmplitude
import AdS5CFT4.SUSY.CoulombSixLocalObstruction
/-! The genuine six-point locality argument applied to the
actual contact/exchange sewn amplitude. A fixed momentum-
conserving chart supplies a nonzero contact polynomial.
The complete tree Ward form and local alternative helicity
component are physical inputs. No all-loop protection of c11
is assumed or inferred. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.CoulombSix
open Finset Polynomial
open scoped BigOperators
def exampleU:S:=![![1,0],![0,1],![1,0],![0,1],![-1,-1],![-1,-1]]
def exampleV:S:=![![0,1],![1,0],![1,0],![0,1],![1,0],![0,1]]

theorem example_momentum (a b:Fin 2):totalP exampleU exampleV a b=0 :=by
  fin_cases a <;>fin_cases b <;>norm_num [totalP,momentum,exampleU,exampleV,Fin.sum_univ_succ]
lemma example_brackets:
    bracket exampleU 0 1=1 ∧ bracket exampleU 2 3=1 ∧ bracket exampleV 1 5=1 :=by
  norm_num [bracket,exampleU,exampleV]
theorem example_pair_sum:(∑k:Fin 3,pairPositive exampleV k)=2 :=by
  norm_num [Fin.sum_univ_succ,pairPositive,pairPlus_read,pairing,bracket,exampleV]
theorem example_amplitude (a b:ℂ):amplitude exampleU exampleV a b=
    2*Complex.I*(b-4*a^2) :=by
  rw [actual_amplitude,example_brackets.1,example_pair_sum]
  ring

theorem vertex_relation (v4 v6:ℂ)
    (W:∀ξ:Weyl,∃Q:Polynomial ℂ,∀z:ℂ,
      bracket (shift exampleU exampleV ξ z) 0 1≠0 → ∃a:ℂ,
      amplitude (shift exampleU exampleV ξ z) exampleV v4 v6 =
        gluonComponent 0 1 (a • delta8Grade (shift exampleU exampleV ξ z)) ∧
      Q.eval z=gluonComponent 2 3 (a • delta8Grade (shift exampleU exampleV ξ z))):
    v6=4*v4^2 := by
  have H:=local_Fsix_D2F6_absent 0 (by decide) exampleU exampleV
    (by rw [example_brackets.1];norm_num) (by rw [example_brackets.2.1];norm_num)
    (Or.inl (by rw [example_brackets.2.2];norm_num))
    (fun _ :Fin 3=>Complex.I*(v6-4*v4^2)) pairedTerm physical_pair (by
      intro ξ
      obtain ⟨Q,hQ⟩:=W ξ
      refine ⟨Q,?_⟩
      intro z hz
      obtain ⟨c,A,B⟩:=hQ z hz
      refine ⟨c,?_,B⟩
      change (amplitudePolynomial exampleU exampleV ξ v4 v6).eval z=_
      rw [amplitude_polynomial_read]
      exact A)
  obtain ⟨ξ,hξ⟩:=H
  have E:(amplitudePolynomial exampleU exampleV ξ v4 v6).eval 0=0:=by
    change eval 0 (shiftedLocal _ _ _ _ _) = _
    rw [hξ,eval_zero]
  rw [amplitude_polynomial_read] at E
  have E0:shift exampleU exampleV ξ 0=exampleU:=by
    funext i a
    simp [shift]
  rw [E0,example_amplitude] at E
  rcases mul_eq_zero.mp E with Z|Z
  · exact False.elim ((mul_ne_zero (by norm_num) Complex.I_ne_zero) Z)
  · exact sub_eq_zero.mp Z

theorem lagrangian_relation (c11 c12:ℂ)
    (W:∀ξ:Weyl,∃Q:Polynomial ℂ,∀z:ℂ,
      bracket (shift exampleU exampleV ξ z) 0 1≠0 → ∃a:ℂ,
      amplitude (shift exampleU exampleV ξ z) exampleV (4*c11) (16*c12) =
        gluonComponent 0 1 (a • delta8Grade (shift exampleU exampleV ξ z)) ∧
      Q.eval z=gluonComponent 2 3 (a • delta8Grade (shift exampleU exampleV ξ z))):
    c12=4*c11^2 :=by
  have E:=vertex_relation (4*c11) (16*c12) W
  linear_combination E/16

#print axioms example_momentum
#print axioms example_pair_sum
#print axioms vertex_relation
#print axioms lagrangian_relation
end AdS5CFT4.SUSY.Ward.CoulombSix
