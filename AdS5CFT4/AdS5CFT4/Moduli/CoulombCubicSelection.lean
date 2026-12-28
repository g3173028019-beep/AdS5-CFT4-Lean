import AdS5CFT4.Moduli.CoulombCubicPotential
/-! Finite-color selection rules of the literal cubic W interaction.
Bipartite off-diagonal configurations (in particular an isolated
single root and its conjugate) have no cubic self-coupling in the
original scalar potential. Cubic interactions with diagonal
Cartan insertions are deliberately outside this hypothesis. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombInteraction
open Matrix Finset
open scoped BigOperators Matrix
def Supported {N:ℕ}(Y:Scalars N)(R:Fin N→Fin N→Prop):Prop:=
    ∀I a b,¬R a b→Y I a b=0
def triangleFree {N:ℕ}(R:Fin N→Fin N→Prop):Prop:=
    ∀a b c,¬(R a b∧R b c∧R c a)
theorem triangle_free_cubic {N:ℕ}(x:Positions N)(Y:Scalars N)(R:Fin N→Fin N→Prop)
    (support:Supported Y R)(sym:∀a b,R a b→R b a)(tr:triangleFree R):
    rawCubic x Y=0:=by
  classical
  rw [actual_root_cubic]
  apply sum_eq_zero;intro I _
  apply sum_eq_zero;intro J _
  apply sum_eq_zero;intro a _
  apply sum_eq_zero;intro b _
  apply sum_eq_zero;intro c _
  by_cases h:R b a
  · by_cases h2:R b c
    · have h3:¬R c a:=fun r=>tr a b c ⟨sym b a h,h2,r⟩
      simp [support I c a h3,support J c a h3,pairRe]
    · simp [support I b c h2,support J b c h2,pairRe]
  · simp [support I b a h,support J b a h,pairRe]
theorem bipartite_triangle_free {N:ℕ}(χ:Fin N→Bool):
    triangleFree (fun a b=>χ a≠χ b):=by
  intro a b c h
  cases ha:χ a <;> cases hb:χ b <;> cases hc:χ c <;>simp_all
theorem bipartite_cubic_zero {N:ℕ}(x:Positions N)(Y:Scalars N)(χ:Fin N→Bool)
    (h:Supported Y (fun a b=>χ a≠χ b)):
    rawCubic x Y=0:=triangle_free_cubic x Y _ h
  (fun _ _ h=>Ne.symm h) (bipartite_triangle_free χ)
theorem isolated_pair_cubic_zero {N:ℕ}(x:Positions N)(Y:Scalars N){p q:Fin N}(pq:p≠q)
    (h:Supported Y (fun a b=>(a=p∧b=q)∨(a=q∧b=p))):
    rawCubic x Y=0:=by
  classical
  apply bipartite_cubic_zero x Y (fun a=>decide (a=p))
  intro I a b hs
  apply h I a b
  intro H
  apply hs
  rcases H with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · subst a;subst b;simp [Ne.symm pq]
  · subst a;subst b;simp [Ne.symm pq]
theorem actual_isolated_pair_even {N:ℕ}(g:ℝ)(x:Positions N){Y:Scalars N}
    (hY:HermitianScalars Y){p q:Fin N}(pq:p≠q)
    (h:Supported Y (fun a b=>(a=p∧b=q)∨(a=q∧b=p)))(t:ℝ):
    scalarPotential g (shiftedScalars x Y t)=
      t^2*quadraticCoefficient g x Y+t^4*scalarPotential g Y:=by
  rw [actual_potential_polynomial g x hY]
  unfold cubicCoefficient
  rw [isolated_pair_cubic_zero x Y pq h]
  ring
#print axioms triangle_free_cubic
#print axioms isolated_pair_cubic_zero
#print axioms actual_isolated_pair_even
end AdS5CFT4.Moduli.CoulombInteraction
