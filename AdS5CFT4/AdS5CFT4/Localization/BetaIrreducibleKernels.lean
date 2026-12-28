import AdS5CFT4.Localization.BetaOrbitBasis
/-! Genuine invariant kernels of the three q-commuting fields.
For an irreducible finite-color triple, every field is either zero
or injective; it cannot have a nonzero proper nullspace. -/
noncomputable section
open Module LinearMap Function
namespace AdS5CFT4.Localization.BetaOrbit

def fRelations{d:ℕ}(q:ℂ)(X Y Z:E d):Prop:=
    X*Y=q •(Y*X) ∧ Y*Z=q •(Z*Y) ∧ Z*X=q •(X*Z)

def invariant{d:ℕ}(W:Submodule ℂ (V d))(X:E d):Prop:=∀v∈W,X v∈W

def irreducible{d:ℕ}(X Y Z:E d):Prop:=
    ∀W:Submodule ℂ (V d),invariant W X → invariant W Y → invariant W Z → W=⊥ ∨ W=⊤

theorem cyclic_f{d:ℕ}{q:ℂ}{X Y Z:E d}(H:fRelations q X Y Z):fRelations q Y Z X:=
  ⟨H.2.1,H.2.2,H.1⟩

theorem cyclic_irred{d:ℕ}{X Y Z:E d}(H:irreducible X Y Z):irreducible Y Z X:=by
  intro W A B C;exact H W C A B

theorem invariant_kernel{d:ℕ}{q:ℂ}(Q:q ≠ 0){X Y Z:E d}(F:fRelations q X Y Z):
    invariant (ker X) X ∧ invariant (ker X) Y ∧ invariant (ker X) Z:=by
  refine ⟨?_,?_,?_⟩
  · intro v V
    rw [mem_ker] at V ⊢
    rw [V,map_zero]
  · intro v V
    rw [mem_ker] at V ⊢
    rw [relation_apply F.1,V,map_zero,smul_zero]
  · intro v V
    rw [mem_ker] at V ⊢
    have H:=relation_apply F.2.2 v
    rw [V,map_zero] at H
    exact (smul_eq_zero.mp H.symm).resolve_left Q

theorem irreducible_zero_or_injective{d:ℕ}{q:ℂ}(Q:q ≠ 0){X Y Z:E d}
    (F:fRelations q X Y Z)(I:irreducible X Y Z):X=0 ∨ Injective X:=by
  obtain ⟨A,B,C⟩:=invariant_kernel Q F
  rcases I (ker X) A B C with H|H
  · exact Or.inr (LinearMap.ker_eq_bot.mp H)
  · exact Or.inl (LinearMap.ker_eq_top.mp H)

theorem all_zero_or_injective{d:ℕ}{q:ℂ}(Q:q ≠ 0){X Y Z:E d}
    (F:fRelations q X Y Z)(I:irreducible X Y Z):
    (X=0 ∨ Injective X) ∧ (Y=0 ∨ Injective Y) ∧ (Z=0 ∨ Injective Z):=
  ⟨irreducible_zero_or_injective Q F I,
    irreducible_zero_or_injective Q (cyclic_f F) (cyclic_irred I),
    irreducible_zero_or_injective Q (cyclic_f (cyclic_f F)) (cyclic_irred (cyclic_irred I))⟩

#print axioms invariant_kernel
#print axioms all_zero_or_injective
end AdS5CFT4.Localization.BetaOrbit
