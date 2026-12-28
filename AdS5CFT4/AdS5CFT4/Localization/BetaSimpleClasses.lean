import AdS5CFT4.Localization.BetaIrreducibleRational
/-! Exhaustive rank of every simple finite-color F-flat block at
a primitive nontrivial phase. Rank-one axes or rank-order blocks;
the earlier minimal-rank D-flat unitary seeds apply to each
rank-order block after cyclic permutation, but this leaf classifies
ranks without assuming the existence of a unitary block assembly. -/
noncomputable section
open Module LinearMap Function
namespace AdS5CFT4.Localization.BetaOrbit

theorem simple_rank_class(n k:ℕ){q:ℂ}(Q:IsPrimitiveRoot q k)(K:1 < k)
    {X Y Z:E (n+1)}(F:fRelations q X Y Z)(I:irreducible X Y Z):
    n+1=1 ∨ n+1=k:=by
  have Q0:q ≠ 0:=by
    intro E
    have H:=Q.pow_eq_one
    rw [E,zero_pow (by omega:k ≠ 0)] at H
    exact zero_ne_one H
  obtain ⟨A,B,C⟩:=all_zero_or_injective Q0 F I
  rcases A with A|A
  · rcases B with B|B
    · subst X Y
      exact Or.inl (axis_rank n Z (cyclic_irred (cyclic_irred I)))
    · rcases C with C|C
      · subst X Z
        exact Or.inl (axis_rank n Y (cyclic_irred I))
      · exact Or.inr (rational_simple_rank n k Q (by omega) (cyclic_f F) (cyclic_irred I) B C)
  · rcases B with B|B
    · rcases C with C|C
      · subst Y Z
        exact Or.inl (axis_rank n X I)
      · exact Or.inr (rational_simple_rank n k Q (by omega) (cyclic_f (cyclic_f F))
          (cyclic_irred (cyclic_irred I)) C A)
    · exact Or.inr (rational_simple_rank n k Q (by omega) F I A B)

#print axioms simple_rank_class
end AdS5CFT4.Localization.BetaOrbit
