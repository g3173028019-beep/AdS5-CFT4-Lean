import AdS5CFT4.Localization.BetaIrreducibleKernels
import Mathlib.LinearAlgebra.Determinant
/-! Irrational beta actual irreducible finite-color F-flat
representations cannot have two nonzero fields, and every
nonzero-rank simple block lies on an ordinary one-dimensional axis.
This excludes higher irreducible blocks even if the original full
matrix triple has a noninvertible field. -/
noncomputable section
open Module LinearMap Function
namespace AdS5CFT4.Localization.BetaOrbit

lemma injective_det{d:ℕ}(X:E d)(I:Injective X):LinearMap.det X ≠ 0:=by
  let e:=LinearEquiv.ofBijective X ⟨I,LinearMap.injective_iff_surjective.mp I⟩
  exact e.isUnit_det'.ne_zero

theorem injective_period{d:ℕ}{q:ℂ}{X Y:E d}(F:X*Y=q •(Y*X))
    (I:Injective X)(J:Injective Y):q^d=1:=by
  have H:=congrArg (LinearMap.det : E d →* ℂ) F
  rw [map_mul,LinearMap.det_smul,map_mul] at H
  have D:Module.finrank ℂ (V d)=d:=by simp [V,Module.finrank_pi]
  rw [D,mul_comm (LinearMap.det Y) (LinearMap.det X)] at H
  apply mul_right_cancel₀ (mul_ne_zero (injective_det X I) (injective_det Y J))
  rw [one_mul]
  exact H.symm

theorem irreducible_no_pair{d:ℕ}{q:ℂ}(Q:q ≠ 0)(B:q^d ≠ 1)
    {X Y Z:E d}(F:fRelations q X Y Z)(I:irreducible X Y Z):X=0 ∨ Y=0:=by
  obtain ⟨A,C,_⟩:=all_zero_or_injective Q F I
  rcases A with A|A
  · exact Or.inl A
  rcases C with C|C
  · exact Or.inr C
  · exact False.elim (B (injective_period F.1 A C))

theorem irreducible_axes{d:ℕ}{q:ℂ}(Q:q ≠ 0)(B:q^d ≠ 1)
    {X Y Z:E d}(F:fRelations q X Y Z)(I:irreducible X Y Z):
    (Y=0 ∧ Z=0) ∨ (Z=0 ∧ X=0) ∨ (X=0 ∧ Y=0):=by
  have A:=irreducible_no_pair Q B F I
  have C:=irreducible_no_pair Q B (cyclic_f F) (cyclic_irred I)
  have E:=irreducible_no_pair Q B (cyclic_f (cyclic_f F)) (cyclic_irred (cyclic_irred I))
  tauto

theorem axis_rank(n:ℕ)(X:E (n+1))(I:irreducible X 0 0):n+1=1:=by
  obtain ⟨l,L⟩:=X.exists_eigenvalue
  obtain ⟨v,H⟩:=L.exists_hasEigenvector
  let W:Submodule ℂ (V (n+1)):=ℂ ∙ v
  have V0:v ≠ 0:=H.2
  have A:invariant W X:=by
    intro w B
    obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp B
    rw [map_smul,H.apply_eq_smul,smul_smul]
    exact Submodule.smul_mem W _ (Submodule.mem_span_singleton_self v)
  have B:invariant W 0:=by intro w _;simp
  rcases I W A B B with J|J
  · have V:v∈W:=Submodule.mem_span_singleton_self v
    rw [J,Submodule.mem_bot] at V
    exact False.elim (V0 V)
  · have E:=finrank_span_singleton (K:=ℂ) V0
    change Module.finrank ℂ W=1 at E
    rw [J,finrank_top] at E
    simpa [V,Module.finrank_pi] using E

theorem irreducible_irrational_rank(n:ℕ){q:ℂ}(Q:q ≠ 0)(B:q^(n+1) ≠ 1)
    {X Y Z:E (n+1)}(F:fRelations q X Y Z)(I:irreducible X Y Z):n+1=1:=by
  rcases irreducible_axes Q B F I with ⟨Y0,Z0⟩|⟨Z0,X0⟩|⟨X0,Y0⟩
  · subst Y Z;exact axis_rank n X I
  · subst X Z;exact axis_rank n Y (cyclic_irred I)
  · subst X Y;exact axis_rank n Z (cyclic_irred (cyclic_irred I))

#print axioms injective_period
#print axioms irreducible_axes
#print axioms irreducible_irrational_rank
end AdS5CFT4.Localization.BetaOrbit
