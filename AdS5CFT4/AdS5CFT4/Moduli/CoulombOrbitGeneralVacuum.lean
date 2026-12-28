import AdS5CFT4.Moduli.CoulombOrbitOptimalMatching
/-! Basis-independence: transform an arbitrary pair of original
commuting Hermitian vacua into joint diagonal frames using the
already verified U(N) theorem. The same assignment minimum
is the real HS metric quotient, independent of that choice. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDistance
open Matrix Finset Set
open scoped Matrix

theorem left_unitary_norm {N:ℕ}(A:Color N)(U:UnitaryColor N):
    frobeniusSq (U.val*A)=frobeniusSq A:=by
  apply Complex.ofReal_injective
  rw [←trace_adjoint_mul_self,←trace_adjoint_mul_self,Matrix.conjTranspose_mul]
  have H:U.valᴴ*U.val=1:=Matrix.UnitaryGroup.star_mul_self U
  congr 1
  calc _=Aᴴ*(U.valᴴ*U.val)*A:=by noncomm_ring
       _=_:=by rw [H,mul_one]

theorem actual_joint_basis {N:ℕ}(X Y:Scalars N)(x y:Positions N)
    (A B U:UnitaryColor N)(hA:∀I,X I*A.val=A.val*diagonalScalars x I)
    (hB:∀I,Y I*B.val=B.val*diagonalScalars y I):
    gaugeCost X Y U=gaugeCost (diagonalScalars x) (diagonalScalars y) (A⁻¹*U*B):=by
  rw [gauge_intertwine_eq,gauge_intertwine_eq]
  unfold intertwineCost
  apply sum_congr rfl;intro I _
  have E:A.valᴴ*X I=diagonalScalars x I*A.valᴴ:=by
    have H:A.valᴴ*A.val=1:=Matrix.UnitaryGroup.star_mul_self A
    have K:A.val*A.valᴴ=1:=Unitary.mul_star_self_of_mem A.prop
    calc
      _=A.valᴴ*(X I*A.val)*A.valᴴ:=by rw [Matrix.mul_assoc A.valᴴ (X I*A.val) A.valᴴ,Matrix.mul_assoc (X I) A.val A.valᴴ,K,mul_one]
      _=diagonalScalars x I*A.valᴴ:=by rw [hA I,←Matrix.mul_assoc A.valᴴ A.val,H,one_mul]
  have J:A.valᴴ*(X I*U.val-U.val*Y I)*B.val=
      diagonalScalars x I*(A⁻¹*U*B).val-(A⁻¹*U*B).val*diagonalScalars y I:=by
    change A.valᴴ*(X I*U.val-U.val*Y I)*B.val=
      diagonalScalars x I*(A.valᴴ*U.val*B.val)-(A.valᴴ*U.val*B.val)*diagonalScalars y I
    calc
      _=(A.valᴴ*X I)*U.val*B.val-A.valᴴ*U.val*(Y I*B.val):=by noncomm_ring
      _=_:=by rw [E,hB I];noncomm_ring
  rw [←J,right_unitary_norm _ B]
  exact (left_unitary_norm _ A⁻¹).symm

theorem original_vacuum_distance {N:ℕ}{X Y:Scalars N}(hX:HermitianScalars X)
    (hY:HermitianScalars Y){g:ℝ}(hg:g≠0)(vx:scalarPotential g X=0)(vy:scalarPotential g Y=0):
    ∃x y:Positions N,GaugeEquivalent X (diagonalScalars x)∧GaugeEquivalent Y (diagonalScalars y)∧
      ∃d:ℝ,IsLeast {z|∃U:UnitaryColor N,gaugeCost X Y U=z} d∧
        IsLeast {z|∃σ:Equiv.Perm (Fin N),permCost x y σ=z} d:=by
  obtain ⟨x,A,hA⟩:=scalarVacuum_diagonalizable hX hg vx
  obtain ⟨y,B,hB⟩:=scalarVacuum_diagonalizable hY hg vy
  refine ⟨x,y,⟨A,hA⟩,⟨B,hB⟩,?_⟩
  obtain ⟨σ,hm,hu,eq⟩:=minimum_assignment x y
  refine ⟨permCost x y σ,⟨?_,?_⟩,⟨⟨σ,rfl⟩,fun z ⟨τ,h⟩=>h ▸ hm τ⟩⟩
  · let U:=A*permU σ*B⁻¹
    refine ⟨U,?_⟩
    rw [actual_joint_basis X Y x y A B U hA hB]
    have E:A⁻¹*U*B=permU σ:=by
      unfold U
      group
    rw [E,eq]
  · rintro z ⟨U,h⟩
    rw [←h,actual_joint_basis X Y x y A B U hA hB]
    exact hu _

#print axioms actual_joint_basis
#print axioms original_vacuum_distance
end AdS5CFT4.Moduli.CoulombDistance
