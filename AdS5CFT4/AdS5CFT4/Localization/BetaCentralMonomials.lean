import AdS5CFT4.Localization.BetaTraceSelection
/-! Center coordinates on the actual cyclic three-scalar beta-deformed
F-flat relation. The proof is matrix-level at every finite rank and
requires no inverse matrices, clock ansatz, or D-flat assumption.
Only sufficient central monomials are asserted here, not the full
center or classification of reduced quantum moduli. -/
open Matrix
noncomputable section
namespace AdS5CFT4.Localization.BetaCentral
open BetaTraceSelection
lemma balanced_Y{d:ℕ}{X Y Z:Col d}{q:ℂ}
    (XY:X*Y=q •(Y*X))(YZ:Y*Z=q •(Z*Y))(a b c:ℕ):
    q^a • (Y*word X Y Z a b c)=q^c • (word X Y Z a b c*Y):=by
  unfold word
  calc
    _=(q^a • (Y*X^a))*Y^b*Z^c:=by simp only [Matrix.smul_mul,Matrix.mul_assoc]
    _=X^a*Y*Y^b*Z^c:=by rw [←move_left XY]
    _=X^a*Y^b*(Y*Z^c):=by
      rw [Matrix.mul_assoc (X^a) Y (Y^b),(Commute.refl Y).pow_right b |>.eq]
      simp only [Matrix.mul_assoc]
    _=_:=by rw [move_right YZ,Matrix.mul_smul];simp only [Matrix.mul_assoc]
lemma balanced_Z{d:ℕ}{X Y Z:Col d}{q:ℂ}
    (YZ:Y*Z=q •(Z*Y))(ZX:Z*X=q •(X*Z))(a b c:ℕ):
    q^b • (Z*word X Y Z a b c)=q^a • (word X Y Z a b c*Z):=by
  unfold word
  calc
    _=q^b • ((Z*X^a)*Y^b*Z^c):=by simp only [Matrix.mul_assoc]
    _=q^b • ((q^a • (X^a*Z))*Y^b*Z^c):=by rw [move_right ZX]
    _=q^a • (X^a*(q^b • (Z*Y^b))*Z^c):=by
      simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.mul_assoc,mul_comm (q^b)]
    _=q^a • (X^a*(Y^b*Z)*Z^c):=by rw [←move_left YZ]
    _=_:=by
      simp only [Matrix.mul_assoc]
      rw [(Commute.refl Z).pow_right c |>.eq]
lemma scalar_cancel{d:ℕ}{A B:Col d}{z:ℂ}(Z:z≠0)(E:z • A=z • B):A=B:=by
  have F:=congrArg (fun M:Col d↦z⁻¹ • M) E
  simpa only [smul_smul,inv_mul_cancel₀ Z,one_smul] using F
theorem central_word{d:ℕ}(X Y Z:Col d){q:ℂ}(Q:q≠0)
    (XY:X*Y=q •(Y*X))(YZ:Y*Z=q •(Z*Y))(ZX:Z*X=q •(X*Z))
    (a b c:ℕ)(AB:q^a=q^b)(BC:q^b=q^c):
    Commute X (word X Y Z a b c) ∧ Commute Y (word X Y Z a b c) ∧
      Commute Z (word X Y Z a b c):=by
  have A:=balanced_word XY ZX a b c
  have B:=balanced_Y XY YZ a b c
  have C:=balanced_Z YZ ZX a b c
  rw [←BC] at A
  rw [AB,←BC] at B
  rw [AB] at C
  exact ⟨scalar_cancel (pow_ne_zero _ Q) A,scalar_cancel (pow_ne_zero _ Q) B,scalar_cancel (pow_ne_zero _ Q) C⟩
theorem central_coordinates{d n:ℕ}(X Y Z:Col d){q:ℂ}(Q:q≠0)(R:q^n=1)
    (XY:X*Y=q •(Y*X))(YZ:Y*Z=q •(Z*Y))(ZX:Z*X=q •(X*Z)):
    (∀A∈({X^n,Y^n,Z^n,X*Y*Z}:Finset (Col d)),Commute X A ∧ Commute Y A ∧ Commute Z A):=by
  intro A H
  simp only [Finset.mem_insert,Finset.mem_singleton] at H
  rcases H with rfl|rfl|rfl|rfl
  · simpa [word] using central_word X Y Z Q XY YZ ZX n 0 0 (by simp [R]) (by simp)
  · simpa [word] using central_word X Y Z Q XY YZ ZX 0 n 0 (by simp [R]) (by simp [R])
  · simpa [word] using central_word X Y Z Q XY YZ ZX 0 0 n (by simp) (by simp [R])
  · simpa [word] using central_word X Y Z Q XY YZ ZX 1 1 1 rfl rfl
#print axioms central_word
#print axioms central_coordinates
end AdS5CFT4.Localization.BetaCentral
