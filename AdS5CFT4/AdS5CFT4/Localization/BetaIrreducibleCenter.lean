import AdS5CFT4.Localization.BetaIrreducibleRank
/-! Genuine Schur lemma on the finite complex q-matrix representation,
then scalar central powers on a simple rational-beta block. -/
noncomputable section
open Module LinearMap Function
namespace AdS5CFT4.Localization.BetaOrbit

theorem scalar_central(n:ℕ){X Y Z:E (n+1)}(I:irreducible X Y Z)
    (A:E (n+1))(AX:Commute A X)(AY:Commute A Y)(AZ:Commute A Z):
    ∃s:ℂ,A=s • (1:E (n+1)):=by
  obtain ⟨s,S⟩:=A.exists_eigenvalue
  obtain ⟨v,H⟩:=S.exists_hasEigenvector
  let W:=A.eigenspace s
  have inv(B:E (n+1))(AB:Commute A B):invariant W B:=by
    intro w M
    change w∈A.eigenspace s at M
    change B w∈A.eigenspace s
    rw [Module.End.mem_eigenspace_iff] at M ⊢
    have E:=congrArg (fun T:E (n+1)=>T w) AB.eq
    change A (B w)=B (A w) at E
    rw [E,M,map_smul]
  rcases I W (inv X AX) (inv Y AY) (inv Z AZ) with J|J
  · have V:v∈W:=H.1
    rw [J,Submodule.mem_bot] at V
    exact False.elim (H.2 V)
  · refine ⟨s,?_⟩
    apply LinearMap.ext
    intro w
    have M:w∈W:=by rw [J];simp
    change w∈A.eigenspace s at M
    rw [Module.End.mem_eigenspace_iff] at M
    simpa using M

lemma move_right_power{d:ℕ}{X Y:E d}{q:ℂ}(H:X*Y=q •(Y*X))(k:ℕ):
    X*Y^k=q^k •(Y^k*X):=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [pow_succ',←mul_assoc,H,smul_mul_assoc,mul_assoc,ih,mul_smul_comm,smul_smul,
      pow_succ',mul_assoc]

lemma move_left_power{d:ℕ}{X Y:E d}{q:ℂ}(H:X*Y=q •(Y*X))(k:ℕ):
    X^k*Y=q^k •(Y*X^k):=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [pow_succ',mul_assoc,ih,mul_smul_comm,←mul_assoc,H,smul_mul_assoc,
      smul_smul,pow_succ,mul_assoc]

theorem scalar_power(n k:ℕ){q:ℂ}{X Y Z:E (n+1)}
    (R:q^k=1)(F:fRelations q X Y Z)(I:irreducible X Y Z):
    ∃s:ℂ,Y^k=s • (1:E (n+1)):=by
  have AX:Commute X (Y^k):=by
    change X*Y^k=Y^k*X
    rw [move_right_power F.1 k,R,one_smul]
  have AZ:Commute (Y^k) Z:=by
    change Y^k*Z=Z*Y^k
    rw [move_left_power F.2.1 k,R,one_smul]
  exact scalar_central n I (Y^k) AX.symm ((Commute.refl Y).pow_left k) AZ

lemma commute_next{d:ℕ}{q:ℂ}{X Y Z:E d}(F:fRelations q X Y Z):
    Commute X (Y*Z):=by
  change X*(Y*Z)=(Y*Z)*X
  calc
    _=(X*Y)*Z:=by rw [mul_assoc]
    _=q •((Y*X)*Z):=by rw [F.1,smul_mul_assoc]
    _=Y*(q •(X*Z)):=by rw [mul_smul_comm,mul_assoc]
    _=_:=by rw [←F.2.2,mul_assoc]

theorem scalar_xyz(n:ℕ){q:ℂ}{X Y Z:E (n+1)}
    (F:fRelations q X Y Z)(I:irreducible X Y Z):∃s:ℂ,X*Y*Z=s • (1:E (n+1)):=by
  have A:=commute_next F
  have B:=commute_next (cyclic_f F)
  have C:=commute_next (cyclic_f (cyclic_f F))
  have R:X*Y*Z=Y*Z*X:=by simpa [mul_assoc] using A.eq
  have T:Y*Z*X=Z*X*Y:=by simpa [mul_assoc] using B.eq
  have H1:Commute X (X*Y*Z):=by
    rw [mul_assoc]
    exact (Commute.refl X).mul_right A
  have H2:Commute Y (X*Y*Z):=by
    rw [R,mul_assoc]
    exact (Commute.refl Y).mul_right B
  have H3:Commute Z (X*Y*Z):=by
    rw [R,T,mul_assoc]
    exact (Commute.refl Z).mul_right C
  exact scalar_central n I (X*Y*Z) H1.symm H2.symm H3.symm

#print axioms scalar_central
#print axioms scalar_power
#print axioms scalar_xyz
end AdS5CFT4.Localization.BetaOrbit
