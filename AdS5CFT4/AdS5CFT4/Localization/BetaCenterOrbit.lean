import AdS5CFT4.Localization.BetaSeedOrbit
/-! Selected rational-beta central coordinates classify the literal
minimal-rank unitary D-flat orbits, not just the abstract algebraic
normal-form parameters. Both sides of the classification are actual
matrix fields and the full ordinary moment map. -/
open Matrix Module
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.BetaMatrix
open BetaOrbit BetaMoment
def selectedTriple(n:ℕ)(q:ℂ)(X Y Z:MatC (n+1)):Prop:=
  (∃XI:MatC (n+1),XI*X=1) ∧ (∃YI:MatC (n+1),YI*Y=1) ∧
    X*Y=q •(Y*X) ∧ Y*Z=q •(Z*Y) ∧ Z*X=q •(X*Z) ∧
    normalMoment (![X,Y,Z]:Fin 3→MatC (n+1))=0
def unitOrbit{d:ℕ}(X Y Z X' Y' Z':MatC d):Prop:=
  ∃U:MatC d,twoSidedUnitary U ∧
    X'=sim U Uᴴ X ∧ Y'=sim U Uᴴ Y ∧ Z'=sim U Uᴴ Z
lemma normal_seed(n:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1)){X Y Z:MatC (n+1)}
    (H:selectedTriple n q X Y Z):
    ∃l r t:ℂ,∃U:MatC (n+1),l≠0 ∧ r≠0 ∧ twoSidedUnitary U ∧
      X=sim U Uᴴ (seedX n q l) ∧ Y=sim U Uᴴ (seedY n r) ∧
      Z=sim U Uᴴ (seedZ n q l r t):=by
  obtain ⟨⟨XI,A⟩,⟨YI,B⟩,XY,YZ,ZX,D⟩:=H
  exact actual_dflat_unitary_normal_form n X Y Z XI YI Q XY YZ ZX A B D
lemma seed_coordinates(n:ℕ){q l r t:ℂ}(Q:IsPrimitiveRoot q (n+1))(L0:l≠0)(R0:r≠0)
    {U X Y Z:MatC (n+1)}(UU:twoSidedUnitary U)
    (DX:X=sim U Uᴴ (seedX n q l))(DY:Y=sim U Uᴴ (seedY n r))(DZ:Z=sim U Uᴴ (seedZ n q l r t)):
    X^(n+1)=l^(n+1) • (1:MatC (n+1)) ∧
      Y^(n+1)=r^(n+1) • (1:MatC (n+1)) ∧ X*Y*Z=t • (1:MatC (n+1)):=by
  constructor
  · rw [DX,←sim_pow UU,seedX_power n Q,sim_scalar_one UU]
  constructor
  · rw [DY,←sim_pow UU,seedY_power,sim_scalar_one UU]
  · rw [DX,DY,DZ,←sim_mul _ _ _ _ UU.2,←sim_mul _ _ _ _ UU.2,seed_xyz n Q L0 R0,sim_scalar_one UU]
lemma compose_normal{d:ℕ}{U U' W A A' X X':MatC d}(UU:twoSidedUnitary U)
    (AX:X=sim U Uᴴ A)(AX':X'=sim U' (U')ᴴ A')(AW:sim W Wᴴ A=A'):
    X'=sim (U'*W*Uᴴ) (U'*W*Uᴴ)ᴴ X:=by
  rw [sim_comp,sim_comp,AX,Matrix.conjTranspose_conjTranspose,sim_pull _ _ _ UU.2,AW,AX']
theorem actual_centers_classify(n:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1)){X Y Z X' Y' Z':MatC (n+1)}
    (A:selectedTriple n q X Y Z)(B:selectedTriple n q X' Y' Z'):
    unitOrbit X Y Z X' Y' Z' ↔
      X^(n+1)=(X')^(n+1) ∧ Y^(n+1)=(Y')^(n+1) ∧ X*Y*Z=X'*Y'*Z':=by
  obtain ⟨l,r,t,U,L0,R0,UU,DX,DY,DZ⟩:=normal_seed n Q A
  obtain ⟨l',r',t',U',L0',R0',UU',DX',DY',DZ'⟩:=normal_seed n Q B
  obtain ⟨PX,PY,PZ⟩:=seed_coordinates n Q L0 R0 UU DX DY DZ
  obtain ⟨PX',PY',PZ'⟩:=seed_coordinates n Q L0' R0' UU' DX' DY' DZ'
  constructor
  · rintro ⟨W,WW,EX,EY,EZ⟩
    constructor
    · rw [EX,←sim_pow WW,PX,sim_scalar_one WW]
    constructor
    · rw [EY,←sim_pow WW,PY,sim_scalar_one WW]
    · rw [EX,EY,EZ,←sim_mul _ _ _ _ WW.2,←sim_mul _ _ _ _ WW.2,PZ,sim_scalar_one WW]
  · rintro ⟨EX,EY,EZ⟩
    rw [PX,PX'] at EX
    rw [PY,PY'] at EY
    rw [PZ,PZ'] at EZ
    have L:=scalar_matrix_faithful n EX
    have R:=scalar_matrix_faithful n EY
    have T:=scalar_matrix_faithful n EZ
    subst t'
    obtain ⟨W,WW,AX,AY,AZ⟩:=seeds_orbit_unique n Q L0 R0 L0' R0' L R (t:=t)
    exact ⟨U'*W*Uᴴ,unit_product (unit_product UU' WW) (unit_adjoint UU),
      compose_normal UU DX DX' AX,compose_normal UU DY DY' AY,compose_normal UU DZ DZ' AZ⟩
#print axioms actual_centers_classify
end AdS5CFT4.Localization.BetaMatrix
