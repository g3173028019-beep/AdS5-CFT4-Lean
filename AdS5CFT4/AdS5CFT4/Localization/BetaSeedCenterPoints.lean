import AdS5CFT4.Localization.BetaDflatNormalForm
import AdS5CFT4.Localization.BetaCenterRelation
import Mathlib.GroupTheory.Perm.Fin
/-! Independent converse on the actual selected rational beta
hypersurface. Any nonzero u,v and arbitrary t are realized by the
literal primitive clock-shift D-flat matrices, with the required
fourth central coordinate w fixed by the genuine matrix relation.
This shows an actual complex coordinate chart, not just necessity. -/
open Matrix Module Finset
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.BetaMatrix
open BetaOrbit BetaMoment BetaTraceSelection
def reverseSeed(n:ℕ)(q:ℂ):MatC (n+1):=(shiftSeed n)ᴴ*(clockSeed n q)ᴴ
def seedX(n:ℕ)(q l:ℂ):MatC (n+1):=l • clockSeed n q
def seedY(n:ℕ)(r:ℂ):MatC (n+1):=r • shiftSeed n
def seedZ(n:ℕ)(q l r t:ℂ):MatC (n+1):=(t/(l*r)) • reverseSeed n q
lemma rotate_phase(n:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1))(j:Fin (n+1)):
    q^(finRotate (n+1) j).val=q*q^j.val:=by
  refine Fin.lastCases ?_ (fun i:Fin n↦?_) j
  · rw [finRotate_last,Fin.val_zero,pow_zero,Fin.val_last,←pow_succ',Q.pow_eq_one]
  · have J:finRotate (n+1) i.castSucc=i.succ:=finRotate_of_lt i.isLt
    rw [J,Fin.val_succ,Fin.val_castSucc,pow_succ']
lemma clock_shift(n:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1)):
    clockSeed n q*shiftSeed n=q •(shiftSeed n*clockSeed n q):=by
  unfold clockSeed
  ext i j
  rw [Matrix.diagonal_mul,Matrix.smul_apply,Matrix.mul_diagonal,shift_seed_apply]
  by_cases H:i=finRotate (n+1) j
  · rw [if_pos H,one_mul,mul_one,smul_eq_mul,H,rotate_phase n Q]
  · rw [if_neg H,mul_zero,zero_mul,smul_zero]
lemma shift_reverse(n:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1)):
    shiftSeed n*reverseSeed n q=q •(reverseSeed n q*shiftSeed n):=by
  let C:=clockSeed n q;let P:=shiftSeed n
  have CU:twoSidedUnitary C:=clock_seed_unitary n Q
  have PU:twoSidedUnitary P:=shift_seed_unitary n
  have E:C*P=q •(P*C):=clock_shift n Q
  have F:P*Cᴴ=q •(Cᴴ*P):=by
    have A:=congrArg (fun M:MatC (n+1)↦Cᴴ*M*Cᴴ) E
    simp only [Matrix.mul_smul,Matrix.smul_mul] at A
    rw [←Matrix.mul_assoc Cᴴ C P,CU.2,one_mul,←Matrix.mul_assoc Cᴴ P C,Matrix.mul_assoc (Cᴴ*P) C Cᴴ,CU.1,mul_one] at A
    exact A
  have A:=congrArg (fun M:MatC (n+1)↦Pᴴ*M) F
  simp only [Matrix.mul_smul] at A
  rw [←Matrix.mul_assoc Pᴴ P Cᴴ,PU.2,one_mul] at A
  change P*(Pᴴ*Cᴴ)=q •((Pᴴ*Cᴴ)*P)
  rw [←Matrix.mul_assoc,PU.1,one_mul,Matrix.mul_assoc]
  exact A
lemma reverse_clock(n:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1)):
    reverseSeed n q*clockSeed n q=q •(clockSeed n q*reverseSeed n q):=by
  let C:=clockSeed n q;let P:=shiftSeed n
  have CU:twoSidedUnitary C:=clock_seed_unitary n Q
  have PU:twoSidedUnitary P:=shift_seed_unitary n
  have E:C*P=q •(P*C):=clock_shift n Q
  have F:Pᴴ*C=q •(C*Pᴴ):=by
    have A:=congrArg (fun M:MatC (n+1)↦Pᴴ*M*Pᴴ) E
    simp only [Matrix.mul_smul,Matrix.smul_mul] at A
    rw [←Matrix.mul_assoc Pᴴ C P,Matrix.mul_assoc (Pᴴ*C) P Pᴴ,PU.1,mul_one,←Matrix.mul_assoc Pᴴ P C,PU.2,one_mul] at A
    exact A
  have A:=congrArg (fun M:MatC (n+1)↦M*Cᴴ) F
  simp only [Matrix.smul_mul] at A
  rw [Matrix.mul_assoc Pᴴ C Cᴴ,CU.1,mul_one] at A
  change (Pᴴ*Cᴴ)*C=q •(C*(Pᴴ*Cᴴ))
  rw [Matrix.mul_assoc Pᴴ Cᴴ C,CU.2,mul_one,←Matrix.mul_assoc]
  exact A
lemma scaled_relation{d:ℕ}{A B:MatC d}{q:ℂ}(H:A*B=q •(B*A))(a b:ℂ):
    (a •A)*(b •B)=q •((b •B)*(a •A)):=by
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,H]
  rw [show b*(a*q)=q*(a*b) by ring]
theorem seed_FD(n:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1))(l r t:ℂ):
    seedX n q l*seedY n r=q •(seedY n r*seedX n q l) ∧
    seedY n r*seedZ n q l r t=q •(seedZ n q l r t*seedY n r) ∧
    seedZ n q l r t*seedX n q l=q •(seedX n q l*seedZ n q l r t) ∧
    normalMoment (![seedX n q l,seedY n r,seedZ n q l r t]:Fin 3→MatC (n+1))=0:=by
  refine ⟨scaled_relation (clock_shift n Q) _ _,scaled_relation (shift_reverse n Q) _ _,
    scaled_relation (reverse_clock n Q) _ _,?_⟩
  unfold normalMoment seedX seedY seedZ reverseSeed
  rw [Fin.sum_univ_three]
  let A:=l • clockSeed n q
  let B:=r • shiftSeed n
  let C:=(t/(l*r)) • ((shiftSeed n)ᴴ*(clockSeed n q)ᴴ)
  change (A*Aᴴ-Aᴴ*A)+(B*Bᴴ-Bᴴ*B)+(C*Cᴴ-Cᴴ*C)=0
  dsimp only [A,B,C]
  have CU:=clock_seed_unitary n Q
  have PU:=shift_seed_unitary n
  rw [normal_scaled CU l,normal_scaled PU r,normal_scaled (unit_product (unit_adjoint PU) (unit_adjoint CU)) (t/(l*r))]
  simp
lemma clock_power(n:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1)):
    (clockSeed n q)^(n+1)=1:=by
  unfold clockSeed
  rw [Matrix.diagonal_pow]
  ext i j
  by_cases H:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    rw [Pi.pow_apply,←pow_mul,mul_comm i.val, pow_mul,Q.pow_eq_one,one_pow]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,H]
lemma perm_power{ι:Type*}[Fintype ι][DecidableEq ι](s:Equiv.Perm ι)(k:ℕ):
    (s.permMatrix ℂ)^k=(s^k).permMatrix ℂ:=by
  induction k with
  | zero=>simp
  | succ k IH=>
    rw [pow_succ',IH,pow_succ s,Matrix.permMatrix_mul]
lemma rotate_order(n:ℕ):(finRotate (n+1))^(n+1)=1:=by
  cases n with
  | zero=>change (finRotate 1)^1=1;rw [pow_one,finRotate_one];rfl
  | succ n=>
    have E:orderOf (finRotate (n+2))=n+2:=by
      rw [(isCycle_finRotate (n:=n)).orderOf,supportFinset_finRotate,Finset.card_univ,Fintype.card_fin]
    calc
      (finRotate (n+2))^(n+2)=(finRotate (n+2))^orderOf (finRotate (n+2)):=congrArg (fun k:ℕ↦(finRotate (n+2))^k) E.symm
      _=1:=pow_orderOf_eq_one _
lemma shift_power(n:ℕ):(shiftSeed n)^(n+1)=1:=by
  unfold shiftSeed
  rw [perm_power,inv_pow,rotate_order,inv_one,Matrix.permMatrix_one]
lemma seedX_power(n:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1))(l:ℂ):
    (seedX n q l)^(n+1)=l^(n+1) • (1:MatC (n+1)):=by rw [seedX,smul_pow,clock_power n Q]
lemma seedY_power(n:ℕ)(r:ℂ):
    (seedY n r)^(n+1)=r^(n+1) • (1:MatC (n+1)):=by rw [seedY,smul_pow,shift_power]
lemma seed_xyz(n:ℕ){q l r t:ℂ}(Q:IsPrimitiveRoot q (n+1))(L0:l≠0)(R0:r≠0):
    seedX n q l*seedY n r*seedZ n q l r t=t • (1:MatC (n+1)):=by
  unfold seedX seedY seedZ reverseSeed
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  have CU:=clock_seed_unitary n Q
  have PU:=shift_seed_unitary n
  rw [Matrix.mul_assoc (clockSeed n q) (shiftSeed n),
    ←Matrix.mul_assoc (shiftSeed n) (shiftSeed n)ᴴ,PU.1,one_mul,CU.1]
  congr 1
  field_simp
theorem seed_invertible(n:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1)){l r:ℂ}(L0:l≠0)(R0:r≠0):
    ((l⁻¹) • (clockSeed n q)ᴴ)*seedX n q l=1 ∧
    ((r⁻¹) • (shiftSeed n)ᴴ)*seedY n r=1:=by
  constructor
  · simp [seedX,Matrix.smul_mul,Matrix.mul_smul,smul_smul,(clock_seed_unitary n Q).2,L0]
  · simp [seedY,Matrix.smul_mul,Matrix.mul_smul,smul_smul,(shift_seed_unitary n).2,R0]
/-- Every point of the selected central hypersurface with nonzero u,v
is realized by genuine F/D-flat matrices. -/
theorem central_point_realized(n:ℕ){q u v:ℂ}(Q:IsPrimitiveRoot q (n+1))(U0:u≠0)(V0:v≠0)(t:ℂ):
    ∃X Y Z XI YI:MatC (n+1),XI*X=1 ∧ YI*Y=1 ∧
      X*Y=q •(Y*X) ∧ Y*Z=q •(Z*Y) ∧ Z*X=q •(X*Z) ∧
      normalMoment (![X,Y,Z]:Fin 3→MatC (n+1))=0 ∧
      X^(n+1)=u • (1:MatC (n+1)) ∧ Y^(n+1)=v • (1:MatC (n+1)) ∧
      X*Y*Z=t • (1:MatC (n+1)) ∧
      Z^(n+1)=(q^triangle (n+1)*t^(n+1)/(u*v)) • (1:MatC (n+1)):=by
  obtain ⟨l,L⟩:=IsAlgClosed.exists_pow_nat_eq u (by omega:0<n+1)
  obtain ⟨r,R⟩:=IsAlgClosed.exists_pow_nat_eq v (by omega:0<n+1)
  have L0:=root_nonzero (by omega:0<n+1) L U0
  have R0:=root_nonzero (by omega:0<n+1) R V0
  let X:=seedX n q l
  let Y:=seedY n r
  let Z:=seedZ n q l r t
  have U:X^(n+1)=u • (1:MatC (n+1)):=by change (seedX n q l)^(n+1)=_;rw [seedX_power n Q,L]
  have V:Y^(n+1)=v • (1:MatC (n+1)):=by change (seedY n r)^(n+1)=_;rw [seedY_power,R]
  have T:X*Y*Z=t • (1:MatC (n+1)):=seed_xyz n Q L0 R0
  obtain ⟨XY,YZ,ZX,D⟩:=seed_FD n Q l r t
  obtain ⟨XI,YI⟩:=seed_invertible n Q L0 R0
  refine ⟨X,Y,Z,_,_,XI,YI,XY,YZ,ZX,D,U,V,T,?_⟩
  have E:=actual_power_relation XY YZ ZX (n+1)
  change X^(n+1)*Y^(n+1)*Z^(n+1)=q^triangle (n+1) • (X*Y*Z)^(n+1) at E
  rw [U,V,T] at E
  apply BetaCentral.scalar_cancel (mul_ne_zero U0 V0)
  simp only [Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,smul_pow,one_pow] at E
  rw [mul_comm v u] at E
  rw [E,smul_smul]
  congr 1
  field_simp
#print axioms central_point_realized
#print axioms seed_FD
#print axioms seed_xyz
end AdS5CFT4.Localization.BetaMatrix
