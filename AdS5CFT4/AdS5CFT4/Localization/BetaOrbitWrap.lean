import AdS5CFT4.Localization.BetaOrbitBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
/-! On the genuine cyclic eigenbasis, the first eigenline is exactly
one-dimensional. This proves the wrap coefficient of the actual shift
and gives the scalar joint commutant for every minimal-rank pair,
not only the chosen clock-shift example. -/
open Module LinearMap Function Matrix
noncomputable section
namespace AdS5CFT4.Localization.BetaOrbit
lemma diagonal_matrix{n:ℕ}(X:E (n+1))(B:Basis (Fin (n+1)) ℂ (V (n+1)))(l q:ℂ)
    (D:∀i,X (B i)=(l*q^i.val) • B i):
    X.toMatrix B B=Matrix.diagonal (fun i:Fin (n+1)↦l*q^i.val):=by
  ext i j
  by_cases A:i=j
  · subst j
    simp [LinearMap.toMatrix_apply,D,Matrix.diagonal_apply,Finsupp.single_apply]
  · simp [LinearMap.toMatrix_apply,D,Matrix.diagonal_apply,Finsupp.single_apply,A,Ne.symm A]
lemma diagonal_repr{n:ℕ}(X:E (n+1))(B:Basis (Fin (n+1)) ℂ (V (n+1)))(l q:ℂ)
    (D:∀i,X (B i)=(l*q^i.val) • B i)(w:V (n+1))(i:Fin (n+1)):
    B.repr (X w) i=(l*q^i.val)*B.repr w i:=by
  have H:=congrFun (X.toMatrix_mulVec_repr B B w) i
  rw [diagonal_matrix X B l q D,Matrix.mulVec_diagonal] at H
  exact H.symm
lemma first_eigenline{n:ℕ}(X:E (n+1))(B:Basis (Fin (n+1)) ℂ (V (n+1))){l q:ℂ}
    (Q:IsPrimitiveRoot q (n+1))(L0:l≠0)
    (D:∀i,X (B i)=(l*q^i.val) • B i)(w:V (n+1))(W:X w=l • w):
    ∃s:ℂ,w=s • B 0:=by
  refine ⟨B.repr w 0,(B.ext_elem_iff).2 ?_⟩
  intro i
  by_cases I:i=0
  · subst i
    simp [Finsupp.single_apply]
  · have F:l*q^i.val≠l:=by
      intro H
      have E:l*q^i.val=l*q^(0:ℕ):=by simpa using H
      exact I (Fin.ext (Q.pow_inj i.isLt (by omega) (mul_left_cancel₀ L0 E)))
    have H:=diagonal_repr X B l q D w i
    rw [W,map_smul,Finsupp.smul_apply,smul_eq_mul] at H
    have C:(l*q^i.val-l)*B.repr w i=0:=by linear_combination -H
    have Z:=eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr F) C
    simp [Finsupp.single_apply,I,Ne.symm I,Z]
lemma orbit_wrap{n:ℕ}(X Y:E (n+1))(B:Basis (Fin (n+1)) ℂ (V (n+1))){l q:ℂ}{v:V (n+1)}
    (Q:IsPrimitiveRoot q (n+1))(H:X*Y=q •(Y*X))(YI:Injective Y)
    (L0:l≠0)(V0:v≠0)(HV:X v=l • v)
    (O:∀i,B i=orbit Y v i.val)(D:∀i,X (B i)=(l*q^i.val) • B i):
    ∃s:ℂ,s≠0 ∧ orbit Y v (n+1)=s • v:=by
  have W:=orbit_eigen H HV (n+1)
  rw [Q.pow_eq_one,mul_one] at W
  obtain ⟨s,S⟩:=first_eigenline X B Q L0 D _ W
  rw [O 0] at S
  simp only [Fin.val_zero,orbit_zero] at S
  refine ⟨s,?_,S⟩
  intro Z
  exact orbit_nonzero Y YI V0 _ (by simpa [Z] using S)
lemma shift_ordinary{n:ℕ}(Y:E (n+1))(B:Basis (Fin (n+1)) ℂ (V (n+1)))(v:V (n+1))
    (O:∀i,B i=orbit Y v i.val)(i:Fin n):
    Y (B i.castSucc)=B i.succ:=by
  rw [O i.castSucc,O i.succ,Fin.val_castSucc,Fin.val_succ,orbit_succ]
lemma shift_last{n:ℕ}(Y:E (n+1))(B:Basis (Fin (n+1)) ℂ (V (n+1)))(v:V (n+1))
    (O:∀i,B i=orbit Y v i.val){s:ℂ}(S:orbit Y v (n+1)=s • v):
    Y (B (Fin.last n))=s • B 0:=by
  rw [O (Fin.last n),O 0,Fin.val_last,Fin.val_zero,orbit_zero,←orbit_succ,S]
/-- Full actual pair normal form at the primitive minimal rank. The
last link retains the nonzero wrap scalar instead of choosing its
nth root in advance. -/
theorem exists_wrap_basis(n:ℕ)(X Y:E (n+1)){q:ℂ}
    (Q:IsPrimitiveRoot q (n+1))(H:X*Y=q •(Y*X))(XI:Injective X)(YI:Injective Y):
    ∃l s:ℂ,∃B:Basis (Fin (n+1)) ℂ (V (n+1)),
      l≠0 ∧ s≠0 ∧ (∀i,X (B i)=(l*q^i.val) • B i) ∧
      (∀i:Fin n,Y (B i.castSucc)=B i.succ) ∧ Y (B (Fin.last n))=s • B 0:=by
  obtain ⟨l,v,B,L0,V0,HV,O,D⟩:=exists_cyclic_basis n X Y Q H XI YI
  obtain ⟨s,S0,S⟩:=orbit_wrap X Y B Q H YI L0 V0 HV O D
  exact ⟨l,s,B,L0,S0,D,shift_ordinary Y B v O,shift_last Y B v O S⟩
lemma commute_orbit{n:ℕ}(A Y:E n)(H:Commute A Y)(v:V n)(j:ℕ):
    A (orbit Y v j)=orbit Y (A v) j:=by
  induction j with
  | zero=>simp [orbit_zero]
  | succ j ih=>
    simp only [orbit_succ,←ih]
    exact congrArg (fun T:E n↦T (orbit Y v j)) H.eq
lemma orbit_smul{n:ℕ}(Y:E n)(v:V n)(s:ℂ)(j:ℕ):orbit Y (s • v) j=s • orbit Y v j:=by
  unfold orbit
  rw [map_smul]
theorem scalar_joint_commutant(n:ℕ)(X Y A:E (n+1)){q:ℂ}
    (Q:IsPrimitiveRoot q (n+1))(H:X*Y=q •(Y*X))(XI:Injective X)(YI:Injective Y)
    (AX:Commute A X)(AY:Commute A Y):
    ∃s:ℂ,A=s • (1:E (n+1)):=by
  obtain ⟨l,v,B,L0,V0,HV,O,D⟩:=exists_cyclic_basis n X Y Q H XI YI
  have W:X (A v)=l • A v:=by
    rw [show X (A v)=A (X v) from congrArg (fun T:E (n+1)↦T v) AX.eq.symm,HV,map_smul]
  obtain ⟨s,S⟩:=first_eigenline X B Q L0 D _ W
  have S':A v=s • v:=by simpa [O 0,orbit_zero] using S
  refine ⟨s,B.ext ?_⟩
  intro i
  rw [O i,commute_orbit A Y AY,S',orbit_smul]
  rfl
#print axioms exists_wrap_basis
#print axioms scalar_joint_commutant
end AdS5CFT4.Localization.BetaOrbit
