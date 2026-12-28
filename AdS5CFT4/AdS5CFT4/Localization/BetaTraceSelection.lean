import AdS5CFT4.Localization.BetaRankObstruction
/-! Finite-color F-flat trace selection on any invertible three-scalar
beta-deformed branch, not only the known rational clock example.
The true cyclic matrix relation and ordinary trace yield the same
residue selection for all finite ranks and all positive powers.
This is necessary, not a classification of F/D-flat vacua. -/
noncomputable section
open Matrix
namespace AdS5CFT4.Localization.BetaTraceSelection
abbrev Col(d:ℕ):=Matrix (Fin d) (Fin d) ℂ
lemma move_right{d:ℕ}{X Y:Col d}{q:ℂ}(H:X*Y=q •(Y*X))(n:ℕ):
    X*Y^n=q^n •(Y^n*X):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ,←Matrix.mul_assoc,ih,Matrix.smul_mul,Matrix.mul_assoc,H,Matrix.mul_smul,smul_smul,
      ←Matrix.mul_assoc,pow_succ]
lemma move_left{d:ℕ}{X Y:Col d}{q:ℂ}(H:X*Y=q •(Y*X))(n:ℕ):
    X^n*Y=q^n •(Y*X^n):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ',Matrix.mul_assoc,ih,Matrix.mul_smul,←Matrix.mul_assoc,H,Matrix.smul_mul,smul_smul,
      Matrix.mul_assoc,pow_succ',mul_comm (q^n) q]
lemma trace_conjugate{d:ℕ}(X:(Col d)ˣ)(A:Col d):
    trace ((X:Col d)*A*(↑X⁻¹:Col d))=trace A:=by
  rw [Matrix.trace_mul_cycle,Units.inv_mul,one_mul]
lemma trace_cancel{d:ℕ}(X:(Col d)ˣ)(A:Col d)(r s:ℂ)
    (H:r •((X:Col d)*A)=s •(A*(X:Col d)))(T:trace A≠0):r=s:=by
  have E:=congrArg (fun B:Col d↦trace (B*(↑X⁻¹:Col d))) H
  simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,trace_conjugate] at E
  rw [Matrix.mul_assoc,Units.mul_inv,mul_one] at E
  exact mul_right_cancel₀ T E

def word{d:ℕ}(X Y Z:Col d)(a b c:ℕ):Col d:=X^a*Y^b*Z^c
lemma balanced_word{d:ℕ}{X Y Z:Col d}{q:ℂ}
    (H:X*Y=q •(Y*X))(J:Z*X=q •(X*Z))(a b c:ℕ):
    q^c •(X*word X Y Z a b c)=q^b •(word X Y Z a b c*X):=by
  unfold word
  have E:X*X^a=X^a*X:=(Commute.refl X).pow_right a |>.eq
  calc
    _=q^c •((X^a*(X*Y^b))*Z^c):=by
      rw [←Matrix.mul_assoc,←Matrix.mul_assoc,E]
      simp only [Matrix.mul_assoc]
    _=q^c •((X^a*(q^b • (Y^b*X)))*Z^c):=by rw [move_right H]
    _=(q^c*q^b) •(X^a*Y^b*(X*Z^c)):=by
      rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
      simp only [Matrix.mul_assoc]
    _=q^b •(X^a*Y^b*(Z^c*X)):=by
      rw [move_left J,Matrix.mul_smul,smul_smul,mul_comm (q^b)]
    _=_:=by rw [←Matrix.mul_assoc]
lemma cyclic_word{d:ℕ}(X Y Z:Col d)(a b c:ℕ):
    trace (word X Y Z a b c)=trace (word Y Z X b c a):=by
  unfold word
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
/-- Same trace cancellation with explicit matrix inverse, keeping all
operations in the original finite-color matrix ring. -/
lemma cancel_phase{d:ℕ}(X XI A:Col d)(R:X*XI=1)(L:XI*X=1)(r s:ℂ)
    (H:r •(X*A)=s •(A*X))(T:trace A≠0):r=s:=by
  have E:=congrArg (fun B:Col d↦trace (B*XI)) H
  simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at E
  rw [Matrix.trace_mul_cycle X A XI,L,one_mul,Matrix.mul_assoc,R,mul_one] at E
  exact mul_right_cancel₀ T E
/-- Necessary phase equalities whenever the actual word has nonzero trace.
Both X and Y lie on the invertible branch; no assumption about Z^{-1}
is even needed. -/
theorem actual_trace_phases{d:ℕ}(X Y Z XI YI:Col d)(q:ℂ)
    (XR:X*XI=1)(XL:XI*X=1)(YR:Y*YI=1)(YL:YI*Y=1)
    (XY:X*Y=q •(Y*X))(YZ:Y*Z=q •(Z*Y))(ZX:Z*X=q •(X*Z))
    (a b c:ℕ)(T:trace (word X Y Z a b c)≠0):
    q^a=q^b ∧ q^b=q^c:=by
  have E:=balanced_word XY ZX a b c
  have F:=balanced_word YZ XY b c a
  have U:trace (word Y Z X b c a)≠0:=by rw [←cyclic_word X Y Z a b c];exact T
  have R:=cancel_phase X XI (word X Y Z a b c) XR XL _ _ E T
  have S:=cancel_phase Y YI (word Y Z X b c a) YR YL _ _ F U
  exact ⟨S.trans R,R.symm⟩
#print axioms balanced_word
#print axioms actual_trace_phases
end AdS5CFT4.Localization.BetaTraceSelection
