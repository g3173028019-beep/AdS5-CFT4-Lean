import AdS5CFT4.SUSY.AnalyticWardLeading

/-! Actual exterior multiplication and odd contraction respect their
physical degrees. Use the already checked Euler action, not a
postulated abstract degree operation. The eigenvalue statement
then lets us control the precise leading component of an odd Ward
operator without implementing quantum coefficient derivatives. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.AnalyticWard
variable {R:Type*}[Field R][CharZero R]{I:Type*}[Fintype I][DecidableEq I][LinearOrder I]

lemma coeff_smul_basis(a:R)(t s:Finset I):
 coeff (a • grassBasis (R:=R) t) s=if t=s then a else 0:=by
 unfold coeff
 rw [map_smul]
 change a*(grassBasis.repr (grassBasis t) s)=_
 rw [Module.Basis.repr_self_apply]
 by_cases H:t=s <;>simp [H]

lemma coeff_euler(f:Grass R I)(s:Finset I):
 coeff (euler f) s=(s.card:R)*coeff f s:=by
 conv_lhs=>rw [←basis_sum f]
 unfold coeff
 rw [map_sum]
 simp only [map_smul,euler_basis,smul_smul]
 rw [map_sum]
 change (Finsupp.lapply s : (Finset I →₀ R)→ₗ[R] R)
   (∑t:Finset I,grassBasis.repr ((coeff f t*(t.card:R)) • grassBasis t))=_
 rw [map_sum]
 change (∑t:Finset I, coeff ((coeff f t*(t.card:R)) • grassBasis t) s)=_
 simp_rw [coeff_smul_basis]
 simp [coeff,mul_comm]

theorem homogeneous_of_euler {d:ℕ}{f:Grass R I}
 (H:euler f=(d:R) • f):homogeneous d f:=by
 intro s hs
 have E:=congrArg (fun v:Grass R I=>coeff v s) H
 rw [coeff_euler] at E
 have T:(s.card:R)*coeff f s=(d:R)*coeff f s:=by simpa [coeff,smul_eq_mul] using E
 have A:((s.card:R)-(d:R))*coeff f s=0:=by linear_combination T
 apply (mul_eq_zero.mp A).resolve_left
 exact sub_ne_zero.mpr (by exact_mod_cast hs)

lemma euler_wedge_mul(n:ℕ)(v:Fin n→OddVec R I)(f:Grass R I):
 euler (ExteriorAlgebra.ιMulti R n v*f)=(n:R) • (ExteriorAlgebra.ιMulti R n v*f)+
 ExteriorAlgebra.ιMulti R n v*euler f:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   rw [ExteriorAlgebra.ιMulti_succ_apply,mul_assoc,euler_gen_mul,ih]
   rw [mul_add,mul_smul_comm,←mul_assoc _ _ (euler f),Nat.cast_succ,add_smul,one_smul]
   abel

theorem homogeneous_mul {d k:ℕ}{f g:Grass R I}
 (hf:homogeneous d f)(hg:homogeneous k g):homogeneous (d+k) (f*g):=by
 apply homogeneous_of_euler
 have E:∀s:Finset I,euler (grassBasis (R:=R) s*g)=
   (s.card:R) • (grassBasis (R:=R) s*g)+grassBasis (R:=R) s*euler g:=by
  intro s;unfold grassBasis
  rw [ExteriorAlgebra.basis_apply]
  exact euler_wedge_mul _ _ _
 calc
  _=euler ((∑s:Finset I,coeff f s • grassBasis s)*g):=by rw [basis_sum]
  _=∑s:Finset I,coeff f s • euler (grassBasis s*g):=by rw [Finset.sum_mul,map_sum];simp only [smul_mul_assoc,map_smul]
  _=∑s:Finset I,(d+k:R) • ((coeff f s • grassBasis s)*g):=by
   apply Finset.sum_congr rfl
   intro s hs
   by_cases hd:s.card=d
   · rw [E,hd,euler_homogeneous hg,mul_smul_comm,smul_add,smul_smul,smul_smul,smul_mul_assoc,smul_smul,add_mul]
     rw [add_smul,mul_comm (d:R),mul_comm (k:R)]
   · simp [hf s hd]
  _=_:=by rw [←Finset.smul_sum,←Finset.sum_mul,basis_sum,Nat.cast_add]

lemma euler_pick_wedge(i:I)(n:ℕ)(v:Fin n→OddVec R I):
 euler (pick i (ExteriorAlgebra.ιMulti R n v))=
 ((n:R)-1) • pick i (ExteriorAlgebra.ιMulti R n v):=by
 induction n with
 | zero=>simp [pick]
 | succ n ih=>
   rw [ExteriorAlgebra.ιMulti_succ_apply,pick_mul_gen,map_sub,map_smul,euler_wedge,euler_gen_mul,ih]
   rw [mul_smul_comm,Nat.cast_succ,add_sub_cancel_right,smul_sub,smul_smul,smul_smul,mul_comm (v 0 i)]
   congr 1
   let X:=ExteriorAlgebra.ι R (v 0)*pick i (ExteriorAlgebra.ιMulti R n (Matrix.vecTail v))
   change X+((n:R)-1) • X=(n:R) • X
   calc
    _=(1:R) • X+((n:R)-1) • X:=by rw [one_smul]
    _=((1:R)+((n:R)-1)) • X:=by rw [add_smul]
    _=_:=by congr 1;ring

theorem homogeneous_pick {d:ℕ}{f:Grass R I}(hd:0<d)(hf:homogeneous d f)(i:I):
 homogeneous (d-1) (pick i f):=by
 apply homogeneous_of_euler
 have E:∀s:Finset I,euler (pick i (grassBasis (R:=R) s))=((s.card:R)-1) • pick i (grassBasis (R:=R) s):=by
  intro s;unfold grassBasis
  rw [ExteriorAlgebra.basis_apply]
  exact euler_pick_wedge i _ _
 calc
  _=euler (pick i (∑s:Finset I,coeff f s • grassBasis s)):=by rw [basis_sum]
  _=∑s:Finset I,coeff f s • euler (pick i (grassBasis s)):=by simp only [map_sum,map_smul]
  _=∑s:Finset I,(↑(d-1):R) • (coeff f s • pick i (grassBasis s)):=by
   apply Finset.sum_congr rfl;intro s hs
   by_cases h:s.card=d
   · rw [E,h,Nat.cast_sub (by omega : 1≤d),Nat.cast_one,smul_smul,smul_smul,mul_comm]
   · simp [hf s h]
  _=_:=by
   rw [←Finset.smul_sum]
   congr 1
   conv_rhs=>rw [←basis_sum f]
   simp only [map_sum,map_smul]

#print axioms homogeneous_of_euler
#print axioms homogeneous_mul
#print axioms homogeneous_pick
end AdS5CFT4.SUSY.AnalyticWard
