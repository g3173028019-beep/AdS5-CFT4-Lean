import AdS5CFT4.Perturbative.XXXFusionLocal

/-! Assemble the actual fused row for arbitrary finite length.
The original two-auxiliary ordered monodromy decomposes into a
spin-one quotient row plus the invariant singlet row. The local
block-triangularity is propagated by multiplication, not postulated
as a transfer-matrix fusion relation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.Fusion
open Matrix
open scoped Kronecker

def spinOneMono(v:ℂ):(n:ℕ)→Row n→Row n→Matrix Trip Trip ℂ
  | 0,_,_=>1
  | n+1,x,y=>fusedLocal v x.1 y.1*spinOneMono v n x.2 y.2

def singletFactor(v:ℂ)(n:ℕ)(x y:Row n):ℂ:=if x=y then qdet v^n else 0

theorem right_projection(A:Both ℂ)(H:symOut*A*antiIn=0):
    symOut*A=(symOut*A*symIn)*symOut:=by
  calc
    _=(symOut*A)*(1:Both ℂ):=by rw [Matrix.mul_one]
    _=(symOut*A)*(symIn*symOut+antiIn*antiOut):=by rw [actual_resolution]
    _=_:=by rw [Matrix.mul_add,←Matrix.mul_assoc (symOut*A) symIn symOut,
      ←Matrix.mul_assoc (symOut*A) antiIn antiOut,H,Matrix.zero_mul,add_zero]

theorem projected_product(A B:Both ℂ)(H:symOut*A*antiIn=0):
    symOut*(A*B)*symIn=(symOut*A*symIn)*(symOut*B*symIn):=by
  calc
    _=(symOut*A)*B*symIn:=by rw [Matrix.mul_assoc symOut A B]
    _=((symOut*A*symIn)*symOut)*B*symIn:=congrArg (fun X:Matrix Trip D ℂ=>X*B*symIn) (right_projection A H)
    _=_:=by simp only [Matrix.mul_assoc]

theorem actual_spin_one_row(v:ℂ)(n:ℕ)(x y:Row n):
    symOut*rowA (v+1) v n x y*symIn=spinOneMono v n x y:=by
  induction n with
  | zero=>
    change symOut*(∑ _ : Unit,(1:Aux ℂ)⊗ₖ(1:Aux ℂ))*symIn=1
    simp [Matrix.one_kronecker_one,sym_inverse]
  | succ n ih=>
    rw [rowA_step,projected_product _ _ (local_cross_zero v x.1 y.1),ih]
    rfl

theorem singlet_step(v:ℂ)(n:ℕ)(x y:Row (n+1)):
    singletFactor v (n+1) x y=(if x.1=y.1 then qdet v else 0)*singletFactor v n x.2 y.2:=by
  rcases x with ⟨p,x⟩;rcases y with ⟨q,y⟩
  unfold singletFactor
  change (if (p,x)=(q,y) then qdet v^(n+1) else 0)=
      (if p=q then qdet v else 0)*(if x=y then qdet v^n else 0)
  simp only [Prod.mk.injEq]
  by_cases P:p=q <;>by_cases W:x=y <;>simp [P,W,pow_succ,mul_comm]

theorem actual_singlet_row(v:ℂ)(n:ℕ)(x y:Row n):
    rowA (v+1) v n x y*antiIn=singletFactor v n x y • antiIn:=by
  induction n with
  | zero=>
    change (∑ _ : Unit,(1:Aux ℂ)⊗ₖ(1:Aux ℂ))*antiIn=(if x=y then qdet v^0 else 0) • antiIn
    have E:x=y:=by exact @Subsingleton.elim Unit inferInstance x y
    simp [Matrix.one_kronecker_one,E]
  | succ n ih=>
    rw [rowA_step,Matrix.mul_assoc,ih,Matrix.mul_smul,local_singlet,smul_smul,singlet_step]
    rw [mul_comm]

theorem singlet_read(v:ℂ)(n:ℕ)(x y:Row n):
    (antiOut*rowA (v+1) v n x y*antiIn).trace=singletFactor v n x y:=by
  rw [Matrix.mul_assoc,actual_singlet_row,Matrix.mul_smul,anti_inverse,Matrix.trace_smul]
  simp

#print axioms actual_spin_one_row
#print axioms actual_singlet_row
#print axioms singlet_read
end AdS5CFT4.Perturbative.XXX.Fusion
