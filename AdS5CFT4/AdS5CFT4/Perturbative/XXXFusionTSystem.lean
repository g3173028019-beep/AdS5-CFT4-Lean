import AdS5CFT4.Perturbative.XXXFusionRow

/-! First exact T-system relation for the actual finite periodic
XXX transfer matrix and its spin-one auxiliary quotient. With the
dimensionless rational convention R(u)=u I+P, the shifts are +1 and
0, and the quantum determinant is [v(v+2)]^L. No full finite-coupling
QSC T-hook asserted. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.Fusion
open Matrix

def fusedTransfer(v:ℂ)(n:ℕ):Matrix (Row n) (Row n) ℂ:=
    fun x y=>(spinOneMono v n x y).trace

theorem actual_trace_resolution(A:Both ℂ):
    A.trace=(symOut*A*symIn).trace+(antiOut*A*antiIn).trace:=by
  calc
    _=((symIn*symOut+antiIn*antiOut)*A).trace:=by rw [actual_resolution,Matrix.one_mul]
    _=((symIn*symOut)*A).trace+((antiIn*antiOut)*A).trace:=by rw [Matrix.add_mul,Matrix.trace_add]
    _=_:=by rw [Matrix.mul_assoc symIn symOut A,Matrix.mul_assoc antiIn antiOut A,
      Matrix.trace_mul_comm symIn (symOut*A),Matrix.trace_mul_comm antiIn (antiOut*A)]

theorem actual_T_system(v:ℂ)(n:ℕ):
    transfer (v+1) n*transfer v n=fusedTransfer v n+qdet v^n • (1:Matrix (Row n) (Row n) ℂ):=by
  ext x y
  rw [←trace_rowA,actual_trace_resolution,actual_spin_one_row,singlet_read]
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply]
  change (spinOneMono v n x y).trace+(if x=y then qdet v^n else 0)=
    (spinOneMono v n x y).trace+qdet v^n*(if x=y then 1 else 0)
  by_cases H:x=y <;>simp [H]

theorem fused_commutes_fundamental(v w:ℂ)(n:ℕ):
    transfer w n*fusedTransfer v n=fusedTransfer v n*transfer w n:=by
  have E:fusedTransfer v n=transfer (v+1) n*transfer v n-qdet v^n • (1:Matrix (Row n) (Row n) ℂ):=by
    rw [actual_T_system];abel
  rw [E,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]
  rw [←Matrix.mul_assoc,transfer_commute w (v+1),Matrix.mul_assoc,transfer_commute w v,←Matrix.mul_assoc]

theorem singular_fused_zero(n:ℕ)(N:0<n):fusedTransfer (-1) n=0:=by
  cases n with
  | zero=>omega
  | succ n=>
    ext x y
    unfold fusedTransfer
    rw [spinOneMono,actual_spin_one]
    simp [localSpinOne]

theorem actual_singular_inverse(n:ℕ)(N:0<n):
    transfer 0 n*transfer (-1) n=(-1:ℂ)^n • (1:Matrix (Row n) (Row n) ℂ):=by
  have E:=actual_T_system (-1) n
  rw [singular_fused_zero n N,zero_add] at E
  have H:qdet (-1)=-1:=by norm_num [qdet]
  rw [H] at E
  simpa using E

theorem actual_empty_fusion(v:ℂ):
    fusedTransfer v 0=3 • (1:Matrix (Row 0) (Row 0) ℂ):=by
  ext x y
  have E:x=y:=by exact @Subsingleton.elim Unit inferInstance x y
  simp [fusedTransfer,spinOneMono,Matrix.trace,Matrix.one_apply,E]

#print axioms actual_T_system
#print axioms fused_commutes_fundamental
#print axioms actual_singular_inverse
end AdS5CFT4.Perturbative.XXX.Fusion
