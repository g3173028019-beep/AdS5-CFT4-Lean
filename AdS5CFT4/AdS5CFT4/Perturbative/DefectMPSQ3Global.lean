import AdS5CFT4.Perturbative.DefectMPSQ3Cycle

/-! Exact third-charge selection for every finite bond
rank k and every finite physical chain length L≥3.
Use real site transpositions, not a formal wavefunction
of commuting letters. Closed cyclic traces annihilate
the total odd charge, including both seam triples. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectMPS
open Matrix Equiv Equiv.Perm Finset XYBilocal
open scoped BigOperators Fin.NatCast
variable {n:ℕ}

def translation(i:Fin (n+3)):Equiv.Perm (Fin (n+3)) where
  toFun j:=j+i
  invFun j:=j-i
  left_inv j:=add_sub_cancel_right j i
  right_inv j:=sub_add_cancel j i

theorem rotation_power(p:ℕ)(j:Fin (n+3)):
    ((finRotate (n+3))^p) j=j+(p:Fin (n+3)):=by
  induction p with
  | zero=>simp
  | succ p ih=>
    rw [pow_succ',Perm.mul_apply,ih,finRotate_apply,Nat.cast_succ]
    abel

theorem translation_is_power(i:Fin (n+3)):
    translation i=(finRotate (n+3))^i.val:=by
  apply Equiv.ext;intro j
  rw [rotation_power]
  change j+i=j+(i.val:Fin (n+3))
  simp

theorem mps_power(k p:ℕ)(f:Config (n+3)):
    mpsState k n (f∘↑((finRotate (n+3))^p))=mpsState k n f:=by
  induction p with
  | zero=>simp
  | succ p ih=>
    rw [pow_succ]
    change mpsState k n ((f∘↑((finRotate (n+3))^p))∘finRotate (n+3))=_
    rw [mps_rotation,ih]

theorem mps_translate(k:ℕ)(i:Fin (n+3)):
    permOp (translation i) (mpsState k n)=mpsState k n:=by
  funext f
  change mpsState k n (f∘translation i)=_
  rw [translation_is_power,mps_power]

theorem local3_covariance(p:Equiv.Perm (Fin (n+3)))(a b c:Fin (n+3)):
    permOp p*local3 a b c=local3 (p a) (p b) (p c)*permOp p:=by
  have K(i j l m:Fin (n+3)):
      permOp p*(P i j*P l m)= (P (p i) (p j)*P (p l) (p m))*permOp p:=by
    rw [←mul_assoc,perm_P,mul_assoc,perm_P,←mul_assoc]
  simp only [local3,mul_sub,K,sub_mul]

theorem translate_at0(i:Fin (n+3)):translation i 0=i:=by change 0+i=i; simp
theorem translate_at1(i:Fin (n+3)):translation i 1=finRotate (n+3) i:=by
  rw [finRotate_apply];change 1+i=i+1;abel
theorem translate_at2(i:Fin (n+3)):
    translation i 2=finRotate (n+3) (finRotate (n+3) i):=by
  simp only [finRotate_apply]
  change 2+i=i+1+1
  have E:(1:Fin (n+3))+1=2:=by
    apply Fin.ext
    change ((1%(n+3)+1%(n+3))%(n+3))=2%(n+3)
    rw [Nat.mod_eq_of_lt (show 1<n+3 by omega)]
  rw [add_assoc,E]
  exact add_comm _ _

theorem translate_next(f:Config (n+3))(i:Fin (n+3)):
    (f∘translation i)∘finRotate (n+3)=f∘translation (finRotate (n+3) i):=by
  funext j
  simp only [Function.comp_apply]
  congr 1
  rw [finRotate_apply i]
  change finRotate (n+3) j+i=j+(i+1)
  rw [finRotate_apply j]
  abel

theorem actual_rotated_local(k:ℕ)(f:Config (n+3))(i:Fin (n+3)):
    local3 i (finRotate (n+3) i) (finRotate (n+3) (finRotate (n+3) i)) (mpsState k n) f=
      bondState k n (f∘translation i)-bondState k n (f∘translation (finRotate (n+3) i)):=by
  have A:=congrArg (fun T:Op (n+3)=>T (mpsState k n) f)
    (local3_covariance (translation i) 0 1 2)
  change local3 0 1 2 (mpsState k n) (f∘translation i)=
    local3 (translation i 0) (translation i 1) (translation i 2)
      (permOp (translation i) (mpsState k n)) f at A
  rw [mps_translate,translate_at0,translate_at1,translate_at2] at A
  rw [←A,actual_local_zero_read,translate_next]

def physicalQ3(n:ℕ):Op (n+3):=∑ i:Fin (n+3),
  local3 i (finRotate (n+3) i) (finRotate (n+3) (finRotate (n+3) i))

theorem actual_Q3_annihilation(k n:ℕ):physicalQ3 n (mpsState k n)=0:=by
  funext f
  unfold physicalQ3
  simp only [LinearMap.sum_apply,Finset.sum_apply,Pi.zero_apply]
  simp_rw [actual_rotated_local]
  rw [Finset.sum_sub_distrib]
  have H:=Equiv.sum_comp (finRotate (n+3)) (fun i=>bondState k n (f∘translation i))
  rw [H,sub_self]

/- For any wave measured by the same finite MPS, a
nonzero Q3 eigenvalue cannot have overlap if the
physical Q3 is used with its skew-Hermitian convention.
The concrete overlap consequence will use the actual
transpose (the permutation matrices are real). -/
#print axioms actual_Q3_annihilation
end AdS5CFT4.Perturbative.DefectMPS
