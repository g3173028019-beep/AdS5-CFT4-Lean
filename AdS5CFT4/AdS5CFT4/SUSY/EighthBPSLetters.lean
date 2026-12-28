import AdS5CFT4.SUSY.OnShellScalarShort

/-! Exact common flavor annihilator of the three actual positive
holomorphic scalar letters 0∧1, 0∧2, 0∧3 in Λ(C⁴).
A chiral supercharge annihilating all three for arbitrary momenta
has flavor along e₀; no antichiral flavor does so. This is a free
on-shell statement for all spinor momenta, not a QFT existence proof. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.EighthBPS
open ScalarShort

def thirdScalar(i:Fin 3):Multiplet:=letter 0*letter i.succ
lemma third_insert(f:Module.Dual ℂ RVector)(i:Fin 3):
 insert f (thirdScalar i)=f (rBasis 0) • letter i.succ-f (rBasis i.succ) • letter 0:=by
 change CliffordAlgebra.contractLeft f (CliffordAlgebra.ι _ (rBasis 0)*letter i.succ)=_
 rw [CliffordAlgebra.contractLeft_ι_mul]
 change _ - letter 0*insert f (letter i.succ)=_
 rw [insert_letter,mul_smul_comm,mul_one]

lemma scalar_neq(i:Fin 3):thirdScalar i≠0:=by
 intro E
 have H:=congrArg (insert (rCovector i.succ)) (congrArg (insert (rCovector 0)) E)
 simp [third_insert,rPairing,insert_letter] at H

theorem all_contract(f:Module.Dual ℂ RVector):
 (∀i:Fin 3,insert f (thirdScalar i)=0)↔f=0:=by
 constructor
 · intro h
   have H:(∀i:Fin 4,f (rBasis i)=0):=by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · have J:=congrArg (insert (rCovector 1)) (h 0)
      simpa [third_insert,insert_letter,rPairing] using J
    · have J:=congrArg (insert (rCovector 0)) (h j)
      simpa [third_insert,insert_letter,rPairing] using J
   apply LinearMap.ext
   intro v
   have B:v=∑i:Fin 4,v i • rBasis i:=by
    funext j
    simp [rBasis,Pi.single_apply,Finset.sum_apply',smul_eq_mul]
   nth_rw 1 [B]
   simp [map_sum,H]
 · rintro rfl i
   simp [third_insert]

theorem all_create(v:RVector):
 (∀i:Fin 3,wedge v (thirdScalar i)=0)↔v=v 0 • rBasis 0:=by
 constructor
 · intro h
   have H(k:Fin 3):v k.succ=0:=by
    let j:Fin 3:=if k=0 then 1 else 0
    have hj:k≠j:=by
     by_cases hk:k=0
     · simp [j,hk]
     · simpa [j,hk] using hk
    have D:insert (rCovector k.succ) (thirdScalar j)=0:=by
     simp [third_insert,rPairing,Fin.succ_ne_zero,Ne.symm hj,Ne.symm (Fin.succ_ne_zero k)]
    have W:=wedge_insert v (rCovector k.succ) (thirdScalar j)
    rw [h j,D,map_zero,show wedge v 0=0 by simp [wedge],zero_add] at W
    have P: (rCovector k.succ) v=0:=(smul_eq_zero.mp W.symm).resolve_right (scalar_neq j)
    simpa [rCovector] using P
   funext k
   refine Fin.cases ?_ (fun j=>?_) k
   · simp [rBasis]
   · simp [rBasis,H j]
 · intro E j
   nth_rw 1 [E]
   change ExteriorAlgebra.ι ℂ (v 0 • rBasis 0)* (ExteriorAlgebra.ι ℂ (rBasis 0)*letter j.succ)=0
   rw [map_smul,smul_mul_assoc,←mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul,smul_zero]

#print axioms all_contract
#print axioms all_create
end AdS5CFT4.SUSY.EighthBPS
