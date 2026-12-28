import AdS5CFT4.SUSY.StressMarginalFrame
import AdS5CFT4.SUSY.StressMarginalNorm
import AdS5CFT4.SUSY.StressDoubletonCurrentWeights
/-! Actual linear Fock-to-matrix evaluation in the specified
self-dual Weyl frame. Extend the true three component coordinates
and the actual bilinear color trace to the tensor product. Thus
the prior four-Q result evaluates to the original self-dual
quadratic SYM density at arbitrary finite-color field data. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Matrix Finset
open scoped TensorProduct
open AdS5CFT4.Protected.Tau (Fslot)
lemma f00_ne_01:fOcc 0 0≠fOcc 0 1:=by
 intro E
 have H:=congrArg (fun p:Occupation=>p.1 (.inl 1)) E
 simp [fOcc,aStep,Finsupp.add_apply,Finsupp.single_apply] at H
lemma f00_ne_11:fOcc 0 0≠fOcc 1 1:=by
 intro E
 have H:=congrArg (fun p:Occupation=>p.1 (.inl 1)) E
 simp [fOcc,aStep,Finsupp.add_apply,Finsupp.single_apply] at H
lemma f01_ne_11:fOcc 0 1≠fOcc 1 1:=by
 intro E
 have H:=congrArg (fun p:Occupation=>p.1 (.inl 0)) E
 simp [fOcc,aStep,Finsupp.add_apply,Finsupp.single_apply] at H
def matrixRead{N:ℕ}(X:Fslot→CM N):Fock→ₗ[ℂ] CM N:=
 (coordinate (fOcc 0 0)).smulRight (frame00 X)+
 (coordinate (fOcc 0 1)).smulRight (frame01 X)+
 (coordinate (fOcc 1 1)).smulRight (frame11 X)
lemma read00{N:ℕ}(X:Fslot→CM N):matrixRead X (field 0 0)=frame00 X:=by
 unfold matrixRead
 change (_ : Fock→ₗ[ℂ] CM N) (basis (fOcc 0 0))=_
 simp [LinearMap.smulRight_apply,coord_read,f00_ne_01,f00_ne_11]
lemma read01{N:ℕ}(X:Fslot→CM N):matrixRead X (field 0 1)=frame01 X:=by
 unfold matrixRead
 change (_ : Fock→ₗ[ℂ] CM N) (basis (fOcc 0 1))=_
 simp [LinearMap.smulRight_apply,coord_read,f00_ne_01.symm,f01_ne_11]
lemma read11{N:ℕ}(X:Fslot→CM N):matrixRead X (field 1 1)=frame11 X:=by
 unfold matrixRead
 change (_ : Fock→ₗ[ℂ] CM N) (basis (fOcc 1 1))=_
 simp [LinearMap.smulRight_apply,coord_read,f00_ne_11.symm,f01_ne_11.symm]
def bilinearTrace{N:ℕ}(X:Fslot→CM N):Fock→ₗ[ℂ] Fock→ₗ[ℂ] ℂ where
 toFun u:=
  {toFun:=fun v=>(matrixRead X u*matrixRead X v).trace
   map_add':=by intro v w;simp [map_add,Matrix.mul_add,Matrix.trace_add]
   map_smul':=by intro c v;simp [map_smul,mul_smul_comm,Matrix.trace_smul]}
 map_add' u v:=by
  apply LinearMap.ext;intro w
  change (matrixRead X (u+v)*matrixRead X w).trace=_
  rw [map_add,Matrix.add_mul,Matrix.trace_add]
  rfl
 map_smul' c u:=by
  apply LinearMap.ext;intro w
  change (matrixRead X (c•u)*matrixRead X w).trace=_
  rw [map_smul,smul_mul_assoc,Matrix.trace_smul]
  rfl
def physicalRead{N:ℕ}(X:Fslot→CM N):DoubleFock→ₗ[ℂ] ℂ:=TensorProduct.lift (bilinearTrace X)
lemma read_pair{N:ℕ}(X:Fslot→CM N)(u v:Fock):
 physicalRead X (u ⊗ₜ[ℂ] v)=(matrixRead X u*matrixRead X v).trace:=by
 simp [physicalRead,bilinearTrace]
theorem actual_Q4_density{N:ℕ}(X:Fslot→CM N):
 physicalRead X marginal=(rawEven X+rawOdd X)/2:=by
 rw [four_Q_actual,map_sub,map_sub,map_smul,read_pair,read_pair,read_pair,read00,read01,read11,
    ←actual_top_tau_frame]
 rfl
/-- Both compact Lorentz Cartans vanish on the actual
three-polarization singlet, computed directly on original modes. -/
theorem actual_marginal_spin(a:Bool):doubleOp (spinCartan a) marginal=0:=by
 rw [actual_top_packet]
 suffices H:doubleOp (spinCartan a) (packet topSlot topCoeff)= (0:ℂ) • packet topSlot topCoeff from by simpa using H
 apply packet_eigen
 intro i
 have H:=pair_eigen (spinCartan a) _ _ _ _ (true_spin_basis a (topSlot i).1) (true_spin_basis a (topSlot i).2)
 change doubleOp (spinCartan a) (doubleBasis (topSlot i))=(spinEig a (topSlot i).1+spinEig a (topSlot i).2) • doubleBasis (topSlot i) at H
 have E:spinEig a (topSlot i).1+spinEig a (topSlot i).2=0:=by
  cases a <;>fin_cases i <;>norm_num [topSlot,fOcc,spinEig,aStep,Finsupp.add_apply,Finsupp.single_apply]
 rw [E] at H
 exact H
#print axioms actual_Q4_density
#print axioms actual_marginal_spin
end AdS5CFT4.SUSY.Singleton.Stress
