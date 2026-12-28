import AdS5CFT4.Localization.TwoTensorQuarticTrace
import AdS5CFT4.Perturbative.QuarticAdjointContraction
import AdS5CFT4.Perturbative.QuarticAdjointBasis
/-! Genuine symmetric multilinear fundamental four-trace and polarized
square of the two-trace. Reuse the previously verified four-leg unit
network classes to compute mixed (not squared-adjoint) invariants. -/
noncomputable section
open Matrix Finset
namespace AdS5CFT4.Localization.TwoTensorRep
open AdS5CFT4.Perturbative.QuarticAdjoint

def Fmap(N:ℕ):MultilinearMap (RingHom.id ℂ) (fun _ : Slot=>M N) ℂ where
  toFun X:=fund4 (X 0) (X 1) (X 2) (X 3)
  map_update_add' := by
    intro dec X a U V
    have E:dec=slotDec:=Subsingleton.elim _ _
    subst dec
    fin_cases a <;> simp [fund4,trace4,Matrix.add_mul,Matrix.mul_add,Matrix.trace_add] <;>ring
  map_update_smul' := by
    intro dec X a c U
    have E:dec=slotDec:=Subsingleton.elim _ _
    subst dec
    fin_cases a <;> simp [fund4,trace4,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] <;>ring

def Qmap(N:ℕ):MultilinearMap (RingHom.id ℂ) (fun _ : Slot=>M N) ℂ where
  toFun X:=pair4 (X 0) (X 1) (X 2) (X 3)
  map_update_add' := by
    intro dec X a U V
    have E:dec=slotDec:=Subsingleton.elim _ _
    subst dec
    fin_cases a <;> simp [pair4,Matrix.add_mul,Matrix.mul_add,Matrix.trace_add] <;>ring
  map_update_smul' := by
    intro dec X a c U
    have E:dec=slotDec:=Subsingleton.elim _ _
    subst dec
    fin_cases a <;> simp [pair4,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] <;>ring

def colorTensor{N:ℕ}(X:MultilinearMap (RingHom.id ℂ) (fun _ : Slot=>M N) ℂ):Tensor N:=
  fun i j↦X (fun a↦unit (i a) (j a))

theorem fund_network (N:ℕ):colorTensor (Fmap N)=fun i j↦(1/6:ℂ)*classTensor p4 i j:=by
  funext i j
  unfold colorTensor classTensor
  rw [p4_expand]
  change fund4 _ _ _ _=_
  simp only [fund4,trace4,unit_trace_four]
  ring
theorem pair_network (N:ℕ):colorTensor (Qmap N)=fun i j↦(1/3:ℂ)*classTensor p22 i j:=by
  funext i j
  unfold colorTensor classTensor
  rw [p22_expand]
  change pair4 _ _ _ _=_
  simp only [pair4,unit_trace_two]
  ring

theorem FA_units (N:ℕ):pairing (colorTensor (Fmap N)) colorD =
    (N:ℂ)*((N:ℂ)^2-1)*((N:ℂ)^2+6)/3:=by
  rw [fund_network,D_classTensor N]
  simp only [pairing_scale_left,pairing_add_right,pairing_scale_right,class_tensor_pair]
  rw [class44,class431,class422]
  ring
theorem QA_units (N:ℕ):pairing (colorTensor (Qmap N)) colorD =
    (10/3:ℂ)*(N:ℂ)^2*((N:ℂ)^2-1):=by
  rw [pair_network,D_classTensor N]
  simp only [pairing_scale_left,pairing_add_right,pairing_scale_right,class_tensor_pair]
  rw [classPair_symmetric p22 p4,classPair_symmetric p22 p31,class422,class3122,class2222]
  ring
#print axioms FA_units
#print axioms QA_units
end AdS5CFT4.Localization.TwoTensorRep
