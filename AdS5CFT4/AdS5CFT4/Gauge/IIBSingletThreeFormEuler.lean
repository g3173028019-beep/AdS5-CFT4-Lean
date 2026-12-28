import AdS5CFT4.Gauge.IIBSingletThreeFormAction
/-! Nonlinear variable-coupling Euler coefficients from the *actual*
local real action first variation. Integration by parts uses the
existing real exterior wedge Leibniz kernel. The axion gradient
coupling is essential: removing it would not match the original
IIB H₃ equation at varying χ. All boundary derivatives are kept. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.ThreeForm.Action
open Finset Real
open scoped BigOperators
open AdS5CFT4.Protected.KK.ThreeForm (Idx Slot aScale hScale sort5 before basis)
open AdS5CFT4.Protected.KK.ThreeForm.CompactBF (RealField RealCoeff dR starR realPair realWedge
  shift slotShift wedge_eom_cancel wedge4 actual_top_Leibniz)

def realScalarWedge(χ:X5→ℝ)(W:RealField)(x:X5)(I:Slot):ℝ:=
  ∑i∈I,(-1:ℝ)^before I i*fderiv ℝ χ x (basis i)*W x (I.erase i)

theorem actual_real_scalar_derivative(χ:X5→ℝ)(W:RealField)(x:X5)(I:Slot)
    (hc:DifferentiableAt ℝ χ x)(hW:∀K,DifferentiableAt ℝ (fun y=>W y K) x):
    dR (scalarMultiple χ W) x I=realScalarWedge χ W x I+χ x*dR W x I:=by
  unfold dR scalarMultiple realScalarWedge
  have D(i:Idx):fderiv ℝ (fun y=>χ y*W y (I.erase i)) x (basis i)=
      fderiv ℝ χ x (basis i)*W x (I.erase i)+χ x*fderiv ℝ (fun y=>W y (I.erase i)) x (basis i):=by
    rw [fderiv_fun_mul hc (hW _)]
    simp
    ring
  simp_rw [D,mul_add,Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  congr 1 <;>apply Finset.sum_congr rfl <;>intro i _ <;>ring

def Hstar(L:ℝ)(U φ:X5→ℝ)(B:RealField):RealField:=starWeight L U φ (-1) (dR B)
def Fstar(L:ℝ)(U φ χ:X5→ℝ)(B C:RealField):RealField:=starWeight L U φ 1 (fluxR χ B C)

def boundaryTerm(L:ℝ)(U φ χ:X5→ℝ)(B C V W:RealField)(x:X5):ℝ:=
  -dR (wedge4 V (Hstar L U φ B)) x univ-
  dR (wedge4 W (Fstar L U φ χ B C)) x univ+
  dR (wedge4 V (scalarMultiple χ (Fstar L U φ χ B C))) x univ+
  (4/L)*dR (wedge4 V C) x univ

def nsEuler(L:ℝ)(U φ χ:X5→ℝ)(B C:RealField)(x:X5)(I:Slot):ℝ:=
  dR (Hstar L U φ B) x I-dR (scalarMultiple χ (Fstar L U φ χ B C)) x I-(4/L)*dR C x I
def rrEuler(L:ℝ)(U φ χ:X5→ℝ)(B C:RealField)(x:X5)(I:Slot):ℝ:=
  dR (Fstar L U φ χ B C) x I+(4/L)*dR B x I

theorem wedge_right_add(P Q R:RealCoeff):
    realWedge P (fun I=>Q I+R I)=realWedge P Q+realWedge P R:=by
  unfold realWedge;rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro I _;split_ifs <;>ring
theorem wedge_right_sub(P Q R:RealCoeff):
    realWedge P (fun I=>Q I-R I)=realWedge P Q-realWedge P R:=by
  unfold realWedge;rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro I _;split_ifs <;>ring
theorem wedge_right_mul(c:ℝ)(P Q:RealCoeff):
    realWedge P (fun I=>c*Q I)=c*realWedge P Q:=by
  unfold realWedge;rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro I _;split_ifs <;>ring

theorem true_nonlinear_euler_boundary(L:ℝ)(U φ χ:X5→ℝ)(B C V W:RealField)(x:X5)
    (hc:∀I,DifferentiableAt ℝ (fun y=>C y I) x)
    (hv:∀I,DifferentiableAt ℝ (fun y=>V y I) x)(hw:∀I,DifferentiableAt ℝ (fun y=>W y I) x)
    (hχ:DifferentiableAt ℝ χ x)
    (hsH:∀I,DifferentiableAt ℝ (fun y=>Hstar L U φ B y I) x)
    (hsF:∀I,DifferentiableAt ℝ (fun y=>Fstar L U φ χ B C y I) x):
    actionVariation L U φ χ B C V W x=
      realWedge (V x) (nsEuler L U φ χ B C x)+realWedge (W x) (rrEuler L U φ χ B C x)+
      boundaryTerm L U φ χ B C V W x:=by
  have hM:∀I,DifferentiableAt ℝ (fun y=>scalarMultiple χ (Fstar L U φ χ B C) y I) x:=
    fun I=>hχ.mul (hsF I)
  rw [actual_action_wedges]
  unfold boundaryTerm nsEuler rrEuler
  rw [actual_top_Leibniz V (Hstar L U φ B) x hv hsH,
    actual_top_Leibniz W (Fstar L U φ χ B C) x hw hsF,
    actual_top_Leibniz V (scalarMultiple χ (Fstar L U φ χ B C)) x hv hM,
    actual_top_Leibniz V C x hv hc]
  simp only [wedge_right_sub,wedge_right_add,wedge_right_mul]
  unfold Hstar Fstar
  ring

theorem true_euler_equals_reduced_forms(L:ℝ)(U φ χ:X5→ℝ)(B C:RealField)(x:X5)(I:Slot)
    (hχ:DifferentiableAt ℝ χ x)
    (hsF:∀I,DifferentiableAt ℝ (fun y=>Fstar L U φ χ B C y I) x):
    (nsEuler L U φ χ B C x I=0∧rrEuler L U φ χ B C x I=0) ↔
    (dR (Hstar L U φ B) x I=realScalarWedge χ (Fstar L U φ χ B C) x I+
      (4/L)*fluxR χ B C x I ∧
      dR (Fstar L U φ χ B C) x I= -(4/L)*dR B x I):=by
  unfold nsEuler rrEuler fluxR
  rw [actual_real_scalar_derivative χ (Fstar L U φ χ B C) x I hχ hsF]
  constructor
  · rintro ⟨A,D⟩
    constructor
    · linear_combination A+χ x*D
    · linear_combination D
  · rintro ⟨A,D⟩
    constructor
    · linear_combination A-χ x*D
    · linear_combination D

#print axioms actual_real_scalar_derivative
#print axioms true_nonlinear_euler_boundary
#print axioms true_euler_equals_reduced_forms
end AdS5CFT4.Gauge.IIBProduct.ThreeForm.Action
