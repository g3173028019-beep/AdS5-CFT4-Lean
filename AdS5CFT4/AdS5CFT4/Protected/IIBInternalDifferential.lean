import AdS5CFT4.Protected.IIBInternalTwoFormAmbient
import AdS5CFT4.Moduli.D3FluxChart
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry
/-! The actual alternating differential form, not just a
component-wise polynomial: restrict complex determinant to real
Cartesian vectors, contract with X and take the true exterior
derivative. Pullback along the independently checked stereographic
chart commutes with the real exterior derivative. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTwo
open Finset Complex Matrix
open scoped BigOperators
def detCam:(Fin 3→ℂ) [⋀^Fin 3]→L[ℂ] ℂ :=
 {Matrix.detRowAlternating with
   cont:=by change Continuous (fun v:Matrix (Fin 3) (Fin 3) ℂ=>v.det);fun_prop}
def holMap:Chart6→L[ℝ] (Fin 3→ℂ):=ContinuousLinearMap.pi (fun a=>linC (holRow a))
def omegaCam:Chart6 [⋀^Fin 3]→L[ℝ] ℂ:=(detCam.restrictScalars ℝ).compContinuousLinearMap holMap
def Zx:Chart6→L[ℝ] ℂ:=linC (holRow 0)
def Ax:Chart6→L[ℝ] ℂ:=linC (holRow 1)
def Bx:Chart6→L[ℝ] ℂ:=linC (holRow 2)
lemma omegaCam_read(u v w:Chart6):
 omegaCam ![u,v,w]=Zx u*(Ax v*Bx w-Ax w*Bx v)-
 Zx v*(Ax u*Bx w-Ax w*Bx u)+Zx w*(Ax u*Bx v-Ax v*Bx u):=by
 change (Matrix.of (fun i j:Fin 3=>(linC (holRow j)) (![u,v,w] i))).det=_
 rw [Matrix.det_fin_three]
 simp [Zx,Ax,Bx] <;>ring
lemma ambient_component(i j k:Axis):omegaCam ![basis6 i,basis6 j,basis6 k]=holOmega i j k:=by
 rw [omegaCam_read];unfold Zx Ax Bx holOmega omega;rw [linC_basis,linC_basis,linC_basis,linC_basis,linC_basis,linC_basis,linC_basis,linC_basis,linC_basis]
set_option maxHeartbeats 800000 in
/-- The wedge of dz₁ with the radial contraction of Ω is Z·Ω
as an actual continuous alternating form, by its determinant. -/
theorem actual_wedge(x:Chart6):
 ContinuousAlternatingMap.alternatizeUncurryFin (Zx.smulRight (omegaCam.curryLeft x))=(Zx x) • omegaCam:=by
 ext v
 rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
 simp only [ContinuousLinearMap.smulRight_apply,ContinuousAlternatingMap.smul_apply,
   ContinuousAlternatingMap.curryLeft_apply_apply]
 simp only [Nat.reduceAdd] at v ⊢
 rw [Fin.sum_univ_three]
 have E0:Matrix.vecCons x (Fin.removeNth 0 v)=![x,v 1,v 2]:=by funext i;fin_cases i <;>rfl
 have E1:Matrix.vecCons x (Fin.removeNth 1 v)=![x,v 0,v 2]:=by funext i;fin_cases i <;>rfl
 have E2:Matrix.vecCons x (Fin.removeNth 2 v)=![x,v 0,v 1]:=by funext i;fin_cases i <;>rfl
 have E:v=![v 0,v 1,v 2]:=by funext i;fin_cases i <;>rfl
 rw [E0,E1,E2]
 conv_rhs=>rw [E]
 simp only [omegaCam_read]
 norm_num <;>ring
def modeForm(n:ℕ)(x:Chart6):Chart6 [⋀^Fin 2]→L[ℝ] ℂ:=
 (Zx x)^n • omegaCam.curryLeft x
lemma modeSmooth(n:ℕ)(x:Chart6):DifferentiableAt ℝ (modeForm n) x:=by
 unfold modeForm;exact ((Zx.differentiableAt).pow n).smul (omegaCam.curryLeft.differentiableAt)
theorem ambient_ext(n:ℕ)(x:Chart6):
 extDeriv (modeForm n) x=(((n:ℂ)+3)*(Zx x)^n) • omegaCam:=by
 unfold extDeriv
 have H:HasFDerivAt (modeForm n)
   ((Zx x)^n • omegaCam.curryLeft+((n • (Zx x)^(n-1)) • Zx).smulRight (omegaCam.curryLeft x)) x:=
   (Zx.hasFDerivAt.pow n).smul (omegaCam.curryLeft.hasFDerivAt)
 rw [H.fderiv,ContinuousAlternatingMap.alternatizeUncurryFin_add,ContinuousAlternatingMap.alternatizeUncurryFin_smul,
   ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft]
 have E:((n • (Zx x)^(n-1)) • Zx).smulRight (omegaCam.curryLeft x)=
   (n • (Zx x)^(n-1)) • Zx.smulRight (omegaCam.curryLeft x):=by
   ext u v;simp [smul_smul]
 rw [E,ContinuousAlternatingMap.alternatizeUncurryFin_smul,actual_wedge]
 cases n with
 | zero =>
   ext v
   simp [nsmul_eq_mul]
 | succ n =>
   ext v
   simp [Nat.cast_succ,nsmul_eq_mul,pow_succ] <;>ring
open AdS5CFT4.Moduli.IIB.RR in
def sphereMap(y:FChart):Chart6:=Fin.cons (stereo y).1 (stereo y).2
open AdS5CFT4.Moduli.IIB.RR in
lemma sphereSmooth:ContDiff ℝ 2 sphereMap:=by
 apply contDiff_pi.mpr;intro i
 refine Fin.cases ?_ (fun j=>?_) i
 · change ContDiff ℝ 2 (fun y:FChart=>1-2/den y)
   unfold den δdot
   fun_prop (disch:=first | exact fun y=>(den_pos y).ne' | positivity)
 · change ContDiff ℝ 2 (fun y:FChart=>2*y j/den y)
   unfold den δdot
   fun_prop (disch:=first | exact fun y=>(den_pos y).ne' | positivity)
open AdS5CFT4.Moduli.IIB.RR in
def internalForm(n:ℕ)(y:FChart):FChart [⋀^Fin 2]→L[ℝ] ℂ:=
 (modeForm n (sphereMap y)).compContinuousLinearMap (fderiv ℝ sphereMap y)
open AdS5CFT4.Moduli.IIB.RR in
theorem actual_sphere_ext(n:ℕ)(y:FChart):
 extDeriv (internalForm n) y=
 (((n:ℂ)+3)*(Zx (sphereMap y))^n) • omegaCam.compContinuousLinearMap (fderiv ℝ sphereMap y):=by
 unfold internalForm
 rw [extDeriv_pullback (r:=2) (modeSmooth n _) sphereSmooth.contDiffAt (by norm_num),ambient_ext]
 rfl
end AdS5CFT4.Protected.KK.InternalTwo
#print axioms AdS5CFT4.Protected.KK.InternalTwo.ambient_ext
#print axioms AdS5CFT4.Protected.KK.InternalTwo.actual_sphere_ext
