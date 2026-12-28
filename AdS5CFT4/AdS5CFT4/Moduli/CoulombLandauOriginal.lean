import AdS5CFT4.Moduli.CoulombLandauConnection
/-! Link the actual one-complex-root magnetic operator and its
normalizable polarization to the original finite-color vector
and scalar Hessian, including the X background in the ten labels.
The original rank-one block is a special case of the verified
rectangular operators, not an independently postulated W equation. -/
noncomputable section
namespace AdS5CFT4.Moduli.LandauW
open Gauge Matrix Complex Finset CoulombBlock
open scoped BigOperators

def oneMat(f:Smooth):Colour 1 Smooth:=fun _ _=>f

theorem oneMat_add(f g:Smooth):oneMat (f+g)=oneMat f+oneMat g:=rfl
theorem oneMat_sub(f g:Smooth):oneMat (f-g)=oneMat f-oneMat g:=rfl
theorem oneMat_mul(f g:Smooth):oneMat (f*g)=oneMat f*oneMat g:=by
  ext i j;simp [oneMat,Matrix.mul_apply,Fin.sum_univ_one]
def oneAdd:Smooth→+Colour 1 Smooth where
  toFun:=oneMat
  map_zero':=rfl
  map_add':=oneMat_add

theorem oneMat_sum{ι:Type*}(s:Finset ι)(f:ι→Smooth):oneMat (∑i∈s,f i)=∑i∈s,oneMat (f i):=map_sum oneAdd f s

theorem oneMat_der(j:Label)(f:Smooth):slotD continuum j (oneMat f)=oneMat (baseD continuum j f):=by
  cases j <;>ext i k <;>rfl

def physicalBlock(B M:ℝ):Bosons 1 Smooth:=fun j=>oneMat (magConn B M j)
def neutralBlock:Bosons 1 Smooth:=fun _=>0

theorem literal_unit_root(B M:ℝ)(j:Label)(f:Smooth):
    rectCoupled continuum (physicalBlock B M) neutralBlock j (oneMat f)=oneMat (scalarCov B M j f):=by
  unfold rectCoupled rectAdj physicalBlock neutralBlock scalarCov rectBaseD
  rw [Matrix.mul_zero,sub_zero,←oneMat_mul]
  change oneMat (baseD continuum j f)+oneMat (magConn B M j*f)=_
  rw [←oneMat_add]

theorem literal_unit_curvature(B M:ℝ)(i j:Label):
    tensor continuum (physicalBlock B M) i j=oneMat (scalarField B M i j):=by
  unfold tensor physicalBlock scalarField bracket
  rw [oneMat_der,oneMat_der,←oneMat_mul,←oneMat_mul,mul_comm (magConn B M j) (magConn B M i),sub_self,add_zero,oneMat_sub]

theorem literal_neutral_curvature(i j:Label):tensor continuum neutralBlock i j=0:=by simp [neutralBlock,tensor,bracket]

theorem rect_spin_eq(B M:ℝ)(v:Label→Smooth)(j:Label):
    rectSpinBox continuum (physicalBlock B M) neutralBlock (fun i=>oneMat (v i)) j=oneMat (spinBox B M v j):=by
  unfold rectSpinBox spinBox rectAdj
  simp only [literal_unit_root,literal_unit_curvature,literal_neutral_curvature,Matrix.mul_zero,sub_zero,←oneMat_mul,two_smul]
  simp_rw [←oneMat_add,←two_mul,←oneMat_sub,oneMat_sum,mul_assoc]

def rootMode(B ε:ℝ)(j:Label):Rect 1 1 Smooth:=oneMat (vectorPacket B ε j)

theorem actual_root_gauge_slice(B M ε:ℝ):
    (∑j:Label,rectCoupled continuum (physicalBlock B M) neutralBlock j (rootMode B ε j))=0:=by
  unfold rootMode
  simp_rw [literal_unit_root,←oneMat_sum,physical_transverse]
  rfl

theorem actual_root_spin(B M ε:ℝ)(j:Label):
    rectSpinBox continuum (physicalBlock B M) neutralBlock (rootMode B ε) j=totalCoeff B M ε • rootMode B ε j:=by
  unfold rootMode
  rw [rect_spin_eq,actual_spin_packet]
  rfl

theorem measured_total_coeff(B M ε:ℝ)(x:Point):
    (totalCoeff B M ε).val x=((B-M^2-2*ε+ε^2*(x 0^2+x 3^2):ℝ):ℂ):=by
  unfold totalCoeff orbital
  change ev x (-(2*hB B)-(mC M)^2-2*eC ε+(eC ε)^2*(coord 0^2+coord 3^2)+4*hB B)=_
  have hv(z:ℂ):ev x (const z)=z:=rfl
  have cv(j:Space):ev x (coord j)=(x j:ℂ):=rfl
  simp only [hB,mC,eC,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,hv,cv]
  push_cast;ring

theorem actual_LLL_eigen(B M:ℝ)(j:Label)(x:Point):
    ((rectSpinBox continuum (physicalBlock B M) neutralBlock (rootMode B 0) j) 0 0).val x=
      ((B-M^2:ℝ):ℂ)*(rootMode B 0 j 0 0).val x:=by
  rw [actual_root_spin,Matrix.smul_apply,smul_eq_mul]
  change (totalCoeff B M 0).val x*(rootMode B 0 j 0 0).val x=_
  rw [measured_total_coeff];ring_nf
#print axioms literal_unit_root
#print axioms literal_unit_curvature
#print axioms actual_root_gauge_slice
#print axioms actual_root_spin
#print axioms actual_LLL_eigen
end AdS5CFT4.Moduli.LandauW
