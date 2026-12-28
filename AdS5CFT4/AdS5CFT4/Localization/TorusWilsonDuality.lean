import AdS5CFT4.Localization.TorusWilsonHamiltonian
import AdS5CFT4.Localization.TorusWilsonHolonomy
/-! # Simultaneous two-circle T-dual of actual compact Wilson zero modes
E=g+B=y K−xJ, det K=1. The supplied Buscher rule for simultaneous
duality is E↦E⁻¹ with exchanged momentum/winding lattice. Its inverse
matrix is computed independently. A unimodular quarter-turn of the
two cycles gives precisely the 4d electromagnetic S coupling
τ↦−1/τ. The real canonical energy is independently invariant under
this momentum/winding exchange (with the same cycle rotation).
-/
open Matrix Real Finset
noncomputable section
namespace AdS5CFT4.Localization.TorusReduction

def targetE(a b c x y:ℝ):M2:=!![y*a,y*b-x;y*b+x,y*c]
def radiusSq(x y:ℝ):ℝ:=x^2+y^2
def Sx(x y:ℝ):ℝ:= -x/radiusSq x y
def Sy(x y:ℝ):ℝ:=y/radiusSq x y
def J:M2:=!![0,1;-1,0]

def EInverse(a b c x y:ℝ):M2:=
  !![y*c/radiusSq x y,(-y*b+x)/radiusSq x y;(-y*b-x)/radiusSq x y,y*a/radiusSq x y]

theorem radius_positive(x y:ℝ)(H:0<y):0<radiusSq x y:=by unfold radiusSq;positivity

theorem actual_Edet(a b c x y:ℝ)(D:a*c-b^2=1):
    (targetE a b c x y).det=radiusSq x y:=by
  rw [Matrix.det_fin_two]
  simp [targetE,radiusSq]
  linear_combination (norm:=ring_nf) y^2*D

theorem true_E_inverse(a b c x y:ℝ)(D:a*c-b^2=1)(H:0<y):
    targetE a b c x y*EInverse a b c x y=1 ∧
      EInverse a b c x y*targetE a b c x y=1:=by
  have R:radiusSq x y≠0:=(radius_positive x y H).ne'
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [targetE,EInverse,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two] <;>
    field_simp [R] <;> unfold radiusSq <;> nlinarith only [congrArg (fun q:ℝ↦y^2*q) D]

theorem dual_rotated(a b c x y:ℝ):
    J.transpose*EInverse a b c x y*J=targetE a b c (Sx x y) (Sy x y):=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [J,EInverse,targetE,Sx,Sy,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem S_positive(x y:ℝ)(H:0<y):0<Sy x y:=div_pos H (radius_positive x y H)

theorem actual_S_energy(a b c x y:ℝ)(H:0<y)(m w:V2):
    energy a b c (Sx x y) (Sy x y) (rot w) (rot m)=energy a b c x y m w:=by
  have R:radiusSq x y≠0:=(radius_positive x y H).ne'
  unfold energy Sx Sy
  simp [quad,rot]
  field_simp [R,H.ne']
  unfold radiusSq
  ring

theorem actual_T_energy(a b c x y:ℝ)(m w:V2):
    energy a b c (x+1) y (fun i↦m i-rot w i) w=energy a b c x y m w:=by
  unfold energy
  simp [quad,rot]
  ring

def Charge:=Z2×Z2
def realZ(v:Z2):V2:=fun i↦(v i:ℝ)
def rotZ(v:Z2):Z2:=![v 1,-v 0]
def Scharge(q:Charge):Charge:=(rotZ q.2,rotZ q.1)
def Tcharge(q:Charge):Charge:=((fun i↦q.1 i-rotZ q.2 i),q.2)

theorem rot_real(v:Z2):realZ (rotZ v)=rot (realZ v):=by
  funext i
  fin_cases i <;>simp [realZ,rotZ,rot]

theorem rot_square(v:Z2):rotZ (rotZ v)=-v:=by
  funext i
  fin_cases i <;>simp [rotZ]

theorem S_square(q:Charge):Scharge (Scharge q)=(-q.1,-q.2):=by
  simp [Scharge,rot_square] <;> rfl

def chargeEnergy(a b c x y:ℝ)(q:Charge):ℝ:=energy a b c x y (realZ q.1) (realZ q.2)

theorem lattice_S(a b c x y:ℝ)(H:0<y)(q:Charge):
    chargeEnergy a b c (Sx x y) (Sy x y) (Scharge q)=chargeEnergy a b c x y q:=by
  unfold chargeEnergy Scharge
  simp only [rot_real]
  exact actual_S_energy a b c x y H _ _

theorem lattice_T(a b c x y:ℝ)(q:Charge):
    chargeEnergy a b c (x+1) y (Tcharge q)=chargeEnergy a b c x y q:=by
  unfold chargeEnergy Tcharge
  have E:realZ (fun i↦q.1 i-rotZ q.2 i)=(fun i↦realZ q.1 i-rot (realZ q.2) i):=by
    funext i
    change ((q.1 i-rotZ q.2 i:ℤ):ℝ)=_
    rw [Int.cast_sub,←rot_real]
    rfl
  rw [E]
  exact actual_T_energy a b c x y _ _

#print axioms true_E_inverse
#print axioms dual_rotated
#print axioms lattice_S
#print axioms lattice_T
end AdS5CFT4.Localization.TorusReduction
