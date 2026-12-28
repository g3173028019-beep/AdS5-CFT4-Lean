import AdS5CFT4.Moduli.EqualRHopfCharge
import AdS5CFT4.Moduli.EqualRHopfBase
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Complete actual unit-S5 tangent frame from the Hopf horizontal
frame and Reeb vector. The full real Laplace eigenvalue is extended
to every degree including zero and one, using the already verified
geodesic Hessian formula. No insertion of a desired KK mass. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR.HopfWave
open AdS5CFT4.Protected
open MvPolynomial Finset Matrix
open scoped BigOperators
def roundE(x:V)(B:AdaptedHorizontal x):Fin 5→V:=Fin.cons (complexJ x) B.E
lemma roundE_tangent(x:V)(B:AdaptedHorizontal x)(i:Fin 5):dot x (roundE x B i)=0:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · exact Reeb_tangent x
  · exact B.tangent j
lemma roundE_ortho(x:V)(hx:dot x x=1)(B:AdaptedHorizontal x)(i j:Fin 5):
    dot (roundE x B i) (roundE x B j)=if i=j then 1 else 0:=by
  refine Fin.cases ?_ (fun i=>?_) i
  · refine Fin.cases ?_ (fun j=>?_) j
    · change dot (complexJ x) (complexJ x)=1
      rw [J_orthogonal,hx]
    · change dot (complexJ x) (B.E j)=if (0:Fin 5)=j.succ then 1 else 0
      rw [show dot (complexJ x) (B.E j)=0 from B.basic j]
      simp [Ne.symm (Fin.succ_ne_zero j)]
  · refine Fin.cases ?_ (fun j=>?_) j
    · change dot (B.E i) (complexJ x)=if i.succ=(0:Fin 5) then 1 else 0
      rw [dot_comm,show dot (complexJ x) (B.E i)=0 from B.basic i]
      simp
    · change dot (B.E i) (B.E j)=if i.succ=j.succ then 1 else 0
      rw [B.ortho];simp

def fullMat(x:V)(B:AdaptedHorizontal x):Matrix Axis Axis ℝ:=Matrix.of (Fin.cons x (roundE x B) : Fin 6→V)
lemma fullMat_rows(x:V)(hx:dot x x=1)(B:AdaptedHorizontal x):
    fullMat x B*(fullMat x B)ᵀ=1:=by
  ext i j
  change dot (fullMat x B i) (fullMat x B j)=(if i=j then 1 else 0)
  refine Fin.cases ?_ (fun i=>?_) i
  · refine Fin.cases ?_ (fun j=>?_) j
    · exact hx
    · change dot x (roundE x B j)=if (0:Fin 6)=j.succ then 1 else 0
      rw [roundE_tangent];simp [Ne.symm (Fin.succ_ne_zero j)]
  · refine Fin.cases ?_ (fun j=>?_) j
    · change dot (roundE x B i) x=if i.succ=(0:Fin 6) then 1 else 0
      rw [dot_comm,roundE_tangent];simp
    · change dot (roundE x B i) (roundE x B j)=if i.succ=j.succ then 1 else 0
      rw [roundE_ortho x hx B];simp
lemma round_complete(x:V)(hx:dot x x=1)(B:AdaptedHorizontal x)(a b:Axis):
    (∑i:Fin 5,roundE x B i a*roundE x B i b)=(if a=b then 1 else 0)-x a*x b:=by
  have h:=(mul_eq_one_comm.mp (fullMat_rows x hx B))
  have e:=congrFun (congrFun h a) b
  change (∑i:Axis,fullMat x B i a*fullMat x B i b)=(if a=b then 1 else 0) at e
  rw [Fin.sum_univ_succ] at e
  change x a*x b+∑i:Fin 5,roundE x B i a*roundE x B i b=_ at e
  linarith
def actualFrame(x:V)(hx:dot x x=1)(B:AdaptedHorizontal x):ShapeTensor.Frame x where
  E:=roundE x B
  sphere:=hx
  tangent:=roundE_tangent x B
  orthonormal:=roundE_ortho x hx B
  complete:=round_complete x hx B

open S5Spectral
open KK.Polarization (lap)
theorem radial_hess_all(p:P)(x:V)(k:ℕ)(hp:p.IsHomogeneous k):
    radialHessAt p x=(k:ℂ)*((k:ℂ)-1)*S5Spectral.evalReal p x:=by
  cases k with
  | zero =>
    have d:p.totalDegree=0:=((MvPolynomial.totalDegree_zero_iff_isHomogeneous Axis).mpr hp)
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp d]
    simp [radialHessAt,pderiv_C,S5Spectral.evalReal]
  | succ n =>
    unfold radialHessAt
    have E(i:Axis):(∑j:Axis,S5Spectral.evalReal (pderiv j (pderiv i p)) x*(x j:ℂ)*(x i:ℂ))=
      (n:ℂ)*S5Spectral.evalReal (pderiv i p) x*(x i:ℂ):=by
      rw [←sum_mul]
      have H':(pderiv i p).IsHomogeneous n:=hp.pderiv
      have A:=actual_euler (pderiv i p) x n H'
      unfold eulerAt at A
      rw [A]
    simp_rw [E,mul_assoc,←mul_sum]
    rw [show (∑i:Axis,S5Spectral.evalReal (pderiv i p) x*(x i:ℂ))=eulerAt p x from rfl,
      actual_euler p x (n+1) hp]
    push_cast;ring
theorem geometric_Lap_all(p:P)(x:V)(F:ShapeTensor.Frame x)(k:ℕ)(hp:p.IsHomogeneous k):
    sphereRough p x F=S5Spectral.evalReal (lap p) x-(k:ℂ)*((k:ℂ)+4)*S5Spectral.evalReal p x:=by
  unfold sphereRough
  simp_rw [actual_geodesic_Hess,sum_sub_distrib,actual_tangent_Hess,radial_hess_all p x k hp]
  have A:(∑_:ShapeTensor.T,∑i:Axis,S5Spectral.evalReal (pderiv i p) x*(x i:ℂ))=
      5*(k:ℂ)*S5Spectral.evalReal p x:=by
    rw [show (∑i:Axis,S5Spectral.evalReal (pderiv i p) x*(x i:ℂ))=eulerAt p x from rfl,
      actual_euler p x k hp]
    norm_num [Finset.sum_const]
    ring
  rw [A];ring
theorem actual_round_harmonic(p:P)(k:ℕ)(hp:p.IsHomogeneous k)(harm:lap p=0)
    (x:V)(hx:dot x x=1)(B:AdaptedHorizontal x):
    sphereRough p x (actualFrame x hx B)= -(k:ℂ)*((k:ℂ)+4)*evalReal p x:=by
  rw [geometric_Lap_all _ _ _ k hp,harm]
  change S5Spectral.evalReal 0 x-(k:ℂ)*((k:ℂ)+4)*evalReal p x=_
  simp [S5Spectral.evalReal]
#print axioms round_complete
#print axioms geometric_Lap_all
#print axioms actual_round_harmonic
end AdS5CFT4.Moduli.EqualR.HopfWave
