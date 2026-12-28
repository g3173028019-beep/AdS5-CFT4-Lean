import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! Two real quadrature components of the same selected Euclidean
tangential Fourier mode on the actual AdS5 Poincare metric.
Their combined action density is independent of the Fourier phase.
All four tangent momenta and the genuine radial jet enter. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Matrix Real
open scoped BigOperators

abbrev Ix:=Fin 5
def radialMetric(L z:ℝ):Matrix Ix Ix ℝ:=(L/z)^2 • 1
def radialInverse(L z:ℝ):Matrix Ix Ix ℝ:=(z/L)^2 • 1

theorem actual_inverse {L z:ℝ}(Lp:0<L)(zp:0<z):
    radialInverse L z*radialMetric L z=1:=by
  unfold radialInverse radialMetric
  simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have E:(L/z)^2*(z/L)^2=1:=by field_simp [Lp.ne',zp.ne']
  rw [E,one_smul]

theorem actual_volume {L z:ℝ}(Lp:0<L)(zp:0<z):
    sqrt (radialMetric L z).det=(L/z)^5:=by
  unfold radialMetric
  rw [Matrix.det_smul,Fintype.card_fin,det_one,mul_one]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  ring

abbrev TangentMomentum:=Fin 4→ℝ
def momentumSq(p:TangentMomentum):ℝ:=∑i,p i^2

def cosineJet(p:TangentMomentum)(f df θ:ℝ):Ix→ℝ:=
  Fin.cons (df*cos θ) (fun i=> -f*p i*sin θ)
def sineJet(p:TangentMomentum)(f df θ:ℝ):Ix→ℝ:=
  Fin.cons (df*sin θ) (fun i=> f*p i*cos θ)

def modeCos(p:TangentMomentum)(f θ x:ℝ)(i:Fin 4):ℝ:=f*cos (θ+p i*x)
def modeSin(p:TangentMomentum)(f θ x:ℝ)(i:Fin 4):ℝ:=f*sin (θ+p i*x)

theorem true_plane_jet(p:TangentMomentum)(f θ:ℝ)(i:Fin 4):
    HasDerivAt (fun x=>modeCos p f θ x i) (-f*p i*sin θ) 0 ∧
    HasDerivAt (fun x=>modeSin p f θ x i) (f*p i*cos θ) 0:=by
  have H:=((hasDerivAt_id' (0:ℝ)).const_mul (p i)).const_add θ
  constructor
  · have J:HasDerivAt (fun x=>f*cos (θ+p i*x)) (f*(-sin (θ+p i*0)*(p i*1))) 0:=H.cos.const_mul f
    have D:f*(-sin (θ+p i*0)*(p i*1))= -f*p i*sin θ:=by rw [mul_zero,add_zero,mul_one];ring
    rw [D] at J
    exact J
  · have J:HasDerivAt (fun x=>f*sin (θ+p i*x)) (f*(cos (θ+p i*0)*(p i*1))) 0:=H.sin.const_mul f
    have D:f*(cos (θ+p i*0)*(p i*1))=f*p i*cos θ:=by rw [mul_zero,add_zero,mul_one];ring
    rw [D] at J
    exact J

theorem true_radial_jet {f:ℝ→ℝ}{df z:ℝ}(J:HasDerivAt f df z)(θ:ℝ):
    HasDerivAt (fun u=>f u*cos θ) (df*cos θ) z ∧
    HasDerivAt (fun u=>f u*sin θ) (df*sin θ) z:=
  ⟨J.mul_const _,J.mul_const _⟩

def kinetic(L z:ℝ)(v:Ix→ℝ):ℝ:=∑i,∑j,radialInverse L z i j*v i*v j

theorem actual_kinetic_sum(L z:ℝ)(v:Ix→ℝ):
    kinetic L z v=(z/L)^2*∑i,(v i)^2:=by
  unfold kinetic radialInverse
  simp [Matrix.smul_apply,Matrix.one_apply,ite_mul,smul_eq_mul,Finset.mul_sum,pow_two,mul_assoc]

theorem actual_quadrature_norm(p:TangentMomentum)(f df θ:ℝ):
    (∑i:Ix,cosineJet p f df θ i ^2)+(∑i:Ix,sineJet p f df θ i ^2)=df^2+momentumSq p*f^2:=by
  have A:(∑i:Ix,cosineJet p f df θ i^2)=(df*cos θ)^2+∑i:Fin 4,(-f*p i*sin θ)^2:=by
    rw [Fin.sum_univ_succ];rfl
  have B:(∑i:Ix,sineJet p f df θ i^2)=(df*sin θ)^2+∑i:Fin 4,(f*p i*cos θ)^2:=by
    rw [Fin.sum_univ_succ];rfl
  rw [A,B]
  rw [show (df*cos θ)^2+(∑i:Fin 4,(-f*p i*sin θ)^2)+( (df*sin θ)^2+∑i:Fin 4,(f*p i*cos θ)^2)=
    (df*cos θ)^2+(df*sin θ)^2+(∑i:Fin 4,((-f*p i*sin θ)^2+(f*p i*cos θ)^2)) by
      rw [Finset.sum_add_distrib];ring]
  have E(i:Fin 4):(-f*p i*sin θ)^2+(f*p i*cos θ)^2=f^2*p i^2:=by
    calc _=f^2*p i^2*(sin θ^2+cos θ^2):=by ring
         _=_:=by rw [sin_sq_add_cos_sq,mul_one]
  simp_rw [E]
  rw [←Finset.mul_sum]
  unfold momentumSq
  linear_combination df^2*(cos_sq_add_sin_sq θ)

def oldDensity(L m2:ℝ)(p:TangentMomentum)(z f df θ:ℝ):ℝ:=
  sqrt (radialMetric L z).det/2*
    (kinetic L z (cosineJet p f df θ)+kinetic L z (sineJet p f df θ)+
    m2*((f*cos θ)^2+(f*sin θ)^2))

def radialDensity(L m2 q z f df:ℝ):ℝ:=
  L^3/(2*z^3)*(df^2+(q+m2*L^2/z^2)*f^2)

theorem actual_radial_density {L z:ℝ}(Lp:0<L)(zp:0<z)(m2:ℝ)(p:TangentMomentum)(f df θ:ℝ):
    oldDensity L m2 p z f df θ=radialDensity L m2 (momentumSq p) z f df:=by
  unfold oldDensity radialDensity
  rw [actual_volume Lp zp,actual_kinetic_sum,actual_kinetic_sum,←mul_add,actual_quadrature_norm]
  have H:(f*cos θ)^2+(f*sin θ)^2=f^2:=by
    calc _=f^2*(cos θ^2+sin θ^2):=by ring
         _=_:=by rw [cos_sq_add_sin_sq,mul_one]
  rw [H]
  field_simp [Lp.ne',zp.ne'] <;>ring

#print axioms true_plane_jet
#print axioms actual_radial_density
end AdS5CFT4.Moduli.RadialAnnulus
