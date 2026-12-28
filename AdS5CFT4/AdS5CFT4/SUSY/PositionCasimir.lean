import AdS4CFT3.AngularCasimir
import Mathlib.Tactic

/-! # Quadratic conformal Casimir from position-space differential generators
On any polynomial of the four complexified Euclidean spacetime coordinates,
not merely the constant primary, the induced scalar generators
P_i=∂_i, D=x·∂+Δ, K_i=2 x_i D−x²∂_i, M_ij=x_i∂_j−x_j∂_i
give C₂=Δ(Δ−4). The rotation calculation reuses the archived dimension-free
divergence identity for the genuine angular generators. The coordinates
here are spacetime coordinates, not the internal scalar six. -/
noncomputable section
namespace AdS5CFT4.SUSY.Position
open MvPolynomial
open AdS4CFT3.AngularCasimir
open scoped Classical
abbrev Poly:=P (Fin 4)
def euler (p:Poly) := ∑ i:Fin 4, X i*pderiv i p
def radiusSq:Poly:=∑ i:Fin 4,(X i)^2
def dil (Δ:ℂ) (p:Poly) := euler p+C Δ*p
def special (Δ:ℂ) (i:Fin 4) (p:Poly) := 2*X i*dil Δ p-radiusSq*pderiv i p
def kinetic (p:Poly) := ∑ i:Fin 4,X i*euler (pderiv i p)

theorem gradient_euler (i:Fin 4) (p:Poly) : pderiv i (euler p)=pderiv i p+euler (pderiv i p) := by
  simp only [euler,map_sum,pderiv_mul,Finset.sum_add_distrib]
  simp [pderiv_X,Pi.single_apply,ite_mul,pderiv_comm i]

theorem euler_twice (p:Poly) : euler (euler p)=euler p+kinetic p := by
  change (∑i:Fin 4,X i*pderiv i (euler p))=_
  simp only [gradient_euler,mul_add,Finset.sum_add_distrib]
  rfl

theorem euler_sum_const (p q:Poly) (c:ℂ) :
    euler (p+C c*q)=euler p+C c*euler q := by
  have e (i:Fin 4) : X i*(pderiv i p+C c*pderiv i q)=X i*pderiv i p+C c*(X i*pderiv i q) := by ring
  simp only [euler,map_add,pderiv_C_mul,e,Finset.sum_add_distrib,← Finset.mul_sum]

theorem spin_general (p:Poly) : sphereCasimir p=3*euler p+kinetic p-radiusSq*flatLaplacian p := by
  let T:=fun i j:Fin 4 ↦ X i*pderiv j (planeRotation i j p)
  have symmPair (i j:Fin 4) : planeRotation i j (planeRotation i j p)=T i j+T j i := by
    have s : planeRotation j i p= -planeRotation i j p := by simp [planeRotation]
    change _-_= _+X j*pderiv i (planeRotation j i p)
    rw [s,map_neg,mul_neg,sub_eq_add_neg]
  have both : (∑ i:Fin 4,∑ j:Fin 4,planeRotation i j (planeRotation i j p))=
      2*(∑ i:Fin 4,∑ j:Fin 4,T i j) := by
    simp only [symmPair,Finset.sum_add_distrib,two_mul]
    exact congrArg ((∑i:Fin 4,∑j:Fin 4,T i j)+·) Finset.sum_comm
  have each (i:Fin 4) : (∑j:Fin 4,T i j)=
      -3*(X i*pderiv i p)-X i*euler (pderiv i p)+(X i)^2*flatLaplacian p := by
    simp only [T,← Finset.mul_sum,sum_div_rotation,Fintype.card_fin]
    change X i*(pderiv i p+X i*flatLaplacian p-(4*pderiv i p+euler (pderiv i p)))=_
    ring
  have half : C (1/2:ℂ)*(2:Poly)=1 := by
    rw [← show C (2:ℂ)=(2:Poly) from map_ofNat ..,← map_mul]; norm_num
  have total : (∑i:Fin 4,∑j:Fin 4,T i j)= -3*euler p-kinetic p+radiusSq*flatLaplacian p := by
    simp only [each,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
    rfl
  rw [sphereCasimir,both,← mul_assoc,half,one_mul,total]; ring

theorem kp (Δ:ℂ) (p:Poly) : (∑i:Fin 4,special Δ i (pderiv i p))=
    2*kinetic p+2*C Δ*euler p-radiusSq*flatLaplacian p := by
  have e (i:Fin 4) : special Δ i (pderiv i p)= 2*(X i*euler (pderiv i p))+
      (2*C Δ)*(X i*pderiv i p)-radiusSq*pderiv i (pderiv i p) := by unfold special dil; ring
  simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,kinetic,euler,flatLaplacian]

def positionC2 (Δ:ℂ) (p:Poly) := dil Δ (dil Δ p)-4*dil Δ p-(∑i:Fin 4,special Δ i (pderiv i p))+sphereCasimir p

theorem scalar_C2 (Δ:ℂ) (p:Poly) : positionC2 Δ p=C (Δ*(Δ-4))*p := by
  rw [positionC2,kp,spin_general]
  change euler (euler p+C Δ*p)+C Δ*(euler p+C Δ*p)-4*(euler p+C Δ*p)-_+_=_
  rw [euler_sum_const,euler_twice,map_mul,map_sub,map_ofNat]
  ring

#print axioms spin_general
#print axioms scalar_C2
end AdS5CFT4.SUSY.Position
