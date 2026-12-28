import AdS5CFT4.SUSY.MarginalQGTPositivity
import Mathlib.Analysis.Complex.RealDeriv

/-! Genuine local two-real-parameter normalized
eigenstate jet: the directional wave derivatives and
mixed derivative are actual derivatives, mixed partial
equality is an explicit regularity input. Berry connection
convention A_i=Im⟨ψ,∂_iψ⟩. Its actual curvature
∂_x A_y−∂_y A_x is exactly 2 Im of the projected tangent
tensor, independent of the parallel phase tangent. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalQGT
open Complex Finset Filter
open scoped Topology ComplexConjugate
variable {I:Type*}[Fintype I][DecidableEq I]

def fullPair(x y:I→ℂ):ℂ:=∑i,conj (x i)*y i

def basisVec(a:I)(i:I):ℂ:=if i=a then 1 else 0

structure StateJet(I:Type*)[Fintype I] where
  psi:ℝ→ℝ→I→ℂ
  dx:ℝ→I→ℂ
  dy:ℝ→I→ℂ
  mixed:I→ℂ
  xActual:∀ᶠ y in 𝓝 0,∀i,HasDerivAt (fun x=>psi x y i) (dx y i) 0
  yActual:∀ᶠ x in 𝓝 0,∀i,HasDerivAt (fun y=>psi x y i) (dy x i) 0
  xMixed:∀i,HasDerivAt (fun y=>dx y i) (mixed i) 0
  yMixed:∀i,HasDerivAt (fun x=>dy x i) (mixed i) 0
  normX:∀ᶠ x in 𝓝 0,fullPair (psi x 0) (psi x 0)=1
  normY:∀ᶠ y in 𝓝 0,fullPair (psi 0 y) (psi 0 y)=1

lemma pair_derivative (v w:ℝ→I→ℂ)(u z:I→ℂ)
    (V:∀i,HasDerivAt (fun t=>v t i) (u i) 0)
    (W:∀i,HasDerivAt (fun t=>w t i) (z i) 0):
    HasDerivAt (fun t=>fullPair (v t) (w t)) (fullPair u (w 0)+fullPair (v 0) z) 0:=by
  unfold fullPair
  have T(i:I):HasDerivAt (fun t=>conj (v t i)*w t i)
      (conj (u i)*w 0 i+conj (v 0 i)*z i) 0:=by
    have C:HasDerivAt (fun t=>conj (v t i)) (conj (u i)) 0:=
      (Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt 0 (V i)
    exact C.mul (W i)
  have H:=HasDerivAt.sum (u:=univ) (fun i _=>T i)
  convert H using 1
  · funext x
    simp only [Finset.sum_apply]
  · rw [sum_add_distrib]

lemma tangent_imaginary(a:I)(v:ℝ→I→ℂ)(u:I→ℂ)
    (V:∀i,HasDerivAt (fun t=>v t i) (u i) 0)
    (E:∀i,v 0 i=basisVec a i)(N:∀ᶠ t in 𝓝 0,fullPair (v t) (v t)=1):
    (u a).re=0:=by
  have D:=pair_derivative v v u u V V
  have Z:HasDerivAt (fun t=>fullPair (v t) (v t)) 0 0:=
    (hasDerivAt_const (x:=0) (c:=(1:ℂ))).congr_of_eventuallyEq N
  have H:=D.unique Z
  have J:fullPair u (v 0)=conj (u a):=by
    unfold fullPair
    simp_rw [E,basisVec,mul_ite,mul_one,mul_zero]
    simp
  have K:fullPair (v 0) u=u a:=by
    unfold fullPair
    simp_rw [E,basisVec,apply_ite conj,map_one,map_zero,ite_mul,one_mul,zero_mul]
    simp
  rw [J,K] at H
  have P:=congrArg Complex.re H
  simp at P
  linarith

def berryY(P:StateJet I)(x:ℝ):ℝ:=(fullPair (P.psi x 0) (P.dy x)).im
def berryX(P:StateJet I)(y:ℝ):ℝ:=(fullPair (P.psi 0 y) (P.dx y)).im

lemma berryY_deriv(P:StateJet I):
    HasDerivAt (berryY P) ((fullPair (P.dx 0) (P.dy 0)+fullPair (P.psi 0 0) P.mixed).im) 0:=by
  have V:=P.xActual.self_of_nhds
  have D:=pair_derivative (fun x=>P.psi x 0) P.dy (P.dx 0) P.mixed V P.yMixed
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 D

lemma berryX_deriv(P:StateJet I):
    HasDerivAt (berryX P) ((fullPair (P.dy 0) (P.dx 0)+fullPair (P.psi 0 0) P.mixed).im) 0:=by
  have V:=P.yActual.self_of_nhds
  have D:=pair_derivative (fun y=>P.psi 0 y) P.dx (P.dy 0) P.mixed V P.xMixed
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 D

lemma fullPair_conj(x y:I→ℂ):conj (fullPair x y)=fullPair y x:=by
  unfold fullPair
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  simp [map_mul,mul_comm]

lemma fullPair_projected(a:I)(x y:I→ℂ):
    fullPair x y=tensor a x y+conj (x a)*y a:=by
  unfold fullPair tensor
  exact (sum_erase_add (s:=univ) (f:=fun i=>conj (x i)*y i) (mem_univ a)).symm

theorem actual_berry_curvature(P:StateJet I)(a:I)(E:∀i,P.psi 0 0 i=basisVec a i):
    deriv (berryY P) 0-deriv (berryX P) 0=curvature a (P.dx 0) (P.dy 0):=by
  have X:=tangent_imaginary a (fun t=>P.psi t 0) (P.dx 0) P.xActual.self_of_nhds E P.normX
  have Y:=tangent_imaginary a (fun t=>P.psi 0 t) (P.dy 0) P.yActual.self_of_nhds E P.normY
  rw [(berryY_deriv P).deriv,(berryX_deriv P).deriv,←fullPair_conj (P.dx 0) (P.dy 0)]
  simp only [Complex.add_im,Complex.conj_im]
  rw [fullPair_projected a (P.dx 0) (P.dy 0),Complex.add_im,Complex.mul_im,Complex.conj_re,
    Complex.conj_im,X,Y]
  unfold curvature
  ring

#print axioms tangent_imaginary
#print axioms actual_berry_curvature
end AdS5CFT4.SUSY.MarginalQGT
