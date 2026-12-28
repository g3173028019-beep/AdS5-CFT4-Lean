import AdS5CFT4.SUSY.EuclideanD3FluxSquare
/-! Direct read of the l=1 and l=2 terms in the original
Euclidean D3 kappa epsilon-contraction, not a fitted Pauli
coefficient. The physical orientation is the ordered four
tangent gamma axes P,Q,A,B of the chosen flat bulk plane.
The independent original torus Abelian gauge curvature and
dimensionless string-unit scaling give exactly these blocks. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.EuD3
open Latitude
open AdS5CFT4.Moduli.TorusD3

def frameF(f:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=!![0,f,0,0;-f,0,0,0;0,0,0,f;0,0,-f,0]
lemma original_flux(α m:ℝ):AdS5CFT4.Moduli.stringScale α • fluxMatrix m m=frameF (scaledFlux α m):=by
 ext i j
 fin_cases i <;>fin_cases j <;>
 norm_num [frameF,fluxMatrix,scaledFlux,AdS5CFT4.Moduli.D3BIon.radialF, Matrix.smul_apply] <;>ring

def eps(i j k l:Fin 4):ℝ:=
 if i=j ∨ i=k ∨ i=l ∨ j=k ∨ j=l ∨ k=l then 0
 else (-1)^((if j.val < i.val then (1:ℕ) else 0)+(if k.val < i.val then (1:ℕ) else 0)+(if l.val < i.val then (1:ℕ) else 0)+
    (if k.val < j.val then (1:ℕ) else 0)+(if l.val < j.val then (1:ℕ) else 0)+(if l.val < k.val then (1:ℕ) else 0))
def dualF(f:ℝ)(i j:Fin 4):ℝ:=(∑k:Fin 4,∑l:Fin 4,eps i j k l*frameF f k l)/2
theorem actual_selfdual(f:ℝ)(i j:Fin 4):dualF f i j=frameF f i j:=by
 fin_cases i <;>fin_cases j <;>norm_num [dualF,eps,frameF,Fin.sum_univ_four] <;>ring

def pairGamma(i j:Fin 4):M32:=if i=j then 0 else lg i.castSucc*lg j.castSucc
def linearGamma(f:ℝ):M32:=∑i:Fin 4,∑j:Fin 4,((dualF f i j:ℂ)/2) • pairGamma i j
theorem actual_linearGamma(f:ℝ):linearGamma f=(f:ℂ) • J:=by
 unfold linearGamma
 simp_rw [actual_selfdual]
 norm_num [Fin.sum_univ_four,frameF,pairGamma]
 rw [lg_anti 1 0 (by decide),lg_anti 3 2 (by decide)]
 unfold J U V
 module

def pfsource(f:ℝ):ℝ:=(∑i:Fin 4,∑j:Fin 4,dualF f i j*frameF f i j)/4
theorem actual_quadratic(f:ℝ):pfsource f=f^2:=by
 unfold pfsource
 simp_rw [actual_selfdual]
 norm_num [Fin.sum_univ_four,frameF]
 ring

#print axioms original_flux
#print axioms actual_selfdual
#print axioms actual_linearGamma
#print axioms actual_quadratic
end AdS5CFT4.SUSY.IIBSpin.EuD3
