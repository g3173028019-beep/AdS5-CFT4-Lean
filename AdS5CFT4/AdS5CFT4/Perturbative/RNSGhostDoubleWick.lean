import AdS5CFT4.Perturbative.RNSWickKernels

/-! Actual first-order ghost stress tensors in the signed
RNS convention b(z)c(w)=1/(z-w), beta(z)gamma(w)=-1/(z-w).
Weight h of B is 2 for odd bc and 3/2 for even beta-gamma.
The opposite ordered contraction is +1/(z-w) in both systems.
No double-contraction coefficient is supplied in advance. -/
noncomputable section
namespace AdS5CFT4.Perturbative.RNS
open Finset

def firstOrderCoeff(odd firstB:Bool):ℂ:=if firstB then -fermionSign odd else 1

def firstOrderContraction(odd firstB:Bool)(m n:ℕ)(z w:ℂ):ℂ:=
  firstOrderCoeff odd firstB*differentiatedPole m n z w

def ghostTWeight(h:ℂ)(a:Fin 2):ℂ:=if a=0 then -h else 1-h

/-- a denotes the derivative count on B; 1-a is that on C. -/
def ghostStress(h:ℂ)(jet:ℕ→ℕ→ℂ):ℂ:=
  ∑ a:Fin 2,ghostTWeight h a*jet a.val (1-a.val)

theorem source_ghost_stress(h:ℂ)(jet:ℕ→ℕ→ℂ):
    ghostStress h jet= -h*jet 0 1+(1-h)*jet 1 0:=by
  simp [ghostStress,ghostTWeight,Fin.sum_univ_two]

/-- B C B C has only one nonzero complete inter-vertex matching:
(0,3),(1,2). The crossed B-B and C-C matching is zero. -/
def ghostDouble(odd:Bool)(h z w:ℂ):ℂ:=
  ∑ a:Fin 2,∑ b:Fin 2,ghostTWeight h a*ghostTWeight h b*
      (moveSign odd 0 3*moveSign odd 0 1)*
      firstOrderContraction odd true a.val (1-b.val) z w*
      firstOrderContraction odd false (1-a.val) b.val z w

def ghostDoubleCoeff(odd:Bool)(h:ℂ):ℂ:=
  ∑ a:Fin 2,∑ b:Fin 2,ghostTWeight h a*ghostTWeight h b*
      (moveSign odd 0 3*moveSign odd 0 1)*
      (firstOrderCoeff odd true * derivativeFactor a.val (1-b.val))*
      (firstOrderCoeff odd false * derivativeFactor (1-a.val) b.val)

theorem pole_product(m n:ℕ)(z w:ℂ):pole m z w*pole n z w=pole (m+n) z w:=by
  simp [pole,pow_add,mul_comm]

theorem actual_double_pole(odd:Bool)(h z w:ℂ):
    ghostDouble odd h z w=ghostDoubleCoeff odd h*pole 4 z w:=by
  unfold ghostDouble ghostDoubleCoeff
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  have N: (1+a.val+(1-b.val))+(1+(1-a.val)+b.val)=4:=by omega
  unfold firstOrderContraction differentiatedPole
  rw [←N]
  rw [←pole_product (1+a.val+(1-b.val)) (1+(1-a.val)+b.val)]
  ring

theorem measured_ghost_double_coeff(odd:Bool)(h:ℂ):
    ghostDoubleCoeff odd h=fermionSign odd*(6*h^2-6*h+1):=by
  cases odd <;>norm_num [ghostDoubleCoeff,ghostTWeight,firstOrderCoeff,derivativeFactor,
    Fin.sum_univ_two,move_sign_pow,fermionSign] <;>ring

theorem bc_double(z w:ℂ):ghostDouble true 2 z w= -13*pole 4 z w:=by
  rw [actual_double_pole,measured_ghost_double_coeff]
  norm_num [fermionSign]

theorem beta_gamma_double(z w:ℂ):ghostDouble false (3/2) z w= (11/2)*pole 4 z w:=by
  rw [actual_double_pole,measured_ghost_double_coeff]
  norm_num [fermionSign]

#print axioms source_ghost_stress
#print axioms actual_double_pole
#print axioms measured_ghost_double_coeff
#print axioms bc_double
#print axioms beta_gamma_double
end AdS5CFT4.Perturbative.RNS
