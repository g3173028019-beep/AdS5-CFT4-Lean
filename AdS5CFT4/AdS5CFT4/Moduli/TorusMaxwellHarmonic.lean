import AdS5CFT4.Moduli.TorusCenterCPBackground

/-! All six independent constant integral harmonic U(1) fluxes on
the unit flat T4, written as three oriented complementary plane
pairs. This is an explicit harmonic-sector flux family (integral
line bundle periods supplied); the interacting non-Abelian quantum
path integral, oscillator determinant and zero-mode measure are
not part of the harmonic sum. -/
noncomputable section
namespace AdS5CFT4.Moduli.TorusMaxwell
open Matrix Real Finset
open scoped BigOperators
open TorusCenter (X thetaWeight cubeIntegral)

abbrev Flux:=Fin 3→ℤ
def blocks(m n:Flux):Matrix (Fin 4) (Fin 4) ℝ:=
    (2*π:ℝ) • (!![0,m 0,m 1,m 2;-(m 0:ℝ),0,n 2,-(n 1:ℝ);
      -(m 1:ℝ),-(n 2:ℝ),0,n 0;-(m 2:ℝ),n 1,-(n 0:ℝ),0]:Matrix (Fin 4) (Fin 4) ℝ)

def A(m n:Flux)(x:X)(ν:Fin 4):ℝ:=
    ∑μ:Fin 4,if μ<ν then blocks m n μ ν*x μ else 0
def dA(m n:Flux)(μ ν:Fin 4):ℝ:=if μ<ν then blocks m n μ ν else 0
def F(m n:Flux)(μ ν:Fin 4):ℝ:=dA m n μ ν-dA m n ν μ

theorem coordinate_jet(x:X)(μ ν:Fin 4):
    HasDerivAt (fun t:ℝ=>Function.update x μ t ν) (if ν=μ then 1 else 0) (x μ):=by
  by_cases h:ν=μ
  · subst ν
    rw [show (fun t:ℝ=>Function.update x μ t μ)=id by funext t;simp,if_pos rfl]
    exact hasDerivAt_id _
  · simpa [Function.update_apply,h] using hasDerivAt_const (x μ) (x ν)

theorem actual_A_jet(m n:Flux)(x:X)(μ ν:Fin 4):
    HasDerivAt (fun t=>A m n (Function.update x μ t) ν) (dA m n μ ν) (x μ):=by
  have D(j:Fin 4):HasDerivAt (fun t:ℝ=>if j<ν then blocks m n j ν*Function.update x μ t j else 0)
      (if j<ν then blocks m n j ν*(if j=μ then 1 else 0) else 0) (x μ):=by
    by_cases h:j<ν
    · simpa only [if_pos h] using (coordinate_jet x μ j).const_mul (blocks m n j ν)
    · simpa only [if_neg h] using hasDerivAt_const (x μ) (0:ℝ)
  apply (HasDerivAt.fun_sum (u:=univ) (fun j _=>D j)).congr_deriv
  unfold dA
  rw [sum_eq_single μ]
  · simp
  · intro j _ h;simp [h]
  · simp

theorem actual_F_blocks(m n:Flux):F m n=blocks m n:=by
  funext μ ν
  fin_cases μ <;>fin_cases ν <;>norm_num [F,dA,blocks,Matrix.smul_apply,smul_eq_mul] <;>ring

def harmonicAction(g:ℝ)(m n:Flux):ℝ:=
    cubeIntegral (fun _=>(∑μ:Fin 4,∑ν:Fin 4,(F m n μ ν)^2)/(4*g^2))
def harmonicQ(m n:Flux):ℝ:=
    cubeIntegral (fun _=>2*(F m n 0 1*F m n 2 3-F m n 0 2*F m n 1 3+
      F m n 0 3*F m n 1 2))/(8*π^2)

theorem actual_Q(m n:Flux):harmonicQ m n=∑i:Fin 3,(m i:ℝ)*(n i:ℝ):=by
  rw [harmonicQ,actual_F_blocks]
  simp [cubeIntegral,blocks,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_three]
  field_simp [pi_ne_zero] <;>ring

theorem actual_action(g:ℝ)(m n:Flux):
    harmonicAction g m n=(2*π^2/g^2)*(∑i:Fin 3,((m i:ℝ)^2+(n i:ℝ)^2)):=by
  rw [harmonicAction,actual_F_blocks]
  simp [cubeIntegral,blocks,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_four,Fin.sum_univ_three]
  ring

def pairWeight(x y:ℝ)(m n:ℤ):ℂ:=
    Complex.exp ((-π*y*((m:ℝ)^2+(n:ℝ)^2):ℝ)+2*π*Complex.I*(x:ℂ)*m*n)

def fullHarmonicWeight(g x:ℝ)(m n:Flux):ℂ:=
    (Real.exp (-harmonicAction g m n):ℂ)*thetaWeight (2*π*x) (harmonicQ m n)

theorem factor_weight {g y:ℝ}(h:g^2=2*π/y)(yp:0<y)(x:ℝ)(m n:Flux):
    fullHarmonicWeight g x m n=∏i:Fin 3,pairWeight x y (m i) (n i):=by
  rw [fullHarmonicWeight,actual_action,actual_Q,h]
  have E:2*π^2/(2*π/y)=π*y:=by field_simp [yp.ne',pi_ne_zero] <;>ring
  rw [E]
  unfold thetaWeight pairWeight
  rw [Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_sum]
  congr 1
  push_cast
  rw [Fin.sum_univ_three,Fin.sum_univ_three,Fin.sum_univ_three]
  ring

#print axioms actual_A_jet
#print axioms actual_F_blocks
#print axioms actual_Q
#print axioms actual_action
#print axioms factor_weight
end AdS5CFT4.Moduli.TorusMaxwell
