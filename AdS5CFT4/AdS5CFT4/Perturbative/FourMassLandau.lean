import AdS5CFT4.Perturbative.FourMassParamAction

/-! Necessary first-type Landau condition in the
selected four-mass scalar box: actual stationary Feynman
quadratic at unit total parameter and zero polynomial
value forces the distance Gram determinant to vanish.
Also derive the same necessary locus directly from the
original on-shell, weighted-loop-stationary equations.
This does not warrant a physical-contour pinch or
claim about cancellation by a supersymmetric numerator. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourMass
open Matrix Finset
open scoped BigOperators

section ParamDerivative
variable {K:Type*} [NontriviallyNormedField K] [CharZero K]

def tangent(i j:Fin 4):V K:=fun r=>(if r=i then 1 else 0)-(if r=j then 1 else 0)

theorem true_param_derivative(x:Fin 4→V K)(α dir:V K):
    HasDerivAt (fun ε:K=>Fbox x (variation α dir ε)) (pairing dir (gradParam x α)) 0:=by
  simp_rw [param_exact_expand]
  have H:=((hasDerivAt_const (0:K) (Fbox x α)).add
      ((hasDerivAt_id (0:K)).mul_const (pairing dir (gradParam x α)))).add
      (((hasDerivAt_id (0:K)).pow 2).mul_const (Fbox x dir))
  convert H using 1 <;> first | rfl | simp [id]

theorem tangent_pair(i j:Fin 4)(q:V K):pairing (tangent i j) q=q i-q j:=by
  simp [pairing,tangent,sub_mul,Finset.sum_sub_distrib,ite_mul]

def paramStationary(x:Fin 4→V K)(α:V K):Prop:=
  ∀i j:Fin 4,deriv (fun ε:K=>Fbox x (variation α (tangent i j) ε)) 0=0

theorem stationary_gradient_zero(x:Fin 4→V K)(α:V K)(W:weight α=1)
    (Z:Fbox x α=0)(H:paramStationary x α):gradParam x α=0:=by
  have E(i:Fin 4):gradParam x α i=gradParam x α 0:=by
    have A:=H i 0
    rw [(true_param_derivative x α (tangent i 0)).deriv,tangent_pair] at A
    exact sub_eq_zero.mp A
  have A:=param_euler x α
  unfold pairing at A
  simp_rw [E] at A
  rw [←Finset.sum_mul] at A
  change weight α*gradParam x α 0=2*Fbox x α at A
  rw [W,one_mul,Z,mul_zero] at A
  funext i
  rw [E i,A]
  rfl

theorem param_Landau_necessary(x:Fin 4→V K)(α:V K)(W:weight α=1)
    (Z:Fbox x α=0)(H:paramStationary x α)(ST:sInv x*tInv x≠0):delta x=0:=by
  have A:=stationary_gradient_zero x α W Z H
  have N:α≠0:=by intro E;rw [E] at W;simp [weight] at W
  have B:(D x).det=0:=(Matrix.exists_mulVec_eq_zero_iff).mp ⟨α,N,A⟩
  rw [cross_ratio_discriminant x ST] at B
  exact (mul_eq_zero.mp B).resolve_left (pow_ne_zero 2 ST)

end ParamDerivative

section OriginalLoop
variable {K:Type*} [Field K] [CharZero K]

def loopStationary(x:Fin 4→V K)(l α:V K):Prop:=
  ∀ μ:Fin 4,∑ i:Fin 4,α i*(l μ-x i μ)=0

theorem actual_loop_Landau_necessary(x:Fin 4→V K)(l α:V K)(C:onCut x l)
    (S:loopStationary x l α)(N:α≠0)(ST:sInv x*tInv x≠0):delta x=0:=by
  have A:(J x l)ᵀ *ᵥ α=0:=by
    funext μ
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,J,Y,Pi.zero_apply]
    calc
      _ = (2*sign μ)*(∑ i:Fin 4,α i*(l μ-x i μ)) := by
        rw [mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [S μ,mul_zero]
  have B:((J x l)ᵀ).det=0:=(Matrix.exists_mulVec_eq_zero_iff).mp ⟨α,N,A⟩
  rw [Matrix.det_transpose] at B
  exact (cut_degenerates_iff x l C ST).mp B
end OriginalLoop

#print axioms true_param_derivative
#print axioms param_Landau_necessary
#print axioms actual_loop_Landau_necessary
end AdS5CFT4.Perturbative.FourMass
