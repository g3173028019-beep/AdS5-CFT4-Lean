import AdS5CFT4.SUSY.PestunS4VectorAlgebra

/-! Selected pure-rotation supersymmetry vector on the actual
round S4 stereographic patch. The explicit seed conditions
P=K=d=0 isolate the rotation piece of the measured bilinear.
Derive its true coordinate jets and actual Lie derivative
of Ω²δ. The physical choice of Pestun localization Q/real
slice and auxiliary-field superalgebra remains an input. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.PestunS4

def rotationSeed(s c:V32):Prop:=(∀i,northP s i=0)∧(∀i,southK c i=0)∧dilScale s c=0
def linVector(x:X4)(s c:V32)(i:Fin 4):ℂ:=∑j:Fin 4,(x j:ℂ)*mixedM s c i j

theorem selected_linear(r:ℝ)(x:X4)(s c:V32)(h:rotationSeed s c)(i:Fin 4):
 coordVector r x s c i=linVector x s c i:=by
 rw [actual_vector_polynomial]
 simp [linVector,h.1,h.2.1]

theorem rotation_skew(s c:V32)(h:rotationSeed s c)(i j:Fin 4):
 mixedM s c i j+mixedM s c j i=0:=by
 rw [mixed_symmetric,h.2.2]
 split_ifs <;>simp

lemma lin_path(x:X4)(s c:V32)(μ i:Fin 4)(t:ℝ):
 linVector (path x μ t) s c i=linVector x s c i+(t:ℂ)*mixedM s c i μ:=by
 unfold linVector path
 push_cast
 simp [add_mul,Finset.sum_add_distrib,apply_ite Complex.ofReal,ite_mul,eq_comm]

theorem actual_rotation_jet(r:ℝ)(x:X4)(s c:V32)(h:rotationSeed s c)(μ i:Fin 4):
 HasDerivAt (fun t=>coordVector r (path x μ t) s c i) (mixedM s c i μ) 0:=by
 simp_rw [selected_linear r _ s c h,lin_path]
 have H:=((hasDerivAt_id' (0:ℝ)).smul_const (mixedM s c i μ)).const_add (linVector x s c i)
 convert H using 1
 all_goals first | exact (one_smul ℝ (mixedM s c i μ)).symm | (funext t; rfl)

lemma tangential(x:X4)(s c:V32)(h:rotationSeed s c):
 ∑i:Fin 4,(x i:ℂ)*linVector x s c i=0:=by
 unfold linVector
 simp only [Finset.mul_sum]
 have H:(∑i:Fin 4,∑j:Fin 4,(x i:ℂ)*((x j:ℂ)*mixedM s c i j))+
   (∑i:Fin 4,∑j:Fin 4,(x i:ℂ)*((x j:ℂ)*mixedM s c i j))=0:=by
   nth_rw 2 [Finset.sum_comm]
   rw [←Finset.sum_add_distrib]
   apply Finset.sum_eq_zero
   intro i hi
   rw [←Finset.sum_add_distrib]
   apply Finset.sum_eq_zero
   intro j hj
   have E:=rotation_skew s c h i j
   linear_combination (x i:ℂ)*(x j:ℂ)*E
 linear_combination H/2

lemma omega_invariant(r:ℝ)(x:X4)(s c:V32)(h:rotationSeed s c):
 ∑j:Fin 4,(dOmega r x j:ℂ)*coordVector r x s c j=0:=by
 simp_rw [selected_linear r x s c h,dOmega]
 push_cast
 have E:(∑j:Fin 4,(-(omega r x:ℂ)^2*(x j:ℂ)/(2*r^2))*linVector x s c j)=
   (-(omega r x:ℂ)^2/(2*r^2))*(∑j:Fin 4,(x j:ℂ)*linVector x s c j):=by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro j hj;ring
 rw [E,tangential x s c h,mul_zero]

/-- Original metric Lie derivative using the measured coordinate
jets of the given vector and the genuine conformal metric. -/
def lieMetric(r:ℝ)(x:X4)(v:Fin 4→ℂ)(dv:Fin 4→Fin 4→ℂ)(i j:Fin 4):ℂ:=
 (omega r x:ℂ)^2*(dv i j+dv j i)+
 (if i=j then (2*(omega r x:ℂ))*(∑k:Fin 4,(dOmega r x k:ℂ)*v k) else 0)

theorem real_metric_killing(r:ℝ)(x:X4)(s c:V32)(h:rotationSeed s c)(i j:Fin 4):
 lieMetric r x (coordVector r x s c) (mixedM s c) i j=0:=by
 unfold lieMetric
 rw [rotation_skew s c h,omega_invariant r x s c h,mul_zero,mul_zero]
 split_ifs <;>simp

theorem rotation_real_if(r:ℝ)(x:X4)(s c:V32)(h:rotationSeed s c)
 (hr:∀i j,star (mixedM s c i j)=mixedM s c i j)(i:Fin 4):
 star (coordVector r x s c i)=coordVector r x s c i:=by
 rw [selected_linear r x s c h]
 unfold linVector
 simp [star_sum,star_mul,hr,mul_comm]

#print axioms actual_rotation_jet
#print axioms real_metric_killing
#print axioms rotation_real_if
end AdS5CFT4.SUSY.PestunS4
