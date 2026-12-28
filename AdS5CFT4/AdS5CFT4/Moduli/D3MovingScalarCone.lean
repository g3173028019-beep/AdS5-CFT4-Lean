import AdS5CFT4.Moduli.D3MovingScalarKinetic

/-! The actual principal symbol of the six derivative Hessians is
diagonal in the moving direction and its five orthogonal directions.
Every nonzero scalar polarization has one common causal cone. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingScalar
open Matrix Finset Real
open scoped BigOperators
open ProbeGrad (Grad)

def inertia(T H v:ℝ)(I:Fin 6):ℝ:=
    if I=0 then T/(sqrt (slowFactor H v))^3 else T/sqrt (slowFactor H v)
def planeGradient(ω:ℝ)(k:Fin 3→ℝ)(A:Fin 6→ℝ):Grad:=
    fun i I=>Fin.cases ω k i*A I
def spatialMomentum(k:Fin 3→ℝ):ℝ:=(k 0)^2+(k 1)^2+(k 2)^2
def polarizationWeight(T H v:ℝ)(A:Fin 6→ℝ):ℝ:=
    ∑I:Fin 6,inertia T H v I*(A I)^2

theorem coefficient_matrix(T H v:ℝ)(Q:Grad):
    kineticQuad T H v Q=∑I:Fin 6,inertia T H v I*((Q 0 I)^2-
      slowFactor H v*((Q 1 I)^2+(Q 2 I)^2+(Q 3 I)^2))/2:=by
  have E:=sum_erase_add (univ:Finset (Fin 6)) (fun I=>inertia T H v I*((Q 0 I)^2-
      slowFactor H v*((Q 1 I)^2+(Q 2 I)^2+(Q 3 I)^2))/2) (mem_univ (0:Fin 6))
  rw [←E]
  have H (I:Fin 6)(hi:I∈univ.erase (0:Fin 6)):
      inertia T H v I*((Q 0 I)^2-slowFactor H v*((Q 1 I)^2+(Q 2 I)^2+(Q 3 I)^2))/2=
      T/(2*sqrt (slowFactor H v))*((Q 0 I)^2-slowFactor H v*((Q 1 I)^2+(Q 2 I)^2+(Q 3 I)^2)):=by
    rw [inertia,if_neg (mem_erase.mp hi).1]
    ring
  rw [sum_congr rfl H,←mul_sum,sum_sub_distrib,←mul_sum]
  unfold kineticQuad inertia timeOrth spaceOrth spaceAlong
  simp
  ring

theorem physical_principal_symbol(T H v ω:ℝ)(k:Fin 3→ℝ)(A:Fin 6→ℝ):
    kineticQuad T H v (planeGradient ω k A)=
      (ω^2-slowFactor H v*spatialMomentum k)*polarizationWeight T H v A/2:=by
  rw [coefficient_matrix,polarizationWeight,mul_sum,sum_div]
  apply sum_congr rfl
  intro I _
  have h1:planeGradient ω k A 1 I=k 0*A I:=rfl
  have h2:planeGradient ω k A 2 I=k 1*A I:=rfl
  have h3:planeGradient ω k A 3 I=k 2*A I:=rfl
  rw [h1,h2,h3]
  unfold spatialMomentum planeGradient
  simp
  ring

theorem inertia_positive {T H v:ℝ}(Tp:0<T)(sp:0<slowFactor H v)(I:Fin 6):0 < inertia T H v I:=by
  unfold inertia
  split_ifs <;>positivity

theorem polarization_positive {T H v:ℝ}(Tp:0<T)(sp:0<slowFactor H v)
    (A:Fin 6→ℝ)(hn:A≠0):0<polarizationWeight T H v A:=by
  have E:∃I:Fin 6,A I≠0:=by
    by_contra! h
    exact hn (funext h)
  obtain ⟨I,hi⟩:=E
  unfold polarizationWeight
  have P:0 < inertia T H v I*(A I)^2:=mul_pos (inertia_positive Tp sp I) (sq_pos_of_ne_zero hi)
  have L:inertia T H v I*(A I)^2≤∑J,inertia T H v J*(A J)^2:=
    single_le_sum (fun j _=>mul_nonneg (inertia_positive Tp sp j).le (sq_nonneg _)) (mem_univ I)
  exact P.trans_le L

theorem common_actual_scalar_cone {T H v:ℝ}(Tp:0<T)(sp:0<slowFactor H v)
    (ω:ℝ)(k:Fin 3→ℝ)(A:Fin 6→ℝ)(hn:A≠0):
    kineticQuad T H v (planeGradient ω k A)=0 ↔ω^2=slowFactor H v*spatialMomentum k:=by
  rw [physical_principal_symbol]
  have P:=polarization_positive Tp sp A hn
  rw [div_eq_zero_iff, mul_eq_zero,or_iff_left (by norm_num:¬(2:ℝ)=0),or_iff_left P.ne',sub_eq_zero]

theorem cone_subluminal {H v ω:ℝ}(Hp:0<H)(sp:0<slowFactor H v)
    (k:Fin 3→ℝ)(e:ω^2=slowFactor H v*spatialMomentum k):
    ω^2≤spatialMomentum k:=by
  rw [e]
  have n:0≤spatialMomentum k:=by unfold spatialMomentum;positivity
  apply mul_le_of_le_one_left n
  unfold slowFactor
  nlinarith [mul_nonneg Hp.le (sq_nonneg v)]

theorem actual_metric_cone {H v:ℝ}(sp:0<slowFactor H v)(ω:ℝ)(k:Fin 3→ℝ):
    (∑i:Fin 4,∑j:Fin 4,Fin.cases ω k i*baseInv H v i j*Fin.cases ω k j)=
      (-ω^2+slowFactor H v*spatialMomentum k)/slowFactor H v:=by
  simp [baseInv,Matrix.diagonal_apply,Fin.sum_univ_four,spatialMomentum]
  rw [show Fin.cases ω k (1:Fin 4)=k 0 by rfl,show Fin.cases ω k (2:Fin 4)=k 1 by rfl,
    show Fin.cases ω k (3:Fin 4)=k 2 by rfl]
  field_simp [sp.ne']
  ring

#print axioms coefficient_matrix
#print axioms common_actual_scalar_cone
#print axioms actual_metric_cone
end AdS5CFT4.Moduli.MovingScalar
