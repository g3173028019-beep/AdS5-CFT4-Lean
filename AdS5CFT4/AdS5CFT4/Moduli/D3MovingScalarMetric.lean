import AdS5CFT4.Moduli.D3ProbeGeneralDet

/-! Local principal part for six scalar fields of a classical D3
probe moving homogeneously in one orthonormal transverse direction.
Keep every independent 4×6 gradient perturbation. The warp is fixed at
the value of the true regular background point: perturbing the position
itself supplies lower-derivative terms, not the derivative Hessian. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingScalar
open Matrix Finset Real
open scoped BigOperators
open ProbeGrad (Mat Grad gradGram)

def slowFactor(H v:ℝ):ℝ:=1-H*v^2
def timeAxis(i:Fin 4):ℝ:=if i=0 then 1 else 0
def background(v:ℝ):Grad:=fun i I=>if i=0 ∧ I=0 then v else 0
def perturbed(v ε:ℝ)(Q:Grad):Grad:=fun i I=>background v i I+ε*Q i I

def base(H v:ℝ):Mat:=diagonal (fun i=>if i=0 then -slowFactor H v else 1)
def cross(H v:ℝ)(Q:Grad):Mat:=fun i j=>H*v*(timeAxis i*Q j 0+timeAxis j*Q i 0)
def quad(H:ℝ)(Q:Grad):Mat:=H • gradGram Q
def normMetric(H v ε:ℝ)(Q:Grad):Mat:=CoulombDilaton.η+H • gradGram (perturbed v ε Q)

theorem actual_gram_entry (v ε:ℝ)(Q:Grad)(i j:Fin 4):
    gradGram (perturbed v ε Q) i j=
      v^2*timeAxis i*timeAxis j+
      ε*v*(timeAxis i*Q j 0+timeAxis j*Q i 0)+ε^2*gradGram Q i j:=by
  unfold gradGram
  simp only [Matrix.mul_apply,Matrix.transpose_apply,perturbed]
  have E (I:Fin 6):background v i I=if I=0 then v*timeAxis i else 0:=by
    by_cases h:i=0 <;>by_cases e:I=0 <;>simp [background,h,e,timeAxis]
  have F (I:Fin 6):background v j I=if I=0 then v*timeAxis j else 0:=by
    by_cases h:j=0 <;>by_cases e:I=0 <;>simp [background,h,e,timeAxis]
  simp_rw [E,F]
  rw [show (∑ I:Fin 6,(ite (I=0) (v*timeAxis i) 0+ε*Q i I)*
        (ite (I=0) (v*timeAxis j) 0+ε*Q j I))=
      ∑ I:Fin 6,(ite (I=0) (v*timeAxis i*(v*timeAxis j)+ε*v*(timeAxis i*Q j I+timeAxis j*Q i I)) 0+
        ε^2*(Q i I*Q j I)) by
    apply sum_congr rfl;intro I _;split_ifs <;>ring]
  rw [sum_add_distrib,←mul_sum]
  simp
  ring

theorem actual_norm_expansion (H v ε:ℝ)(Q:Grad):
    normMetric H v ε Q=base H v+ε • cross H v Q+ε^2 • quad H Q:=by
  ext i j
  simp only [normMetric,actual_gram_entry,base,cross,quad,CoulombDilaton.η,
    Matrix.add_apply,Matrix.diagonal_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;>fin_cases j <;>norm_num [timeAxis,CoulombDilaton.sign,slowFactor] <;>ring

theorem actual_induced_metric {H:ℝ}(Hp:0<H)(v ε:ℝ)(Q:Grad):
    ProbeGrad.actualMetric H 1 (perturbed v ε Q)=(sqrt H)⁻¹ • normMetric H v ε Q:=by
  unfold ProbeGrad.actualMetric normMetric
  rw [one_pow,mul_one,smul_add,smul_smul]
  have A:(sqrt H)⁻¹*H=sqrt H:=by
    field_simp [(sqrt_pos.mpr Hp).ne']
    nlinarith [sq_sqrt Hp.le]
  rw [A]

theorem true_physical_determinant {H:ℝ}(Hp:0<H)(v ε:ℝ)(Q:Grad):
    -(ProbeGrad.actualMetric H 1 (perturbed v ε Q)).det= -(normMetric H v ε Q).det/H^2:=by
  rw [actual_induced_metric Hp,Matrix.det_smul,Fintype.card_fin,inv_pow,
    show sqrt H^4=(sqrt H^2)^2 by ring,sq_sqrt Hp.le]
  ring

#print axioms actual_gram_entry
#print axioms actual_induced_metric
#print axioms true_physical_determinant
end AdS5CFT4.Moduli.MovingScalar
