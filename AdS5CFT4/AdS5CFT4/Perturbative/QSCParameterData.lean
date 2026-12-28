import AdS5CFT4.Perturbative.QSCParameterResidual
import AdS5CFT4.Perturbative.QSCKonishiPhysicalSeeds

/-! A compact physical trial family. Unlike independent
pointwise asymptotic germs, it carries genuinely joint
continuous reduced P,R on a common analytic disk.
Dimension can vary with the same parameters. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Metric

structure KinParameterData(E:Type*) [TopologicalSpace E] where
  dim:E → ℝ
  dimCont:Continuous dim
  dimLow:∀x,4<dim x
  dimHigh:∀x,dim x<5
  p:E → ℂ → Vec4
  r:E → ℂ → Vec4
  pEven:∀x,EvenAnalytic (p x)
  rEven:∀x,EvenAnalytic (r x)
  products:∀x a,p x 0 a*r x 0 a=kinProducts (dim x) a
  radius:ℝ
  radiusPos:0<radius
  radiusLe:radius≤1
  pCont:∀a,ContinuousOn (fun q:E × ℂ  =>  p q.1 q.2 a) (paramDisk E radius)
  rCont:∀a,ContinuousOn (fun q:E × ℂ  =>  r q.1 q.2 a) (paramDisk E radius)
  pDiff:∀x a,DifferentiableOn ℂ (fun w => p x w a) (closedBall 0 radius)
  rDiff:∀x a,DifferentiableOn ℂ (fun w => r x w a) (closedBall 0 radius)

variable {E:Type*} [TopologicalSpace E]

theorem param_at_zero {R:ℝ}(R0:0<R)(p:E → ℂ → Vec4)
    (P:∀a,ContinuousOn (fun q:E × ℂ => p q.1 q.2 a) (paramDisk E R))(a:Fin 4):
    Continuous (fun x => p x 0 a):=by
  rw [←continuousOn_univ]
  exact (P a).comp (continuous_id.prodMk continuous_const).continuousOn
    (fun x _ => ⟨Set.mem_univ _,by simpa using R0.le⟩)

theorem KinParameterData.hCont (X:KinParameterData E)(i:Fin 4):
    Continuous (fun x => kinH (X.dim x) i):=by
  have D:Continuous (fun x => (X.dim x:ℂ)):=Complex.continuous_ofReal.comp X.dimCont
  have A:=D.div_const (2:ℂ)
  fin_cases i
  · exact A
  · exact A.add continuous_const
  · exact D.neg.div_const (2:ℂ)
  · exact continuous_const.sub A

theorem KinParameterData.leadingCont (X:KinParameterData E)(a i:Fin 4):
    Continuous (fun x => kinLeading (X.p x 0) (X.dim x) a i):=by
  unfold kinLeading
  exact (continuous_const.mul (param_at_zero X.radiusPos X.p X.pCont a)).div
    ((X.hCont i).sub continuous_const)
    (fun x => sub_ne_zero.mpr (kinH_m_regular _ (X.dimLow x) (X.dimHigh x) i a))

def KinParameterData.operator (X:KinParameterData E)(i:Fin 4)(k:ℕ)(x:E):Mat4:=
  coeffOperator kinM (X.p x 0) (X.r x 0) (kinH (X.dim x) i-2*(k:ℂ))

theorem KinParameterData.operatorCont (X:KinParameterData E)(i:Fin 4)(k:ℕ):
    Continuous (X.operator i k):=by
  apply continuous_matrix
  intro a b
  unfold KinParameterData.operator coeffOperator exponentMatrix
  change Continuous (fun x  => 
    (if a=b then kinH (X.dim x) i-2*(k:ℂ) else 0)-
      ((if a=b then kinM a else 0)+(I*X.p x 0 a)*X.r x 0 b))
  split_ifs <;>
    exact (by
      first
      | exact ((X.hCont i).sub continuous_const).sub (continuous_const.add
          ((continuous_const.mul (param_at_zero X.radiusPos X.p X.pCont a)).mul
            (param_at_zero X.radiusPos X.r X.rCont b)))
      | exact continuous_const.sub (continuous_const.add
          ((continuous_const.mul (param_at_zero X.radiusPos X.p X.pCont a)).mul
            (param_at_zero X.radiusPos X.r X.rCont b))))

theorem KinParameterData.operatorNe (X:KinParameterData E)(i:Fin 4)(k:ℕ)(K:0<k)(x:E):
    det (X.operator i k x)≠0:=
  coeffOperator_det kinM (kinH (X.dim x)) (X.p x 0) (X.r x 0) (kinLeading (X.p x 0) (X.dim x))
    (kin_leading_det _ _ _ (X.dimLow x) (X.dimHigh x) (X.products x))
    (kin_leading_matrix _ _ _ (X.dimLow x) (X.dimHigh x) (X.products x)) _
    (kinH_even_nonresonant _ (X.dimLow x) (X.dimHigh x) k K i)

theorem family_matrix_inverse (A:E → Mat4)(H:Continuous A)(N:∀x,det (A x)≠0):
    Continuous (fun x => (A x)⁻¹):=by
  rw [continuous_iff_continuousAt]
  intro x
  have J:ContinuousAt (fun M:Mat4 => M⁻¹) (A x):=by
    apply continuousAt_matrix_inv
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (N x)
  exact J.comp H.continuousAt

#print axioms KinParameterData.leadingCont
#print axioms KinParameterData.operatorNe
#print axioms family_matrix_inverse
end AdS5CFT4.Perturbative.QSC.MixedQ
