import AdS5CFT4.Localization.TensorTorusCycleDuality
/-! # True shortest torus cycles and the selected wrapped-string mass ratio
With the fixed torus metric from compactification, a lifted C¹ curve
joining integer translates has its actual length bounded below by the
straight representative in that homology class. The geometric result
also applies to a finite-tension external self-dual string / stretched
M2 between separated M5 sheets, assuming the string tension input.
Compare Green–Lambert–Papadopoulos–Townsend hep-th/9605146 and Schwarz
arXiv:1307.5795 §2.2 (cycle length of a wrapped M2). No massive
non-Abelian spectrum is inferred from a free tensor. -/
open Real MeasureTheory Set Finset Matrix
open scoped Interval
noncomputable section
namespace AdS5CFT4.Localization.TensorTorus

def tau(x y:ℝ):ℂ:=⟨x,y⟩
def complexTangent(x y:ℝ)(u v:ℝ):ℂ:=(u:ℂ)+tau x y*(v:ℂ)
def metricSquare(x y A:ℝ)(u v:ℝ):ℝ:=
  ∑i:Fin 2,∑j:Fin 2,torusMetric x y A i j*(![u,v]:Fin 2→ℝ) i*(![u,v]:Fin 2→ℝ) j
theorem actual_metric_norm(x y A u v:ℝ):
    metricSquare x y A u v=A/y*‖complexTangent x y u v‖^2:=by
  unfold metricSquare complexTangent
  simp [torusMetric,Fin.sum_univ_two,Complex.sq_norm,Complex.normSq_apply,tau,Complex.mul_re,Complex.mul_im]
  ring
theorem actual_metric_speed(x y A u v:ℝ)(Y:0<y)(P:0<A):
    sqrt (metricSquare x y A u v)=sqrt (A/y)*‖complexTangent x y u v‖:=by
  rw [actual_metric_norm,Real.sqrt_mul (by positivity),sqrt_sq (norm_nonneg _)]
def stepComplex(x y:ℝ)(q:Cycle):ℂ:=complexTangent x y q.1 q.2
def cycleLength(x y A:ℝ)(q:Cycle):ℝ:=sqrt (A/y)*‖stepComplex x y q‖
def liftedLength(x y A:ℝ)(dγ:ℝ→ℂ):ℝ:=sqrt (A/y)*∫t in (0:ℝ)..1,‖dγ t‖
theorem shortest_cycle(x y A:ℝ)(q:Cycle)(γ dγ:ℝ→ℂ)
    (D:∀t∈uIcc (0:ℝ) 1,HasDerivAt γ (dγ t) t)
    (I:IntervalIntegrable dγ volume 0 1)(E:γ 1-γ 0=stepComplex x y q):
    cycleLength x y A q≤liftedLength x y A dγ:=by
  have H:=intervalIntegral.norm_integral_le_integral_norm (f:=dγ) (μ:=volume) (by norm_num:(0:ℝ)≤1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D I,E] at H
  exact mul_le_mul_of_nonneg_left H (sqrt_nonneg _)
def straight(x y:ℝ)(q:Cycle)(z₀:ℂ)(t:ℝ):ℂ:=z₀+(t:ℂ)*stepComplex x y q
theorem straight_deriv(x y:ℝ)(q:Cycle)(z₀:ℂ)(t:ℝ):
    HasDerivAt (straight x y q z₀) (stepComplex x y q) t:=by
  have H:=((hasDerivAt_id' t).ofReal_comp).mul_const (stepComplex x y q)
  have Q:HasDerivAt (fun t:ℝ↦(t:ℂ)*stepComplex x y q) (stepComplex x y q) t:=by
    simpa only [Complex.ofReal_one,one_mul] using H
  exact Q.const_add z₀
theorem straight_endpoint(x y:ℝ)(q:Cycle)(z₀:ℂ):
    straight x y q z₀ 1-straight x y q z₀ 0=stepComplex x y q:=by simp [straight]
theorem straight_attains(x y A:ℝ)(q:Cycle):
    liftedLength x y A (fun _↦stepComplex x y q)=cycleLength x y A q:=by
  unfold liftedLength cycleLength
  rw [intervalIntegral.integral_const]
  simp
def wrappedMass(T x y A:ℝ)(q:Cycle):ℝ:=T*cycleLength x y A q
theorem actual_mass_ratio(T x y A:ℝ)(Y:0<y)(P:0<A)(H:0<T)(q:Cycle):
    wrappedMass T x y A q/wrappedMass T x y A (1,0)=‖stepComplex x y q‖:=by
  have C:stepComplex x y (1,0)=1:=by simp [stepComplex,complexTangent]
  unfold wrappedMass cycleLength
  rw [C,norm_one,mul_one]
  field_simp [H.ne',show sqrt (A/y)≠0 by positivity]
theorem length_charge_sq(x y A:ℝ)(Y:0<y)(P:0<A)(q:Cycle):
    (cycleLength x y A q)^2=metricSquare x y A q.1 q.2:=by
  rw [actual_metric_norm,cycleLength,stepComplex,mul_pow,sq_sqrt (by positivity)]
theorem actual_length_duality(a b c d:ℤ)(x y A:ℝ)(D:a*d-b*c=1)(Y:0<y)(P:0<A)(q:Cycle):
    cycleLength (newX a b c d x y) (newY c d x y) A q=
      cycleLength x y A (liftCycle a b c d q):=by
  have h:(a:ℝ)*d-b*c=1:=by exact_mod_cast D
  have yn:=newY_pos (a:ℝ) b c d x y h Y
  have M:=actual_metric_transform (a:ℝ) b c d x y A h Y
  have Q:=congrArg (fun M:Matrix (Fin 2) (Fin 2) ℝ↦
    ∑i:Fin 2,∑j:Fin 2,M i j*(![(q.1:ℝ),(q.2:ℝ)]:Fin 2→ℝ) i*(![(q.1:ℝ),(q.2:ℝ)]:Fin 2→ℝ) j) M
  have E:(cycleLength (newX a b c d x y) (newY c d x y) A q)^2=
      (cycleLength x y A (liftCycle a b c d q))^2:=by
    rw [length_charge_sq _ _ _ yn P,length_charge_sq _ _ _ Y P]
    unfold metricSquare
    simp only [cycleMatrix,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_two] at Q ⊢
    simp [liftCycle] at Q ⊢
    push_cast
    linarith only [Q]
  have L:0≤cycleLength (newX a b c d x y) (newY c d x y) A q:=by unfold cycleLength;positivity
  have R:0≤cycleLength x y A (liftCycle a b c d q):=by unfold cycleLength;positivity
  nlinarith only [E,sq_nonneg (cycleLength (newX a b c d x y) (newY c d x y) A q-cycleLength x y A (liftCycle a b c d q)),L,R]
#print axioms actual_metric_speed
#print axioms shortest_cycle
#print axioms actual_mass_ratio
#print axioms actual_length_duality
end AdS5CFT4.Localization.TensorTorus
