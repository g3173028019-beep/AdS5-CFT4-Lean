import AdS5CFT4.Moduli.GlobalKGRotationGeometry
/-! On each actual S3 orbit of the equal-spin metric, horizontal
and Hopf second directional derivatives are independent. Verify
that the Hopf integral curve has the true quaternion velocity at
every point and evaluate its second derivative on actual charge
harmonics. The quaternion frame's own bracket has zero diagonal
Koszul contraction for the Berger-fiber metric: the angular
divergence introduces no additional first-directional term. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualSpin
open GlobalKG.Angular Real Complex MvPolynomial Finset
open scoped BigOperators
open AdS4CFT3.AngularCasimir (planeRotation)

theorem actual_hopf_velocity(x:V)(t:ℝ):
    qFrame (circle x (qFrame x 0) t) 0=(-Real.sin t) • x+Real.cos t • qFrame x 0:=by
  funext i
  fin_cases i <;>simp [circle,qFrame,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring

lemma charge_value(p:P)(x:V):
    (∑i:Axis,evalReal (pderiv i p) x*(qFrame x 0 i:ℂ))=I*evalReal (chargeOp p) x:=by
  unfold chargeOp planeRotation evalReal castV
  simp [map_mul,map_add,map_sub,eval_C,eval_X,Fin.sum_univ_succ,qFrame]
  ring_nf
  simp [I_sq]
  ring

theorem actual_hopf_first(p:P)(x:V)(t:ℝ)(q:ℝ)(eig:chargeOp p=C (q:ℂ)*p):
    HasDerivAt (circleEval p x (qFrame x 0)) (I*(q:ℂ)*circleEval p x (qFrame x 0) t) t:=by
  let e:=qFrame x 0
  let y:=circle x e t
  have d(i:Axis):HasDerivAt (fun s=>circle x e s i) (qFrame y 0 i) t:=by
    have v:=congrFun (actual_hopf_velocity x t) i
    change qFrame y 0 i=(-Real.sin t)*x i+Real.cos t*e i at v
    rw [v]
    unfold circle
    exact ((Real.hasDerivAt_cos t).mul_const (x i)).fun_add ((Real.hasDerivAt_sin t).mul_const (e i))
  have h:=generic_polynomial_chain p (fun r=>castV (circle x e r))
    (fun _=>castV (qFrame y 0)) t (fun i=>(d i).ofReal_comp)
  apply h.congr_deriv
  change (∑i:Axis,evalReal (pderiv i p) y*(qFrame y 0 i:ℂ))=I*(q:ℂ)*evalReal p y
  rw [charge_value,eig]
  unfold evalReal
  rw [map_mul,eval_C]
  ring

theorem actual_hopf_second(p:P)(x:V)(t:ℝ)(q:ℝ)(eig:chargeOp p=C (q:ℂ)*p):
    deriv (deriv (circleEval p x (qFrame x 0))) t=-(q:ℂ)^2*circleEval p x (qFrame x 0) t:=by
  have E:deriv (circleEval p x (qFrame x 0))=
    fun r=>I*(q:ℂ)*circleEval p x (qFrame x 0) r:=by
    funext r
    exact (actual_hopf_first p x r q eig).deriv
  rw [E,((actual_hopf_first p x t q eig).const_mul (I*(q:ℂ))).deriv]
  ring_nf
  simp [I_sq]

def horizontalLB(p:P)(x:V):ℂ:=
  deriv (deriv (circleEval p x (qFrame x 1))) 0+
  deriv (deriv (circleEval p x (qFrame x 2))) 0
theorem actual_horizontal_eigen(l:ℕ)(p:Harmonic l)(x:V)(hx:dot x x=1)(q:ℝ)
    (eig:chargeOp p.val.val=C (q:ℂ)*p.val.val):
    horizontalLB p.val.val x=(-(l:ℂ)*((l:ℂ)+2)+(q:ℂ)^2)*evalReal p.val.val x:=by
  have h:=physical_angular_eigen l p x hx
  have e:=actual_hopf_second p.val.val x 0 q eig
  have e0:circleEval p.val.val x (qFrame x 0) 0=evalReal p.val.val x:=by
    unfold circleEval circle
    simp
  rw [e0] at e
  unfold angularLB at h
  have s: (∑a:Fin 3,deriv (deriv (circleEval p.val.val x (qFrame x a))) 0)=
    deriv (deriv (circleEval p.val.val x (qFrame x 0))) 0+horizontalLB p.val.val x:=by
      unfold horizontalLB
      rw [Fin.sum_univ_succ]
      simp [Fin.sum_univ_succ]
  rw [s,e] at h
  linear_combination h

/-- The linear quaternion tangent-vector field has the exact
ambient derivative on a straight displacement, not a guessed
frame connection. -/
theorem frame_directional_jet(x v:V)(a:Fin 3)(i:Axis):
    HasDerivAt (fun t:ℝ=>qFrame (x+t • v) a i) (qFrame v a i) 0:=by
  have h(j:Axis):HasDerivAt (fun t:ℝ=>x j+t*v j) (v j) 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v j)).const_add (x j)
  fin_cases a <;>fin_cases i <;>simp [qFrame,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    first | simpa using h 0 | simpa using h 1 | simpa using h 2 | simpa using h 3 |
      simpa using (h 0).fun_neg | simpa using (h 1).fun_neg | simpa using (h 2).fun_neg | simpa using (h 3).fun_neg
def frameBracket(x:V)(i j:Fin 3):V:=qFrame (qFrame x i) j-qFrame (qFrame x j) i
theorem bracket_diag_zero(x:V)(i j:Fin 3):dot (qFrame x i) (frameBracket x i j)=0:=by
  fin_cases i <;>fin_cases j <;>
    simp [dot,frameBracket,qFrame,Pi.sub_apply,Fin.sum_univ_succ] <;>ring
def bergerMetric(h:ℝ)(x v z:V):ℝ:=dot v z+(h-1)*dot (qFrame x 0) v*dot (qFrame x 0) z
theorem berger_koszul_diag_zero(h:ℝ)(x:V)(hx:dot x x=1)(i j:Fin 3):
    bergerMetric h x (qFrame x i) (frameBracket x i j)=0:=by
  unfold bergerMetric
  rw [bracket_diag_zero,frame_ortho x hx 0 i]
  by_cases e:0=i
  · subst i
    rw [bracket_diag_zero]
    simp
  · simp [e]
/-- Geometrically this is the diagonal Koszul term; together with
constant orbit-frame metric components it vanishes for every
angular-frame self covariant derivative. The radial and temporal
volume factors are treated separately by EqualSpinKGMetric. -/
theorem actual_angular_wave_term {h:ℝ}(hp:0<h)(l:ℕ)(p:Harmonic l)(x:V)(hx:dot x x=1)(q:ℝ)
    (eig:chargeOp p.val.val=C (q:ℂ)*p.val.val):
    horizontalLB p.val.val x+(h:ℂ)⁻¹*deriv (deriv (circleEval p.val.val x (qFrame x 0))) 0=
      (-(l:ℂ)*((l:ℂ)+2)+(q:ℂ)^2-(q:ℂ)^2/(h:ℂ))*evalReal p.val.val x:=by
  rw [actual_horizontal_eigen l p x hx q eig,actual_hopf_second _ _ _ q eig]
  have e:circleEval p.val.val x (qFrame x 0) 0=evalReal p.val.val x:=by unfold circleEval circle;simp
  rw [e]
  ring

#print axioms actual_hopf_velocity
#print axioms actual_hopf_second
#print axioms actual_horizontal_eigen
#print axioms frame_directional_jet
#print axioms berger_koszul_diag_zero
#print axioms actual_angular_wave_term
end AdS5CFT4.Moduli.EqualSpin
