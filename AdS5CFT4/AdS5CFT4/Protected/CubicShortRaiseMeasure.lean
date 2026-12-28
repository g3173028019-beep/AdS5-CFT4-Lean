import AdS5CFT4.Protected.QuarticShortHessianMeasure

/-! Actual finite-color (3,p,p+1) nonextremal triangle with one B and
 two conjugate A factors on the short leg. No single-trace condition
 on either long state. The exact three-matrix Gaussian is reduced by
 the measured coordinate adjoints to a color-contracted gradient and
 Hessian, and finally to a holomorphic raising differential. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset MeasureTheory
open AdS5CFT4.Protected.TraceSplit (centerDeriv mat)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj inner_sum_left inner_sum_right actual_adjoint)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def raisePair(e f g:Edge N)(F G:P N):ℂ:=Gaussian.inner (quarticL e f F) (shortCubicR g G)

theorem actual_raisePair(e f g:Edge N)(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0):
 raisePair e f g F G=Gaussian.inner (pderiv g F) (pderiv f (pderiv e G)):=by
 unfold raisePair quarticL shortCubicR centerXi
 rw [mul_assoc,slot_creation_adj,
  slot_lower_product (0:Fin 3) triA (by decide) _ _ _ (fun i=>slotTag_diff 0 1 (by decide) i _),projected_gradient_ground e G hg]
 rw [slot_creation_adj,
  slot_lower_product (0:Fin 3) triA (by decide) _ _ _ (fun i=>slotTag_diff 0 1 (by decide) i _),projected_gradient_ground f (pderiv e G) (ground_pderiv e G hg)]
 rw [←inner_conj,slot_creation_adj,slot_lower_spread (1:Fin 3) triB (by decide),projected_gradient_ground g F hf]
 rw [inner_conj,multi_shared_pair triB triA 2 (by decide) (by decide) tri_overlap]

def cubicRaise(F G:P N):ℂ:=3*∑i:Fin N,∑j:Fin N,∑k:Fin N,raisePair (j,i) (k,j) (k,i) F G

def rawRaise(F:P N):P N:=∑i:Fin N,∑j:Fin N,∑k:Fin N,
 X (j,i)* (X (k,j)*pderiv (k,i) F)

theorem measured_raising(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0):
 cubicRaise F G=3*Gaussian.inner (rawRaise F) G:=by
 unfold cubicRaise rawRaise
 simp_rw [actual_raisePair _ _ _ F G hf hg,inner_sum_left,actual_adjoint]

def raiseDensity(z:Fin 3×Edge N→ℂ)(i j k:Fin N)(F G:P N):ℂ:=
 conj (eval z (quarticL (j,i) (k,j) F))*eval z (shortCubicR (k,i) G)

theorem cubicRaise_density(z:Fin 3×Edge N→ℂ)(F G:P N):
 3*(∑i:Fin N,∑j:Fin N,∑k:Fin N,raiseDensity z i j k F G)=
 3*Matrix.trace (((triCenter z 0)ᴴ)^2 * triCenter z 1)*
  conj (eval (fun e=>∑a∈triB,z (a,e)) F)*eval (fun e=>∑a∈triA,z (a,e)) G:=by
 let L:ℂ:=eval (fun e=>∑a∈triB,z (a,e)) F
 let R:ℂ:=eval (fun e=>∑a∈triA,z (a,e)) G
 have E(i j k:Fin N):raiseDensity z i j k F G=
  (conj (triCenter z 0 j i)*conj (triCenter z 0 k j)*triCenter z 1 k i)*conj L*R:=by
  unfold raiseDensity quarticL shortCubicR
  simp only [map_mul,eval_triCenter,eval_multiSpread]
  change _= _*conj L*R
  unfold L R
  ring
 simp_rw [E,←sum_mul]
 have H:(∑i:Fin N,∑j:Fin N,∑k:Fin N,conj (triCenter z 0 j i)*conj (triCenter z 0 k j)*triCenter z 1 k i)=
  Matrix.trace (((triCenter z 0)ᴴ)^2 * triCenter z 1):=by
  rw [pow_two,Matrix.mul_assoc]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,mul_sum,Matrix.conjTranspose_apply]
  apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj;apply sum_congr rfl;intro k hk
  change _=conj (triCenter z 0 j i)*(conj (triCenter z 0 k j)*triCenter z 1 k i)
  ring
 rw [H]
 unfold L R
 ring

theorem literal_cubicRaise(F G:P N):cubicRaise F G=
 ∫z:Fin 3×Edge N→ℂ,3*Matrix.trace (((triCenter z 0)ᴴ)^2*triCenter z 1)*
  conj (eval (fun e=>∑a∈triB,z (a,e)) F)*eval (fun e=>∑a∈triA,z (a,e)) G
 ∂Gaussian.ensemble (Fin 3×Edge N):=by
 have H(i j k:Fin N):raisePair (j,i) (k,j) (k,i) F G=∫z,raiseDensity z i j k F G ∂Gaussian.ensemble (Fin 3×Edge N):=rfl
 have I(i j k:Fin N):Integrable (fun z:Fin 3×Edge N→ℂ=>raiseDensity z i j k F G) (Gaussian.ensemble (Fin 3×Edge N)):=Gaussian.integrable_pair _ _
 unfold cubicRaise
 simp_rw [H]
 simp_rw [←integral_finsetSum _ (fun k _=>I _ _ k)]
 have I2(i j:Fin N):Integrable (fun z:Fin 3×Edge N→ℂ=>∑k:Fin N,raiseDensity z i j k F G) (Gaussian.ensemble (Fin 3×Edge N)):=integrable_finsetSum _ (fun k _=>I i j k)
 simp_rw [←integral_finsetSum _ (fun j _=>I2 _ j)]
 have I3(i:Fin N):Integrable (fun z:Fin 3×Edge N→ℂ=>∑j:Fin N,∑k:Fin N,raiseDensity z i j k F G) (Gaussian.ensemble (Fin 3×Edge N)):=integrable_finsetSum _ (fun j _=>I2 i j)
 rw [←integral_finsetSum _ (fun i _=>I3 i),←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with z
 exact cubicRaise_density z F G

#print axioms actual_raisePair
#print axioms measured_raising
#print axioms literal_cubicRaise
end AdS5CFT4.Protected.OneBridge
