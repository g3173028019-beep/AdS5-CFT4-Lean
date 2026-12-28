import AdS5CFT4.Moduli.GlobalKGChargeBound
/-! Generic finite-dimensional polynomial chain rule from actual
real parameter derivatives, specialized to the true simultaneous
Hopf rotation of both external S3 complex planes. Its first jet
equals the charge operator in GlobalKGChargeBound. The selected
holomorphic and antiholomorphic powers saturate the bound. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG.Angular
open MvPolynomial Finset Complex Real
open scoped BigOperators ComplexConjugate
open AdS4CFT3.AngularCasimir (planeRotation flatLaplacian)

lemma generic_polynomial_chain {α:Type*}[Fintype α](p:MvPolynomial α ℂ)
    (f g:ℝ→α→ℂ)(t:ℝ)(h:∀i,HasDerivAt (fun r=>f r i) (g t i) t):
    HasDerivAt (fun r=>eval (f r) p) (∑i:α,eval (f t) (pderiv i p)*g t i) t:=by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C,pderiv_C,map_zero,zero_mul,sum_const_zero]
    exact hasDerivAt_const t c
  | add p q hp hq =>
    simp_rw [map_add]
    convert hp.add hq using 1
    simp [add_mul,sum_add_distrib]
  | mul_X p i hp =>
    have H:=hp.mul (h i)
    have E:(∑j:α,eval (f t) (pderiv j (p*X i))*g t j)=
        (∑j:α,eval (f t) (pderiv j p)*g t j)*f t i+eval (f t) p*g t i:=by
      simp only [pderiv_mul,pderiv_X,Pi.single_apply,map_add,map_mul,eval_X]
      have F(j:α):eval (f t) (if i=j then (1:MvPolynomial α ℂ) else 0)=if i=j then 1 else 0:=by split_ifs <;>simp
      simp_rw [F,add_mul,sum_add_distrib]
      have A:(∑j:α,eval (f t) (pderiv j p)*f t i*g t j)=(∑j:α,eval (f t) (pderiv j p)*g t j)*f t i:=by
        rw [sum_mul];apply sum_congr rfl;intro j _;ring
      have B:(∑j:α,eval (f t) p*(if i=j then 1 else 0)*g t j)=eval (f t) p*g t i:=by
        simp [mul_ite,ite_mul,eq_comm]
      rw [A,B]
    simp_rw [map_mul,eval_X]
    rw [E]
    exact H

theorem actual_rotation_generator(p:P)(x:V):
    HasDerivAt (circleEval p x (qFrame x 0)) (I*evalReal (chargeOp p) x) 0:=by
  let e:=qFrame x 0
  have d(i:Axis):HasDerivAt (fun t=>circle x e t i) (e i) 0:=by
    unfold circle
    simpa using ((Real.hasDerivAt_cos 0).mul_const (x i)).fun_add ((Real.hasDerivAt_sin 0).mul_const (e i))
  have h:=generic_polynomial_chain p (fun t=>castV (circle x e t)) (fun _=>castV e) 0
    (fun i=>(d i).ofReal_comp)
  apply h.congr_deriv
  have E:circle x e 0=x:=by funext i;simp [circle]
  rw [E]
  change (∑i:Axis,evalReal (pderiv i p) x*(e i:ℂ))=I*evalReal (chargeOp p) x
  unfold chargeOp planeRotation evalReal castV e
  simp [map_mul,map_add,map_sub,eval_C,eval_X,Fin.sum_univ_succ,qFrame]
  ring_nf
  simp [I_sq]
  ring

def rotationSign(s:Bool):ℝ:=if s then 1 else -1
def highestZ(s:Bool):P:=X 0+C ((rotationSign s:ℂ)*I)*X 1
def highest(s:Bool)(l:ℕ):P:=highestZ s^l

def polar(s:Bool)(i:Axis):ℂ:=if i=0 then 1 else if i=1 then (rotationSign s:ℂ)*I else 0
lemma highest_hom(s:Bool)(l:ℕ):(highest s l).IsHomogeneous l:=by
  have h:(highestZ s).IsHomogeneous 1:=
    (isHomogeneous_X ℂ (0:Axis)).add (isHomogeneous_C_mul_X ((rotationSign s:ℂ)*I) (1:Axis))
  simpa [highest] using h.pow l
lemma highest_nonzero(s:Bool)(l:ℕ):highest s l≠0:=by
  intro h
  have e:=congrArg (eval (fun i:Axis=>if i=0 then (1:ℂ) else 0)) h
  simpa [highest,highestZ] using e
lemma highest_linear_deriv(s:Bool)(i:Axis):pderiv i (highestZ s)=C (polar s i):=by
  fin_cases i <;> simp [highestZ,polar,pderiv_C_mul,pderiv_X,Pi.single_apply]
lemma null_polar(s:Bool):∑i:Axis,(C (polar s i):P)^2=0:=by
  cases s <;>norm_num [polar,rotationSign,Fin.sum_univ_succ,←map_pow,Complex.I_sq]
lemma highest_first(s:Bool)(i:Axis)(k:ℕ):
    pderiv i (highestZ s^(k+1))=C ((k:ℂ)+1)*(highestZ s)^k*C (polar s i):=by
  rw [pderiv_pow,highest_linear_deriv]
  simp
lemma highest_second(s:Bool)(i:Axis)(k:ℕ):
    pderiv i (pderiv i (highestZ s^(k+2)))=
      (C ((k:ℂ)+2)*C ((k:ℂ)+1)*(highestZ s)^k)*(C (polar s i))^2:=by
  rw [highest_first,pderiv_mul,pderiv_C,pderiv_C_mul,highest_first]
  push_cast
  ring
theorem highest_harmonic(s:Bool)(l:ℕ):flatLaplacian (highest s l)=0:=by
  match l with
  | 0=>simp [highest,flatLaplacian,pderiv_one]
  | 1=>simp [highest,flatLaplacian,highest_linear_deriv,pderiv_C]
  | k+2=>simp only [highest,flatLaplacian,highest_second,←mul_sum,null_polar,mul_zero]

lemma linear_rotation(s:Bool):planeRotation 0 1 (highestZ s)+planeRotation 2 3 (highestZ s)=
    C ((rotationSign s:ℂ)*I)*highestZ s:=by
  unfold planeRotation
  simp [highest_linear_deriv,polar,highestZ]
  have e:(C I:P)^2= -1:=by rw [←map_pow,Complex.I_sq];simp
  cases s <;>simp [rotationSign,mul_add] <;>ring_nf <;>rw [e] <;>ring

theorem highest_charge(s:Bool)(l:ℕ):
    chargeOp (highest s l)=C (((l:ℝ)*rotationSign s):ℂ)*highest s l:=by
  cases l with
  | zero=>simp [highest,chargeOp,planeRotation]
  | succ k=>
    have E:planeRotation 0 1 (highestZ s^(k+1))+planeRotation 2 3 (highestZ s^(k+1))=
      C ((k:ℂ)+1)*(highestZ s)^k*(planeRotation 0 1 (highestZ s)+planeRotation 2 3 (highestZ s)):=by
        unfold planeRotation
        simp only [highest_first,highest_linear_deriv]
        ring
    unfold highest chargeOp
    rw [E,linear_rotation]
    have F: (-I)*((k:ℂ)+1)*((rotationSign s:ℂ)*I)=((k:ℂ)+1)*(rotationSign s:ℂ):=by
      ring_nf
      simp [I_sq]
    rw [pow_succ]
    push_cast
    calc
      _=C ((-I)*((k:ℂ)+1)*((rotationSign s:ℂ)*I))*(highestZ s^k*highestZ s):=by
        simp only [map_mul];ring
      _=_:=by rw [F]
def highestMode(s:Bool)(l:ℕ):Harmonic l:=⟨⟨highest s l,highest_hom s l⟩,highest_harmonic s l⟩

#print axioms generic_polynomial_chain
#print axioms actual_rotation_generator
#print axioms highest_harmonic
#print axioms highest_charge
end AdS5CFT4.Moduli.GlobalKG.Angular
