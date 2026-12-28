import AdS5CFT4.Moduli.D3CoulombDilatonJet
/-! True Lorentz conformal metric e^{2u}η, with scalar field u
having actual independent coordinate derivatives. The Levi-Civita
connection and its derivative are computed from the literal metric,
so the compensator curvature is not an assigned anomaly polynomial. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDilaton
open Real Matrix Finset
open scoped BigOperators
def δ(i j:Ix):ℝ:=if i=j then 1 else 0
def flat(i j:Ix):ℝ:=δ i j*sign i
lemma sign_sq(i:Ix):sign i^2=1:=by unfold sign;split_ifs <;>norm_num
lemma flat_raised(i j:Ix):sign i*flat i j=δ i j:=by
  unfold flat δ
  by_cases h:i=j
  · simp [h,←pow_two,sign_sq]
  · simp [h]
lemma flat_eq(i j:Ix):flat i j=η i j:=by
  unfold flat δ η;by_cases h:i=j <;>simp [Matrix.diagonal_apply,h]

def confMetric(u:Scalar4)(x:Vec)(i j:Ix):ℝ:=exp (2*u.field x)*flat i j
def confInverse(u:Scalar4)(x:Vec)(i j:Ix):ℝ:=exp (-2*u.field x)*flat i j
def cPartial(i:Ix)(f:Vec→ℝ)(x:Vec):ℝ:=deriv (fun t=>f (Function.update x i t)) (x i)

theorem real_inverse(u:Scalar4)(x:Vec)(i j:Ix):
    (∑k:Ix,confMetric u x i k*confInverse u x k j)=δ i j:=by
  rw [sum_eq_single i]
  · unfold confMetric confInverse flat δ
    simp only [ite_true,one_mul]
    by_cases h:i=j
    · subst j
      simp only [ite_true,one_mul]
      have e:exp (2*u.field x)*exp (-2*u.field x)=1:=by rw [←exp_add,show 2*u.field x+(-2)*u.field x=0 by ring,exp_zero]
      calc _=(exp (2*u.field x)*exp (-2*u.field x))*sign i^2:=by ring
           _=1:=by rw [e,sign_sq,one_mul]
    · simp [h]
  · intro k _ hn
    simp [confMetric,flat,δ,Ne.symm hn]
  · simp

theorem metric_partial(u:Scalar4)(x:Vec)(p i j:Ix):
    cPartial p (fun y=>confMetric u y i j) x=2*u.d x p*exp (2*u.field x)*flat i j:=by
  unfold cPartial confMetric
  have h:=(((u.first x p).const_mul 2).exp).mul_const (flat i j)
  simpa [Function.update_eq_self,mul_comm,mul_left_comm,mul_assoc] using h.deriv

def conn(u:Scalar4)(x:Vec)(k i j:Ix):ℝ:=
    ∑p:Ix,confInverse u x k p/2*(
      cPartial i (fun y=>confMetric u y p j) x+
      cPartial j (fun y=>confMetric u y p i) x-
      cPartial p (fun y=>confMetric u y i j) x)
def algebraΓ(v:Vec)(k i j:Ix):ℝ:=δ k i*v j+δ k j*v i-flat i j*sign k*v k
def algebraD(H:Mat)(a k i j:Ix):ℝ:=δ k i*H a j+δ k j*H a i-flat i j*sign k*H a k

theorem actual_connection(u:Scalar4)(x:Vec)(k i j:Ix):
    conn u x k i j=algebraΓ (u.d x) k i j:=by
  unfold conn
  simp_rw [metric_partial]
  rw [sum_eq_single k]
  · have e:exp (-2*u.field x)*exp (2*u.field x)=1:=by rw [←exp_add,show -2*u.field x+2*u.field x=0 by ring,exp_zero]
    unfold confInverse
    have h:flat k k=sign k:=by simp [flat,δ]
    rw [h]
    calc
      _=(exp (-2*u.field x)*exp (2*u.field x))*(
        sign k*flat k j*u.d x i+sign k*flat k i*u.d x j-sign k*flat i j*u.d x k):=by ring
      _=_:=by rw [e,one_mul,flat_raised,flat_raised];unfold algebraΓ;ring

  · intro p _ hp
    simp [confInverse,flat,δ,Ne.symm hp]
  · simp

theorem actual_connection_derivative(u:Scalar4)(x:Vec)(a k i j:Ix):
    cPartial a (fun y=>conn u y k i j) x=algebraD (u.h x) a k i j:=by
  unfold cPartial
  have e:(fun t=>conn u (Function.update x a t) k i j)=
    fun t=>algebraΓ (u.d (Function.update x a t)) k i j:=by
    funext t;exact actual_connection u _ _ _ _
  rw [e]
  unfold algebraΓ algebraD
  have h:=((u.second x a j).const_mul (δ k i)).fun_add ((u.second x a i).const_mul (δ k j))
  have h' := h.fun_sub ((u.second x a k).const_mul (flat i j*sign k))
  exact h'.deriv

#print axioms real_inverse
#print axioms metric_partial
#print axioms actual_connection
#print axioms actual_connection_derivative
end AdS5CFT4.Moduli.CoulombDilaton
