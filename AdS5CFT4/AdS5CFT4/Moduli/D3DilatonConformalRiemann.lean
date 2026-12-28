import AdS5CFT4.Moduli.D3DilatonConformalRicci
/-! Real full conformal Riemann tensor in the Lorentz chart.
The complete quadratic Christoffel contraction is derived before
the antisymmetric difference. The reduced Riemann tensor is
exactly the flat metric/Schouten wedge, so the Weyl remainder is
zero for the literal conformal metric and every actual scalar jet. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDilaton
open Finset Real
open scoped BigOperators

theorem flat_sym(i j:Ix):flat i j=flat j i:=by
  by_cases h:i=j
  · subst j;rfl
  · simp [flat,δ,h,Ne.symm h]

lemma combine_deltaR(i:Ix)(f:Ix→ℝ):(∑p:Ix,δ p i*f p)=f i:=by simp [δ,ite_mul]
lemma combine_deltaL(i:Ix)(f:Ix→ℝ):(∑p:Ix,δ i p*f p)=f i:=by simp [δ,ite_mul]
lemma combine_flat_delta(i j:Ix):(∑p:Ix,flat i p*δ p j)=flat i j:=by simp [δ,mul_ite]
lemma combine_flat_signed(i:Ix)(f:Ix→ℝ):(∑p:Ix,flat i p*(sign p*f p))=f i:=by
  rw [sum_eq_single i]
  · simp [flat,δ,←mul_assoc,←pow_two,sign_sq]
  · intro p _ hp;simp [flat,δ,Ne.symm hp]
  · simp

theorem complete_gamma_product(v:Vec)(k a b i:Ix):
    (∑p:Ix,algebraΓ v k a p*algebraΓ v p b i)=
      δ k a*(2*v b*v i-flat b i*minkNorm v)+δ k b*v a*v i+δ k i*v a*v b-
      sign k*v k*(flat a b*v i+flat a i*v b):=by
  calc
    _=∑p:Ix,(
        (δ k a*v i)*(δ p b*v p)+(δ k a*v b)*(δ p i*v p)-
        (δ k a*flat b i)*(sign p*(v p)^2)+
        (v a*v i)*(δ k p*δ p b)+(v a*v b)*(δ k p*δ p i)-
        (v a*flat b i)*(δ k p*(sign p*v p))-
        (sign k*v k*v i)*(flat a p*δ p b)-
        (sign k*v k*v b)*(flat a p*δ p i)+
        (sign k*v k*flat b i)*(flat a p*(sign p*v p))):=by
      apply sum_congr rfl;intro p _
      unfold algebraΓ
      ring
    _=_:=by
      simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,combine_deltaR,combine_deltaL,
        combine_flat_delta,combine_flat_signed]
      unfold minkNorm
      ring

def reducedSchouten(v:Vec)(H:Mat)(i j:Ix):ℝ:=
    -H i j+v i*v j-flat i j*minkNorm v/2
def SchoutenWedge(v:Vec)(H:Mat)(k i a b:Ix):ℝ:=
  flat k a*reducedSchouten v H i b-flat k b*reducedSchouten v H i a-
    flat i a*reducedSchouten v H k b+flat i b*reducedSchouten v H k a

def actualRiemannUp(u:Scalar4)(x:Vec)(k i a b:Ix):ℝ:=
    cPartial a (fun y=>conn u y k b i) x-cPartial b (fun y=>conn u y k a i) x+
      ∑p:Ix,(conn u x k a p*conn u x p b i-conn u x k b p*conn u x p a i)
def actualRiemannDown(u:Scalar4)(x:Vec)(k i a b:Ix):ℝ:=
    exp (2*u.field x)*sign k*actualRiemannUp u x k i a b

theorem sign_delta(i j:Ix):sign i*δ i j=flat i j:=by unfold flat;ring

theorem algebra_Riemann_decomp(v:Vec)(H:Mat)(hs:∀i j,H i j=H j i)(k i a b:Ix):
    sign k*(algebraD H a k b i-algebraD H b k a i+
      (∑p:Ix,algebraΓ v k a p*algebraΓ v p b i)-
      (∑p:Ix,algebraΓ v k b p*algebraΓ v p a i))=SchoutenWedge v H k i a b:=by
  rw [complete_gamma_product,complete_gamma_product]
  unfold algebraD
  rw [hs a b,flat_sym b i,flat_sym a i,flat_sym b a,hs a i,hs b i,hs a k,hs b k]
  calc
    _= (sign k*δ k b)*(H i a-v a*v i+flat i a*minkNorm v)
        -(sign k*δ k a)*(H i b-v b*v i+flat i b*minkNorm v)
        +(sign k)^2*(-flat i b*H k a+flat i a*H k b+
          v k*(flat i b*v a-flat i a*v b)):=by ring
    _=_:=by
      rw [sign_delta,sign_delta,sign_sq]
      unfold SchoutenWedge reducedSchouten
      ring

theorem actual_conformal_Riemann(u:Scalar4)(x:Vec)(k i a b:Ix):
    actualRiemannDown u x k i a b=exp (2*u.field x)*SchoutenWedge (u.d x) (u.h x) k i a b:=by
  unfold actualRiemannDown actualRiemannUp
  simp_rw [actual_connection_derivative,actual_connection,sum_sub_distrib]
  rw [mul_assoc]
  congr 1
  rw [show algebraD (u.h x) a k b i-algebraD (u.h x) b k a i+
        ((∑p:Ix,algebraΓ (u.d x) k a p*algebraΓ (u.d x) p b i)-
         (∑p:Ix,algebraΓ (u.d x) k b p*algebraΓ (u.d x) p a i))=
        algebraD (u.h x) a k b i-algebraD (u.h x) b k a i+
        (∑p:Ix,algebraΓ (u.d x) k a p*algebraΓ (u.d x) p b i)-
        (∑p:Ix,algebraΓ (u.d x) k b p*algebraΓ (u.d x) p a i) by ring]
  exact algebra_Riemann_decomp _ _ (u.sym x) k i a b

/-- Same Schouten tensor independently fixed by the actual Ricci
and scalar; the reduced form uses the flat metric components. -/
theorem actual_Schouten(u:Scalar4)(x:Vec)(i j:Ix):
    reducedSchouten (u.d x) (u.h x) i j=
      actualRicci u x i j/2-confMetric u x i j*actualR u x/12:=by
  rw [true_conformal_Ricci,true_scalar_curvature]
  unfold reducedSchouten confMetric
  have e:exp (2*u.field x)*exp (-2*u.field x)=1:=by rw [←exp_add,show 2*u.field x+ -2*u.field x=0 by ring,exp_zero]
  calc
    _= -u.h x i j+u.d x i*u.d x j-flat i j*minkNorm (u.d x)/2:=rfl
    _= (-2*u.h x i j-flat i j*box (u.h x)+2*(u.d x i*u.d x j-flat i j*minkNorm (u.d x)))/2+
      (exp (2*u.field x)*exp (-2*u.field x))*flat i j*(box (u.h x)+minkNorm (u.d x))/2:=by rw [e];ring
    _=_:=by ring

def actualWeyl(u:Scalar4)(x:Vec)(k i a b:Ix):ℝ:=
    actualRiemannDown u x k i a b-
    (confMetric u x k a*(actualRicci u x i b/2-confMetric u x i b*actualR u x/12)-
      confMetric u x k b*(actualRicci u x i a/2-confMetric u x i a*actualR u x/12)-
      confMetric u x i a*(actualRicci u x k b/2-confMetric u x k b*actualR u x/12)+
      confMetric u x i b*(actualRicci u x k a/2-confMetric u x k a*actualR u x/12))
theorem literal_Weyl_zero(u:Scalar4)(x:Vec)(k i a b:Ix):actualWeyl u x k i a b=0:=by
  unfold actualWeyl
  rw [actual_conformal_Riemann,←actual_Schouten,←actual_Schouten,←actual_Schouten,←actual_Schouten]
  unfold SchoutenWedge confMetric
  ring

#print axioms actual_conformal_Riemann
#print axioms actual_Schouten
#print axioms literal_Weyl_zero
end AdS5CFT4.Moduli.CoulombDilaton
