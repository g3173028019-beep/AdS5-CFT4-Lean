import AdS5CFT4.Protected.FourSchwingerTransform

/-! # Positive Schwinger-parameter representation of the Euclidean AdS₅ D-function
Both the literal four-dimensional boundary Gaussian and the positive radial
integral are evaluated. The separated dependence survives only in the six
pair distances in the quadratic form. No inverse Mellin contour is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four
open Real MeasureTheory Set
open scoped Topology

def T (t:Params) := t.1.1+t.1.2+t.2.1+t.2.2
def bary (t:Params) (a b c e:E4) :=
  (t.1.1/T t) • a + (t.1.2/T t) • b + (t.2.1/T t) • c + (t.2.2/T t) • e
def pairsQ (t:Params) (a b c e:E4) :=
  t.1.1*t.1.2*dist a b^2+t.1.1*t.2.1*dist a c^2+t.1.1*t.2.2*dist a e^2+
  t.1.2*t.2.1*dist b c^2+t.1.2*t.2.2*dist b e^2+t.2.1*t.2.2*dist c e^2
def lengths (d : ℝ) (t:Params) :=
  t.1.1^(d-1)*t.1.2^(d-1)*t.2.1^(d-1)*t.2.2^(d-1)
theorem T_pos {t:Params} (ha : active t) : 0<T t := by obtain ⟨_,_,_,_⟩ := ha;unfold T;positivity

theorem variance (t:Params) (ht : active t) (u a b c e : E4) :
    t.1.1*dist u a^2+t.1.2*dist u b^2+t.2.1*dist u c^2+t.2.2*dist u e^2 =
    T t*dist u (bary t a b c e)^2+pairsQ t a b c e/T t := by
  have h := (T_pos ht).ne'
  unfold bary pairsQ
  simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul, Finset.mul_sum,←Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl;intro i _
  field_simp [h];unfold T;ring

def radialS (d T z : ℝ) := z^(4*d-5)*exp (-T*z^2)
def flatS (T : ℝ) (m u:E4) := exp (-T*‖u-m‖^2)
def constantS (d : ℝ) (t:Params) (a b c e:E4) :=
  lengths d t*exp (-(pairsQ t a b c e/T t))

theorem split_joint (d : ℝ) {t:Params} (ha : active t) (a b c e:E4) (P : Point 4) :
    joint d a b c e P t = constantS d t a b c e*(radialS d (T t) P.1*flatS (T t) (bary t a b c e) P.2) := by
  have m := variance t ha P.2 a b c e
  rw [dist_eq_norm P.2 (bary t a b c e)] at m
  have ex : -(den P a*t.1.1) + -(den P b*t.1.2) + -(den P c*t.2.1) + -(den P e*t.2.2) =
     -(pairsQ t a b c e/T t)+ -(T t)*P.1^2 + -(T t)*‖P.2-bary t a b c e‖^2 := by
    unfold den
    change _ = _ + -(t.1.1+t.1.2+t.2.1+t.2.2)*P.1^2 + _
    linarith only [m]
  have ee := congrArg Real.exp ex
  simp only [exp_add] at ee
  unfold joint pairAux aux constantS lengths radialS flatS
  linear_combination P.1^(4*d-5)*t.1.1^(d-1)*t.1.2^(d-1)*t.2.1^(d-1)*t.2.2^(d-1)*ee

theorem flatS_int {s:ℝ} (hs : 0<s) (c:E4) : (∫ u,flatS s c u) = (π/s)^2 := by
  have A : (∫ u:E4, flatS s c u)=∫ u:E4,exp (-s*‖u‖^2) := by
    have e (u:E4) : flatS s c u=exp (-s*‖c-u‖^2) := by rw [flatS,norm_sub_rev]
    simp_rw [e]
    exact integral_sub_left_eq_self (fun u:E4=>exp (-s*‖u‖^2)) volume c
  rw [A,GaussianFourier.integral_rexp_neg_mul_sq_norm hs]
  norm_num [E4,E]

theorem radialS_int {d s:ℝ} (hd : 1<d) (hs : 0<s) :
    (∫ z,radialS d s z ∂rayMeasure)=s^(-(2*d-2))/2*Gamma (2*d-2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=4*d-5) (b:=s) (by norm_num) (by linarith) hs
  rw [show -(4*d-5+1)/2=-(2*d-2) by ring,show (4*d-5+1)/2=2*d-2 by ring] at h
  simp only [rpow_two] at h
  exact h.trans (by ring)

def schwinger (d : ℝ) (a b c e:E4) (t:Params) :=
  lengths d t*(T t)^(-2*d)*exp (-(pairsQ t a b c e/T t))

theorem fixed_parameters {d:ℝ} (hd : 1<d) {t:Params} (h : active t) (a b c e:E4) :
    (∫ P,joint d a b c e P t ∂(halfSpace 4)) =
    π^2/2*Gamma (2*d-2)*schwinger d a b c e t := by
  simp_rw [split_joint d h];rw [integral_const_mul,
    integral_prod_mul (radialS d (T t)) (flatS (T t) (bary t a b c e)),radialS_int hd (T_pos h),flatS_int (T_pos h)]
  have ht := T_pos h
  have m : (T t)^(-(2*d-2))*(T t)^(-(2:ℝ))=(T t)^(-2*d) := by rw [←rpow_add ht];congr 1;ring
  rw [schwinger,constantS,←m,rpow_neg ht.le (2:ℝ),rpow_two]
  ring

theorem true_four_parameter {d:ℝ} (hd : 1<d) {a b c e:E4} (h : separated a b c e) :
    D d a b c e=π^2*Gamma (2*d-2)/(2*Gamma d^4)*(∫ t,schwinger d a b c e t ∂rays) := by
  have g := (Gamma_pos_of_pos (show 0<d by linarith)).ne'
  have H := swap_to_parameters hd h
  have HH : (fun t=>∫ P,joint d a b c e P t ∂(halfSpace 4)) =ᵐ[rays]
        (fun t=>π^2/2*Gamma (2*d-2)*schwinger d a b c e t) :=
    rays_active.mono (fun t ht=>fixed_parameters hd ht a b c e)
  rw [integral_congr_ae HH,integral_const_mul] at H
  have alg (B A G I D0:ℝ) (hG:G≠0) (hE : G^4*D0=B/2*A*I) : D0=B*A/(2*G^4)*I := by
    field_simp [hG];linear_combination 2*hE
  exact alg _ _ _ _ _ g H

theorem schwinger_integrable {d:ℝ} (hd : 1<d) {a b c e:E4} (h : separated a b c e) :
    Integrable (schwinger d a b c e) rays := by
  apply Integrable.of_integral_ne_zero
  intro h0
  have m:=true_four_parameter hd h
  rw [h0,mul_zero] at m
  exact (four_pos hd h).ne' m

end AdS5CFT4.Protected.Witten.Contact.Four
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.true_four_parameter
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.schwinger_integrable
