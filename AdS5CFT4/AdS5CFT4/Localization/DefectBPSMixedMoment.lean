import AdS5CFT4.Localization.DefectTopWeakMeasure
/-! Exact compact moments of the actual square-root factor appearing
in the localized planar defect sinh measure. The initial moment is the
independent measured semicircle law, and all higher powers follow from
the pointwise true compact support identity (not a Beta fit). -/
noncomputable section
open Real MeasureTheory Set
namespace AdS5CFT4.Localization.DefectBPS
open DefectTopFunctional

def M(p k:ℕ):ℝ:=∫y:ℝ,y^(2*p)*(base y)^(2*k+1)
def Mform(p k:ℕ):ℝ:=π*((2*p).factorial:ℝ)*((2*k+2).factorial:ℝ)/
    (4^(p+k+1)*(p.factorial:ℝ)*(k+1).factorial*(p+k+1).factorial)

lemma M_int(p k:ℕ):Integrable (fun y:ℝ=>y^(2*p)*(base y)^(2*k+1)):=by
  have H:=base_integrable (f:=fun y=>y^(2*p)*(base y)^(2*k)) (by unfold base;fun_prop)
  simpa only [pow_succ,mul_assoc] using H

lemma base_square_mul(y:ℝ):base y*base y^2=base y*(1-y^2):=by
  by_cases S:0≤1-y^2
  · unfold base;rw [sq_sqrt S]
  · unfold base;rw [sqrt_eq_zero_of_nonpos (le_of_not_ge S)];ring

theorem M_step(p k:ℕ):M p (k+1)=M p k-M (p+1) k:=by
  unfold M
  rw [←integral_sub (M_int p k) (M_int (p+1) k)]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by
    dsimp only []
    rw [show 2*(k+1)+1=(2*k)+1+2 by omega,pow_add,pow_succ (base y) (2*k)]
    rw [mul_assoc (base y^(2*k)) (base y) _,base_square_mul]
    rw [show 2*(p+1)=2*p+2 by omega,pow_add]
    ring)

theorem M_base(p:ℕ):M p 0=Mform p 0:=by
  have H:=base_semicircle (fun x=>x^(2*p))
  change (∫ y:ℝ,(2*y)^(2*p)*base y)=_ at H
  simp_rw [mul_pow,mul_assoc,integral_const_mul,semicircle_even_moment] at H
  have E:(2:ℝ)^(2*p)*M p 0=π/2*((2*p).factorial:ℝ)/(p.factorial*(p+1).factorial:ℝ):=by
    unfold M
    simpa [mul_div_assoc] using H
  unfold Mform
  simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.factorial_one,Nat.cast_one,mul_one]
  norm_num
  apply mul_left_cancel₀ (show (2:ℝ)^(2*p)≠0 by positivity)
  rw [E,pow_mul,show (2:ℝ)^2=4 by norm_num,pow_succ (4:ℝ) p]
  field_simp
  <;>ring

lemma Mform_next_p(p k:ℕ):
    Mform (p+1) k=(2*(p:ℝ)+1)/(2*((p:ℝ)+k+2))*Mform p k:=by
  unfold Mform
  rw [show 2*(p+1)=2*p+1+1 by omega,Nat.factorial_succ (2*p+1),Nat.factorial_succ (2*p),
    Nat.factorial_succ p,show p+1+k+1=(p+k+1)+1 by omega,
    Nat.factorial_succ (p+k+1),pow_succ (4:ℝ) (p+k+1)]
  push_cast
  field_simp (disch:=positivity)
  <;>ring

lemma Mform_next_k(p k:ℕ):
    Mform p (k+1)=(2*(k:ℝ)+3)/(2*((p:ℝ)+k+2))*Mform p k:=by
  unfold Mform
  rw [show 2*(k+1)+2=(2*k+2)+1+1 by omega,Nat.factorial_succ (2*k+2+1),Nat.factorial_succ (2*k+2),
    Nat.factorial_succ (k+1),show p+(k+1)+1=(p+k+1)+1 by omega,
    Nat.factorial_succ (p+k+1),pow_succ (4:ℝ) (p+k+1)]
  push_cast
  field_simp (disch:=positivity)
  <;>ring

theorem M_exact(p k:ℕ):M p k=Mform p k:=by
  induction k generalizing p with
  | zero=>exact M_base p
  | succ k IH=>
    rw [M_step,IH,IH,Mform_next_p,Mform_next_k]
    field_simp (disch:=positivity)
    <;>ring

#print axioms M_exact
end AdS5CFT4.Localization.DefectBPS
