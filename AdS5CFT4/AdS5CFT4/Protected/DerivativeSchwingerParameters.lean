import AdS5CFT4.Protected.DerivativeContactBulk

/-! # The radial z² insertion translates to the Schwinger first moment
For separated positions the true bulk correction has no additional singular
integral: the parameter factor is (2Δ−2)p_be t_b t_e/(Δ² T). -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Derivative
open Real MeasureTheory Set Filter

lemma radial_moment {d s:ℝ} (hd:1<d) (hs:0<s) :
    (∫ z,z^2*radialS d s z ∂rayMeasure)=((2*d-2)/s)*(∫ z,radialS d s z ∂rayMeasure) := by
  have eq : (fun z=>z^2*radialS d s z)=ᵐ[rayMeasure] radialS (d+1/2) s :=
    (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).mono (fun z hz=>by
      change 0<z at hz;dsimp only;unfold radialS;rw [←mul_assoc,←rpow_two,←rpow_add hz];congr 2;ring)
  rw [integral_congr_ae eq,radialS_int (by linarith) hs,radialS_int hd hs,
    show 2*(d+1/2)-2=(2*d-2)+1 by ring,Gamma_add_one (by linarith),
    show -((2*d-2)+1)= -(2*d-2)-1 by ring,rpow_sub_one hs.ne'];ring

def mark (b e:E4) (t:Params) := dist b e^2*t.1.2*t.2.2/T t

theorem insert_parameters {d:ℝ} (hd:1<d) {t:Params} (ht:active t) (a b c e:E4) :
    (∫ P,insertion d a b c e P t ∂halfSpace 4)=
    (π^2/2*Gamma (2*d-2)*((2*d-2)/d^2))*(mark b e t*schwinger d a b c e t) := by
  have eq (P:Point 4) : insertion d a b c e P t=
    (dist b e^2/d^2*t.1.2*t.2.2*constantS d t a b c e)*((P.1^2*radialS d (T t) P.1)*flatS (T t) (bary t a b c e) P.2) := by
    rw [insertion,split_joint d ht];ring
  simp_rw [eq];rw [integral_const_mul,integral_prod_mul (fun z=>z^2*radialS d (T t) z) (flatS _ _),radial_moment hd (T_pos ht)]
  have hh:=fixed_parameters hd ht a b c e
  simp_rw [split_joint d ht] at hh
  rw [integral_const_mul,integral_prod_mul (radialS _ _) (flatS _ _)] at hh
  unfold mark;linear_combination (dist b e^2/d^2*t.1.2*t.2.2*((2*d-2)/T t))*hh

def parameterWeight (d:ℝ) (a b c e:E4) (t:Params) := mark b e t*schwinger d a b c e t

theorem corr_schwinger {d:ℝ} (hd:1<d) {a b c e:E4} (h:separated a b c e) :
    (∫ P,corr d a b c e P ∂halfSpace 4)=
    π^2*Gamma (2*d-2)/(2*Gamma d^4)*((2*d-2)/d^2)*(∫ t,parameterWeight d a b c e t ∂rays) := by
  have d0:0<d:=by linarith
  have g:= (Gamma_pos_of_pos d0).ne'
  have eq := integral_integral_swap (abs_insertion hd h)
  rw [integral_congr_ae (positive_height.mono (fun _ hz=>insert_legs d0 a b c e hz)),
    integral_congr_ae (rays_active.mono (fun _ ht=>insert_parameters hd ht a b c e)),
    integral_const_mul,integral_const_mul] at eq
  unfold parameterWeight;field_simp [g,d0.ne'] at eq ⊢;linear_combination eq

theorem parameterWeight_integrable {d:ℝ} (hd:1<d) {a b c e:E4} (h:separated a b c e) :
    Integrable (parameterWeight d a b c e) rays := by
  have A : Integrable (fun t => ∫ P,insertion d a b c e P t ∂halfSpace 4) rays :=
    (abs_insertion hd h).integral_prod_right
  let K:=π^2/2*Gamma (2*d-2)*((2*d-2)/d^2)
  have hK:0<K:=by
    have B:0<2*d-2:=by linarith
    have d0:0<d:=by linarith
    exact mul_pos (mul_pos (by positivity) (Gamma_pos_of_pos B)) (div_pos B (sq_pos_of_pos d0))
  have B : Integrable (fun t=>K*parameterWeight d a b c e t) rays :=
    A.congr (rays_active.mono fun _ ht=>insert_parameters hd ht a b c e)
  exact (B.const_mul K⁻¹).congr (Eventually.of_forall (fun t=>by change K⁻¹*(K*_) = _;rw [←mul_assoc,inv_mul_cancel₀ hK.ne',one_mul]))

end AdS5CFT4.Protected.Witten.Contact.Four.Derivative
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.Derivative.corr_schwinger
