import AdS5CFT4.Perturbative.CuspSunsetIntegral

/-! The same original sunset has its genuine three positive
Schwinger parameters a,b,c. Independently integrate its
coupled two-complex-momentum Gaussian by actual completion of
squares and measured planar Gaussian integrals. Fubini is
justified by the already independently convergent original
massive graph, rather than asserting a formal Gaussian
change of integration order. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspSunset
open Real Set MeasureTheory
open AdS5CFT4.Protected.Witten.Contact

def rayExp(A s:ℝ):ℝ:=exp (-(A*s))

theorem rayExp_actual {A:ℝ}(P:0< A):(∫s in Ioi (0:ℝ),rayExp A s)=1/A:=by
  have H:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=1) (r:=A) zero_lt_one P
  norm_num [Real.Gamma_nat_eq_factorial] at H
  simpa [rayExp,one_div] using H

theorem planar_gaussian {A:ℝ}(P:0< A):
    (∫z:ℂ,exp (-(A*‖z‖^2)))=π/A:=by
  change (∫z:ℂ,rayExp A (‖z‖^2))=_
  rw [squared_radial (rayExp A),rayExp_actual P]
  ring

def gaussian(a b c:ℝ)(p q:ℂ):ℝ:=
  exp (-(a*‖p‖^2+b*‖q‖^2+c*‖p+q‖^2))

theorem coupled_square {a b c:ℝ}(B:0< b)(C:0< c)(p q:ℂ):
    a*‖p‖^2+b*‖q‖^2+c*‖p+q‖^2=
      (b+c)*‖q+((c/(b+c):ℝ):ℂ)*p‖^2+(a+b*c/(b+c))*‖p‖^2:=by
  have H:0< b+c:=by positivity
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  field_simp [H.ne'];ring

theorem gaussian_q {a b c:ℝ}(A:0< a)(B:0< b)(C:0< c)(p:ℂ):
    (∫q:ℂ,gaussian a b c p q)=π/(b+c)*exp (-( (a+b*c/(b+c))*‖p‖^2)):=by
  let d:ℂ:=((c/(b+c):ℝ):ℂ)*p
  have H:gaussian a b c p=fun q=>exp (-( (a+b*c/(b+c))*‖p‖^2))*exp (-( (b+c)*‖q+d‖^2)):=by
    funext q;unfold gaussian
    rw [coupled_square B C,←exp_add]
    dsimp [d]
    congr 1;ring
  have J:(∫q:ℂ,exp (-((b+c)*‖q+d‖^2)))=∫q:ℂ,exp (-((b+c)*‖q‖^2)):=
    integral_add_right_eq_self (fun q:ℂ=>exp (-((b+c)*‖q‖^2))) d
  rw [H,integral_const_mul,J,planar_gaussian (by positivity)]
  ring

theorem gaussian_pq {a b c:ℝ}(A:0< a)(B:0< b)(C:0< c):
    (∫p:ℂ,∫q:ℂ,gaussian a b c p q)=π^2/(a*b+a*c+b*c):=by
  simp_rw [gaussian_q A B C]
  rw [integral_const_mul,planar_gaussian (by positivity)]
  have D:0< a+b*c/(b+c):=by positivity
  have E:0< a*b+a*c+b*c:=by positivity
  field_simp [show b+c≠0 by positivity,D.ne',E.ne']
  <;>ring

theorem gaussian_integrable {a b c:ℝ}(A:0< a)(B:0< b)(C:0< c):
    Integrable (Function.uncurry (gaussian a b c)) planePair:=by
  apply positive_fubini (gaussian a b c)
  · unfold Function.uncurry gaussian;fun_prop
  · exact ae_of_all _ (fun p=>ae_of_all _ (fun q=>by unfold gaussian;positivity))
  · exact ae_of_all _ (fun p=>by rw [gaussian_q A B C];positivity)
  · rw [gaussian_pq A B C];positivity

abbrev Params:=ℝ × (ℝ × ℝ)
abbrev paramMeasure:Measure Params:=rayMeasure.prod (rayMeasure.prod rayMeasure)

def schwinger(m:ℝ)(pq:ℂ × ℂ)(abc:Params):ℝ:=
  exp (-(m*(2*abc.1+abc.2.1+abc.2.2)))*gaussian abc.1 abc.2.1 abc.2.2 pq.1 pq.2

theorem schwinger_factors(m:ℝ)(pq:ℂ × ℂ)(abc:Params):
    schwinger m pq abc=rayExp (‖pq.1‖^2+2*m) abc.1*
      (rayExp (‖pq.2‖^2+m) abc.2.1*rayExp (‖pq.1+pq.2‖^2+m) abc.2.2):=by
  unfold schwinger gaussian rayExp
  rw [←exp_add,←exp_add,←exp_add]
  congr 1;ring

theorem at_momentum {m:ℝ}(M:0< m)(pq:ℂ × ℂ):
    (∫abc:Params,schwinger m pq abc ∂paramMeasure)=raw m pq.1 pq.2:=by
  simp_rw [schwinger_factors]
  rw [integral_prod_mul (rayExp (‖pq.1‖^2+2*m)) (fun bc:ℝ × ℝ=>rayExp (‖pq.2‖^2+m) bc.1*rayExp (‖pq.1+pq.2‖^2+m) bc.2),
    integral_prod_mul (rayExp (‖pq.2‖^2+m)) (rayExp (‖pq.1+pq.2‖^2+m))]
  change (∫a in Ioi (0:ℝ),rayExp (‖pq.1‖^2+2*m) a)*
    ((∫b in Ioi (0:ℝ),rayExp (‖pq.2‖^2+m) b)*(∫c in Ioi (0:ℝ),rayExp (‖pq.1+pq.2‖^2+m) c))=_
  rw [rayExp_actual (by positivity),rayExp_actual (by positivity),rayExp_actual (by positivity)]
  unfold raw
  simp only [one_div,mul_inv_rev]
  ring

theorem at_parameters {m a b c:ℝ}(M:0< m)(A:0< a)(B:0< b)(C:0< c):
    (∫pq:ℂ × ℂ,schwinger m pq (a,b,c) ∂planePair)=
      π^2*exp (-(m*(2*a+b+c)))/(a*b+a*c+b*c):=by
  change (∫pq:ℂ × ℂ,exp (-(m*(2*a+b+c)))*gaussian a b c pq.1 pq.2 ∂planePair)=_
  rw [integral_const_mul]
  change exp (-(m*(2*a+b+c)))*(∫pq:ℂ × ℂ,Function.uncurry (gaussian a b c) pq ∂planePair)=_
  rw [integral_prod _ (gaussian_integrable A B C)]
  change exp (-(m*(2*a+b+c)))*(∫p:ℂ,∫q:ℂ,gaussian a b c p q)=_
  rw [gaussian_pq A B C]
  ring

theorem schwinger_joint_integrable {m:ℝ}(M:0< m):
    Integrable (Function.uncurry (schwinger m)) (planePair.prod paramMeasure):=by
  apply positive_fubini (schwinger m)
  · unfold Function.uncurry schwinger gaussian;fun_prop
  · exact ae_of_all _ (fun pq=>ae_of_all _ (fun abc=>by unfold schwinger gaussian;positivity))
  · exact ae_of_all _ (fun pq=>by rw [at_momentum M];unfold raw;positivity)
  · simp_rw [at_momentum M]
    rw [actual_original M]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos pi_pos) (by norm_num)) catalan_positive) M

theorem positive_param_measure:
    ∀ᵐ abc:Params ∂paramMeasure,0< abc.1 ∧ 0< abc.2.1 ∧ 0< abc.2.2:=by
  have E:MeasurableSet {x:Params | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2}:=by
    change MeasurableSet ({x:Params | 0 < x.1} ∩
      ({x:Params | 0 < x.2.1} ∩ {x:Params | 0 < x.2.2}))
    exact (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).measurableSet.inter
        (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).measurableSet)
  rw [Measure.ae_prod_iff_ae_ae E]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a A
  have E2:MeasurableSet {x:ℝ × ℝ | 0 < a ∧ 0 < x.1 ∧ 0 < x.2}:=by
    change MeasurableSet ({x:ℝ × ℝ | 0 < a} ∩
      ({x:ℝ × ℝ | 0 < x.1} ∩ {x:ℝ × ℝ | 0 < x.2}))
    exact (isOpen_lt continuous_const continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const continuous_fst).measurableSet.inter
        (isOpen_lt continuous_const continuous_snd).measurableSet)
  rw [Measure.ae_prod_iff_ae_ae E2]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with b B
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with c C
  exact ⟨A,B,C⟩

theorem actual_three_schwinger {m:ℝ}(M:0< m):
    (∫abc:Params,exp (-(m*(2*abc.1+abc.2.1+abc.2.2)))/(abc.1*abc.2.1+
      abc.1*abc.2.2+abc.2.1*abc.2.2) ∂paramMeasure)=2*catalan/m:=by
  have H:=integral_integral_swap (schwinger_joint_integrable M)
  simp_rw [at_momentum M] at H
  rw [actual_original M] at H
  have E:(fun abc:Params=>∫pq:ℂ × ℂ,schwinger m pq abc ∂planePair)=ᵐ[paramMeasure]
      fun abc=>π^2*(exp (-(m*(2*abc.1+abc.2.1+abc.2.2)))/(abc.1*abc.2.1+
      abc.1*abc.2.2+abc.2.1*abc.2.2)):=by
    filter_upwards [positive_param_measure] with abc P
    rcases abc with ⟨a,b,c⟩
    rw [at_parameters M P.1 P.2.1 P.2.2]
    ring
  rw [integral_congr_ae E,integral_const_mul] at H
  apply mul_left_cancel₀ (pow_ne_zero 2 pi_ne_zero)
  rw [←H]
  ring

#print axioms gaussian_pq
#print axioms schwinger_joint_integrable
#print axioms actual_three_schwinger
end AdS5CFT4.Perturbative.CuspSunset
