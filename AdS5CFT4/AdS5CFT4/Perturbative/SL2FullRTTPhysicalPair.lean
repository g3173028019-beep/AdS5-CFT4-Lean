import AdS5CFT4.Perturbative.SL2FullRTTTwoNonzero
import AdS5CFT4.Perturbative.SL2GeneralBetheGrid

/-! The selected two-impurity state from actual physical real SL2 Bethe
roots satisfies the monodromy eigenvector relation, with nonzero
verified by a genuine polynomial coefficient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.FullRTT
open Matrix Complex
open AdS5CFT4.Perturbative.SL2.General
open AdS5CFT4.Perturbative.XXX.Counting

theorem actual_real_shift_ne (x:ℝ)(a:ℝ)(ha:a≠0): (x:ℂ)+I*(a:ℂ)≠0:=by
  intro H
  have E:=congrArg Complex.im H
  simpa [ha] using E

theorem actual_real_vacA_ne (L:ℕ)(x:ℝ):vacA L x≠0:=by
  apply pow_ne_zero
  intro H
  have E:=congrArg Complex.im H
  norm_num [Complex.div_ofNat_im,Complex.add_im] at E

theorem actual_two_nonzero {n:ℕ}(i:Fin n)(s:List (Fin n))(hs:s.Nodup)(h:i∉s)(v w:ℝ):
    stateTwo (i::s) (v:ℂ) (w:ℂ)≠0:=by
  intro E
  have D:=actual_two_first_second_derivative i s hs h (v:ℂ) (w:ℂ)
  rw [E,map_zero,map_zero] at D
  have N:=mul_ne_zero (mul_ne_zero (show (-4:ℂ)≠0 by norm_num)
      (actual_real_vacA_ne s.length v)) (actual_real_vacA_ne s.length w)
  exact N (MvPolynomial.C_injective (Fin n) ℂ (by rw [←D,map_zero]))

theorem rational_first_unwanted (L:ℕ)(v w:ℝ)(h:v≠w)
    (H:rationalBethe L (![v,w]:Fin 2→ℝ) 0):
    fw I v w*vacA L v=fw (-I) v w*vacD L v:=by
  unfold rationalBethe at H
  simp only [Fin.prod_univ_two,cons_val_zero,cons_val_one,sub_self] at H
  have S:factor 1 0= -1:=by unfold factor; norm_num
  rw [S,inv_neg,inv_one,neg_one_mul,neg_neg] at H
  have N1:(v:ℂ)-I/2≠0:=by
    intro Z
    have E:=congrArg Complex.im Z
    norm_num [Complex.div_ofNat_im,Complex.sub_im] at E
  have N2:(v:ℂ)-(w:ℂ)+I≠0:=by
    intro Z
    have E:=congrArg Complex.im Z
    norm_num [Complex.add_im,Complex.sub_im] at E
  have d:(v:ℂ)-(w:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast h)
  unfold factor at H
  push_cast at H
  simp only [mul_one] at H
  change (((v:ℂ)+I*(1/2))/((v:ℂ)-I*(1/2)))^L=
      (((v:ℂ)-(w:ℂ)+I)/((v:ℂ)-(w:ℂ)-I))⁻¹ at H
  rw [inv_div] at H
  simp only [mul_one_div,div_pow] at H
  unfold vacA vacD fw
  have K:((v:ℂ)+I/2)^L*((v:ℂ)-(w:ℂ)+I)=
      ((v:ℂ)-(w:ℂ)-I)*((v:ℂ)-I/2)^L:=(div_eq_div_iff (pow_ne_zero L N1) N2).mp H
  field_simp [d]
  linear_combination K

theorem rational_second_unwanted (L:ℕ)(v w:ℝ)(h:v≠w)
    (H:rationalBethe L (![v,w]:Fin 2→ℝ) 1):
    fw I w v*vacA L w=fw (-I) w v*vacD L w:=by
  apply rational_first_unwanted L w v h.symm
  unfold rationalBethe at H ⊢
  simp only [Fin.prod_univ_two,cons_val_zero,cons_val_one,sub_self] at H ⊢
  rwa [mul_comm]

theorem actual_physical_two_transfer {L:ℕ}(v w u:ℝ)(uv:u≠v)(uw:u≠w)(vw:v≠w)
    (Hv:rationalBethe L (![v,w]:Fin 2→ℝ) 0)(Hw:rationalBethe L (![v,w]:Fin 2→ℝ) 1):
    transfer L u (stateTwo (List.ofFn (fun i:Fin L=>i)) v w)=
      (fw I u v*fw I u w*vacA L u+fw (-I) u v*fw (-I) u w*vacD L u) •
      stateTwo (List.ofFn (fun i:Fin L=>i)) v w:=by
  have H:=actual_two_on_shell (List.ofFn (fun i:Fin L=>i))
    (List.nodup_ofFn.mpr Function.injective_id) u v w uv uw vw
    (by simpa using rational_first_unwanted L v w vw Hv)
    (by simpa using rational_second_unwanted L v w vw Hw)
  simpa [transfer,fullMono,Matrix.trace,Matrix.diag,Fin.sum_univ_two,Arow,Drow] using H

#print axioms actual_physical_two_transfer
#print axioms rational_first_unwanted
#print axioms rational_second_unwanted
#print axioms actual_two_nonzero
end AdS5CFT4.Perturbative.SL2.FullRTT
