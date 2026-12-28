import AdS5CFT4.SUSY.IntegratedRadialChart
/-! Actual Feynman denominator of the I4 box after the radial
cross-ratio map. Two factors with unit-circle roots give a
uniform positive denominator even at r=1/3 and all angles. -/
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedRadial
open Real Complex
open scoped ComplexConjugate

def boxDen(r η t:ℝ):ℝ:=1-(1+radialU r η-radialV r η)*t+radialU r η*t^2

lemma norm_rho_exact {r η:ℝ}(hr:0≤r)(hη:|η|≤1):‖rhoC r η‖=r:=by
 have A:=rho_normSq r η hη
 rw [←Complex.sq_norm] at A
 nlinarith [norm_nonneg (rhoC r η)]
theorem actual_box_den_complex{r η t:ℝ}(hr:0<r)(hr':r<1)(hη:|η|≤1):
 boxDen r η t=Complex.normSq (1-(t:ℂ)*zOf (rhoC r η)):=by
 rw [boxDen,←actual_radial_U r η hη,←actual_radial_V hr hr' hη]
 generalize zOf (rhoC r η)=z
 rw [Complex.normSq_apply,Complex.normSq_apply,Complex.normSq_apply]
 simp [Complex.mul_re,Complex.mul_im]
 ring
lemma actual_box_root_factor(p:ℂ)(t:ℝ)(h:|2*t-1|≤1)(hp:1+p≠0):
 1-(t:ℂ)*zOf p=
   ((1-rhoC 1 (2*t-1)*p)*(1-(conj (rhoC 1 (2*t-1)))*p))/(1+p)^2:=by
 let u:=rhoC 1 (2*t-1)
 have A:u+conj u=(2*(2*t-1):ℝ):=by
   apply Complex.ext <;>simp [u,rhoC] <;>ring
 have B:u*conj u=1:=by
   rw [Complex.mul_conj,rho_normSq 1 _ h]
   norm_num
 change _=((1-u*p)*(1-conj u*p))/(1+p)^2
 unfold zOf
 field_simp [hp]
 push_cast at A
 linear_combination p*A-p^2*B
theorem actual_box_den_lower{r η t:ℝ}(hr:0<r)(hR:r≤1/3)(hη:|η|≤1)(ht:0≤t∧t≤1):
 1/16≤boxDen r η t:=by
 let p:=rhoC r η
 let u:=rhoC 1 (2*t-1)
 have T:|2*t-1|≤1:=abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
 have P:‖p‖=r:=norm_rho_exact hr.le hη
 have U:‖u‖=1:=norm_rho_exact (by norm_num) T
 have N:1+p≠0:=plus_ne hr (by linarith) hη
 have Q:1-r≤‖1-u*p‖:=by
   have H:=norm_sub_norm_le (1:ℂ) (u*p)
   rw [norm_one,norm_mul,U,P,one_mul] at H;exact H
 have R:1-r≤‖1-(conj u)*p‖:=by
   have H:=norm_sub_norm_le (1:ℂ) ((conj u)*p)
   rw [norm_one,norm_mul,Complex.norm_conj,U,P,one_mul] at H;exact H
 have S:‖1+p‖≤1+r:=by simpa [P] using norm_add_le (1:ℂ) p
 have H:1/4≤‖1-(t:ℂ)*zOf p‖:=by
   rw [actual_box_root_factor p t T N,norm_div,norm_mul,norm_pow]
   change 1/4≤(‖1-u*p‖*‖1-(conj u)*p‖)/‖1+p‖^2
   apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr N))).2
   have A:=mul_le_mul Q R (by linarith) (norm_nonneg (1-u*p))
   have B:=pow_le_pow_left₀ (norm_nonneg _) S 2
   have C:(1+r)^2/4≤(1-r)^2:=by
     nlinarith [mul_nonneg (show 0≤1-3*r by linarith) (show 0≤3-r by linarith)]
   nlinarith
 rw [actual_box_den_complex hr (by linarith) hη,←Complex.sq_norm]
 exact (by norm_num: (1/16:ℝ)=(1/4:ℝ)^2) ▸ pow_le_pow_left₀ (by norm_num) H 2
#print axioms actual_box_den_lower
end AdS5CFT4.SUSY.IntegratedRadial
