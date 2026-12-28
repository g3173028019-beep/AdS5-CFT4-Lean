import AdS5CFT4.Protected.S5HeatTraceSpectrum
/-! Controlled first two local terms of the scalar angular heat
trace at t=h². Error O(h⁴) in the rescaled trace, derived from
actual Poisson tails and the ordinary exponential Taylor bound. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Heat
open Real Complex
open scoped FourierTransform SchwartzMap
def leading4:ℂ:=(3*Real.sqrt Real.pi/4:ℝ)
def leading2:ℂ:=(Real.sqrt Real.pi/2:ℝ)
def expFactor(h:ℝ):ℂ:=(Real.exp (4*h^2):ℂ)/24
def heatApprox(h:ℝ):ℂ:=expFactor h*(leading4-(h:ℂ)^2*leading2)

lemma hsmall_sq(h:ℝ)(H:0<h)(J:h≤1):h^2≤1:=by nlinarith

theorem trace_approx_error:
 ∃ C:ℝ,0≤C∧∀h:ℝ,0<h→h≤1→
  ‖(h:ℂ)^5*heatTrace (h^2)-heatApprox h‖≤C*h^4:=by
 obtain ⟨C,hC,A⟩:=actual_lattice_error 4
 obtain ⟨D,hD,B⟩:=actual_lattice_error 2
 refine ⟨Real.exp 4/24*(C+D),by positivity,?_⟩
 intro h H J
 have U:=hsmall_sq h H J
 rw [zero4] at A
 rw [zero2] at B
 rw [actual_heat_lattice h H]
 change ‖expFactor h*(lattice 4 h-(h:ℂ)^2*lattice 2 h)-heatApprox h‖≤_
 rw [heatApprox,show expFactor h*(lattice 4 h-(h:ℂ)^2*lattice 2 h)-
    expFactor h*(leading4-(h:ℂ)^2*leading2)=
    expFactor h*((lattice 4 h-leading4)-(h:ℂ)^2*(lattice 2 h-leading2)) by ring,norm_mul]
 have E:‖expFactor h‖≤Real.exp 4/24:=by
   simp only [expFactor,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),show ‖(24:ℂ)‖=24 by norm_num,show ‖(4:ℂ)‖=4 by norm_num]
   exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
 have F:‖(lattice 4 h-leading4)-(h:ℂ)^2*(lattice 2 h-leading2)‖≤(C+D)*h^4:=by
   calc
     _≤‖lattice 4 h-leading4‖+‖(h:ℂ)^2*(lattice 2 h-leading2)‖:=norm_sub_le _ _
     _≤C*h^4+h^2*(D*h^4):=by
       rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H]
       exact add_le_add (A h H) (mul_le_mul_of_nonneg_left (B h H) (by positivity))
     _≤(C+D)*h^4:=by
       have K:=mul_le_mul_of_nonneg_right U (show 0≤D*h^4 by positivity)
       nlinarith
 calc
   _≤Real.exp 4/24*((C+D)*h^4):=mul_le_mul E F (norm_nonneg _) (by positivity)
   _= _ :=by ring

def coeff0:ℂ:=leading4/24
def coeff1:ℂ:=(4*leading4-leading2)/24
theorem local_constants:
 coeff0=(Real.sqrt Real.pi/32:ℝ)∧coeff1=(5*Real.sqrt Real.pi/48:ℝ):=by
 constructor <;>simp only [coeff0,coeff1,leading4,leading2,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat] <;>ring

lemma exponential_error(h:ℝ)(H:0<h)(J:h≤1/2):
 ‖(Real.exp (4*h^2):ℂ)-1-4*(h:ℂ)^2‖≤16*h^4:=by
 have K:‖(4*(h:ℂ)^2)‖≤1:=by
   rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H]
   norm_num
   nlinarith
 have E:=Complex.exp_bound_sq 0 (4*(h:ℂ)^2) K
 simp only [zero_add,Complex.exp_zero,norm_one,one_mul,smul_eq_mul,mul_one] at E
 have F:(4*(h:ℂ)^2)=((4*h^2:ℝ):ℂ):=by push_cast;ring
 rw [Complex.ofReal_exp,←F]
 calc
   _≤‖4*(h:ℂ)^2‖^2:=E
   _=16*h^4:=by rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H];norm_num <;>ring

theorem approximation_taylor:
 ∃ C:ℝ,0≤C∧∀h:ℝ,0<h→h≤1/2→
 ‖heatApprox h-coeff0-(h:ℂ)^2*coeff1‖≤C*h^4:=by
 refine ⟨(16*(‖leading4‖+‖leading2‖)+4*‖leading2‖)/24,by positivity,?_⟩
 intro h H J
 have U:=hsmall_sq h H (by linarith)
 rw [show heatApprox h-coeff0-(h:ℂ)^2*coeff1=
  (((Real.exp (4*h^2):ℂ)-1-4*(h:ℂ)^2)*(leading4-(h:ℂ)^2*leading2)-4*(h:ℂ)^4*leading2)/24 by
   unfold heatApprox expFactor coeff0 coeff1;ring]
 rw [norm_div]
 have E:‖leading4-(h:ℂ)^2*leading2‖≤‖leading4‖+‖leading2‖:=by
   apply (norm_sub_le _ _).trans
   rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H]
   nlinarith [mul_le_mul_of_nonneg_right U (norm_nonneg leading2)]
 have F:=norm_sub_le (((Real.exp (4*h^2):ℂ)-1-4*(h:ℂ)^2)*(leading4-(h:ℂ)^2*leading2))
     (4*(h:ℂ)^4*leading2)
 simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H,show ‖(24:ℂ)‖=24 by norm_num,show ‖(4:ℂ)‖=4 by norm_num] at F ⊢
 apply (div_le_div_of_nonneg_right F (by norm_num)).trans
 have T:=mul_le_mul (exponential_error h H J) E (norm_nonneg _) (by positivity)
 apply (div_le_iff₀ (by norm_num:0<(24:ℝ))).mpr
 nlinarith

theorem two_actual_heat_coefficients:
 ∃ C:ℝ,0≤C∧∀h:ℝ,0<h→h≤1/2→
 ‖(h:ℂ)^5*heatTrace (h^2)-coeff0-(h:ℂ)^2*coeff1‖≤C*h^4:=by
 obtain ⟨C,hC,E⟩:=trace_approx_error
 obtain ⟨D,hD,F⟩:=approximation_taylor
 refine ⟨C+D,by positivity,?_⟩
 intro h H J
 have L:=(norm_add_le ((h:ℂ)^5*heatTrace (h^2)-heatApprox h)
                    (heatApprox h-coeff0-(h:ℂ)^2*coeff1))
 rw [show (h:ℂ)^5*heatTrace (h^2)-heatApprox h+(heatApprox h-coeff0-(h:ℂ)^2*coeff1)=
      (h:ℂ)^5*heatTrace (h^2)-coeff0-(h:ℂ)^2*coeff1 by ring] at L
 exact L.trans (by linarith [E h H (by linarith),F h H J])

#print axioms local_constants
#print axioms two_actual_heat_coefficients
end AdS5CFT4.Protected.S5Heat
