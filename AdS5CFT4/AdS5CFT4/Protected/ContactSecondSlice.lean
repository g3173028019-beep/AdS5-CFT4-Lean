import AdS5CFT4.Protected.EinsteinShearFeynman
import AdS5CFT4.Protected.ContactSecondRadial
import AdS5CFT4.Protected.ContactMarkedRead
/-! A fixed-depth Feynman swap for the derivative numerator in the
(2,p,p+2) tensor Witten vertex. The unprojected product is integrable
in the four boundary coordinates at every z>0. This statement is
purposefully not the joint five-dimensional absolute integral. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Second
open Real MeasureTheory Set Filter EinsteinShear
def data(n:ℕ):Data 4:=⟨1,(n:ℝ)+2,2,by norm_num,by positivity,by norm_num,by norm_num;positivity⟩
def core(n:ℕ)(z:ℝ)(a b:E4)(i j:I)(u:E4):ℝ:=
 num i j u a b/(den z u a^3*den z u b^(n+3))
def mixed(n:ℕ)(z:ℝ)(a b:E4)(t:ℝ)(u:E4):ℝ:=mixedDen (den z u a) (den z u b) 3 ((n:ℝ)+3) t
def marked(n:ℕ)(z:ℝ)(a b:E4)(i j:I)(t:ℝ)(u:E4):ℝ:=num i j u a b*mixed n z a b t u
private lemma bound_slot {z:ℝ}(hz:0<z)(i:I)(u a:E4):
 z*|u i-a i|≤den z u a:=by
 have E:|u i-a i|≤dist u a:=by simpa [dist_eq_norm] using PiLp.norm_apply_le (u-a) i
 unfold den;nlinarith only [mul_le_mul_of_nonneg_left E hz.le,sq_nonneg (z-dist u a),sq_nonneg z,sq_nonneg (dist u a)]
lemma coreL1(n:ℕ){z:ℝ}(hz:0<z)(a b:E4)(i j:I):Integrable (core n z a b i j):=by
 have W (a:E4):Integrable (fun u=>((den z u a)^4)⁻¹):=by
   simpa only [weight,den,add_comm (z^2)] using weightL1 (sq_pos_of_pos hz) 4 (by norm_num) a
 apply (((W a).add (W b)).const_mul (1/(z^2*(z^2)^n))).mono'
    (by apply Measurable.aestronglyMeasurable;unfold core num den;fun_prop)
 filter_upwards with u
 let A:=den z u a;let B:=den z u b
 have hA:0<A:=den_pos hz _ _;have hB:0<B:=den_pos hz _ _
 have v:0<z^2*(z^2)^n:=by positivity
 have h1:=mul_le_mul (bound_slot hz i u a) (bound_slot hz j u b) (by positivity) hA.le
 have H:z^2*(|u i-a i| *|u j-b j|)≤A*B:=by nlinarith only [h1]
 have FG:((A^2*B^2)⁻¹:ℝ)≤(A^4)⁻¹+(B^4)⁻¹:=by
    field_simp [hA.ne',hB.ne'];nlinarith [sq_nonneg (A^2-B^2),sq_nonneg (A*B)]
 have pw:(z^2)^n≤B^n:=pow_le_pow_left₀ (sq_nonneg z) (by unfold B den;linarith [sq_nonneg (dist u b)]) n
 change ‖((u i-a i)*(u j-b j))/(A^3*B^(n+3))‖≤(1/(z^2*(z^2)^n))*((A^4)⁻¹+(B^4)⁻¹)
 rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by positivity : 0<A^3*B^(n+3))]
 calc _≤1/(z^2*(A^2*B^(n+2))):=by
         rw [pow_add B n 3,pow_add B n 2]
         field_simp [hz.ne',hA.ne',hB.ne'] <;> nlinarith only [H]
      _≤1/(z^2*(z^2)^n)*(A^2*B^2)⁻¹:=by
         rw [pow_add B n 2, ←div_eq_mul_inv,div_div]
         apply div_le_div_of_nonneg_left (by positivity) (by positivity)
         nlinarith only [mul_le_mul_of_nonneg_left pw (show 0≤z^2*(A^2*B^2) by positivity)]
      _≤_:=mul_le_mul_of_nonneg_left FG (by positivity)
lemma mixed_point(n:ℕ){z:ℝ}(hz:0<z)(a b u:E4):
 (∫ t,mixed n z a b t u ∂rayMeasure)=beta ((n:ℝ)+3) 3/(den z u a^3*den z u b^(n+3)):=by
 simp only [mixed];rw [feynman (den_pos hz _ _) (den_pos hz _ _) (by norm_num) (by positivity)]
 rw [rpow_neg (den_pos hz _ _).le,rpow_neg (den_pos hz _ _).le,show (n:ℝ)+3=((n+3:ℕ):ℝ) by push_cast;rfl,rpow_natCast]
 norm_num;ring
theorem signed_fubini(n:ℕ){z:ℝ}(hz:0<z)(a b:E4)(i j:I):
 Integrable (Function.uncurry (marked n z a b i j)) (rayMeasure.prod volume):=by
 let F:=fun (u:E4)(t:ℝ)=>marked n z a b i j t u
 let B:=beta ((n:ℝ)+3) 3
 have hB:0<B:=beta_pos (by positivity) (by norm_num)
 have hm:Measurable (Function.uncurry F):=by unfold F marked mixed mixedDen den num Function.uncurry;fun_prop
 have HH (u:E4):Integrable (fun t=>mixed n z a b t u) rayMeasure:=by
   apply Integrable.of_integral_ne_zero;rw [mixed_point n hz];exact (div_pos hB (by positivity [den_pos hz u a,den_pos hz u b])).ne'
 have E (u:E4):(∫ t,‖F u t‖ ∂rayMeasure)=B*‖core n z a b i j u‖:=by
   have K (t:ℝ)(ht:0<t):‖F u t‖=|num i j u a b| *mixed n z a b t u:=by
     have A:=den_pos hz u a;have B:=den_pos hz u b
     unfold F marked;rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤mixed n z a b t u by unfold mixed mixedDen;positivity)]
   rw [setIntegral_congr_fun (measurableSet_Ioi (a:=(0:ℝ))) (fun t ht=>K t ht),integral_const_mul,mixed_point n hz,core,Real.norm_eq_abs,abs_div,abs_of_pos (show 0<(den z u a)^3*(den z u b)^(n+3) by positivity [den_pos hz u a,den_pos hz u b])]
   unfold B;ring
 have prodL:Integrable (Function.uncurry F) (volume.prod rayMeasure):=by
   apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
   constructor
   · filter_upwards with u;exact (HH u).const_mul (num i j u a b)
   · change Integrable (fun u=>∫ t,‖F u t‖ ∂rayMeasure) _
     simp_rw [E];exact (coreL1 n hz a b i j).norm.const_mul B
 exact prodL.swap
theorem feynman_shear(n:ℕ){z:ℝ}(hz:0<z)(a b:E4)(i j:I):
 beta ((n:ℝ)+3) 3*(∫ u,core n z a b i j u)=
 ∫ t,(∫ u,marked n z a b i j t u) ∂rayMeasure:=by
 have E (u:E4):(∫ t,marked n z a b i j t u ∂rayMeasure)=beta ((n:ℝ)+3) 3*core n z a b i j u:=by
   simp only [marked];rw [integral_const_mul,mixed_point n hz,core];ring
 have H:=integral_integral_swap (signed_fubini n hz a b i j)
 simp_rw [E] at H;rw [integral_const_mul] at H;exact H.symm
end AdS5CFT4.Protected.Witten.Contact.Second
#print axioms AdS5CFT4.Protected.Witten.Contact.Second.signed_fubini
