import AdS5CFT4.Protected.ContactFrame

/-! # The lifted six-dimensional Riesz convolution for the BF scalar exchange
This reuses the same Feynman parameter/completion of the square as the
boundary-dimension three/four contact calculation, now at the genuine
six-dimensional exponent four. Here ℝ⁶ is a Euclidean Green integration
device for the m²L²=−4 AdS₅ propagator, not a physical internal space. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open Real MeasureTheory Set Filter Contact
abbrev E6:=E 6
def conv (a b y:E6):ℝ := 1/(dist y a^4*dist y b^4)
def mix (a b:E6) (t:ℝ) (y:E6) := t/(dist y a^2+t*dist y b^2)^4

lemma mass_six : kernelMass 6 4=π^3/6 := by
  rw [kernelMass_gamma 6 (by norm_num : (6:ℝ)/2<4)]
  norm_num [Real.Gamma_nat_eq_factorial]

lemma mix_point {a b y:E6} (ha:y≠a) (hb:y≠b) :
    (∫ t,mix a b t y ∂rayMeasure)=conv a b y/6 := by
  have A:0<dist y a:=dist_pos.mpr ha
  have B:0<dist y b:=dist_pos.mpr hb
  have H:=feynman (sq_pos_of_pos A) (sq_pos_of_pos B) (by norm_num : 0<(2:ℝ)) (by norm_num : 0<(2:ℝ))
  have e : (fun t=>mix a b t y) = mixedDen (dist y a^2) (dist y b^2) 2 2 := by
    funext t;unfold mix mixedDen
    norm_num [rpow_neg_eq_inv_rpow,div_eq_mul_inv]
  rw [e,H,conv,beta]
  norm_num [rpow_neg_eq_inv_rpow,Real.Gamma_nat_eq_factorial];ring

lemma mix_space {a b:E6} (hne:a≠b) {t:ℝ} (ht:0<t) :
    (∫ y,mix a b t y)=π^3/(6*dist a b^2)*(1+t)⁻¹^2 := by
  let M:=shiftMass t (dist a b)
  have hM:0<M:=shift_pos ht (dist_pos.mpr hne)
  have H:=centered (d:=4) hM (center t a b)
  norm_num only [Nat.cast_ofNat,show (6:ℝ)/2-4= -1 by norm_num,Real.rpow_neg_one] at H
  rw [mass_six] at H
  have eq (y:E6):mix a b t y=(t/(1+t)^4)*((dist y (center t a b)^2+M)^(-(4:ℝ))) := by
    have sq:=square ht (0:ℝ) y a b
    simp only [zero_pow (by decide:(2:ℕ)≠0),zero_add] at sq
    rw [mix,sq,Real.rpow_neg_eq_inv_rpow,rpow_ofNat];unfold M
    simp only [mul_pow,div_eq_mul_inv,mul_inv_rev,inv_pow];ring
  simp_rw [eq];rw [integral_const_mul,H]
  unfold M shiftMass;field_simp [ht.ne',show 1+t≠0 by positivity,(dist_pos.mpr hne).ne'] <;> ring

theorem convolution {a b:E6} (hne:a≠b) : (∫ y,conv a b y)=π^3/dist a b^2 := by
  have ar:∀ᵐ t:ℝ ∂rayMeasure,0<t:=ae_restrict_mem measurableSet_Ioi
  have hread:=ar.mono (fun _ ht=>mix_space hne ht)
  have rate:(∫ t:ℝ,(1+t)⁻¹^2 ∂rayMeasure)=1 := by
    have H:=beta_ray (by norm_num : 0<(1:ℝ)) (by norm_num : 0<(1:ℝ))
    norm_num [ray,beta,Real.Gamma_two,Real.rpow_neg_eq_inv_rpow] at H
    simpa only [inv_pow] using H
  have hd:0<dist a b:=dist_pos.mpr hne
  have F:Integrable (Function.uncurry (mix a b)) (rayMeasure.prod volume) := by
    apply positive_fubini
    · unfold Function.uncurry mix;fun_prop
    · filter_upwards [ar] with t ht;filter_upwards with y;unfold mix;positivity
    · filter_upwards [ar,hread] with t ht hh;rw [hh];positivity
    · rw [integral_congr_ae hread,integral_const_mul,rate];positivity
  have R: (fun y=>∫ t,mix a b t y ∂rayMeasure)=ᵐ[volume] fun y=>conv a b y/6 := by
    filter_upwards [volume.ae_ne a,volume.ae_ne b] with y h1 h2 using mix_point h1 h2
  have sw:=integral_integral_swap F
  rw [integral_congr_ae hread,integral_const_mul,rate,integral_congr_ae R,integral_div] at sw
  field_simp [hd.ne'] at sw ⊢;linear_combination -sw

end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.convolution
