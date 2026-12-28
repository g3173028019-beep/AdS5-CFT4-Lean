import AdS5CFT4.Protected.BFWeightedShifted

/-! Original weighted Riesz convolution in the six-dimensional auxiliary
flat chart needed for (3,3)→BF after inversion. The transverse numerator
is integrated by the actual shifted radial moment. Both resulting beta
integrals are absolutely convergent; singular boundary-point measures
are never silently differentiated. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.BFWeighted
open Real MeasureTheory Set Filter Finset
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact AdS5CFT4.Protected.Shadow

def weightedPair(a b y:V):ℝ:=rho y*pairRiesz 3 2 a b y
def weightedMix(a b:V)(t:ℝ)(y:V):ℝ:=rho y*rieMix 3 2 a b t y

def rate0(t:ℝ):ℝ:=(1+t)⁻¹^3
def rate1(t:ℝ):ℝ:=t*(1+t)⁻¹^3

lemma rho_nonneg(y:V):0≤rho y:=sum_nonneg (fun _ _=>sq_nonneg _)
lemma rho_zero_coord(a:V)(h:rho a=0)(i:Fin (aux 0)):a (index 0 (Sum.inl i))=0:=by
 have E:(a (index 0 (Sum.inl i)))^2≤rho a:=by
  unfold rho
  exact single_le_sum (fun j _=>sq_nonneg (a (index 0 (Sum.inl j)))) (mem_univ i)
 rw [h] at E;nlinarith [sq_nonneg (a (index 0 (Sum.inl i)))]

lemma rho_center(a b:V)(ha:rho a=0){t:ℝ}(ht:0<t):rho (center t a b)=(t/(1+t))^2*rho b:=by
 unfold rho Contact.center
 simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
 have E:1-1/(1+t)=t/(1+t):=by field_simp [show 1+t≠0 by positivity] <;>ring
 simp_rw [rho_zero_coord a ha,mul_zero,zero_add,E,mul_pow,←mul_sum]

lemma weighted_point{a b y:V}(ha:y≠a)(hb:y≠b):
 (∫t,weightedMix a b t y ∂rayMeasure)=weightedPair a b y/12:=by
 unfold weightedMix weightedPair
 rw [integral_const_mul,pair_feynman 3 2 (by norm_num) (by norm_num) a b y ha hb]
 norm_num [beta,Gamma_nat_eq_factorial];ring

lemma space_mix{a b:V}(ha:rho a=0)(hab:a≠b){t:ℝ}(ht:0<t):
 (∫y:V,weightedMix a b t y)=π^3/24*(rate0 t/dist a b^2+rate1 t*rho b/dist a b^4):=by
 let M:=shiftMass t (dist a b)
 have hM:0<M:=shift_pos ht (dist_pos.mpr hab)
 have E(y:V):weightedMix a b t y=(t/(1+t)^5)*(rho y*shifted 5 M (center t a b) y):=by
  unfold weightedMix rieMix mixedDen shifted
  have S:=square ht (0:ℝ) y a b
  simp only [zero_pow (by decide:2≠0),zero_add] at S
  rw [S,Real.mul_rpow (by positivity) (by change 0≤dist y (center t a b)^2+M;positivity)]
  norm_num [Real.rpow_neg_eq_inv_rpow,div_eq_mul_inv];ring
 simp_rw [E]
 rw [integral_const_mul,shifted_rho_moment M hM (center t a b),rho_center a b ha ht]
 unfold M shiftMass rate0 rate1
 field_simp [ht.ne',show 1+t≠0 by positivity,(dist_pos.mpr hab).ne'] <;>ring

lemma rate0_exact:(∫t,rate0 t ∂rayMeasure)=1/2:=by
 have H:=beta_ray (by norm_num:0<(1:ℝ)) (by norm_num:0<(2:ℝ))
 norm_num [ray,beta,Gamma_nat_eq_factorial,Real.rpow_neg_eq_inv_rpow] at H
 simpa [rate0,inv_pow] using H
lemma rate1_exact:(∫t,rate1 t ∂rayMeasure)=1/2:=by
 have H:=beta_ray (by norm_num:0<(2:ℝ)) (by norm_num:0<(1:ℝ))
 norm_num [ray,beta,Gamma_nat_eq_factorial,Real.rpow_neg_eq_inv_rpow] at H
 simpa [rate1,inv_pow] using H
lemma rate0_L1:Integrable rate0 rayMeasure:=Integrable.of_integral_ne_zero (by rw [rate0_exact];norm_num)
lemma rate1_L1:Integrable rate1 rayMeasure:=Integrable.of_integral_ne_zero (by rw [rate1_exact];norm_num)

lemma rate_combination(a b:V):Integrable (fun t:ℝ=>π^3/24*(rate0 t/dist a b^2+rate1 t*rho b/dist a b^4)) rayMeasure:=by
 exact ((((rate0_L1.div_const (dist a b^2)).add ((rate1_L1.mul_const (rho b)).div_const (dist a b^4)))).const_mul _)

lemma exact_rate(a b:V):
 (∫t,π^3/24*(rate0 t/dist a b^2+rate1 t*rho b/dist a b^4) ∂rayMeasure)=π^3/48*(1/dist a b^2+rho b/dist a b^4):=by
 rw [integral_const_mul,integral_add (rate0_L1.div_const _) ((rate1_L1.mul_const _).div_const _),integral_div,integral_div,integral_mul_const,rate0_exact,rate1_exact]
 ring

lemma mix_fubini{a b:V}(ha:rho a=0)(hab:a≠b):Integrable (Function.uncurry (weightedMix a b)) (rayMeasure.prod volume):=by
 have ar:∀ᵐ t:ℝ ∂rayMeasure,0<t:=ae_restrict_mem measurableSet_Ioi
 have E:=ar.mono (fun _ ht=>space_mix ha hab ht)
 apply positive_fubini
 · unfold Function.uncurry weightedMix rieMix mixedDen rho;fun_prop
 · filter_upwards [ar] with t ht
   filter_upwards with y
   unfold weightedMix rieMix mixedDen
   exact mul_nonneg (rho_nonneg y) (by positivity)
 · filter_upwards [ar,E] with t ht hr
   rw [hr];unfold rate0 rate1
   have D:0<dist a b:=dist_pos.mpr hab
   have B:=rho_nonneg b
   positivity
 · rw [integral_congr_ae E,exact_rate]
   have D:0<dist a b:=dist_pos.mpr hab
   have B:=rho_nonneg b
   positivity

theorem actual_weighted_pair{a b:V}(ha:rho a=0)(hab:a≠b):
 (∫y:V,weightedPair a b y)=π^3/4*(1/dist a b^2+rho b/dist a b^4):=by
 have ar:∀ᵐ t:ℝ ∂rayMeasure,0<t:=ae_restrict_mem measurableSet_Ioi
 have E:=ar.mono (fun _ ht=>space_mix ha hab ht)
 have R:(fun y=>∫t,weightedMix a b t y ∂rayMeasure)=ᵐ[volume] fun y=>weightedPair a b y/12:=by
  filter_upwards [volume.ae_ne a,volume.ae_ne b] with y h1 h2 using weighted_point h1 h2
 have H:=integral_integral_swap (mix_fubini ha hab)
 rw [integral_congr_ae E,exact_rate,integral_congr_ae R,integral_div] at H
 linarith only [H]

lemma weighted_pair_L1{a b:V}(ha:rho a=0)(hab:a≠b):Integrable (weightedPair a b):=by
 apply Integrable.of_integral_ne_zero
 rw [actual_weighted_pair ha hab]
 have D:0<dist a b:=dist_pos.mpr hab
 have B:=rho_nonneg b
 positivity

#print axioms space_mix
#print axioms actual_weighted_pair
#print axioms weighted_pair_L1
end AdS5CFT4.Protected.Witten.MixedExchange.BFWeighted
