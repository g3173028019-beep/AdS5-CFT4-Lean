import AdS5CFT4.Protected.MixedExchangeGreen

/-! Actual Euclidean scalar exchange with arbitrary balanced external
weights a,b>1, a+b=Δ+2, exchanged Δ=m+2. The same original unit Newton
kernel and star-triangle theorem are valid beyond external charge two.
For a=b=3 and Δ=4 this gives the first charge-three scalar channel. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.Balanced
open Real MeasureTheory Set Filter Metric
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact AdS5CFT4.Protected.Shadow

def density(m:ℕ)(s t:ℝ)(z:ℝ)(u a b:E 4)(Y:E (total m)):ℝ:=
 newtonCoeff m*tripleRiesz (charge m:ℝ) s t (lift m z u) (lift m 0 a) (lift m 0 b) Y

def response(m:ℕ)(s t:ℝ)(z:ℝ)(u a b:E 4):ℝ:=z^(charge m:ℝ)*∫Y:E (total m),density m s t z u a b Y

def reduced(s t:ℝ)(a b:E 4)(z:ℝ)(u:E 4):ℝ:=
 Extreme.leg (s-1) a z u*Extreme.leg (t-1) b z u/(4*(s-1)*(t-1)*dist a b^2)

lemma coefficient(m:ℕ){s t:ℝ}(hs:1<s)(ht:1<t)(h:s+t=(charge m:ℝ)+2):
 newtonCoeff m*starCoeff (total m) (charge m:ℝ) s t=1/(4*(s-1)*(t-1)):=by
 have S:0<s-1:=sub_pos.mpr hs
 have T:0<t-1:=sub_pos.mpr ht
 have M:0<(charge m:ℝ):=lt_trans zero_lt_one (charge_gt m)
 have HS:=Gamma_add_one S.ne'
 have HT:=Gamma_add_one T.ne'
 rw [show s-1+1=s by ring] at HS
 rw [show t-1+1=t by ring] at HT
 unfold newtonCoeff starCoeff
 rw [dimension_half,show (charge m:ℝ)+1-(charge m:ℝ)=1 by ring,show (charge m:ℝ)+1-s=t-1 by linarith,show (charge m:ℝ)+1-t=s-1 by linarith,Gamma_one]
 rw [HS,HT]
 field_simp [S.ne',T.ne',(Gamma_pos_of_pos S).ne',(Gamma_pos_of_pos T).ne',(Gamma_pos_of_pos M).ne',show π^((charge m:ℝ)+1)≠0 by positivity] <;>ring

lemma density_L1(m:ℕ){s t:ℝ}(hs:1<s)(ht:1<t)(h:s+t=(charge m:ℝ)+2){z:ℝ}(hz:0<z)(u:E 4){a b:E 4}(hab:a≠b):
 Integrable (density m s t z u a b):=by
 unfold density
 exact (actual_star_L1 (n:=total m) (charge m:ℝ) s t (lt_trans zero_lt_one (charge_gt m)) (by linarith) (by linarith)
   (by rw [dimension_half];linarith) (by rw [dimension_half];linarith) (by rw [dimension_half];linarith)
   (by linarith [dimension_half m]) _ _ _ (lift_separate m z hz u a) (lift_separate m z hz u b) (boundary_distinct m hab)).const_mul _

lemma edge_shape(m:ℕ){s t:ℝ}(h:s+t=(charge m:ℝ)+2)(z:ℝ)(u a b:E 4):
 starEdges (n:=total m) (charge m:ℝ) s t (lift m z u) (lift m 0 a) (lift m 0 b)=
 (dist a b^2)^(-1:ℝ)*(dist u b^2+z^2)^(-(t-1))*(dist u a^2+z^2)^(-(s-1)):=by
 unfold starEdges
 rw [dimension_half,show (charge m:ℝ)+1-(charge m:ℝ)=1 by ring,show (charge m:ℝ)+1-s=t-1 by linarith,show (charge m:ℝ)+1-t=s-1 by linarith]
 rw [distance_pow_sq _ _ dist_nonneg,distance_pow_sq _ _ dist_nonneg,distance_pow_sq _ _ dist_nonneg,
   dist_comm (lift m 0 b) (lift m z u),lift_dist,lift_dist,lift_dist]
 simp only [sub_self,zero_pow (by decide:2≠0),zero_add,sub_zero]
 rw [add_comm (z^2) (dist u b^2),add_comm (z^2) (dist u a^2)]

/-- True original unit Newton convolution, not a contact ansatz. -/
theorem actual_balanced_response(m:ℕ){s t:ℝ}(hs:1<s)(ht:1<t)(h:s+t=(charge m:ℝ)+2){z:ℝ}(hz:0<z)(u:E 4){a b:E 4}(hab:a≠b):
 response m s t z u a b=reduced s t a b z u:=by
 unfold response density
 rw [integral_const_mul,actual_star_triangle (n:=total m) (charge m:ℝ) s t (lt_trans zero_lt_one (charge_gt m)) (by linarith) (by linarith)
  (by rw [dimension_half];linarith) (by rw [dimension_half];linarith) (by rw [dimension_half];linarith)
  (by linarith [dimension_half m]) _ _ _ (lift_separate m z hz u a) (lift_separate m z hz u b) (boundary_distinct m hab),
  ←mul_assoc (newtonCoeff m),coefficient m hs ht h,edge_shape m h]
 unfold reduced Extreme.leg Extreme.bulk genK
 have Z:z^(s-1)*z^(t-1)=z^(charge m:ℝ):=by rw [←Real.rpow_add hz];congr 1;linarith
 rw [←Z,show (dist a b^2)^(-1:ℝ)=(dist a b^2)⁻¹ by rw [Real.rpow_neg (sq_nonneg _),Real.rpow_one]]
 field_simp [(dist_pos.mpr hab).ne',sub_ne_zero.mpr hs.ne',sub_ne_zero.mpr ht.ne'] <;>ring

#print axioms coefficient
#print axioms density_L1
#print axioms actual_balanced_response
end AdS5CFT4.Protected.Witten.MixedExchange.Balanced
