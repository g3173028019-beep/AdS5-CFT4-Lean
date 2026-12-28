import AdS5CFT4.Protected.SplitHarmonicEndpoints

/-! The actual principal-series boundary wave overlap is
Hermitian positive semidefinite on finite collinear bulk
point sets, before invoking any spherical spectral formula.
This is distinct from full spectral resolution/completeness. -/
noncomputable section
namespace AdS5CFT4.Protected.SplitH
open Real Complex MeasureTheory Finset
open scoped BigOperators Classical ComplexConjugate
open AdS5CFT4.Protected.Witten (kernelShape_integrable)
def profile(ν z:ℝ)(x:E4):ℂ:=rawKernel (plus ν) z ‖x‖
def overlap(ν z w:ℝ):ℂ:=∫x:E4,conj (profile ν z x)*profile ν w x
lemma conj_plus(ν:ℝ):conj (plus ν)=minus ν:=by
  norm_num [plus,minus,map_mul,map_add,sub_eq_add_neg]
  exact Complex.conj_ofReal (2:ℝ)
lemma conj_profile(ν z:ℝ)(x:E4):
    conj (profile ν z x)=rawKernel (minus ν) z ‖x‖:=by
  rw [profile,rawKernel,←Complex.exp_conj,map_mul,conj_plus,Complex.conj_ofReal,rawKernel]
lemma overlap_split(ν z:ℝ):overlap ν 1 z=splitBoundary ν z:=by
  unfold overlap splitBoundary splitRad
  simp_rw [conj_profile,profile,mul_comm]
lemma pair_bound(ν z w r:ℝ)(hz:0<z)(hw:0<w):
    ‖rawKernel (minus ν) z r*rawKernel (plus ν) w r‖≤
      (z/min 1 (z^2))^2*(w/min 1 (w^2))^2*(1+r^2)^(-4:ℝ):=by
  rw [norm_mul,norm_raw _ _ _ hz (minus_re ν),norm_raw _ _ _ hw (plus_re ν)]
  calc _≤((z/min 1 (z^2))/(1+r^2))^2*((w/min 1 (w^2))/(1+r^2))^2:=
      mul_le_mul (pow_le_pow_left₀ (base_pos z r hz).le (radix_bound z r hz) 2)
        (pow_le_pow_left₀ (base_pos w r hw).le (radix_bound w r hw) 2) (by positivity) (by positivity)
       _=_:=by
        rw [Real.rpow_neg (by positivity),show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
        field_simp [show 0<1+r^2 by positivity,show 0<min 1 (z^2) by positivity,show 0<min 1 (w^2) by positivity] <;> ring
lemma overlap_L1(ν z w:ℝ)(hz:0<z)(hw:0<w):
    Integrable (fun x:E4=>conj (profile ν z x)*profile ν w x):=by
  simp_rw [conj_profile,profile]
  apply ((kernelShape_integrable 4 (d:=4) (by norm_num)).const_mul
    ((z/min 1 (z^2))^2*(w/min 1 (w^2))^2)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold rawKernel
    fun_prop
  · exact Filter.Eventually.of_forall fun x=>pair_bound ν z w ‖x‖ hz hw
variable {ι:Type*}[Fintype ι]
def princPacket(ν:ℝ)(z:ι→ℝ)(c:ι→ℂ)(x:E4):ℂ:=∑i,c i*profile ν (z i) x
lemma packet_inner_pt(ν:ℝ)(z:ι→ℝ)(c:ι→ℂ)(x:E4):
    (∑i,∑j,conj (c i)*c j*(conj (profile ν (z i) x)*profile ν (z j) x))=
      (‖princPacket ν z c x‖^2:ℝ):=by
  have H:conj (princPacket ν z c x)*princPacket ν z c x=(‖princPacket ν z c x‖^2:ℝ):=by
    rw [mul_comm,Complex.mul_conj',Complex.ofReal_pow]
  rw [←H,princPacket,map_sum,sum_mul]
  simp_rw [mul_sum,map_mul]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  ring
theorem actual_overlap_PSD(ν:ℝ)(z:ι→ℝ)(c:ι→ℂ)(hz:∀i,0<z i):
    (∑i,∑j,conj (c i)*c j*overlap ν (z i) (z j))=
      ((∫x:E4,‖princPacket ν z c x‖^2):ℂ) ∧
      0≤∫x:E4,‖princPacket ν z c x‖^2:=by
  constructor
  · unfold overlap
    simp_rw [←integral_const_mul]
    have I(i j:ι):Integrable (fun x:E4=>conj (c i)*c j*(conj (profile ν (z i) x)*profile ν (z j) x)):=
      (overlap_L1 ν (z i) (z j) (hz i) (hz j)).const_mul _
    simp_rw [←integral_finsetSum _ (fun j _=>I _ j)]
    rw [←integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>I i j))]
    simp_rw [packet_inner_pt]
    simp only [Complex.ofReal_pow]
  · exact integral_nonneg fun x=>sq_nonneg _
theorem normalized_coincident(ν:ℝ):
    splitNormalized ν 0=((ν^2*(1+ν^2)/(24*π^3):ℝ):ℂ):=by
  unfold splitNormalized
  rw [Real.exp_zero,coincidence_mass]
  have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  unfold alpha
  push_cast
  field_simp [P]
  ring_nf
  simp only [Complex.I_sq]
  ring
theorem split_green_allν(ν u:ℝ)(hu:0<u):
    splitNormalized ν u=Complex.I*(ν:ℂ)/(2*(π:ℂ))*
      (radialGreen (alpha ν) u-radialGreen (-alpha ν) u):=by
  by_cases H:ν=0
  · subst ν;simp [splitNormalized,alpha]
  · exact actual_split_green_difference ν u H hu
#print axioms overlap_L1
#print axioms actual_overlap_PSD
#print axioms normalized_coincident
#print axioms split_green_allν
end AdS5CFT4.Protected.SplitH
