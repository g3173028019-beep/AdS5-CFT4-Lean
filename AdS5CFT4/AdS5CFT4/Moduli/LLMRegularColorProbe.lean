import AdS5CFT4.Moduli.LLMBlackWhiteBoundary
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Regular LLM open patch: exact opposite-color plane convolution,
positive cap, genuine differentiated integral and quantitative limit.
Infinite white complements are allowed, not just compact droplets. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.RegularProbe
open Real Filter Set MeasureTheory
open scoped Topology

def K2(y:ℝ)(p:ℂ):ℝ:=1/(π*(‖p‖^2+y^2)^2)
def K3(y:ℝ)(p:ℂ):ℝ:=1/(π*(‖p‖^2+y^2)^3)
def slope(y:ℝ)(p:ℂ):ℝ:= -4*y*K3 y p
def A(S:Set ℂ)(y:ℝ):ℝ:=∫p in S,K2 y p
def D(S:Set ℂ)(y:ℝ):ℝ:=∫p in S,slope y p

lemma K2_nonneg(y:ℝ)(p:ℂ):0≤K2 y p:=by unfold K2;positivity
lemma K3_nonneg(y:ℝ)(p:ℂ):0≤K3 y p:=by unfold K3;positivity
lemma K2_meas(y:ℝ):Measurable (K2 y):=by unfold K2;fun_prop
lemma slope_meas(y:ℝ):Measurable (slope y):=by unfold slope K3;fun_prop
lemma K2_bound {δ:ℝ}(d:0<δ)(y:ℝ)(p:ℂ)(r:δ≤‖p‖):K2 y p≤4/δ^2*K δ p:=by
  have R:δ^2≤‖p‖^2:=by nlinarith [norm_nonneg p]
  have P:0<‖p‖^2+y^2:=by nlinarith [sq_pos_of_pos d,sq_nonneg y]
  have B:‖p‖^2+δ^2≤2*(‖p‖^2+y^2):=by nlinarith [sq_nonneg y]
  have B2:(‖p‖^2+δ^2)^2≤4*(‖p‖^2+y^2)^2:=by
    calc
      _≤(2*(‖p‖^2+y^2))^2:=(sq_le_sq₀ (by positivity) (by positivity)).mpr B
      _=_:=by ring
  unfold K2 K rad
  calc
    _≤4/(π*(‖p‖^2+δ^2)^2):=by
      apply (div_le_div_iff₀ (mul_pos pi_pos (pow_pos P _)) (by positivity)).mpr
      convert mul_le_mul_of_nonneg_left B2 pi_pos.le using 1 <;>ring
    _=_:=by field_simp [d.ne'] <;>ring
lemma K3_bound {δ:ℝ}(d:0<δ)(y:ℝ)(p:ℂ)(r:δ≤‖p‖):K3 y p≤4/δ^4*K δ p:=by
  have R:δ^2≤‖p‖^2+y^2:=by nlinarith [norm_nonneg p,sq_nonneg y]
  have P:0<‖p‖^2+y^2:=(sq_pos_of_pos d).trans_le R
  have E:K3 y p=K2 y p/(‖p‖^2+y^2):=by unfold K2 K3;field_simp [pi_ne_zero,P.ne'] <;>ring
  rw [E]
  calc
    _≤(4/δ^2*K δ p)/(‖p‖^2+y^2):=div_le_div_of_nonneg_right (K2_bound d y p r) P.le
    _≤(4/δ^2*K δ p)/δ^2:=div_le_div_of_nonneg_left (mul_nonneg (by positivity) (nonneg_K _ _)) (sq_pos_of_pos d) R
    _=_:=by field_simp [d.ne'] <;>ring
lemma slope_bound {δ:ℝ}(d:0<δ)(y:ℝ)(p:ℂ)(r:δ≤‖p‖):
    |slope y p|≤16 * |y| /δ^4*K δ p:=by
  calc
    |slope y p|=4 * |y| *K3 y p:=by simp [slope,abs_mul,abs_of_nonneg (K3_nonneg y p)]
    _≤4 * |y| *(4/δ^4*K δ p):=mul_le_mul_of_nonneg_left (K3_bound d y p r) (by positivity)
    _=_:=by ring
lemma K2_jet {δ:ℝ}(d:0<δ)(y:ℝ)(p:ℂ)(r:δ≤‖p‖):
    HasDerivAt (fun t=>K2 t p) (slope y p) y:=by
  have R:0<‖p‖^2+y^2:=by nlinarith [sq_pos_of_pos d,sq_nonneg y,norm_nonneg p]
  have J:= ((((hasDerivAt_id y).fun_pow 2).const_add (‖p‖^2)).fun_pow 2).const_mul π
  have Q := (hasDerivAt_const y (1:ℝ)).fun_div J (by exact mul_ne_zero pi_ne_zero (pow_ne_zero 2 (show ‖p‖^2+id y^2≠0 by exact R.ne')))
  apply Q.congr_deriv
  unfold slope K3
  simp only [id_eq,zero_mul,one_mul,mul_one,zero_sub,Nat.cast_ofNat,pow_one]
  field_simp [pi_ne_zero,R.ne'] <;>ring
lemma K2_integrable {S:Set ℂ}(hS:MeasurableSet S){δ:ℝ}(d:0<δ)(sep:∀p∈S,δ≤‖p‖)(y:ℝ):IntegrableOn (K2 y) S:=by
  apply ((K_int d).const_mul (4/δ^2)).integrableOn.mono' (K2_meas y).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (K2_nonneg y p)]
  exact K2_bound d y p (sep p hp)

theorem actual_A_jet {S:Set ℂ}(hS:MeasurableSet S){δ:ℝ}(d:0<δ)(sep:∀p∈S,δ≤‖p‖)(y:ℝ):
    IntegrableOn (slope y) S ∧ HasDerivAt (A S) (D S y) y:=by
  let I:=Ioo (y-1) (y+1)
  have hI:I∈𝓝 y:=Ioo_mem_nhds (by linarith) (by linarith)
  have hb:∀ᵐ p ∂volume.restrict S,∀t∈I,‖slope t p‖≤16 * (|y|+1)/δ^4*K δ p:=by
    filter_upwards [ae_restrict_mem hS] with p hp
    intro t ht
    have ht':|t|≤|y|+1:=abs_le.mpr ⟨by linarith [neg_le_abs y,ht.1],by linarith [le_abs_self y,ht.2]⟩
    rw [Real.norm_eq_abs]
    refine (slope_bound d t p (sep p hp)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (nonneg_K _ _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht' (by norm_num)) (by positivity)
  have hj:∀ᵐ p ∂volume.restrict S,∀t∈I,HasDerivAt (fun u=>K2 u p) (slope t p) t:=by
    filter_upwards [ae_restrict_mem hS] with p hp
    intro t _
    exact K2_jet d t p (sep p hp)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=K2) (F':=slope)
    (bound:=fun p=>16 * (|y|+1)/δ^4*K δ p) hI
    (.of_forall fun t=>(K2_meas t).aestronglyMeasurable) (K2_integrable hS d sep y)
    (slope_meas y).aestronglyMeasurable hb ((K_int d).const_mul _).integrableOn hj

theorem actual_A_positive {S:Set ℂ}(hS:MeasurableSet S){δ:ℝ}(d:0<δ)(sep:∀p∈S,δ≤‖p‖)(sp:0<volume S):0<A S 0:=by
  rw [A,setIntegral_pos_iff_support_of_nonneg_ae (.of_forall (K2_nonneg 0)) (K2_integrable hS d sep 0)]
  have E:Function.support (K2 0)∩S=S:=by
    ext p;constructor
    · exact fun hp=>hp.2
    · intro hp
      have R:0<‖p‖:=d.trans_le (sep p hp)
      exact ⟨(show K2 0 p≠0 by unfold K2;positivity),hp⟩
  rwa [E]
theorem actual_D_bound {S:Set ℂ}(hS:MeasurableSet S){δ:ℝ}(d:0<δ)(sep:∀p∈S,δ≤‖p‖)(y:ℝ):
    |D S y|≤16 * |y| /δ^4:=by
  have hi:=((K_int d).const_mul (16 * |y| /δ^4)).integrableOn (s:=S)
  have M:∀ᵐ p ∂volume.restrict S,|slope y p|≤16 * |y| /δ^4*K δ p:=
    (ae_restrict_mem hS).mono fun p hp=>slope_bound d y p (sep p hp)
  unfold D
  calc
    _≤∫p in S,|slope y p|:=abs_integral_le_integral_abs
    _≤∫p in S,16 * |y| /δ^4*K δ p:=integral_mono_ae (actual_A_jet hS d sep y).1.abs hi M
    _=16 * |y| /δ^4*(∫p in S,K δ p):=integral_const_mul _ _
    _≤16 * |y| /δ^4*1:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [←K_mass d];exact setIntegral_le_integral (K_int d) (.of_forall (nonneg_K _))
    _=_:=by ring

theorem measured_regular_data {S:Set ℂ}(hS:MeasurableSet S){δ:ℝ}(d:0<δ)(sep:∀p∈S,δ≤‖p‖)(sp:0<volume S):
    0<A S 0 ∧ ContinuousAt (A S) 0 ∧ (∀y>0,HasDerivAt (A S) (D S y) y) ∧
    Tendsto (D S) (𝓝[>]0) (𝓝 0):=by
  refine ⟨actual_A_positive hS d sep sp,(actual_A_jet hS d sep 0).2.continuousAt,fun y _=>(actual_A_jet hS d sep y).2,?_⟩
  have t:Tendsto (fun y:ℝ=>y) (𝓝[>]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have b:Tendsto (fun y:ℝ=>16 * |y| /δ^4) (𝓝[>]0) (𝓝 0):=by simpa using (t.abs.const_mul (16:ℝ)).div_const (δ^4)
  apply squeeze_zero_norm' _ b
  filter_upwards with y
  rw [Real.norm_eq_abs]
  exact actual_D_bound hS d sep y

theorem actual_filling(E:Set ℂ)(w:ℂ)(y:ℝ):filling E w y=y^2*A (seen E w) y:=by
  rw [filling,A,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  unfold K rad K2
  ring

theorem actual_regular_colors {E:Set ℂ}(hE:MeasurableSet E)(w:ℂ){y:ℝ}(hy:0<y):
    zfield E w y= -1/2+y^2*A (seen Eᶜ w) y ∧
    zfield E w y= 1/2-y^2*A (seen E w) y:=by
  have c:=complement hE w hy
  rw [actual_filling Eᶜ w y] at c
  constructor
  · unfold zfield;linarith
  · rw [zfield,actual_filling]
#print axioms actual_A_jet
#print axioms actual_D_bound
#print axioms measured_regular_data
#print axioms actual_regular_colors
end AdS5CFT4.Moduli.LLM.RegularProbe
