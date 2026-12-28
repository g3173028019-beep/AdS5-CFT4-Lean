import AdS5CFT4.Moduli.LLMAxisGammaMoment
/-! Exact positive Gamma one-body variances of the axis kernel. The
strict lower bound already comes from any occupied k=0 orbital. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Real MeasureTheory Set Filter
open scoped Interval Topology

theorem gammaWeight_pos(k:ℕ){s:ℝ}(hs:0<s):0<gammaWeight k s:=by unfold gammaWeight;positivity

theorem gamma_weight_integrable(k:ℕ):IntegrableOn (gammaWeight k) (Ioi 0):=by
 have J:=Real.GammaIntegral_convergent (s:=(k:ℝ)+1) (by positivity)
 rw [show (k:ℝ)+1-1=k by ring] at J
 simp_rw [Real.rpow_natCast,mul_comm (exp _)] at J
 exact J.div_const _

theorem gamma_mass(k:ℕ):gammaMoment k (fun _=>1)=1:=by
 unfold gammaMoment gammaWeight
 simp only [one_mul,integral_div]
 have J:=Real.Gamma_eq_integral (s:=(k:ℝ)+1) (by positivity)
 rw [show (k:ℝ)+1-1=k by ring] at J
 simp_rw [Real.rpow_natCast,mul_comm (exp _)] at J
 rw [←J,Real.Gamma_nat_eq_factorial]
 exact div_self (by positivity)

def microscopicKernel(c s:ℝ):ℝ:=c^2/(s+c^2)^2
-- Extend to the negative half-line without a singular pole, while
-- agreeing with the physical squared-radius kernel everywhere sampled.
def axisRadial(c s:ℝ):ℝ:=microscopicKernel c (max s 0)
lemma axis_radial_eq(c:ℝ){s:ℝ}(h:0≤s):axisRadial c s=microscopicKernel c s:=by
 unfold axisRadial;rw [max_eq_left h]

theorem axis_cont {c:ℝ}(cp:0<c):Continuous (axisRadial c):=by
 change Continuous (fun s:ℝ=> c^2/(max s 0+c^2)^2)
 have H:Continuous (fun s:ℝ=>max s 0+c^2):=(continuous_id.max continuous_const).add continuous_const
 have Z(s:ℝ):(max s 0+c^2)^2≠0:=pow_ne_zero 2 (ne_of_gt (add_pos_of_nonneg_of_pos (le_max_right s 0) (sq_pos_of_pos cp)))
 exact (continuous_const (y:=c^2)).div (H.pow 2) Z

theorem axis_bound {c:ℝ}(cp:0<c)(s:ℝ):|axisRadial c s|≤1/c^2:=by
 unfold axisRadial microscopicKernel
 rw [abs_of_nonneg (by positivity)]
 calc
  _≤c^2/(c^2)^2:=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
   (pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left (le_max_right _ _)) 2)
  _=_:=by field_simp [cp.ne']

theorem gamma_axis_int(k:ℕ){c:ℝ}(cp:0<c):
 IntegrableOn (fun s=>axisRadial c s*gammaWeight k s) (Ioi 0):=by
 exact (gamma_weight_integrable k).bdd_mul (axis_cont cp).aestronglyMeasurable
   (Filter.Eventually.of_forall fun s=>by simpa [Real.norm_eq_abs] using axis_bound cp s)

theorem gamma_axis_square_int(k:ℕ){c:ℝ}(cp:0<c):
 IntegrableOn (fun s=>axisRadial c s^2*gammaWeight k s) (Ioi 0):=by
 apply (gamma_weight_integrable k).bdd_mul ((axis_cont cp).pow 2).aestronglyMeasurable
 filter_upwards with s
 change |axisRadial c s^2|≤(1/c^2)^2
 rw [abs_of_nonneg (sq_nonneg _),←sq_abs (axisRadial c s)]
 exact pow_le_pow_left₀ (abs_nonneg _) (axis_bound cp s) 2

def gammaVariance(k:ℕ)(c:ℝ):ℝ:=
 gammaMoment k (fun s=>axisRadial c s^2)-(gammaMoment k (axisRadial c))^2

theorem gamma_variance_square(k:ℕ){c:ℝ}(cp:0<c):
 gammaVariance k c=∫s in Ioi (0:ℝ),(axisRadial c s-gammaMoment k (axisRadial c))^2*gammaWeight k s:=by
 let m:=gammaMoment k (axisRadial c)
 have E(s:ℝ):(axisRadial c s-m)^2*gammaWeight k s=
   axisRadial c s^2*gammaWeight k s+
    ((-2*m)*(axisRadial c s*gammaWeight k s)+m^2*gammaWeight k s):=by ring
 change gammaMoment k (fun s=>axisRadial c s^2)-m^2=∫s in Ioi (0:ℝ),(axisRadial c s-m)^2*gammaWeight k s
 simp_rw [E]
 have A:IntegrableOn (fun s=>(-2*m)*(axisRadial c s*gammaWeight k s)) (Ioi 0):=
  (gamma_axis_int k cp).const_mul _
 have B:IntegrableOn (fun s=>m^2*gammaWeight k s) (Ioi 0):=
  (gamma_weight_integrable k).const_mul _
 have C:IntegrableOn (fun s=>(-2*m)*(axisRadial c s*gammaWeight k s)+m^2*gammaWeight k s) (Ioi 0):=A.add B
 rw [integral_add (gamma_axis_square_int k cp) C,integral_add A B,integral_const_mul,integral_const_mul]
 have H:(∫s in Ioi (0:ℝ),gammaWeight k s)=1:=by simpa [gammaMoment] using gamma_mass k
 rw [H]
 change gammaMoment k (fun s=>axisRadial c s^2)-m^2=gammaMoment k (fun s=>axisRadial c s^2)+((-2*m)*m+m^2*1)
 ring

theorem gamma_variance_nonneg(k:ℕ){c:ℝ}(cp:0<c):0≤gammaVariance k c:=by
 rw [gamma_variance_square k cp]
 exact setIntegral_nonneg measurableSet_Ioi (fun s hs=>mul_nonneg (sq_nonneg _) (gammaWeight_pos k hs).le)

theorem axis_one_two {c:ℝ}(cp:0<c):axisRadial c 2<axisRadial c 1:=by
 rw [axis_radial_eq c (by norm_num),axis_radial_eq c (by norm_num)]
 unfold microscopicKernel
 exact div_lt_div_of_pos_left (by positivity) (by positivity)
   (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide:2≠0))

theorem gamma_variance_positive(k:ℕ){c:ℝ}(cp:0<c):0<gammaVariance k c:=by
 let m:=gammaMoment k (axisRadial c)
 let G:ℝ→ℝ:=fun s=>(axisRadial c s-m)^2*gammaWeight k s
 have P:0<∫s in (1:ℝ)..2,G s:=by
  apply intervalIntegral.integral_pos (by norm_num)
   (by unfold G gammaWeight;exact (((axis_cont cp).sub continuous_const).pow 2).mul (by fun_prop) |>.continuousOn)
  · intro s hs
    exact mul_nonneg (sq_nonneg _) (gammaWeight_pos k (by linarith [hs.1])).le
  · have H:axisRadial c 1≠m∨axisRadial c 2≠m:=by
      by_contra e
      push_neg at e
      have T:=axis_one_two cp
      rw [e.1,e.2] at T
      exact lt_irrefl _ T
    rcases H with h|h
    · exact ⟨1,by norm_num, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (gammaWeight_pos k (by norm_num))⟩
    · exact ⟨2,by norm_num, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (gammaWeight_pos k (by norm_num))⟩
 rw [gamma_variance_square k cp]
 change 0<∫s in Ioi (0:ℝ),G s
 rw [intervalIntegral.integral_of_le (by norm_num: (1:ℝ)≤2)] at P
 apply P.trans_le
 apply setIntegral_mono_set
 · exact ((gamma_axis_square_int k cp).add (((gamma_axis_int k cp).const_mul (-2*m)).add
      ((gamma_weight_integrable k).const_mul (m^2)))).congr
      (by filter_upwards with s;unfold G;simp only [Pi.add_apply];ring)
 · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
   exact mul_nonneg (sq_nonneg _) (gammaWeight_pos k hs).le
 · exact Eventually.of_forall fun s hs=>show 0<s from lt_trans (by norm_num : 0<(1:ℝ)) hs.1

#print axioms gamma_mass
#print axioms gamma_variance_square
#print axioms gamma_variance_positive
end AdS5CFT4.Moduli.LLM.Probe
