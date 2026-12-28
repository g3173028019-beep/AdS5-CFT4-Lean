import AdS5CFT4.Localization.DefectQuarticTopRaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
/-! # Global L¹ control of the original separated projected contact
This prevents interpreting a totalized iterated integral of a
nonintegrable expression as a Witten diagram. For w=z²>0,
the positive base w/(ABC) is globally ≤5/(1+x²+w)^2 by
selecting the two separated denominators. Every differentiated
correction is bounded by a squared-distance identity. The
whole original signed projected contact is dominated by
85/[(1+x²)(1+z²)], integrable on the actual half-plane measure.
-/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticDomination
open DefectQuarticTopRaw

def G(w x:ℝ):ℝ:=1+x^2+w

theorem base_bound {w:ℝ}(W:0<w)(x:ℝ):
    0≤base w x ∧base w x≤5/(G w x)^2:=by
  obtain ⟨A0,M0,C0⟩:=denominators W x
  have G0:0<G w x:=by unfold G;positivity
  have hA:w≤A w x:=by unfold A;exact le_add_of_nonneg_left (sq_nonneg _)
  have hM:w≤M w x:=by unfold M;exact le_add_of_nonneg_left (sq_nonneg _)
  have hC:w≤rightDen w x:=by unfold rightDen;exact le_add_of_nonneg_left (sq_nonneg _)
  have gM:1/2≤|x|→G w x/5≤M w x:=by
    intro K
    have Z:1/4≤x^2:=by nlinarith only [sq_abs x,mul_nonneg (sub_nonneg.mpr K) (show 0≤|x|+1/2 by positivity)]
    unfold G M;nlinarith
  have H:(G w x)*(G w x/5)*w≤A w x*M w x*rightDen w x:=by
    by_cases P:0≤x
    · have EA:G w x≤A w x:=by unfold G A;nlinarith
      by_cases L:1/2≤x
      · have EM:=gM (by rwa [abs_of_nonneg P])
        exact mul_le_mul (mul_le_mul EA EM (by positivity) A0.le) hC W.le (by positivity)
      · have EC:G w x/5≤rightDen w x:=by
          unfold G rightDen
          have J:0≤1/2-x:=by linarith
          nlinarith only [mul_nonneg (show 0≤1-2*x by linarith) (show 0≤4-2*x by linarith),W.le]
        calc G w x*(G w x/5)*w=(G w x*w)*(G w x/5):=by ring
          _≤(A w x*M w x)*rightDen w x:=mul_le_mul (mul_le_mul EA hM W.le A0.le) EC (by positivity) (by positivity)
    · have X:x<0:=lt_of_not_ge P
      have EC:G w x≤rightDen w x:=by unfold G rightDen;nlinarith
      by_cases L:x≤ -1/2
      · have EM:=gM (by rw [abs_of_neg X];linarith)
        calc G w x*(G w x/5)*w=(w*(G w x/5))*G w x:=by ring
          _≤(A w x*M w x)*rightDen w x:=mul_le_mul (mul_le_mul hA EM (by positivity) A0.le) EC (by positivity) (by positivity)
      · have EA:G w x/5≤A w x:=by
          unfold G A
          have J:0≤x+1/2:=by linarith
          nlinarith only [mul_nonneg (show 0≤1+2*x by linarith) (show 0≤4+2*x by linarith),W.le]
        calc G w x*(G w x/5)*w=((G w x/5)*w)*G w x:=by ring
          _≤(A w x*M w x)*rightDen w x:=mul_le_mul (mul_le_mul EA hM W.le A0.le) EC (by positivity) (by positivity)
  refine ⟨by unfold base;positivity,?_⟩
  unfold base
  apply (div_le_iff₀ (mul_pos (mul_pos A0 M0) C0)).2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos G0)).2
  nlinarith only [H]

theorem correction_bounds {w:ℝ}(W:0<w)(x:ℝ):
    w/(A w x*M w x)≤1 ∧ w/(M w x*rightDen w x)≤1 ∧
    4*w/(A w x*rightDen w x)≤1 ∧w/A w x≤1 ∧w/M w x≤1 ∧w/rightDen w x≤1:=by
  obtain ⟨A0,M0,C0⟩:=denominators W x
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply (div_le_iff₀ (mul_pos A0 M0)).2
    have E:A w x*M w x-w=(w+(x+1)*x)^2:=by unfold A M;ring
    linarith [sq_nonneg (w+(x+1)*x)]
  · apply (div_le_iff₀ (mul_pos M0 C0)).2
    have E:M w x*rightDen w x-w=(w+x*(x-1))^2:=by unfold M rightDen;ring
    linarith [sq_nonneg (w+x*(x-1))]
  · apply (div_le_iff₀ (mul_pos A0 C0)).2
    have E:A w x*rightDen w x-4*w=(w+(x+1)*(x-1))^2:=by unfold A rightDen;ring
    linarith [sq_nonneg (w+(x+1)*(x-1))]
  · apply (div_le_iff₀ A0).2;unfold A;nlinarith [sq_nonneg (x+1)]
  · apply (div_le_iff₀ M0).2;unfold M;nlinarith [sq_nonneg x]
  · apply (div_le_iff₀ C0).2;unfold rightDen;nlinarith [sq_nonneg (x-1)]

theorem absolute_bound {w:ℝ}(W:0<w)(x:ℝ):
    |rational w x|≤85/(G w x)^2:=by
  have H:=base_bound W x
  obtain ⟨A0,M0,C0⟩:=denominators W x
  obtain ⟨J1,J2,J3,J4,J5,J6⟩:=correction_bounds W x
  have L:0≤w*(1/(A w x*M w x)+1/rightDen w x+1/A w x+1/(M w x*rightDen w x)):=by positivity
  have U:w*(1/(A w x*M w x)+1/rightDen w x+1/A w x+1/(M w x*rightDen w x))≤4:=by
    calc _=w/(A w x*M w x)+w/rightDen w x+w/A w x+w/(M w x*rightDen w x):=by ring
      _≤4:=by linarith
  have E:|9/2-5/2*w*(1/(A w x*M w x)+1/rightDen w x+1/A w x+1/(M w x*rightDen w x))
     -4*w/(A w x*rightDen w x)-w/M w x|≤17:=by
    apply abs_le.mpr
    have K:0≤4*w/(A w x*rightDen w x):=by positivity
    have N:0≤w/M w x:=by positivity
    constructor <;>linarith
  unfold rational
  rw [abs_mul,abs_of_nonneg H.1]
  calc base w x*|9/2-5/2*w*(1/(A w x*M w x)+1/rightDen w x+1/A w x+1/(M w x*rightDen w x))
      -4*w/(A w x*rightDen w x)-w/M w x|≤base w x*17:=mul_le_mul_of_nonneg_left E H.1
    _≤(5/(G w x)^2)*17:=mul_le_mul_of_nonneg_right H.2 (by norm_num)
    _=85/(G w x)^2:=by ring

theorem product_bound {z:ℝ}(Z:0<z)(x:ℝ):
    |original z x|≤85*((1+z^2)⁻¹*(1+x^2)⁻¹):=by
  rw [literal_projection Z]
  apply (absolute_bound (sq_pos_of_pos Z) x).trans
  have P:0<1+z^2:=by positivity
  have Q:0<1+x^2:=by positivity
  have R:0<G (z^2) x:=by unfold G;positivity
  have E:(1+z^2)*(1+x^2)≤(G (z^2) x)^2:=by
    unfold G;nlinarith only [sq_nonneg z,sq_nonneg x,sq_nonneg (z^2),sq_nonneg (x^2),mul_nonneg (sq_nonneg z) (sq_nonneg x)]
  rw [←mul_inv,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos P Q) E

def μ:Measure (ℝ×ℝ):=(volume.restrict (Ioi (0:ℝ))).prod volume

theorem actual_L1:Integrable (fun p:ℝ×ℝ ↦original p.1 p.2) μ:=by
  have F:Integrable (fun p:ℝ×ℝ ↦(1+p.1^2)⁻¹*(1+p.2^2)⁻¹) μ:=
    integrable_inv_one_add_sq.integrableOn.mul_prod integrable_inv_one_add_sq
  have R: Measurable (fun p:ℝ×ℝ ↦rational (p.1^2) p.2):=by unfold rational base A M rightDen;fun_prop
  have P:∀ᵐ p ∂μ,0<p.1:=by
    unfold μ
    have H:MeasurableSet {p:ℝ×ℝ|0<p.1}:=by
      change MeasurableSet (Prod.fst ⁻¹' Ioi (0:ℝ))
      exact measurableSet_Ioi.preimage measurable_fst
    apply (Measure.ae_prod_iff_ae_ae H).2
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z Z
    exact Filter.Eventually.of_forall (fun x ↦Z.out)
  have E:(fun p:ℝ×ℝ ↦original p.1 p.2)=ᵐ[μ](fun p:ℝ×ℝ ↦rational (p.1^2) p.2):=by
    filter_upwards [P] with p Z
    exact literal_projection Z _
  apply ((F.const_mul 85).mono' (R.aestronglyMeasurable.congr E.symm)) 
  filter_upwards [P] with p Z
  rw [Real.norm_eq_abs]
  exact product_bound Z p.2

#print axioms base_bound
#print axioms absolute_bound
#print axioms actual_L1
end AdS5CFT4.Localization.DefectQuarticDomination
