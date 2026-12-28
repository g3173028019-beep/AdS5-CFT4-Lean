import AdS5CFT4.Localization.DefectQuarticDynamic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
/-! # General separated non-topological channel is genuinely L¹
The constants depend on χ's strictly positive separation
min(χ,1−χ). No uniform coincident-point limit is claimed.
At least two shifted denominators are bounded below by a fixed
positive multiple of 1+x²+z², and the gradient correction terms
are bounded by exact squared-distance identities.
-/
open Real Set Filter MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticDynamicDom
open DefectQuarticDynamic

def eps(t:ℝ):ℝ:=min t (1-t)
def k(t:ℝ):ℝ:=(eps t)^2/16
def g(x z:ℝ):ℝ:=1+x^2+z^2
def base(t z x:ℝ):ℝ:=z^2/(D x z*D (x-t) z*D (x-1) z)
theorem eps_pos{t:ℝ}(T0:0<t)(T1:t<1):0<eps t:=lt_min T0 (sub_pos.mpr T1)
theorem eps_le{t:ℝ}(T1:t<1):eps t≤1:=(min_le_left _ _).trans T1.le
theorem k_pos{t:ℝ}(T0:0<t)(T1:t<1):0<k t:=by unfold k;positivity [eps_pos T0 T1]
theorem k_bound{t:ℝ}(T0:0<t)(T1:t<1):k t≤1/16:=by
  unfold k
  have E:=eps_pos T0 T1
  have F:=eps_le T1
  nlinarith [mul_nonneg (sub_nonneg.mpr F) (show 0≤1+eps t by linarith)]
theorem D_pos{z:ℝ}(Z:0<z)(a:ℝ):0<D a z:=by unfold D;positivity
theorem D_lower(a z:ℝ):z^2≤D a z:=by unfold D;linarith [sq_nonneg a]

theorem separated{t v x z:ℝ}(T0:0<t)(T1:t<1)(V0:0≤v)(V1:v≤1)(H:eps t/2≤|x-v|):
    k t*g x z≤D (x-v) z:=by
  have E:=eps_pos T0 T1
  have P:0<k t:=k_pos T0 T1
  have K:=k_bound T0 T1
  have S:3*k t≤(3/4)*(x-v)^2:=by
    unfold k
    nlinarith only [sq_abs (x-v),mul_nonneg (sub_nonneg.mpr H) (show 0≤|x-v|+eps t/2 by positivity [E])]
  have M:k t*(2*(x-v)^2)≤(1/8)*(x-v)^2:=by
    calc k t*(2*(x-v)^2)=2*k t*(x-v)^2:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (x-v))
  have Q:k t*z^2≤z^2:=by
    simpa using mul_le_mul_of_nonneg_right (show k t≤1 by linarith) (sq_nonneg z)
  have X:x^2≤2*(x-v)^2+2:=by nlinarith [sq_nonneg (x-2*v),mul_nonneg V0 (sub_nonneg.mpr V1)]
  calc k t*g x z ≤ k t*(3+2*(x-v)^2+z^2):=
       mul_le_mul_of_nonneg_left (by unfold g;linarith) P.le
    _ ≤ D (x-v) z:=by unfold D;nlinarith only [S,M,Q,sq_nonneg (x-v)]

theorem base_bound{t z:ℝ}(T0:0<t)(T1:t<1)(Z:0<z)(x:ℝ):
    0≤base t z x ∧base t z x≤1/((k t)^2*(g x z)^2):=by
  have A:=D_pos Z x;have B:=D_pos Z (x-t);have C:=D_pos Z (x-1)
  have G:0<k t*g x z:=by positivity [k_pos T0 T1,show 0<g x z by unfold g;positivity]
  have H:(k t*g x z)^2*z^2≤D x z*D (x-t) z*D (x-1) z:=by
    have L:eps t≤t:=min_le_left _ _
    have R:eps t≤1-t:=min_le_right _ _
    by_cases X:x≤t/2
    · have B1:=separated (z:=z) T0 T1 T0.le T1.le (show eps t/2≤|x-t| by rw [abs_of_nonpos (by linarith)];linarith)
      have C1:=separated (z:=z) T0 T1 (by norm_num:0≤(1:ℝ)) le_rfl (show eps t/2≤|x-1| by rw [abs_of_nonpos (by linarith)];linarith)
      calc _=z^2*((k t*g x z)*(k t*g x z)):=by ring
        _≤D x z*(D (x-t) z*D (x-1) z):=mul_le_mul (D_lower x z) (mul_le_mul B1 C1 G.le B.le) (by positivity) A.le
        _=_:=by ring
    · by_cases Y:(1+t)/2≤x
      · have A1:=separated (z:=z) T0 T1 (by norm_num:0≤(0:ℝ)) (by norm_num: (0:ℝ)≤1) (show eps t/2≤|x-0| by rw [abs_of_nonneg (by linarith)];linarith)
        have B1:=separated (z:=z) T0 T1 T0.le T1.le (show eps t/2≤|x-t| by rw [abs_of_nonneg (by linarith)];linarith)
        calc _ ≤ (D (x-0) z*D (x-t) z)*D (x-1) z:=by
              apply mul_le_mul _ (D_lower (x-1) z) (sq_nonneg _) (mul_nonneg (D_pos Z (x-0)).le B.le)
              rw [sq]
              exact mul_le_mul A1 B1 G.le (D_pos Z (x-0)).le
          _=_:=by simp
      · have A1:=separated (z:=z) T0 T1 (by norm_num:0≤(0:ℝ)) (by norm_num:(0:ℝ)≤1) (show eps t/2≤|x-0| by rw [abs_of_nonneg (by linarith)];linarith)
        have C1:=separated (z:=z) T0 T1 (by norm_num:0≤(1:ℝ)) le_rfl (show eps t/2≤|x-1| by rw [abs_of_nonpos (by linarith)];linarith)
        calc _=(k t*g x z)*z^2*(k t*g x z):=by ring
          _≤(D (x-0) z*D (x-t) z)*D (x-1) z:=by
              exact mul_le_mul (mul_le_mul A1 (D_lower (x-t) z) (sq_nonneg _) (D_pos Z (x-0)).le)
                C1 G.le (mul_nonneg (D_pos Z (x-0)).le B.le)
          _=_:=by simp
  unfold base
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ (mul_pos (mul_pos A B) C)).mpr
  rw [div_mul_eq_mul_div,one_mul]
  apply (le_div_iff₀ (show 0<(k t)^2*(g x z)^2 by have :=sq_pos_of_pos G;rw [mul_pow] at this;exact this)).mpr
  calc z^2*((k t)^2*(g x z)^2)=(k t*g x z)^2*z^2:=by ring
    _≤_:=by simpa using H

theorem distance_bound{z:ℝ}(Z:0<z)(a b:ℝ):
    0≤(a-b)^2*z^2/(D a z*D b z) ∧(a-b)^2*z^2/(D a z*D b z)≤1:=by
  refine ⟨by positivity [D_pos Z a,D_pos Z b],?_⟩
  apply (div_le_iff₀ (mul_pos (D_pos Z a) (D_pos Z b))).mpr
  unfold D;nlinarith only [sq_nonneg (z^2+a*b)]
def bracket(t z x:ℝ):ℝ:=3-2*(z^2/(D x z*D (x-1) z)+z^2/D (x-t) z+z^2/D x z+
  (1-t)^2*z^2/(D (x-t) z*D (x-1) z))+8*(1-t)*z^4/(D x z*D (x-t) z*D (x-1) z)
theorem raw_factor(t z x:ℝ):raw t x (x-t) (x-1) z=base t z x*bracket t z x:=by
  unfold raw base bracket; simp only [div_eq_mul_inv,mul_inv,←inv_pow] <;>ring
theorem abs_bracket{t z:ℝ}(T0:0<t)(T1:t<1)(Z:0<z)(x:ℝ):|bracket t z x|≤19:=by
  have A:=D_pos Z x;have B:=D_pos Z (x-t);have C:=D_pos Z (x-1)
  have J:=distance_bound Z x (x-1)
  simp only [show x-(x-1)=1 by ring,one_pow,one_mul] at J
  have K:=distance_bound Z (x-t) (x-1)
  rw [show x-t-(x-1)=1-t by ring] at K
  have M:0≤z^2/D (x-t) z ∧z^2/D (x-t) z≤1:=⟨by positivity,(div_le_one B).mpr (D_lower (x-t) z)⟩
  have N:0≤z^2/D x z ∧z^2/D x z≤1:=⟨by positivity,(div_le_one A).mpr (D_lower x z)⟩
  have P:0≤8*(1-t)*z^4/(D x z*D (x-t) z*D (x-1) z) ∧
    8*(1-t)*z^4/(D x z*D (x-t) z*D (x-1) z)≤8:=by
    refine ⟨by positivity,?_⟩
    calc _=8*((1-t)*(z^2/(D x z*D (x-1) z)*(z^2/D (x-t) z))):=by simp only [div_eq_mul_inv,mul_inv] <;>ring
      _≤8*(1*1):=mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by
            simpa using mul_le_mul J.2 M.2 M.1 (by norm_num:0≤(1:ℝ))) (by positivity) (by norm_num)) (by norm_num)
      _=8:=by ring
  unfold bracket;exact abs_le.mpr ⟨by linarith [J.1,J.2,K.1,K.2,M.1,M.2,N.1,N.2,P.1],by linarith [J.1,K.1,M.1,N.1,P.2]⟩

theorem absolute_bound{t z:ℝ}(T0:0<t)(T1:t<1)(Z:0<z)(x:ℝ):
    |original t z x|≤(19/(k t)^2)*((1+x^2)⁻¹*(1+z^2)⁻¹):=by
  rw [literal_channel Z,raw_factor,abs_mul,abs_of_nonneg (base_bound T0 T1 Z x).1]
  have G:0<g x z:=by unfold g;positivity
  have E:(1+x^2)*(1+z^2)≤(g x z)^2:=by unfold g;nlinarith [sq_nonneg x,sq_nonneg z,sq_nonneg (x^2),sq_nonneg (z^2),mul_nonneg (sq_nonneg x) (sq_nonneg z)]
  calc _≤base t z x*19:=mul_le_mul_of_nonneg_left (abs_bracket T0 T1 Z x) (base_bound T0 T1 Z x).1
    _≤1/((k t)^2*(g x z)^2)*19:=mul_le_mul_of_nonneg_right (base_bound T0 T1 Z x).2 (by norm_num)
    _=19/(k t)^2/(g x z)^2:=by simp only [div_eq_mul_inv,mul_inv] <;>ring
    _≤19/(k t)^2/((1+x^2)*(1+z^2)):=div_le_div_of_nonneg_left (by positivity) (by positivity) E
    _=_:=by simp only [div_eq_mul_inv,mul_inv] <;>ring

def μ:Measure (ℝ×ℝ):=volume.prod (volume.restrict (Ioi (0:ℝ)))
theorem actual_L1{t:ℝ}(T0:0<t)(T1:t<1):
    Integrable (fun p:ℝ×ℝ ↦original t p.2 p.1) μ:=by
  have F:Integrable (fun p:ℝ×ℝ ↦(1+p.1^2)⁻¹*(1+p.2^2)⁻¹) μ:=
    integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq.integrableOn
  have R:Measurable (fun p:ℝ×ℝ ↦raw t p.1 (p.1-t) (p.1-1) p.2):=by unfold raw D;fun_prop
  have P:∀ᵐ p ∂μ,0<p.2:=by
    unfold μ
    have H:MeasurableSet {p:ℝ×ℝ|0<p.2}:=by
      change MeasurableSet (Prod.snd ⁻¹' Ioi (0:ℝ))
      exact measurableSet_Ioi.preimage measurable_snd
    apply (Measure.ae_prod_iff_ae_ae H).2
    exact Filter.Eventually.of_forall (fun x ↦(ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono (fun z Z ↦mem_Ioi.mp Z))
  have E:(fun p:ℝ×ℝ ↦original t p.2 p.1)=ᵐ[μ](fun p:ℝ×ℝ ↦raw t p.1 (p.1-t) (p.1-1) p.2):=by
    filter_upwards [P] with p Z;exact literal_channel Z t p.1
  apply ((F.const_mul (19/(k t)^2)).mono' (R.aestronglyMeasurable.congr E.symm))
  filter_upwards [P] with p Z
  rw [Real.norm_eq_abs];exact absolute_bound T0 T1 Z p.1
#print axioms actual_L1
end AdS5CFT4.Localization.DefectQuarticDynamicDom
