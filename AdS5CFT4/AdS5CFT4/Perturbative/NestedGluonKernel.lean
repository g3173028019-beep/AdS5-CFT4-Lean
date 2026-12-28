import AdS5CFT4.Perturbative.AFDressedFermiMoments
import AdS5CFT4.Perturbative.BESCuspDressingLeading
import Mathlib.MeasureTheory.Integral.Prod

/-! Tr F^L source effective nested kernel in Rej--Staudacher--Zieme
hep-th/0702151 Eq.(1.9),(4.30),(4.34). The actual fermionic
auxiliary thermal factor replaces the bosonic intermediate
BES factor, with coefficient 4g² rather than 8g². -/
noncomputable section
namespace AdS5CFT4.Perturbative.NestedGluon
open Real MeasureTheory Set Filter BES BES.Cusp AF
open scoped Topology

def Kn (g t s:ℝ):ℝ:=4*g^2*(∫r in Ioi (0:ℝ),r*fermi r*(K1 g t r*K0 g r s))
def fMoment(k:ℕ):ℝ:=∫r in Ioi (0:ℝ),r^k*fermi r

theorem fMoment_nonneg(k:ℕ):0≤fMoment k:=by
  unfold fMoment
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  exact mul_nonneg (pow_nonneg T.le _) (by unfold fermi;positivity)

theorem fMoment_two:fMoment 2=(3/2)*zeta 3:=actual_fermi_second

theorem Kn_integrable(g t s:ℝ):
    IntegrableOn (fun r=>r*fermi r*(K1 g t r*K0 g r s)) (Ioi (0:ℝ)):=by
  apply ((fermi_weight_L1 1).const_mul (1/4)).mono'
  · have FC:Continuous fermi:=by rw [show fermi=Octagon.logistic from funext fermi_to_logistic];exact Octagon.logistic_cont
    have A:Continuous (fun r:ℝ=>r*fermi r):=continuous_id.mul FC
    exact (A.mul ((K1_right_cont g t).mul (K0_left_cont g s))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r R
    have P:0≤r*fermi r:=mul_nonneg R.le (by unfold fermi;positivity)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg P,abs_mul,pow_one]
    have B:|K1 g t r| * |K0 g r s|≤1/4:=
      (mul_le_mul (K1_bound _ _ _) (K0_bound _ _ _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_left B P).trans_eq (by ring)

theorem Kn_bound(g t s:ℝ):|Kn g t s|≤g^2*fMoment 1:=by
  have E:∀ᵐ r:ℝ ∂volume.restrict (Ioi 0),‖r*fermi r*(K1 g t r*K0 g r s)‖≤(1/4)*(r^1*fermi r):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r R
    have P:0≤r*fermi r:=mul_nonneg R.le (by unfold fermi;positivity)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg P,abs_mul,pow_one]
    have B:|K1 g t r| * |K0 g r s|≤1/4:=
      (mul_le_mul (K1_bound _ _ _) (K0_bound _ _ _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_left B P).trans_eq (by ring)
  have H:=norm_integral_le_of_norm_le ((fermi_weight_L1 1).const_mul (1/4)) E
  rw [Real.norm_eq_abs,integral_const_mul] at H
  unfold Kn fMoment
  rw [abs_mul,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring)

theorem Kn_zero_left(g s:ℝ):Kn g 0 s=0:=by simp [Kn,K1_zero_left]

theorem Kn_cont(g:ℝ):Continuous (fun p:ℝ×ℝ=>Kn g p.1 p.2):=by
  unfold Kn
  apply Continuous.const_mul
  apply MeasureTheory.continuous_of_dominated (bound:=fun r:ℝ=>(1/4)*(r^1*fermi r))
  · intro p
    exact (Kn_integrable g p.1 p.2).aestronglyMeasurable
  · intro p
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r R
    have P:0≤r*fermi r:=mul_nonneg R.le (by unfold fermi;positivity)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg P,abs_mul,pow_one]
    have B:|K1 g p.1 r| * |K0 g r p.2|≤1/4:=
      (mul_le_mul (K1_bound _ _ _) (K0_bound _ _ _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_left B P).trans_eq (by ring)
  · exact (fermi_weight_L1 1).const_mul _
  · apply ae_of_all
    intro r
    exact continuous_const.mul (((K1_left_cont g r).comp continuous_fst).mul ((K0_right_cont g r).comp continuous_snd))

def Kact (K:ℝ→ℝ→ℝ)(ρ:ℝ→ℝ)(t:ℝ):ℝ:=∫s in Ioi (0:ℝ),K t s*ρ s

theorem Kact_L1 {K:ℝ→ℝ→ℝ}(C:Continuous (fun p:ℝ×ℝ=>K p.1 p.2))
    (B:ℝ)(H:∀ t s,|K t s|≤B){ρ:ℝ→ℝ}(R:IntegrableOn ρ (Ioi 0))(t:ℝ):
    IntegrableOn (fun s=>K t s*ρ s) (Ioi 0):=by
  apply (R.norm.const_mul B).mono'
  · exact (C.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul R.aestronglyMeasurable
  · apply ae_of_all
    intro s
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (H t s) (norm_nonneg _)

theorem Kact_bound {K:ℝ→ℝ→ℝ}(B:ℝ)(H:∀ t s,|K t s|≤B){ρ:ℝ→ℝ}(R:IntegrableOn ρ (Ioi 0))(t:ℝ):
    |Kact K ρ t|≤B*(∫s in Ioi (0:ℝ),‖ρ s‖):=by
  unfold Kact
  have E:∀ᵐ s:ℝ ∂volume.restrict (Ioi 0),‖K t s*ρ s‖≤B*‖ρ s‖:=ae_of_all _ (fun s=>by
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (H t s) (norm_nonneg _))
  have J:=norm_integral_le_of_norm_le (R.norm.const_mul B) E
  rwa [Real.norm_eq_abs,integral_const_mul] at J

theorem Kact_cont {K:ℝ→ℝ→ℝ}(C:Continuous (fun p:ℝ×ℝ=>K p.1 p.2))
    (B:ℝ)(H:∀ t s,|K t s|≤B){ρ:ℝ→ℝ}(R:IntegrableOn ρ (Ioi 0)):
    Continuous (Kact K ρ):=by
  unfold Kact
  apply MeasureTheory.continuous_of_dominated (bound:=fun s=>B*‖ρ s‖)
  · intro t
    exact (Kact_L1 C B H R t).aestronglyMeasurable
  · intro t
    exact ae_of_all _ (fun s=>by rw [norm_mul,Real.norm_eq_abs];exact mul_le_mul_of_nonneg_right (H t s) (norm_nonneg _))
  · exact R.norm.const_mul _
  · exact ae_of_all _ (fun s=>(C.comp (continuous_id.prodMk continuous_const)).mul continuous_const)

#print axioms Kn_bound
#print axioms Kn_cont
#print axioms Kact_L1
end AdS5CFT4.Perturbative.NestedGluon
