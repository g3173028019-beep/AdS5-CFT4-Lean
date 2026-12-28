import AdS5CFT4.Localization.JointHermiteGapModes
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Genuine first and second resolvent derivatives under a finite measure
A reusable analytic lemma for the conditional rectangle Hessian:
both r(y,z)=y/(y+z) and r² enter. The hypotheses are the actual
nonnegative random variable with its first and second moments;
the derivative bounds are uniform on every positive lower-y
interval, not a presumed differentiability of a formal integral.
-/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.InstantonResolvent
def r(y z:ℝ):ℝ:=y/(y+z)
def r1(y z:ℝ):ℝ:=z/(y+z)^2
def r2(y z:ℝ):ℝ:= -2*z/(y+z)^3
def F(a b y z:ℝ):ℝ:=a*r y z+b*(r y z)^2
def F1(a b y z:ℝ):ℝ:=a*r1 y z+2*b*r y z*r1 y z
def F2(a b y z:ℝ):ℝ:=a*r2 y z+2*b*((r1 y z)^2+r y z*r2 y z)

theorem dr{y z:ℝ}(Y:0 < y)(Z:0 ≤ z):HasDerivAt (fun t↦r t z) (r1 y z) y:=by
  have H:y+z≠0:=by positivity
  apply ((hasDerivAt_id' y).div ((hasDerivAt_id' y).add_const z) H).congr_deriv
  unfold r1
  ring
theorem dr1{y z:ℝ}(Y:0 < y)(Z:0 ≤ z):HasDerivAt (fun t↦r1 t z) (r2 y z) y:=by
  have H:y+z≠0:=by positivity
  apply ((hasDerivAt_const y z).div (((hasDerivAt_id' y).add_const z).pow 2) (pow_ne_zero _ H)).congr_deriv
  simp only [Pi.pow_apply]
  unfold r2
  field_simp [H]
  ring
theorem dF(a b:ℝ){y z:ℝ}(Y:0 < y)(Z:0 ≤ z):HasDerivAt (fun t↦F a b t z) (F1 a b y z) y:=by
  apply (((dr Y Z).const_mul a).add (((dr Y Z).pow 2).const_mul b)).congr_deriv
  unfold F1
  ring
theorem dF1(a b:ℝ){y z:ℝ}(Y:0 < y)(Z:0 ≤ z):HasDerivAt (fun t↦F1 a b t z) (F2 a b y z) y:=by
  apply (((dr1 Y Z).const_mul a).add (((dr Y Z).const_mul (2*b)).mul (dr1 Y Z))).congr_deriv
  unfold F2
  ring

theorem r_bounds{y z l:ℝ}(L:0 < l)(Y:l≤y)(Z:0 ≤ z):
    0 ≤ r y z ∧ r y z≤1 ∧ 0 ≤ r1 y z ∧ r1 y z≤z/l^2 ∧ |r2 y z|≤2*z/l^3:=by
  have Y':0 < y:=L.trans_le Y
  have P:l≤y+z:=by linarith
  unfold r r1 r2
  refine ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith),
    by positivity,by gcongr,?_⟩
  rw [abs_div,abs_of_nonpos (by nlinarith : -2*z≤0),abs_of_pos (by positivity)]
  rw [neg_mul,neg_neg]
  gcongr

def bound0(a b:ℝ):ℝ:=|a| + |b|
def bound1(a b l z:ℝ):ℝ:=(|a| + 2*|b|)*(z/l^2)
def bound2(a b l z:ℝ):ℝ:=|a| *(2*z/l^3)+2*|b| *(z^2/l^4+2*z/l^3)

theorem F_bound(a b:ℝ){y z l:ℝ}(L:0 < l)(Y:l≤y)(Z:0 ≤ z):
    |F a b y z|≤bound0 a b:=by
  obtain ⟨R,T,S,V,W⟩:=r_bounds L Y Z
  unfold F bound0
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg R,abs_of_nonneg (sq_nonneg (r y z))]
  have Q:r y z^2≤1:=by nlinarith [mul_nonneg R (sub_nonneg.mpr T)]
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_left T (abs_nonneg a))
    (by simpa using mul_le_mul_of_nonneg_left Q (abs_nonneg b))

theorem F1_bound(a b:ℝ){y z l:ℝ}(L:0 < l)(Y:l≤y)(Z:0 ≤ z):
    |F1 a b y z|≤bound1 a b l z:=by
  obtain ⟨R,T,S,V,W⟩:=r_bounds L Y Z
  unfold F1 bound1
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg R,abs_of_nonneg S,abs_of_nonneg (by norm_num:0 ≤ (2:ℝ))]
  calc
    _≤|a| *(z/l^2)+2*|b| *1*(z/l^2):=by gcongr
    _=_:=by ring

theorem F2_bound(a b:ℝ){y z l:ℝ}(L:0 < l)(Y:l≤y)(Z:0 ≤ z):
    |F2 a b y z|≤bound2 a b l z:=by
  obtain ⟨R,T,S,V,W⟩:=r_bounds L Y Z
  unfold F2 bound2
  have E:|(r1 y z)^2+r y z*r2 y z|≤z^2/l^4+2*z/l^3:=by
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (sq_nonneg (r1 y z)),abs_mul,abs_of_nonneg R]
    have B:(r1 y z)^2≤(z/l^2)^2:=pow_le_pow_left₀ S V _
    rw [div_pow,←pow_mul] at B
    have C:r y z*|r2 y z|≤1*(2*z/l^3):=
      mul_le_mul T W (abs_nonneg _) zero_le_one
    simpa using add_le_add B C
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg (by norm_num:0 ≤ (2:ℝ))]
  exact add_le_add (mul_le_mul_of_nonneg_left W (abs_nonneg a))
    (mul_le_mul_of_nonneg_left E (show 0 ≤ 2*|b| by positivity))

section
variable {α:Type*}[MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ] (z:α→ℝ)
variable (Z:Measurable z) (Z0:∀x,0≤z x)
variable (I1:Integrable z μ) (I2:Integrable (fun x↦(z x)^2) μ)

include Z Z0 in
theorem F_int(a b:ℝ){y:ℝ}(Y:0 < y):Integrable (fun x↦F a b y (z x)) μ:=by
  have M:Measurable (F a b y):=by unfold F r;fun_prop
  apply (integrable_const (bound0 a b)).mono' (M.comp Z).aestronglyMeasurable
  exact Eventually.of_forall (fun x↦F_bound a b Y le_rfl (Z0 x))

include Z Z0 I1 in
theorem F1_int(a b:ℝ){y:ℝ}(Y:0 < y):Integrable (fun x↦F1 a b y (z x)) μ:=by
  have M:Measurable (F1 a b y):=by unfold F1 r r1;fun_prop
  have J:Integrable (fun x↦bound1 a b y (z x)) μ:=by
    unfold bound1
    exact (I1.div_const _).const_mul _
  apply J.mono' (M.comp Z).aestronglyMeasurable
  exact Eventually.of_forall (fun x↦F1_bound a b Y le_rfl (Z0 x))

include I1 I2 in
theorem F2_dom_integrable(a b l:ℝ):Integrable (fun x↦bound2 a b l (z x)) μ:=by
  unfold bound2
  exact (((I1.const_mul 2).div_const _).const_mul _).add
    (((I2.div_const _).add ((I1.const_mul 2).div_const _)).const_mul _)
include Z Z0 I1 I2 in
theorem F2_int(a b:ℝ){y:ℝ}(Y:0 < y):Integrable (fun x↦F2 a b y (z x)) μ:=by
  have M:Measurable (F2 a b y):=by unfold F2 r r1 r2;fun_prop
  apply (F2_dom_integrable μ z I1 I2 a b y).mono' (M.comp Z).aestronglyMeasurable
  exact Eventually.of_forall (fun x↦F2_bound a b Y le_rfl (Z0 x))

def avg(a b y:ℝ):ℝ:=∫x,F a b y (z x) ∂μ
def avg1(a b y:ℝ):ℝ:=∫x,F1 a b y (z x) ∂μ
def avg2(a b y:ℝ):ℝ:=∫x,F2 a b y (z x) ∂μ

include Z Z0 I1 in
theorem avg_deriv(a b:ℝ){y:ℝ}(Y:0 < y):HasDerivAt (avg μ z a b) (avg1 μ z a b y) y:=by
  let l:=y/2
  have L:0 < l:=by unfold l;positivity
  have D:Integrable (fun x↦bound1 a b l (z x)) μ:=by
    unfold bound1
    exact (I1.div_const _).const_mul _
  have M(t:ℝ):Measurable (F a b t):=by unfold F r;fun_prop
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t x↦F a b t (z x)) (F':=fun t x↦F1 a b t (z x))
    (Ici_mem_nhds (show l<y by unfold l;linarith))
    (Eventually.of_forall (fun t↦((M t).comp Z).aestronglyMeasurable))
    (F_int μ z Z Z0 a b Y) (F1_int μ z Z Z0 I1 a b Y).aestronglyMeasurable
    (Eventually.of_forall (fun x t (ht:t∈Ici l)↦F1_bound a b L ht (Z0 x))) D
    (Eventually.of_forall (fun x t (ht:t∈Ici l)↦dF a b (L.trans_le ht) (Z0 x)))).2

include Z Z0 I1 I2 in
theorem avg1_deriv(a b:ℝ){y:ℝ}(Y:0 < y):HasDerivAt (avg1 μ z a b) (avg2 μ z a b y) y:=by
  let l:=y/2
  have L:0 < l:=by unfold l;positivity
  have D:=F2_dom_integrable μ z I1 I2 a b l
  have M(t:ℝ):Measurable (F1 a b t):=by unfold F1 r r1;fun_prop
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t x↦F1 a b t (z x)) (F':=fun t x↦F2 a b t (z x))
    (Ici_mem_nhds (show l<y by unfold l;linarith))
    (Eventually.of_forall (fun t↦((M t).comp Z).aestronglyMeasurable))
    (F1_int μ z Z Z0 I1 a b Y) (F2_int μ z Z Z0 I1 I2 a b Y).aestronglyMeasurable
    (Eventually.of_forall (fun x t (ht:t∈Ici l)↦F2_bound a b L ht (Z0 x))) D
    (Eventually.of_forall (fun x t (ht:t∈Ici l)↦dF1 a b (L.trans_le ht) (Z0 x)))).2
end

#print axioms dF
#print axioms dF1
#print axioms avg_deriv
#print axioms avg1_deriv
end AdS5CFT4.Localization.InstantonResolvent
