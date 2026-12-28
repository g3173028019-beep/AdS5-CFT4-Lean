import AdS5CFT4.Localization.OneBoxPhysicalRemainders

/-! Actual synchronized-scale averaged remainders in the original Weyl
measure. The bound is uniform jointly at t=2πs, including the product.
-/
noncomputable section
open MeasureTheory Real Finset Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.OneBox
open MassLinear MassWilson ChiralQuadratic

def boxCap (N : ℕ) : ℝ := 2*N*(8*N+20)*((N:ℝ)+1)^3
def wilsonCap : ℝ := (4*π)^2
def wilsonSlope : ℝ := 4*π+2

theorem boxCap_nn (N : ℕ) : 0≤boxCap N := by unfold boxCap;positivity

theorem boxDom {N : ℕ} {s : ℝ} (S : |s|≤1) (x : cartan N) :
    |localBoxDiv s x|≤boxCap N * exp (6*size x) := by
  have E := pow_le_pow_left₀ ((rdom_ge_one x).trans' zero_le_one) (rdom_exp x) 3
  rw [mul_pow,←Real.exp_natCast_mul] at E
  refine (localBoxDiv_bound x S).trans ?_
  unfold boxCap
  have K := mul_le_mul_of_nonneg_left E (show 0≤(2:ℝ)*N*(8*N+20) by positivity)
  convert K using 1
  · ring

theorem wilsonDom {N : ℕ} (hN : 0<N) {s : ℝ} (S : |s|≤1) (x : cartan N) :
    |wilsonPhysicalDiv s x|≤wilsonCap*exp (wilsonSlope*size x) := wilsonPhysical_bound hN x S

theorem boxDiv_meas (N : ℕ) (s : ℝ) : Measurable (localBoxDiv (N:=N) s) :=
  ((regular_continuous.measurable.comp (show Measurable (scaled (N:=N) s) by unfold scaled;fun_prop)).sub_const _).div_const _

theorem wilsonDiv_meas (N : ℕ) (s : ℝ) : Measurable (wilsonPhysicalDiv (N:=N) s) :=
  ((trace_meas (N:=N) true (2*π*s)).sub_const _).div_const _

def mean {N : ℕ} (f : cartan N→ℝ) : ℝ := (∫x,f x ∂weylMeasure N)/partition N

theorem mean_limit {N : ℕ} (F : ℝ→cartan N→ℝ) (f : cartan N→ℝ) (c k : ℝ)
    (M : ∀ s,Measurable (F s))
    (B : ∀ s, |s|≤1 → ∀ x, |F s x|≤c*exp (k*size x))
    (L : ∀ x, Tendsto (fun s↦F s x) (𝓝[≠] 0) (𝓝 (f x))) :
    Tendsto (fun s↦mean (F s)) (𝓝[≠] 0) (𝓝 (mean f)) := by
  unfold mean
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence (fun x:cartan N↦c*exp (k*size x))
  · exact Eventually.of_forall (fun s↦(M s).aestronglyMeasurable)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num))] with s S
    exact Eventually.of_forall (fun x↦B s (abs_le.mpr S) x)
  · exact (size_exp N k).const_mul c
  · exact Eventually.of_forall L

theorem mean_box_limit {N : ℕ} (N2 : 2≤N) :
    Tendsto (fun s ↦ mean (localBoxDiv (N:=N) s)) (𝓝[≠] 0) (𝓝 (mean (boxLocalLimit (N:=N)))) :=
  mean_limit _ _ (boxCap N) 6 (boxDiv_meas N) (fun s S x ↦ boxDom S x) (localBoxDiv_limit N2)

theorem mean_wilson_limit {N : ℕ} (hN : 0<N) :
    Tendsto (fun s ↦ mean (wilsonPhysicalDiv (N:=N) s)) (𝓝[≠] 0) (𝓝 (mean (wilsonLocalLimit (N:=N)))) :=
  mean_limit _ _ wilsonCap wilsonSlope (wilsonDiv_meas N)
    (fun s S x ↦ wilsonDom hN S x) (wilsonPhysical_limit hN)

theorem mixed_dom {N : ℕ} (hN : 0<N) {s : ℝ} (S : |s|≤1) (x : cartan N) :
    |wilsonPhysicalDiv s x*localBoxDiv s x|≤wilsonCap*boxCap N*exp ((wilsonSlope+6)*size x) := by
  rw [abs_mul,add_mul,exp_add]
  have E:=mul_le_mul (wilsonDom hN S x) (boxDom S x) (abs_nonneg _)
    (by unfold wilsonCap;positivity : 0≤wilsonCap*exp (wilsonSlope*size x))
  convert E using 1
  ring

theorem mean_joint_limit {N : ℕ} (N2 : 2≤N) :
    Tendsto (fun s ↦ mean (fun x : cartan N ↦ wilsonPhysicalDiv s x*localBoxDiv s x))
      (𝓝[≠] 0) (𝓝 (mean (fun x : cartan N ↦ wilsonLocalLimit x*boxLocalLimit x))) :=
  mean_limit _ _ (wilsonCap*boxCap N) (wilsonSlope+6)
    (fun s ↦ (wilsonDiv_meas N s).mul (boxDiv_meas N s))
    (fun s S x ↦ mixed_dom (by omega:0<N) S x)
    (fun x ↦ (wilsonPhysical_limit (by omega:0<N) x).mul (localBoxDiv_limit N2 x))

theorem div_box_i {N : ℕ} {s : ℝ} (S : |s|≤1) :
    Integrable (localBoxDiv (N:=N) s) (weylMeasure N) :=
  ((size_exp N 6).const_mul (boxCap N)).mono' (boxDiv_meas N s).aestronglyMeasurable
    (Eventually.of_forall (fun x↦boxDom S x))

theorem div_wilson_i {N : ℕ} (hN : 0<N) {s : ℝ} (S : |s|≤1) :
    Integrable (wilsonPhysicalDiv (N:=N) s) (weylMeasure N) :=
  ((size_exp N wilsonSlope).const_mul wilsonCap).mono' (wilsonDiv_meas N s).aestronglyMeasurable
    (Eventually.of_forall (fun x↦wilsonDom hN S x))

theorem div_product_i {N : ℕ} (hN : 0<N) {s : ℝ} (S : |s|≤1) :
    Integrable (fun x : cartan N↦wilsonPhysicalDiv s x*localBoxDiv s x) (weylMeasure N) :=
  ((size_exp N (wilsonSlope+6)).const_mul (wilsonCap*boxCap N)).mono'
    ((wilsonDiv_meas N s).mul (boxDiv_meas N s)).aestronglyMeasurable
    (Eventually.of_forall (fun x↦mixed_dom hN S x))

#print axioms mean_joint_limit
#print axioms div_product_i
end AdS5CFT4.Localization.OneBox
