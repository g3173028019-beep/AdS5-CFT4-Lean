import AdS5CFT4.Localization.MagneticMassRoot
import AdS5CFT4.Localization.MatrixStein
import AdS5CFT4.Localization.InverseGapRegularAE
/-! # Actual rescaled minuscule magnetic Weyl measure (theta=0)
The neutral roots retain their Vandermonde and each incident root has
the shifted north/south factor (a_i-a_j)^2+1/4. The common small-s power
of the neutral Vandermonde cancels in a normalized expectation.
The ambient Cartan Gaussian is the original product measure; it is
not the ordinary full Vandermonde Gaussian for a magnetic insertion. -/
open Real Finset MeasureTheory Filter MvPolynomial
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.MagneticMassMeasure
open MagneticMassRoot

def others {N:ℕ}(a:Fin N) := (univ:Finset (Fin N)).erase a
def neutral {N:ℕ}(a:Fin N) := (others a).offDiag.filter (fun p:Fin N×Fin N↦p.1<p.2)
def gap {N:ℕ}(x:cartan N)(i j:Fin N):ℝ:=x i-x j
def weight {N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N) :=
  (∏p∈neutral a,(gap x p.1 p.2)^2)*(∏i∈others a,((s*gap x i a)^2+1/4))
def rawWeight {N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N) :=
  (∏p∈neutral a,(s*gap x p.1 p.2)^2)*(∏i∈others a,((s*gap x i a)^2+1/4))

theorem original_factor {N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N):
    rawWeight a s x=s^(2*(neutral a).card)*weight a s x:=by
  unfold rawWeight weight
  simp_rw [mul_pow,prod_mul_distrib,prod_const,←pow_mul]
  ring

def insertion {N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N) :=
  (∑p∈neutral a,insertPair false (s*gap x p.1 p.2))+
  (∑i∈others a,insertPair true (s*gap x i a))
def C {N:ℕ}(a:Fin N) := ((N-1:ℕ):ℝ)*(π^2-8*log 2)

theorem insertion_zero {N:ℕ}(a:Fin N)(x:cartan N):insertion a 0 x=C a:=by
  simp [insertion,C,neutral_zero_pair,crossing_zero_pair,others] <;> ring
theorem weight_pos {N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N)(H:Function.Injective x):0<weight a s x:=by
  unfold weight
  apply mul_pos (prod_pos (fun p hp ↦?_)) (prod_pos (fun i _ ↦by positivity))
  have D:=((mem_filter.mp hp).2).ne
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun E↦D (H E)))
theorem weight_nonneg{N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N):0≤weight a s x:=by
  unfold weight;positivity

theorem weight_continuous{N:ℕ}(a:Fin N)(s:ℝ):Continuous (weight a s):=by
  unfold weight gap;fun_prop
theorem insert_continuous{N:ℕ}(a:Fin N)(s:ℝ):Continuous (insertion a s):=by
  unfold insertion gap
  exact (continuous_finsetSum _ (fun p _ ↦(MagneticMassRoot.insert_continuous false).comp (by fun_prop))).add
    (continuous_finsetSum _ (fun i _ ↦(MagneticMassRoot.insert_continuous true).comp (by fun_prop)))
theorem weight_s_continuous {N:ℕ}(a:Fin N)(x:cartan N):Continuous (fun s↦weight a s x):=by
  unfold weight gap;fun_prop
theorem insert_s_continuous {N:ℕ}(a:Fin N)(x:cartan N):Continuous (fun s↦insertion a s x):=by
  unfold insertion gap
  exact (continuous_finsetSum _ (fun p _ ↦(MagneticMassRoot.insert_continuous false).comp (by fun_prop))).add
    (continuous_finsetSum _ (fun i _ ↦(MagneticMassRoot.insert_continuous true).comp (by fun_prop)))

def radius {N:ℕ}(x:cartan N):ℝ:=1+∑i,(x i)^2
theorem radius_one {N:ℕ}(x:cartan N):1≤radius x:=by unfold radius;linarith [sum_nonneg (s:=univ) (fun i (_:i∈univ) ↦sq_nonneg (x i))]
theorem gap_sq_le {N:ℕ}(x:cartan N)(i j:Fin N):(gap x i j)^2≤4*radius x:=by
  have A:(x i)^2≤∑k,(x k)^2:=single_le_sum (fun _ _↦sq_nonneg _) (mem_univ _)
  have B:(x j)^2≤∑k,(x k)^2:=single_le_sum (fun _ _↦sq_nonneg _) (mem_univ _)
  unfold gap radius
  nlinarith [sq_nonneg (x i+x j)]

def degree {N:ℕ}(a:Fin N):ℕ:=(neutral a).card+(others a).card
def envelope {N:ℕ}(a:Fin N)(x:cartan N):ℝ:=(5*radius x)^degree a
theorem weight_bound{N:ℕ}(a:Fin N){s:ℝ}(hs:|s|≤1)(x:cartan N):weight a s x≤envelope a x:=by
  have R:=radius_one x
  have B:=pow_le_pow_left₀ (abs_nonneg s) hs 2
  rw [sq_abs,one_pow] at B
  have A:∀i j:Fin N,(s*gap x i j)^2+1/4≤5*radius x:=by
    intro i j
    have G:=gap_sq_le x i j
    rw [mul_pow]
    nlinarith [mul_nonneg (sub_nonneg.mpr B) (sq_nonneg (gap x i j))]
  have H:∀i j:Fin N,(gap x i j)^2≤5*radius x:=fun i j↦by linarith [gap_sq_le x i j]
  unfold weight envelope degree
  rw [pow_add]
  apply mul_le_mul
  · exact (Finset.prod_le_prod₀ (fun p _↦sq_nonneg _) (fun p _↦H p.1 p.2)).trans_eq (by simp)
  · exact (Finset.prod_le_prod₀ (fun i _↦by positivity) (fun i _↦A i a)).trans_eq (by simp)
  · positivity
  · positivity

theorem gap_linear {N:ℕ}(x:cartan N)(i j:Fin N){s:ℝ}(hs:|s|≤1):
    |s*gap x i j|≤5*radius x:=by
  have A:=abs_nonneg (gap x i j)
  have B:=gap_sq_le x i j
  have R:=radius_one x
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right hs A).trans
  rw [one_mul]
  nlinarith [sq_nonneg (|gap x i j|-1),sq_abs (gap x i j)]

theorem insertion_bound{N:ℕ}(a:Fin N){s:ℝ}(hs:|s|≤1)(x:cartan N):
    |insertion a s x|≤ (degree a:ℝ)*(260*MassKernel.moment 2+π^2)*radius x:=by
  have R:=radius_one x
  have M:0≤MassKernel.moment 2:=tsum_nonneg (fun j↦by have P:=MassKernel.p_pos j;positivity)
  have B(c:Bool)(i j:Fin N):|insertPair c (s*gap x i j)|≤(260*MassKernel.moment 2+π^2)*radius x:=by
    apply (insert_bound c _).trans
    have G:=gap_linear x i j hs
    nlinarith [mul_nonneg M (sub_nonneg.mpr G),mul_nonneg M (sub_nonneg.mpr R),
      mul_nonneg (sq_nonneg π) (sub_nonneg.mpr R)]
  unfold insertion degree
  apply (abs_add_le _ _).trans
  have P:|∑p∈neutral a,insertPair false (s*gap x p.1 p.2)|≤((neutral a).card:ℝ)*((260*MassKernel.moment 2+π^2)*radius x):=by
    apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum (s:=neutral a) (fun p _ ↦B false p.1 p.2)).trans_eq (by simp)
  have Q:|∑i∈others a,insertPair true (s*gap x i a)|≤((others a).card:ℝ)*((260*MassKernel.moment 2+π^2)*radius x):=by
    apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum (s:=others a) (fun i _ ↦B true i a)).trans_eq (by simp)
  exact (add_le_add P Q).trans_eq (by push_cast;ring)

theorem radius_power_int(N k:ℕ):
    Integrable (fun x:cartan N↦radius x^k) (gaussianCartan N):=by
  let p:MatrixStein.Poly N := 1+∑i:Fin N,(X i)^2
  convert MatrixStein.integrableP (p^k) using 1
  funext x;simp [p,radius]
theorem envelope_int{N:ℕ}(a:Fin N):Integrable (envelope a) (gaussianCartan N):=by
  unfold envelope;simpa only [mul_pow] using (radius_power_int N (degree a)).const_mul ((5:ℝ)^degree a)

theorem mass_weight_int{N:ℕ}(a:Fin N){s:ℝ}(hs:|s|≤1):Integrable (weight a s) (gaussianCartan N):=by
  apply (envelope_int a).mono' (weight_continuous a s).aestronglyMeasurable
  exact Eventually.of_forall (fun x↦by rw [Real.norm_eq_abs,abs_of_nonneg (weight_nonneg a s x)];exact weight_bound a hs x)

theorem denominator_pos{N:ℕ}(a:Fin N){s:ℝ}(hs:|s|≤1):
    0<∫x,weight a s x ∂gaussianCartan N:=by
  have H:=integral_nonneg (μ:=gaussianCartan N) (weight_nonneg a s)
  by_contra! E
  have Z:∫x,weight a s x ∂gaussianCartan N=0:=le_antisymm E H
  have D:= (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (weight_nonneg a s)) (mass_weight_int a hs)).mp Z
  have F:= (InverseGap.regular_ae N).and D
  have W:∀ᵐx:cartan N ∂gaussianCartan N,False:=F.mono (fun x h↦(weight_pos a s x h.1).ne' h.2)
  have Y:gaussianCartan N=0:=by simpa using W
  have K:gaussianCartan N Set.univ=1:=by unfold gaussianCartan;simp
  simp [Y] at K

#print axioms original_factor
#print axioms insertion_bound
#print axioms denominator_pos
end AdS5CFT4.Localization.MagneticMassMeasure
