import AdS5CFT4.Localization.CircleImageKernel
/-! # Literal periodic harmonic image sum: exact measured circle average
The dimensionless z/L coordinate t has period one. For p≥1 and
h>0 each image is unit p (h(t+n)), where h=L/r. Prove exact
integer relabeling, true summability, and exchange of the actual
circle integral with the absolutely integrable positive image
sum by unfolding translated unit intervals of the whole line.
No continuum approximation is used for the zero Fourier mode.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS5CFT4.Localization.CircleImageAverage
open CircleImageKernel

def scaled(p h x:ℝ):ℝ:=unit p (h*x)
def normalized(p h t:ℝ):ℝ:=∑'n:ℤ,scaled p h (t+n)
theorem scaled_integrable{p h:ℝ}(P:1≤p)(H:h≠0):Integrable (scaled p h):=
  (unit_integrable P).comp_mul_left' H
theorem scaled_cont(p h:ℝ):Continuous (scaled p h):=(unit_continuous p).comp (by fun_prop)
theorem scaled_pos(p h x:ℝ):0<scaled p h x:=unit_pos p _
theorem scaled_even(p h x:ℝ):scaled p h (-x)=scaled p h x:=by
  simp [scaled,CircleImageKernel.unit,mul_neg]
theorem scaled_zero(p h:ℝ):scaled p h 0=1:=by simp [scaled,CircleImageKernel.unit]
theorem scaled_anti{p h:ℝ}(P:0≤p)(H:0<h):AntitoneOn (scaled p h) (Ici 0):=by
  intro x X y Y E
  have X0:0≤x:=X
  have Y0:0≤y:=Y
  unfold scaled CircleImageKernel.unit
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr P)
  have K:=mul_le_mul_of_nonneg_left E H.le
  nlinarith only [K,mul_nonneg (sub_nonneg.mpr K) (show 0≤h*x+h*y by positivity)]

theorem base_summable{p h:ℝ}(P:1≤p)(H:0<h):
    Summable (fun n:ℕ↦scaled p h n):=
  (scaled_anti (by linarith) H).summable_of_integrableOn_Ioi_zero
    (scaled_integrable P H.ne').integrableOn fun x _↦(scaled_pos p h x).le
theorem shifted_summable{p h t:ℝ}(P:1≤p)(H:0<h)(T0:0≤t):
    Summable (fun n:ℕ↦scaled p h (t+n)):=by
  refine Summable.of_nonneg_of_le (fun n↦(scaled_pos p h _).le) ?_ (base_summable P H)
  intro n
  exact scaled_anti (by linarith) H (show (n:ℝ)∈Ici 0 from Set.mem_Ici.mpr (Nat.cast_nonneg n)) (show t+(n:ℝ)∈Ici 0 from Set.mem_Ici.mpr (add_nonneg T0 (Nat.cast_nonneg n))) (by linarith)
theorem negative_image(p h t:ℝ)(n:ℕ):
    scaled p h (t+(-(n+1):ℤ))=scaled p h (1-t+n):=by
  have E:(t+(((-(n+1):ℤ)):ℝ))= -(1-t+n):=by push_cast;ring
  rw [E,scaled_even]
theorem actual_summable_cell{p h t:ℝ}(P:1≤p)(H:0<h)(T0:0≤t)(T1:t≤1):
    Summable (fun n:ℤ↦scaled p h (t+n)):=by
  apply Summable.of_nat_of_neg_add_one
  · simpa using shifted_summable P H T0
  · simp_rw [negative_image]
    exact shifted_summable P H (sub_nonneg.mpr T1)

theorem periodic(p h t:ℝ)(k:ℤ):normalized p h (t+k)=normalized p h t:=by
  unfold normalized
  have H:(fun n:ℤ↦scaled p h (t+(k:ℝ)+n))=(fun n:ℤ↦scaled p h (t+((k+n:ℤ):ℝ))):=by
    funext n;congr 1;push_cast;ring
  rw [H]
  exact (Equiv.addLeft k).tsum_eq (fun n:ℤ↦scaled p h (t+n))
theorem actual_summable{p h:ℝ}(P:1≤p)(H:0<h)(t:ℝ):
    Summable (fun n:ℤ↦scaled p h (t+n)):=by
  let k:=⌊t⌋
  let a:=t-(k:ℝ)
  have A:0≤a:=by unfold a k;linarith [Int.floor_le t]
  have B:a≤1:=by unfold a k;linarith [Int.lt_floor_add_one t]
  have C:=actual_summable_cell P H A B
  have G:= (Equiv.addLeft k).summable_iff.mpr C
  convert G using 1
  funext n
  change scaled p h (t+n)=scaled p h (a+((k+n:ℤ):ℝ))
  unfold a
  push_cast;ring

theorem cell_integrable(p h:ℝ)(n:ℤ):
    Integrable (fun t:ℝ↦scaled p h (t+n)) (volume.restrict (Ioc 0 1)):=by
  have C:Continuous (fun t:ℝ↦scaled p h (t+n)):=(scaled_cont p h).comp (by fun_prop)
  exact (C.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
theorem norm_integral_cell(p h:ℝ)(n:ℤ):
    (∫ t in Ioc (0:ℝ) 1,‖scaled p h (t+n)‖)=
      ∫t in (0:ℝ)..1,scaled p h (t+n):=by
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [Real.norm_eq_abs,abs_of_pos (scaled_pos p h _)]
theorem true_cell_average{p h:ℝ}(P:1≤p)(H:0<h):
    (∫t in (0:ℝ)..1,normalized p h t)=h⁻¹*(∫x:ℝ,unit p x):=by
  have Q:Integrable (scaled p h):=scaled_integrable P H.ne'
  have U:=Q.hasSum_intervalIntegral_comp_add_int
  have S:Summable (fun n:ℤ↦∫ t in Ioc (0:ℝ) 1,‖scaled p h (t+n)‖):=by
    simp_rw [norm_integral_cell]
    exact U.summable
  have E:=integral_tsum_of_summable_integral_norm (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (cell_integrable p h) S
  simp_rw [←intervalIntegral.integral_of_le zero_le_one] at E
  unfold normalized
  rw [←E,U.tsum_eq]
  unfold scaled
  rw [Measure.integral_comp_mul_left]
  simp [Real.norm_eq_abs,abs_of_pos H]

def physical(p r L z:ℝ):ℝ:=∑'n:ℤ,kernel p r (z+L*n)
theorem actual_scaling(p:ℝ){r L:ℝ}(R:0<r)(L0:0<L)(t:ℝ):
    physical p r L (L*t)=r^(-2*p)*normalized p (L/r) t:=by
  unfold physical normalized
  simp_rw [kernel_as_scaled p R]
  rw [tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  unfold scaled
  congr 1;ring
theorem physical_average{p r L:ℝ}(P:1≤p)(R:0<r)(L0:0<L):
    (∫z in (0:ℝ)..L,physical p r L z)/L=
      r^(1-2*p)/L*(∫x:ℝ,unit p x):=by
  have H:=L0.ne'
  have E:=intervalIntegral.integral_comp_mul_left (physical p r L) H (a:=0) (b:=1)
  simp at E
  rw [div_eq_mul_inv,mul_comm,←E]
  simp_rw [actual_scaling p R L0]
  rw [intervalIntegral.integral_const_mul,true_cell_average P (div_pos L0 R)]
  rw [inv_div,←mul_assoc,show r^(-2*p)*(r/L)=r^(1-2*p)/L by
    calc _ = (r*r^(-2*p))/L := by ring
         _ = (r^(1:ℝ)*r^(-2*p))/L := by rw [Real.rpow_one]
         _ = _ := by rw [←Real.rpow_add R];congr 2 <;>ring]
#print axioms actual_summable_cell
#print axioms periodic
#print axioms actual_summable
#print axioms true_cell_average
#print axioms physical_average
end AdS5CFT4.Localization.CircleImageAverage
