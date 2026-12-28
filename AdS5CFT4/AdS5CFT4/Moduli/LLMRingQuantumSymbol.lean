import AdS5CFT4.Moduli.LLMRectangularPeriods
import AdS5CFT4.Moduli.LLMBargmannSea
import AdS5CFT4.Moduli.LLMQuantumBulk

/-! Quantum black ring, not a hand-assigned classical indicator.
Take the rectangular Young states with K m holes and N m particles
and scale the oscillator plane by √m. Their exact one-body coherent
symbols converge away from the two color edges to the characteristic
function of a macroscopic black annulus. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux
open Real Finset Filter MeasureTheory
open scoped Topology BigOperators
def bandSet(K N:ℕ):Finset ℕ:=range (K+N) \ range K
theorem band_membership(K N k:ℕ):k∈bandSet K N ↔ K≤k ∧ k<K+N:=by simp [bandSet,and_comm]
theorem is_filled_set(K N k:ℕ):
    k∈bandSet K N ↔ ∃i:Fin N,(AdS4CFT3.D4FluxHalfBPSFermiSea.fill (rect N K)).val i=k:=by
  rw [band_membership];constructor
  · rintro ⟨l,u⟩;refine ⟨⟨k-K,by omega⟩,?_⟩;change K+(k-K)=k;omega
  · rintro ⟨i,eq⟩;change K+i.val=k at eq;omega
theorem band_symbol (K N:ℕ)(z:ℂ):
    coherentFill (bandSet K N) z=seaProfile (K+N) (‖z‖^2)-seaProfile K (‖z‖^2):=by
  rw [coherent_trace,bandSet,seaProfile,seaProfile,Finset.sum_sdiff_eq_sub];apply range_mono;omega

def discProfile(M m:ℕ)(p:ℂ):ℝ:=seaProfile (M*m) (‖p‖^2*m)
def bandProfile(K N m:ℕ)(p:ℂ):ℝ:=discProfile (K+N) m p-discProfile K m p

theorem genuine_symbol(K N m:ℕ)(p:ℂ):
    coherentFill (bandSet (K*m) (N*m)) ((sqrt m:ℝ) • p)=bandProfile K N m p:=by
  rw [band_symbol,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt (by positivity)]
  unfold bandProfile discProfile;rw [Nat.add_mul,mul_comm (m:ℝ)]
theorem profile_bounds(K N m:ℕ)(p:ℂ):0≤bandProfile K N m p ∧ bandProfile K N m p≤1:=by
  rw [←genuine_symbol,coherent_trace]
  have nn(k:ℕ):0≤weight (‖(sqrt m:ℝ) • p‖^2) k:=weights_nonneg (sq_nonneg _) _
  constructor
  · exact sum_nonneg (fun k _↦nn k)
  · rw [←(weights_sum (sq_nonneg ‖(sqrt m:ℝ) • p‖)).tsum_eq]
    exact (weights_sum (sq_nonneg ‖(sqrt m:ℝ) • p‖)).summable.sum_le_tsum _ (fun i _↦nn i)

theorem scaled_disk {M:ℕ}(hm:0<M){p:ℂ}(p0:p≠0)(off:‖p‖≠sqrt (M:ℝ)):
    Tendsto (fun m↦discProfile M m p) atTop (𝓝 (if ‖p‖<sqrt M then 1 else 0)):=by
  have mp:0<(M:ℝ):=by exact_mod_cast hm
  have rr:=sq_sqrt mp.le
  have p2:0<‖p‖^2:=sq_pos_of_pos (norm_pos_iff.mpr p0)
  have ne:‖p‖^2/(M:ℝ)≠1:=by
    intro h;apply off;apply (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
    rw [div_eq_iff mp.ne'] at h;linarith
  have comp:= (sharp_disk_limit (a:=‖p‖^2/(M:ℝ)) (by positivity) ne).comp
    (tendsto_atTop_atTop_of_monotone (fun i j h↦Nat.mul_le_mul_left M h) (fun i↦⟨i,by nlinarith⟩))
  have eq(m:ℕ):‖p‖^2/(M:ℝ)*((M*m:ℕ):ℝ)=‖p‖^2*m:=by push_cast;field_simp
  have iff:‖p‖^2/(M:ℝ)<1 ↔ ‖p‖<sqrt (M:ℝ):=by
    rw [div_lt_iff₀ mp,one_mul]
    calc ‖p‖^2<(M:ℝ) ↔ ‖p‖^2<(sqrt M)^2 :=by rw [rr]
         _ ↔ ‖p‖<sqrt (M:ℝ):=sq_lt_sq₀ (norm_nonneg _) (sqrt_nonneg _)
  change Tendsto (fun m:ℕ↦seaProfile (M*m) (‖p‖^2/(M:ℝ)*((M*m:ℕ):ℝ))) atTop _ at comp
  simpa only [discProfile,eq,if_congr iff rfl rfl] using comp

theorem band_pointwise {K N:ℕ}(hk:0<K)(hn:0<N){p:ℂ}(p0:p≠0)
    (inner:‖p‖≠sqrt K)(outer:‖p‖≠sqrt ((K+N:ℕ):ℝ)):
    Tendsto (fun m↦bandProfile K N m p) atTop
      (𝓝 ((annulus (sqrt K) (sqrt ((K+N:ℕ):ℝ))).indicator (fun _↦(1:ℝ)) p)):=by
  have order:sqrt (K:ℝ)<sqrt ((K+N:ℕ):ℝ):=by apply sqrt_lt_sqrt (by positivity);exact_mod_cast (by omega:K<K+N)
  have d:=(scaled_disk (M:=K+N) (by omega) p0 outer).sub (scaled_disk hk p0 inner)
  unfold bandProfile;convert d using 2
  unfold annulus;by_cases x:‖p‖<sqrt (K:ℝ)
  · have h:=x.trans order;simp only [Set.indicator,Set.mem_setOf_eq,not_le.mpr x,false_and,ite_false,if_pos x,if_pos h,sub_self]
  · have h:=le_of_not_gt x;by_cases y:‖p‖<sqrt ((K+N:ℕ):ℝ) <;> simp [Set.indicator,x,y,h]

theorem band_probes {K N:ℕ}(hk:0<K)(hn:0<N)(f:ℂ→ℝ)(fi:Integrable f):
    Tendsto (fun m↦∫p:ℂ,f p*bandProfile K N m p) atTop
      (𝓝 (∫p in annulus (sqrt K) (sqrt ((K+N:ℕ):ℝ)),f p)):=by
  have null(R:ℝ):∀ᵐ p:ℂ,‖p‖≠R:=by
    have t:=Measure.addHaar_sphere (volume:Measure ℂ) (0:ℂ) R
    rw [ae_iff];simpa [Metric.sphere,dist_zero_right] using t
  rw [←integral_indicator (annulus_meas _ _)]
  apply tendsto_integral_of_dominated_convergence (F:=fun m p↦f p*bandProfile K N m p) (fun p↦‖f p‖) _ fi.norm
  · intro m;filter_upwards with p;have b:=profile_bounds K N m p
    rw [norm_mul,Real.norm_eq_abs (bandProfile K N m p),abs_of_nonneg b.1]
    exact mul_le_of_le_one_right (norm_nonneg _) b.2
  · filter_upwards [volume.ae_ne (0:ℂ),null (sqrt K),null (sqrt ((K+N:ℕ):ℝ))] with p p0 hi ho
    have pt:=(band_pointwise hk hn p0 hi ho).const_mul (f p)
    by_cases m:p∈annulus (sqrt K) (sqrt ((K+N:ℕ):ℝ))
    · simpa only [Set.indicator_of_mem m,mul_one] using pt
    · simpa only [Set.indicator_of_notMem m,mul_zero] using pt
  · intro m;have c:Continuous (bandProfile K N m):=by unfold bandProfile discProfile seaProfile weight;fun_prop
    exact fi.aestronglyMeasurable.mul c.aestronglyMeasurable
#print axioms genuine_symbol
#print axioms band_probes
end AdS5CFT4.Moduli.LLM.Flux
