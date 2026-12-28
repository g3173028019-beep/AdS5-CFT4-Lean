import AdS5CFT4.Moduli.LLMRingQuantumGeometry
import AdS5CFT4.Moduli.LLMEdgeMacroscopic
/-! Arbitrary finite disjoint macroscopic occupied bands, including a
disk at the origin. Construct the actual nonrectangular Young state
from its ordered occupied orbitals; the profile is its measured
Bargmann projector, not a prescribed supergravity filling. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux
open Matrix Finset Real Filter MeasureTheory Edge
open AdS4CFT3.D4FluxHalfBPSFermiSea
open scoped Topology BigOperators
variable {ι:Type*}[DecidableEq ι]
def micro(I:Finset ι)(a n:ι→ℕ)(m:ℕ):Finset ℕ:=I.biUnion fun i↦bandSet (a i*m) (n i*m)
def YoungOf(S:Finset ℕ):GNO S.card:=unfill ⟨S.orderEmbOfFin rfl,(S.orderEmbOfFin rfl).strictMono⟩
theorem realizes(S:Finset ℕ):univ.image (fill (YoungOf S)).val=S:=by
  rw [YoungOf,fill_unfill];exact S.image_orderEmbOfFin_univ rfl
def apart(I:Finset ι)(a n:ι→ℕ):Prop:=
  ∀i∈I,∀j∈I,i≠j→a i+n i≤a j ∨ a j+n j≤a i
theorem microscopic_disjoint {I:Finset ι}{a n:ι→ℕ}(h:apart I a n)(m:ℕ):
    (I:Set ι).PairwiseDisjoint (fun i↦bandSet (a i*m) (n i*m)):=by
  intro i hi j hj ne;apply disjoint_left.mpr;intro t x y
  obtain ⟨l,u⟩:=(band_membership _ _ _).mp x;obtain ⟨l',u'⟩:=(band_membership _ _ _).mp y
  rcases h i hi j hj ne with e|e
  · have b:=Nat.mul_le_mul_right m e;rw [Nat.add_mul] at b;omega
  · have b:=Nat.mul_le_mul_right m e;rw [Nat.add_mul] at b;omega
theorem actual_multiple {I:Finset ι}{a n:ι→ℕ}(h:apart I a n)(m:ℕ)(p:ℂ):
    coherentFill (univ.image (fill (YoungOf (micro I a n m))).val) ((sqrt m:ℝ) • p)=
      ∑i∈I,bandProfile (a i) (n i) m p:=by
  rw [realizes,coherent_trace,micro,sum_biUnion (microscopic_disjoint h m)]
  apply sum_congr rfl;intro i _;rw [←coherent_trace,genuine_symbol]
theorem zeroband {n:ℕ}(m:ℕ)(p:ℂ):bandProfile 0 n m p=discProfile n m p:=by simp [bandProfile,discProfile,seaProfile]
theorem all_band_point {a n:ℕ}(hn:0<n){p:ℂ}(p0:p≠0)(inner:‖p‖≠sqrt a)(outer:‖p‖≠sqrt ((a+n:ℕ):ℝ)):
    Tendsto (fun m↦bandProfile a n m p) atTop
      (𝓝 ((annulus (sqrt a) (sqrt ((a+n:ℕ):ℝ))).indicator (fun _↦(1:ℝ)) p)):=by
  by_cases h:a=0
  · subst a
    have b:=scaled_disk hn p0 (by simpa using outer)
    simpa [zeroband,annulus,Set.indicator,norm_nonneg] using b
  · exact band_pointwise (Nat.pos_of_ne_zero h) hn p0 inner outer
theorem all_band_probes {a n:ℕ}(hn:0<n)(f:ℂ→ℝ)(fi:Integrable f):
    Tendsto (fun m↦∫p:ℂ,f p*bandProfile a n m p) atTop
      (𝓝 (∫p in annulus (sqrt a) (sqrt ((a+n:ℕ):ℝ)),f p)):=by
  have null(R:ℝ):∀ᵐ p:ℂ,‖p‖≠R:=by
    have t:=Measure.addHaar_sphere (volume:Measure ℂ) (0:ℂ) R
    rw [ae_iff];simpa [Metric.sphere,dist_zero_right] using t
  rw [←integral_indicator (annulus_meas _ _)]
  apply tendsto_integral_of_dominated_convergence (F:=fun m p↦f p*bandProfile a n m p) (fun p↦‖f p‖) _ fi.norm
  · intro m;filter_upwards with p;have b:=profile_bounds a n m p
    rw [norm_mul,Real.norm_eq_abs (bandProfile _ _ _ _),abs_of_nonneg b.1];exact mul_le_of_le_one_right (norm_nonneg _) b.2
  · filter_upwards [volume.ae_ne (0:ℂ),null (sqrt a),null (sqrt ((a+n:ℕ):ℝ))] with p p0 hi ho
    have pt:=(all_band_point hn p0 hi ho).const_mul (f p)
    by_cases e:p∈annulus (sqrt a) (sqrt ((a+n:ℕ):ℝ))
    · simpa only [Set.indicator_of_mem e,mul_one] using pt
    · simpa only [Set.indicator_of_notMem e,mul_zero] using pt
  · intro m;have c:Continuous (bandProfile a n m):=by unfold bandProfile discProfile seaProfile weight;fun_prop
    exact fi.aestronglyMeasurable.mul c.aestronglyMeasurable
theorem integ_band(a n m:ℕ)(f:ℂ→ℝ)(fi:Integrable f):
    Integrable (fun p↦f p*bandProfile a n m p):=by
  have c:Continuous (bandProfile a n m):=by unfold bandProfile discProfile seaProfile weight;fun_prop
  apply fi.norm.mono' (fi.aestronglyMeasurable.mul c.aestronglyMeasurable)
  filter_upwards with p; have b:=profile_bounds a n m p;change ‖f p*bandProfile a n m p‖≤‖f p‖;rw [norm_mul,Real.norm_eq_abs (bandProfile _ _ _ _),abs_of_nonneg b.1]
  exact mul_le_of_le_one_right (norm_nonneg _) b.2
def symbol(I:Finset ι)(a n:ι→ℕ)(m:ℕ)(p:ℂ):ℝ:=
  coherentFill (univ.image (fill (YoungOf (micro I a n m))).val) ((sqrt m:ℝ) • p)
theorem multiple_probes {I:Finset ι}{a n:ι→ℕ}(h:apart I a n)(hn:∀i∈I,0<n i)(f:ℂ→ℝ)(fi:Integrable f):
    Tendsto (fun m↦∫p:ℂ,f p*symbol I a n m p) atTop
      (𝓝 (∑i∈I,∫p in annulus (sqrt (a i)) (sqrt ((a i+n i:ℕ):ℝ)),f p)):=by
  have e(m:ℕ):(∫p:ℂ,f p*symbol I a n m p)=∑i∈I,∫p:ℂ,f p*bandProfile (a i) (n i) m p:=by
    simp only [symbol,actual_multiple h,mul_sum]
    exact integral_finsetSum _ (fun _ _↦integ_band _ _ _ _ fi)
  simp_rw [e];exact tendsto_finsetSum I (fun i hi↦all_band_probes (hn i hi) f fi)
#print axioms realizes
#print axioms multiple_probes
end AdS5CFT4.Moduli.LLM.Flux
