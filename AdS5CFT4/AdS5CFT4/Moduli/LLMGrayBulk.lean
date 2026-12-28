import AdS5CFT4.Moduli.LLMGraySea
import AdS5CFT4.Moduli.LLMQuantumBulk

/-! The limit of staircase Young states has a half-gray source in a
macroscopically enlarged disk. The difference survives the actual
bulk integral and is not merely a combinatorial filling fraction. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real Set Metric Filter MeasureTheory
open scoped Topology
def softEven(N:ℕ)(p:ℂ):ℝ:=evenSea N (‖p‖^2*N)
def grayField(R:ℝ)(w:ℂ)(y:ℝ):ℝ:=1/2-filling (ball (0:ℂ) R) w y/2
def grayDisk(R r y:ℝ):ℝ:=1/4+diskZ R r y/2
theorem gray_disk_field {R r y:ℝ}(R0:0≤R)(r0:0≤r)(hy:0<y):
    grayField R (r:ℂ) y=grayDisk R r y:=by
  have e:=(disk_convolution R0 r0 hy).1
  unfold grayField grayDisk zfield at *;linarith only [e]
theorem softEven_ae:∀ᵐ p:ℂ,Tendsto (fun N↦softEven N p) atTop
    (𝓝 ((ball (0:ℂ) (sqrt 2)).indicator (fun _↦(1/2:ℝ)) p)):=by
  have ns:∀ᵐ p:ℂ,p∉sphere (0:ℂ) (sqrt 2):=by
    rw [ae_iff];simpa only [not_not, ofPred_mem_eq] using Measure.addHaar_sphere (volume:Measure ℂ) (0:ℂ) (sqrt 2)
  filter_upwards [ns,volume.ae_ne (0:ℂ)] with p hp h0
  have n:=norm_nonneg p
  have ne:‖p‖≠sqrt 2:=by simpa [Metric.mem_sphere] using hp
  have er:0<sqrt (2:ℝ):=by positivity
  have qq:sqrt (2:ℝ)^2=2:=sq_sqrt (by norm_num)
  have off:‖p‖^2≠2:=by rw [←qq];exact fun e↦ne ((sq_eq_sq₀ n er.le).mp e)
  have h:=gray_limit (sq_pos_of_pos (norm_pos_iff.mpr h0)) off
  by_cases l:‖p‖<sqrt 2
  · rw [indicator_of_mem (show p∈ball (0:ℂ) (sqrt 2) by simpa [Metric.mem_ball] using l)]
    have z:‖p‖^2<2:=by rw [←qq];exact (sq_lt_sq₀ n er.le).mpr l
    simpa only [softEven,if_pos z] using h
  · rw [indicator_of_notMem (show p∉ball (0:ℂ) (sqrt 2) by simpa [Metric.mem_ball] using l)]
    have z:¬‖p‖^2<2:=by rw [←qq];exact fun h↦l ((sq_lt_sq₀ n er.le).mp h)
    simpa only [softEven,if_neg z] using h
theorem gray_probes(f:ℂ→ℝ)(fi:Integrable f):
    Tendsto (fun N↦∫p:ℂ,f p*softEven N p) atTop (𝓝 ((∫p in ball (0:ℂ) (sqrt 2),f p)/2)):=by
  rw [←integral_div,←integral_indicator measurableSet_ball]
  have co(N:ℕ):Continuous (softEven N):=by unfold softEven evenSea weight;fun_prop
  apply tendsto_integral_of_dominated_convergence (F:=fun N p↦f p*softEven N p) (fun p↦‖f p‖)
    (fun N↦fi.aestronglyMeasurable.mul (co N).aestronglyMeasurable) fi.norm
  · intro N;filter_upwards with p
    have ge:=gray_error N (x:=‖p‖^2*N) (by positivity)
    have le:=ge.2.2.2.trans (bounded_sea _ (by positivity)).2
    rw [norm_mul,Real.norm_eq_abs (softEven N p),abs_of_nonneg (show 0≤softEven N p from ge.2.2.1)]
    exact mul_le_of_le_one_right (norm_nonneg _) le
  · filter_upwards [softEven_ae] with p h
    by_cases hp:p∈ball (0:ℂ) (sqrt 2)
    · simpa only [indicator_of_mem hp,mul_one_div] using h.const_mul (f p)
    · simpa only [indicator_of_notMem hp,mul_zero] using h.const_mul (f p)
theorem quantum_gray_bulk (w:ℂ){y:ℝ}(hy:0<y):
    Tendsto (fun N:ℕ↦1/2-∫p:ℂ,K y (w-p)*softEven N p) atTop (𝓝 (grayField (sqrt 2) w y)):=by
  unfold grayField;rw [filling_original measurableSet_ball]
  exact (gray_probes _ ((K_int hy).comp_sub_left w)).const_sub (1/2:ℝ)
#print axioms gray_probes
#print axioms quantum_gray_bulk
end AdS5CFT4.Moduli.LLM
