import AdS5CFT4.Gauge.TensorMomentumRealEquation
/-! True conserved positive horizon optical Wronskian at finite real
frequency and real spatial momentum. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Complex Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.BulkSound (ext_cont)
open scoped Topology ComplexConjugate
def rkFlux (k ω:ℝ) (h:0<ω) (t:ℝ):ℝ:=(conj (rkWave k ω h t)*rkMomentum k ω h t).im
def rkEnvFlux (k ω:ℝ) (h:0<ω) (t:ℝ):ℝ:=(conj (rkEnv k ω h t)*(I*(ω:ℂ)*rkEnv k ω h t+rkPrime k ω h t)).im
theorem rkFlux_eq (k ω:ℝ) (h:0<ω) (t:ℝ):rkFlux k ω h t=rkEnvFlux k ω h t:=by
  unfold rkFlux rkEnvFlux rkWave rkMomentum
  have e:conj (RealFrequency.phase ω (narrowRealK k ω h) t*rkEnv k ω h t)*(RealFrequency.phase ω (narrowRealK k ω h) t*(I*(ω:ℂ)*rkEnv k ω h t+rkPrime k ω h t))=
      (conj (RealFrequency.phase ω (narrowRealK k ω h) t)*RealFrequency.phase ω (narrowRealK k ω h) t)*(conj (rkEnv k ω h t)*(I*(ω:ℂ)*rkEnv k ω h t+rkPrime k ω h t)):=by
    rw [map_mul];ring
  rw [e,phase_unit,one_mul]
theorem rkPrime_cont (k ω:ℝ) (h:0<ω):ContinuousOn (rkPrime k ω h) (Icc (0:ℝ) 1):=by
  have E:rkPrime k ω h=(fun t:ℝ=> -(RealFrequency.phase (-2*ω) (narrowRealK k ω h) t*tail (osc (2*ω) (narrowRealK k ω h) (weightMap k (narrowRealK k ω h)*realModeK k ω h)) t)):=by
    funext t;unfold rkPrime;rw [neg_mul]
  rw [E]
  exact (phase_tail_cont (osc_measurable (2*ω) (narrowRealK k ω h) (weightMap k (narrowRealK k ω h)*realModeK k ω h)) (osc_bound (2*ω) (narrowRealK k ω h) (weightMap k (narrowRealK k ω h)*realModeK k ω h)) (-2*ω) (narrowRealK k ω h)).neg
theorem rkFlux_cont (k ω:ℝ) (h:0<ω):ContinuousOn (rkFlux k ω h) (Icc (0:ℝ) 1):=by
  rw [show rkFlux k ω h=rkEnvFlux k ω h from funext (rkFlux_eq k ω h)]
  have E:Continuous (rkEnv k ω h):=ext_cont _
  have C:Continuous (fun t=>conj (rkEnv k ω h t)):=continuous_conj.comp E
  intro t ht
  have D:=((E.continuousOn (s:=Icc (0:ℝ) 1)).const_mul (I*(ω:ℂ))).add (rkPrime_cont k ω h)
  exact continuous_im.continuousAt.comp_continuousWithinAt ((C.continuousWithinAt).mul (D t ht))
theorem rkFlux_horizon (k ω:ℝ) (h:0<ω):rkFlux k ω h 1=ω:=by
  rw [rkFlux_eq];unfold rkEnvFlux rkEnv rkPrime;rw [realModeK_horizon k h,tail_end]
  simp [mul_im,mul_re]
theorem rkFlux_deriv (k:ℝ) {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (rkFlux k ω h) 0 t:=by
  have d:=rkWave_d k h ht
  have p:=rkMomentum_d k h ht
  have c:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
  apply (imCLM.hasFDerivAt.comp_hasDerivAt t (c.mul p)).congr_deriv
  simp [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,pow_two] <;>ring
theorem rkFlux_constant (k:ℝ) {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    rkFlux k ω h t=ω:=by
  have C:=rkFlux_cont k ω h
  have M:EqOn (rkFlux k ω h) (fun _=>ω) (Ioo (0:ℝ) 1):=by
    intro x hx
    have sub:Icc x 1⊆Icc (0:ℝ) 1:=fun _ j=>⟨hx.1.le.trans j.1,j.2⟩
    have E:=constant_of_has_deriv_right_zero (a:=x) (b:=1) (f:=rkFlux k ω h)
       (C.mono sub) (fun y hy=>(rkFlux_deriv k h ⟨hx.1.trans_le hy.1,hy.2⟩).hasDerivWithinAt)
    rw [←E 1 ⟨hx.2.le,le_rfl⟩,rkFlux_horizon]
  have closed:IsClosed {x∈Icc (0:ℝ) 1|rkFlux k ω h x=ω}:=isClosed_Icc.isClosed_eq C continuousOn_const
  have sub:=closure_minimal (show Ioo (0:ℝ) 1⊆{x∈Icc (0:ℝ) 1|rkFlux k ω h x=ω} from fun x hx=>⟨Ioo_subset_Icc_self hx,M hx⟩) closed
  rw [closure_Ioo (by norm_num:(0:ℝ)≠1)] at sub
  exact (sub ht).2
theorem no_radial_node (k:ℝ) {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):rkWave k ω h t≠0:=by
  intro z
  have e:=rkFlux_constant k h ht;rw [rkFlux,z] at e
  simp at e;linarith
#print axioms rkFlux_constant
end AdS5CFT4.Gauge.TensorMomentum
