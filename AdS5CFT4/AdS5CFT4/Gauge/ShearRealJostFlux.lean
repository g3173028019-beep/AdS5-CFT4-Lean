import AdS5CFT4.Gauge.ShearRealJostEquation
/-! # Exact positive absorptive horizon flux for all ω>0
The envelope definition removes the infinite phase at the actual
horizon. Its derivative momentum tends to zero, leaving precisely ω.
The original real-potential optical equation propagates that nonzero
Wronskian to the full constructed closed horizon band. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.BulkSound (ext_cont)
open scoped Topology ComplexConjugate
attribute [local irreducible] ingoing narrow phase tail
def flux (ω:ℝ) (h:0<ω) (t:ℝ):ℝ:=(conj (wave ω h t)*momentum ω h t).im
def envFlux (ω:ℝ) (h:0<ω) (t:ℝ):ℝ:=(conj (envl ω h t)*(I*(ω:ℂ)*envl ω h t+envPrime ω h t)).im
theorem phase_unit (ω:ℝ) (B:Band) (t:ℝ):conj (phase ω B t)*phase ω B t=1:=by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm];norm_num
theorem flux_eq (ω:ℝ) (h:0<ω) (t:ℝ):flux ω h t=envFlux ω h t:=by
  unfold flux envFlux wave momentum
  have e:conj (phase ω (narrow ω h) t*envl ω h t)*(phase ω (narrow ω h) t*(I*(ω:ℂ)*envl ω h t+envPrime ω h t))=
      (conj (phase ω (narrow ω h) t)*phase ω (narrow ω h) t)*(conj (envl ω h t)*(I*(ω:ℂ)*envl ω h t+envPrime ω h t)):=by
    rw [map_mul];ring
  rw [e,phase_unit,one_mul]
theorem envPrime_cont (ω:ℝ) (h:0<ω):ContinuousOn (envPrime ω h) (Icc (0:ℝ) 1):=by
  have E:envPrime ω h=(fun t:ℝ=> -(phase (-2*ω) (narrow ω h) t*tail (osc (2*ω) (narrow ω h) (ingoing ω h)) t)):=by
    funext t;unfold envPrime;rw [neg_mul]
  rw [E]
  exact (phase_tail_cont (osc_measurable (2*ω) (narrow ω h) (ingoing ω h)) (osc_bound (2*ω) (narrow ω h) (ingoing ω h)) (-2*ω) (narrow ω h)).neg
theorem flux_cont (ω:ℝ) (h:0<ω):ContinuousOn (flux ω h) (Icc (0:ℝ) 1):=by
  rw [show flux ω h=envFlux ω h from funext (flux_eq ω h)]
  have E:Continuous (envl ω h):=ext_cont _
  have C:Continuous (fun t=>conj (envl ω h t)):=continuous_conj.comp E
  intro t ht
  have D:=((E.continuousOn (s:=Icc (0:ℝ) 1)).const_mul (I*(ω:ℂ))).add (envPrime_cont ω h)
  exact continuous_im.continuousAt.comp_continuousWithinAt ((C.continuousWithinAt).mul (D t ht))
theorem flux_horizon (ω:ℝ) (h:0<ω):flux ω h 1=ω:=by
  rw [flux_eq];unfold envFlux envl envPrime;rw [ingoing_horizon,tail_end]
  simp [mul_im,mul_re]
theorem flux_deriv {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (flux ω h) 0 t:=by
  have d:=wave_d h ht
  have p:=momentum_d h ht
  have c:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
  apply (imCLM.hasFDerivAt.comp_hasDerivAt t (c.mul p)).congr_deriv
  simp [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,pow_two] <;>ring
theorem flux_constant {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    flux ω h t=ω:=by
  have C:=flux_cont ω h
  have M:EqOn (flux ω h) (fun _=>ω) (Ioo (0:ℝ) 1):=by
    intro x hx
    have sub:Icc x 1⊆Icc (0:ℝ) 1:=fun _ j=>⟨hx.1.le.trans j.1,j.2⟩
    have E:=constant_of_has_deriv_right_zero (a:=x) (b:=1) (f:=flux ω h)
       (C.mono sub) (fun y hy=>(flux_deriv h ⟨hx.1.trans_le hy.1,hy.2⟩).hasDerivWithinAt)
    rw [←E 1 ⟨hx.2.le,le_rfl⟩,flux_horizon]
  have closed:IsClosed {x∈Icc (0:ℝ) 1|flux ω h x=ω}:=isClosed_Icc.isClosed_eq C continuousOn_const
  have sub:=closure_minimal (show Ioo (0:ℝ) 1⊆{x∈Icc (0:ℝ) 1|flux ω h x=ω} from fun x hx=>⟨Ioo_subset_Icc_self hx,M hx⟩) closed
  rw [closure_Ioo (by norm_num:(0:ℝ)≠1)] at sub
  exact (sub ht).2
theorem no_radial_node {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):wave ω h t≠0:=by
  intro z
  have e:=flux_constant h ht;rw [flux,z] at e
  simp at e;linarith
#print axioms flux_constant
#print axioms no_radial_node
end AdS5CFT4.Gauge.ShearSpectral.RealFrequency

