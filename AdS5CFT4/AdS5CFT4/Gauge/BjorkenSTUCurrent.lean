import AdS5CFT4.Gauge.BjorkenConservation
/-! All three independent Cartan R currents in the actual Milne metric.
Homogeneous boost-invariant charge transport with no external R sources
and no transverse gradients is J_i^μ=n_i u^μ. The covariant current Ward
identity is obtained from the original connection, not an assumed dilution
law. The absence of anomalous source terms is the zero-external-field input. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real Set
def current (n:ℝ→ℝ) (X:Point) (μ:Axis):ℝ:=if μ=0 then n (X 0) else 0
def currentDivergence (n:ℝ→ℝ) (X:Point):ℝ:=
  ∑μ:Axis,(coordPart (fun Y=>current n Y μ) X μ+
    ∑ν:Axis,conn X μ μ ν*current n X ν)
theorem current_partial {n:ℝ→ℝ} {X:Point} {d:ℝ} (D:HasDerivAt n d (X 0)):
    ∑μ:Axis,coordPart (fun Y=>current n Y μ) X μ=d:=by
  norm_num [Fin.sum_univ_succ,coordPart,current,shift,deriv_const]
  have A:=D.comp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add (X 0)) (by simp)
  simpa [add_comm,Function.comp_def] using A.deriv
theorem actual_current_div {n:ℝ→ℝ} {X:Point} (h:0<X 0) {d:ℝ} (D:HasDerivAt n d (X 0)):
    currentDivergence n X=d+n (X 0)/(X 0):=by
  unfold currentDivergence
  rw [Finset.sum_add_distrib,current_partial D]
  simp_rw [conn_actual X h]
  norm_num [Fin.sum_univ_succ,current]
  ring
theorem commoving_current_iff {n:ℝ→ℝ} {X:Point} (h:0<X 0) {d:ℝ} (D:HasDerivAt n d (X 0)):
    currentDivergence n X=0 ↔ HasDerivAt (fun τ:ℝ=>τ*n τ) 0 (X 0):=by
  rw [actual_current_div h D]
  have H:=((hasDerivAt_id' (X 0)).fun_mul D)
  constructor
  · intro e
    apply H.congr_deriv
    field_simp [h.ne'] at e
    simp only [id_eq,one_mul];linarith
  · intro e
    have V:=H.unique e
    simp only [id_eq,one_mul] at V
    field_simp [h.ne'];linarith
def atTime (τ:ℝ):Point:=fun μ=>if μ=0 then τ else 0
@[simp] theorem atTime_zero (τ:ℝ):atTime τ 0=τ:=by simp [atTime]
/-- Any genuinely differentiable solution of all three Ward identities on
a connected positive-time interval has three independent constants. -/
theorem all_R_charges_conserved {n:Fin 3→ℝ→ℝ} {a b:ℝ} (ha:0≤a) {t₀:ℝ} (ht:t₀∈Ioo a b)
    (D:∀i:Fin 3,∀t∈Ioo a b,DifferentiableAt ℝ (n i) t)
    (W:∀i:Fin 3,∀t∈Ioo a b,currentDivergence (n i) (atTime t)=0):
    ∀i:Fin 3,∀t∈Ioo a b,t*n i t=t₀*n i t₀:=by
  intro i
  have H(t:ℝ)(h:t∈Ioo a b):HasDerivAt (fun τ:ℝ=>τ*n i τ) 0 t:=by
    have E:0<atTime t 0:=by simp;exact ha.trans_lt h.1
    have R:HasDerivAt (n i) (deriv (n i) t) (atTime t 0):=by simpa only [atTime_zero] using (D i t h).hasDerivAt
    simpa only [atTime_zero] using (commoving_current_iff E R).mp (W i t h)
  have C:EqOn (fun τ:ℝ=>τ*n i τ) (fun _=>t₀*n i t₀) (Ioo a b):=by
    apply isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (fun t ht=>(H t ht).differentiableAt.differentiableWithinAt) (differentiableOn_const (t₀*n i t₀))
    · intro t ht;rw [(H t ht).deriv,deriv_const]
    · exact ht
    · rfl
  exact C
#print axioms actual_current_div
#print axioms all_R_charges_conserved
end AdS5CFT4.Gauge.Bjorken
