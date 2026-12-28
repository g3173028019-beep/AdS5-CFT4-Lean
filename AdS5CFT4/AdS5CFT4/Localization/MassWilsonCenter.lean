import AdS5CFT4.Localization.MassWilsonCircle
/-! # Actual SU(N) and U(N) circle covariance are identical
Factor the center for the true normalized Wilson vacuum and for its
Barnes curvature insertion, including the source's integrability.
The center factor cancels in the connected mass Hessian, not by a
large-rank approximation. -/
noncomputable section
open MeasureTheory Real Finset Set Filter
namespace AdS5CFT4.Localization.MassWilson
open MassAction MassLinear MassHessian

def markTest{N:ℕ}(N0:0<N)(b:Bool)(t:ℝ)(i:Fin N):Test N where
  w:=fun x↦oneBody b t x i
  measurable:=by unfold oneBody traceFree;cases b <;> simp <;> fun_prop
  positive:=fun x↦exp_pos _
  cap:=1
  slope:=2*|t|
  bound:=fun x↦by simpa using mark_bound N0 b t x i

theorem mark_int{N:ℕ}(N0:0<N)(b:Bool)(t:ℝ)(i:Fin N):
    Integrable (fun x:cartan N↦oneBody b t x i) (weylMeasure N):=
  observable_int (markTest N0 b t i)

theorem mark_insert_int{N:ℕ}(N0:0<N)(b:Bool)(s t:ℝ)(i:Fin N):
    Integrable (fun x:cartan N↦oneBody b t x i*MassAction.insert s x) (weylMeasure N):=by
  let W:=markTest N0 b t i
  have H:(0:ℝ)∈Icc (-1:ℝ) 1:=by norm_num
  apply (dom_integrable W s).mono' (W.measurable.mul
    (show Measurable (MassAction.insert s (N:=N)) by unfold MassAction.insert gap;fun_prop)).aestronglyMeasurable
  filter_upwards with x
  simpa [F2,F,W,markTest] using (weighted_envelope W s x H).2.2

theorem trace_center_factor{N:ℕ}(N0:0<N)(G:cartan N→ℝ)
    (G0:∀x:cartan N,∀c:ℝ,G (fun i↦x i+c)=G x)(t:ℝ)
    (I:∀b:Bool,∀i:Fin N,Integrable (fun x:cartan N↦oneBody b t x i*G x) (weylMeasure N)):
    (∫x:cartan N,traceCircle true t x*G x ∂weylMeasure N)=
      exp (-t^2/(2*N))*(∫x:cartan N,traceCircle false t x*G x ∂weylMeasure N):=by
  simp only [traceCircle,div_mul_eq_mul_div,sum_mul]
  rw [integral_div,integral_div,integral_finsetSum _ (fun i _↦I true i),integral_finsetSum _ (fun i _↦I false i),
    ←mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  simpa [oneBody] using centered_mark N0 G G0 i t

theorem vacuum_center{N:ℕ}(N0:0<N)(t:ℝ):
    (∫x:cartan N,traceCircle true t x ∂weylMeasure N)=
      exp (-t^2/(2*N))*(∫x:cartan N,traceCircle false t x ∂weylMeasure N):=by
  simpa using trace_center_factor N0 (fun _↦1) (fun _ _↦rfl) t
    (fun b i↦by simpa using mark_int N0 b t i)

theorem insertion_center{N:ℕ}(N0:0<N)(s t:ℝ):
    (∫x:cartan N,traceCircle true t x*MassAction.insert s x ∂weylMeasure N)=
      exp (-t^2/(2*N))*(∫x:cartan N,traceCircle false t x*MassAction.insert s x ∂weylMeasure N):=
  trace_center_factor N0 (MassAction.insert s) (insertion_shift s) t (fun b i↦mark_insert_int N0 b s t i)

def circleMixed{N:ℕ}(N0:0<N)(b:Bool)(s t:ℝ):ℝ:=
  deriv (deriv (fun m↦log (normalized (circleTest N0 b t) s m))) 0

theorem actual_circle_mixed{N:ℕ}(N0:0<N)(b:Bool)(s t:ℝ):
    circleMixed N0 b s t=
      (∫x:cartan N,traceCircle b t x*MassAction.insert s x ∂weylMeasure N)/
      (∫x:cartan N,traceCircle b t x ∂weylMeasure N) - response N s:=
  mixed_log_hessian (circleTest N0 b t) s

theorem circle_center_independent{N:ℕ}(N0:0<N)(s t:ℝ):
    circleMixed N0 true s t=circleMixed N0 false s t:=by
  rw [actual_circle_mixed,actual_circle_mixed,vacuum_center N0 t,insertion_center N0 s t]
  rw [mul_div_mul_left _ _ (exp_pos _).ne']

#print axioms actual_circle_mixed
#print axioms circle_center_independent
end AdS5CFT4.Localization.MassWilson
