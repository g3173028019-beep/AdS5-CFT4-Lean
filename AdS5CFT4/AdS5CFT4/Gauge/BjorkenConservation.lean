import AdS5CFT4.Gauge.BjorkenMilne
/-! Actual covariant conservation and trace of boost-invariant stress
in Milne coordinates. E, PL and PT can be arbitrary differentiable
profiles; the conservation law is derived from all original
connection terms rather than postulated as an ODE. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real
def stress (E PL PT:ℝ→ℝ) (X:Point) (i j:Axis):ℝ:=
  if i=j then if i=0 then E (X 0) else if i=1 then PL (X 0)/(X 0)^2 else PT (X 0) else 0
def traceStress (E PL PT:ℝ→ℝ) (X:Point):ℝ:=
  ∑i:Axis,∑j:Axis,metric X i j*stress E PL PT X i j
theorem stress_trace (E PL PT:ℝ→ℝ) (X:Point) (h:0<X 0):
    traceStress E PL PT X= -E (X 0)+PL (X 0)+2*PT (X 0):=by
  unfold traceStress;norm_num [metric,stress,Fin.sum_univ_succ]
  field_simp [h.ne'] <;>ring
def divStress (E PL PT:ℝ→ℝ) (X:Point) (ν:Axis):ℝ:=
  ∑μ:Axis,(coordPart (fun Y=>stress E PL PT Y μ ν) X μ+
    ∑ρ:Axis, (conn X μ μ ρ*stress E PL PT X ρ ν+conn X ν μ ρ*stress E PL PT X μ ρ))
theorem stress_partial_sum {E PL PT:ℝ→ℝ} {X:Point} {d:ℝ} (D:HasDerivAt E d (X 0)) (ν:Axis):
    ∑μ:Axis,coordPart (fun Y=>stress E PL PT Y μ ν) X μ=if ν=0 then d else 0:=by
  fin_cases ν <;>norm_num [Fin.sum_univ_succ,coordPart,stress,shift,deriv_const]
  have A:=D.comp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add (X 0)) (by simp)
  simpa [add_comm,Function.comp_def] using A.deriv
theorem stress_connections (E PL PT:ℝ→ℝ) (X:Point) (h:0<X 0) (ν:Axis):
    (∑μ:Axis,∑ρ:Axis,(conn X μ μ ρ*stress E PL PT X ρ ν+conn X ν μ ρ*stress E PL PT X μ ρ))=
      if ν=0 then (E (X 0)+PL (X 0))/(X 0) else 0:=by
  simp_rw [conn_actual X h]
  fin_cases ν <;>norm_num [Fin.sum_univ_succ,stress] <;>field_simp [h.ne'] <;>ring
theorem actual_conservation {E PL PT:ℝ→ℝ} {X:Point} (h:0<X 0) {d:ℝ} (D:HasDerivAt E d (X 0)) (ν:Axis):
    divStress E PL PT X ν=if ν=0 then d+(E (X 0)+PL (X 0))/(X 0) else 0:=by
  unfold divStress;rw [Finset.sum_add_distrib,stress_partial_sum D,stress_connections E PL PT X h]
  split <;>simp_all
theorem conservation_iff {E PL PT:ℝ→ℝ} {X:Point} (h:0<X 0) {d:ℝ} (D:HasDerivAt E d (X 0)):
    (∀ν:Axis,divStress E PL PT X ν=0) ↔ d= -(E (X 0)+PL (X 0))/(X 0):=by
  constructor
  · intro H;have V:=H 0;rw [actual_conservation h D] at V;simp at V;linear_combination V
  · intro e ν;rw [actual_conservation h D,e];split <;>ring
#print axioms stress_trace
#print axioms conservation_iff
end AdS5CFT4.Gauge.Bjorken
