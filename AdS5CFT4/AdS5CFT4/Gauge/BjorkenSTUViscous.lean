import AdS5CFT4.Gauge.BjorkenSTUFirstLaw
import AdS5CFT4.Gauge.BjorkenSTUCurrent
/-! Physical first-gradient charged Bjorken stress using independently
determined local STU thermodynamics and the classical η/Sphysical=1/(4π)
input (so the reduced η=s). The three homogeneous R currents have no
external sources or transverse gradients; no heat conduction or
second-order charged constitutive law is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real AdS5CFT4.Moduli.STU
def viscE (L:ℝ) (s:ℝ→ℝ) (j:ℝ→Charge) (t:ℝ):ℝ:=stuEnergy L (s t) (j t)
def viscPL (L:ℝ) (s:ℝ→ℝ) (j:ℝ→Charge) (t:ℝ):ℝ:=viscE L s j t/3-4*s t/(3*t)
def viscPT (L:ℝ) (s:ℝ→ℝ) (j:ℝ→Charge) (t:ℝ):ℝ:=viscE L s j t/3+2*s t/(3*t)
def viscRHS (L:ℝ) (s:ℝ) (j:Charge) (τ:ℝ):ℝ:=-s/τ+s/(3*Real.pi*stuTemp L s j*τ^2)
theorem visc_trace (L:ℝ) (s:ℝ→ℝ) (j:ℝ→Charge) {X:Point} (h:0<X 0):
    traceStress (viscE L s j) (viscPL L s j) (viscPT L s j) X=0:=by
  rw [stress_trace _ _ _ _ h]
  unfold viscPL viscPT;ring
theorem charged_current_iff {L:ℝ} (lp:0<L) {j:ℝ→Charge} {X:Point} (h:0<X 0) {dj:Charge}
    (J:∀i:Fin 3,HasDerivAt (fun t=>j t i) (dj i) (X 0)):
    (∀i:Fin 3,currentDivergence (fun t=>stuCharge L (j t) i) X=0)
      ↔ ∀i:Fin 3,dj i= -j (X 0) i/(X 0):=by
  constructor
  · intro W i
    have E:=W i
    rw [actual_current_div h (actual_charge_path J i)] at E
    unfold stuCharge at E
    field_simp [lp.ne',h.ne'] at E ⊢
    linarith
  · intro R i
    rw [actual_current_div h (actual_charge_path J i),R i]
    unfold stuCharge;ring
theorem charged_energy_on_currents {L s ds τ:ℝ} (lp:0<L) (sp:0<s) (h:0<τ) (j:Charge)
    (tp:0<stuTemp L s j) (dj:Charge) (C:∀i:Fin 3,dj i= -j i/τ):
    (stuTemp L s j*(4*Real.pi*ds)+∑i:Fin 3,stuChem L s j i*(2*dj i/L)
        = -(4*stuEnergy L s j/3-4*s/(3*τ))/τ) ↔ ds=viscRHS L s j τ:=by
  have sumEq:(∑i:Fin 3,stuChem L s j i*(2*dj i/L))=
      -(∑i:Fin 3,stuChem L s j i*stuCharge L j i)/τ:=by
    simp_rw [C]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,stuCharge]
    ring
  rw [sumEq]
  have E:=stu_euler lp sp j
  have sv:(∑i:Fin 3,stuChem L s j i*stuCharge L j i)=4*stuEnergy L s j/3-stuTemp L s j*stuEntropy s:=by linarith
  rw [sv]
  have K:stuTemp L s j*(4*Real.pi*ds)-(4*stuEnergy L s j/3-stuTemp L s j*stuEntropy s)/τ-
      (-(4*stuEnergy L s j/3-4*s/(3*τ))/τ)=4*Real.pi*stuTemp L s j*(ds-viscRHS L s j τ):=by
    unfold stuEntropy viscRHS
    field_simp [h.ne',Real.pi_ne_zero,tp.ne'] <;>ring
  constructor
  · intro V
    have U:4*Real.pi*stuTemp L s j*(ds-viscRHS L s j τ)=0:=by
      rw [←K];linear_combination V
    have H:4*Real.pi*stuTemp L s j≠0:=by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp U).resolve_left H)
  · intro R
    rw [R];unfold stuEntropy viscRHS
    field_simp [h.ne',Real.pi_ne_zero,tp.ne'] <;>ring
theorem actual_viscous_Ward {L:ℝ} (lp:0<L) {s:ℝ→ℝ} {j:ℝ→Charge} {X:Point} (h:0<X 0)
    (sp:0<s (X 0)) (tp:0<stuTemp L (s (X 0)) (j (X 0))) {ds:ℝ} {dj:Charge}
    (S:HasDerivAt s ds (X 0)) (J:∀i:Fin 3,HasDerivAt (fun t=>j t i) (dj i) (X 0)):
    ((∀ν:Axis,divStress (viscE L s j) (viscPL L s j) (viscPT L s j) X ν=0) ∧
      (∀i:Fin 3,currentDivergence (fun t=>stuCharge L (j t) i) X=0)) ↔
      ds=viscRHS L (s (X 0)) (j (X 0)) (X 0) ∧ ∀i:Fin 3,dj i= -j (X 0) i/(X 0):=by
  have EJ:HasDerivAt (viscE L s j) _ (X 0):=energy_path_firstLaw lp sp S J
  rw [charged_current_iff lp h J,conservation_iff h EJ]
  constructor
  · rintro ⟨E,C⟩
    have H:= (charged_energy_on_currents (ds:=ds) lp sp h (j (X 0)) tp dj C)
    refine ⟨H.mp ?_,C⟩
    convert E using 1 <;>unfold viscPL viscE <;>ring
  · rintro ⟨R,C⟩
    refine ⟨?_,C⟩
    have H:=(charged_energy_on_currents (ds:=ds) lp sp h (j (X 0)) tp dj C).mpr R
    convert H using 1 <;>unfold viscPL viscE <;>ring
theorem actual_entropy_rate {L:ℝ} {s:ℝ→ℝ} {j:ℝ→Charge} {τ:ℝ} (h:0<τ)
    (sp:0<s τ) (tp:0<stuTemp L (s τ) (j τ))
    (S:HasDerivAt s (viscRHS L (s τ) (j τ) τ) τ):
    HasDerivAt (fun t=>t*stuEntropy (s t)) (4*s τ/(3*stuTemp L (s τ) (j τ)*τ)) τ ∧
    0<4*s τ/(3*stuTemp L (s τ) (j τ)*τ):=by
  refine ⟨?_,by positivity⟩
  apply ((hasDerivAt_id' τ).fun_mul (S.const_mul (4*Real.pi))).congr_deriv
  unfold viscRHS
  field_simp [h.ne',tp.ne',Real.pi_ne_zero] <;>ring
theorem actual_ratio_rate {L:ℝ} {s:ℝ→ℝ} {j:ℝ→Charge} {τ:ℝ} (h:0<τ)
    (sp:0<s τ) (tp:0<stuTemp L (s τ) (j τ)) (i:Fin 3)
    (S:HasDerivAt s (viscRHS L (s τ) (j τ) τ) τ)
    (J:HasDerivAt (fun t=>j t i) (-j τ i/τ) τ):
    HasDerivAt (fun t=>j t i/s t) (-j τ i/(3*Real.pi*stuTemp L (s τ) (j τ)*s τ*τ^2)) τ:=by
  apply (J.fun_div S sp.ne').congr_deriv
  unfold viscRHS
  field_simp [h.ne',sp.ne',tp.ne',Real.pi_ne_zero] <;>ring
#print axioms actual_viscous_Ward
#print axioms actual_entropy_rate
#print axioms actual_ratio_rate
end AdS5CFT4.Gauge.Bjorken
