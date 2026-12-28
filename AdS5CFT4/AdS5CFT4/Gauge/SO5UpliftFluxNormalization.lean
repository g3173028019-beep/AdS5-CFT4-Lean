import AdS5CFT4.Gauge.SO5UpliftFiveForm
import AdS5CFT4.Gauge.SO6CriticalClassification
import AdS5CFT4.Gauge.KKNonlinearTFluxIntegral
/-! Flux normalization on the actual nonlinear SO(5) geometry.
The internal volume density times q agrees with original Eq.(4)
magnetic angular density, using precisely 3 a^6=1. The integral on the
unsquashed unit S5 is the independently checked arbitrary-T Stokes
identity; no rounded volume is substituted for the physical magnetic
density. The compact sphere Stokes assumption is explicitly exposed.
-/
noncomputable section
namespace AdS5CFT4.Gauge.SO5Uplift
open Real Set Matrix
open scoped BigOperators
theorem magDensity_exact {a t:ℝ}(ha:0<a)(hn:3*a^6=1)(ht:t∈Ioo 0 π):
    magDensity a t=6*a^2*sin t^4/(Delta a t)^2:=by
  have q:=stress_scaled ha t
  have d:=sqrt_pos.2 (Delta_pos ha t)
  have D:sqrt (Delta a t)^2=Delta a t:=sq_sqrt (Delta_pos ha t).le
  have R:exp (LB a t+4*LC a t)^2=E (LB a t)*E (LC a t)^4:=by
    rw [←exp_nat_mul];unfold E;rw [←exp_nat_mul,←exp_add]
    congr 1 <;> norm_num <;> ring
  apply (pow_left_inj₀ (by unfold magDensity fluxAmp;positivity) (by positivity) (by decide:2≠0)).mp
  unfold magDensity
  rw [mul_pow,R,radial_scale ha,sphere_scale ha ht,div_pow,mul_pow]
  have A:(fluxAmp a t)^2*sqrt (Delta a t)=36*a^4/(Delta a t)^2:=by linear_combination 4*q
  calc
    _= ((fluxAmp a t)^2*sqrt (Delta a t)) *
       (sin t^2)^4/(3*a^2*(a*sqrt (Delta a t))^4):=by ring
    _= _:=by
      rw [A,mul_pow,show sqrt (Delta a t)^4=(sqrt (Delta a t)^2)^2 by ring,D]
      field_simp [ha.ne',(Delta_pos ha t).ne']
      linear_combination -36*sin t^8*hn

namespace Round
open AdS5CFT4.Gauge.KKNonAbelian
def polar(t:ℝ)(n:Fin 5→ℝ):Vec:=Fin.cases (cos t) (fun i=>sin t*n i)
theorem polar_unit(t:ℝ)(n:Fin 5→ℝ)(hn:sphereDot n n=1):KKNonAbelian.unit (polar t n):=by
  unfold KKNonAbelian.unit dot polar
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ]
  change cos t*cos t+sphereDot (fun i=>sin t*n i) (fun i=>sin t*n i)=1
  rw [sphereDot_scaled,hn]
  nlinarith [sin_sq_add_cos_sq t]
theorem action_squash(a t:ℝ)(n:Fin 5→ℝ):
    action (SO6.squashMatrix a) (polar t n)=Fin.cases (3*a*cos t) (fun i=>a*sin t*n i):=by
  funext i;refine Fin.cases ?_ (fun j=>?_) i
  · simp [action,SO6.squashMatrix,SO6.squashVector,polar,Matrix.mulVec_diagonal]
  · simp [action,SO6.squashMatrix,SO6.squashVector,polar,Matrix.mulVec_diagonal,Fin.succ_ne_zero]
    ring
theorem delta_squash(a t:ℝ)(n:Fin 5→ℝ)(hn:sphereDot n n=1):
    delta (SO6.squashMatrix a) (polar t n)=Delta a t:=by
  rw [delta,action_squash]
  unfold dot polar;rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ]
  have k:(∑i:Fin 5,sin t*n i*(a*sin t*n i))=
      sin t*(a*sin t)*sphereDot n n:=by
    exact sphereDot_scaled _ _ _ _
  -- normalize the inner linear factor explicitly
  rw [k,hn]
  unfold Delta
  linear_combination a*(sin_sq_add_cos_sq t)
theorem norm_action(a t:ℝ)(n:Fin 5→ℝ)(hn:sphereDot n n=1):
    dot (action (SO6.squashMatrix a) (polar t n)) (action (SO6.squashMatrix a) (polar t n))=
      a^2*sin t^2+9*a^2*cos t^2:=by
  rw [action_squash]
  unfold dot;rw [Fin.sum_univ_succ];simp only [Fin.cases_zero,Fin.cases_succ]
  change _+sphereDot (fun i=>a*sin t*n i) (fun i=>a*sin t*n i)=_
  rw [sphereDot_scaled,hn];ring
theorem trace_squash(a:ℝ):(SO6.squashMatrix a).trace=8*a:=by
  unfold SO6.squashMatrix Matrix.trace
  simp only [diag_apply,diagonal_apply_eq,Fin.sum_univ_succ]
  simp [SO6.squashVector,Fin.succ_ne_zero];ring
theorem actual_original_magnetic {a t:ℝ}(ha:0<a)(hn:3*a^6=1)(ht:t∈Ioo 0 π)
    (n:Fin 5→ℝ)(hu:sphereDot n n=1):
    magDensity a t=fluxDensity (SO6.squashMatrix a) (polar t n)*sin t^4:=by
  rw [magDensity_exact ha hn ht,fluxDensity,magneticU,norm_action a t n hu,delta_squash a t n hu,trace_squash]
  have Q:=actual_flux_potential a t
  unfold fluxPotential at Q
  rw [show -(2*(a^2*sin t^2+9*a^2*cos t^2)-Delta a t*(8*a))=6*a^2 by linarith]
  ring
theorem positive_squash {a:ℝ}(ha:0<a):positiveScalar (SO6.squashMatrix a):=by
  intro v h
  unfold dot action SO6.squashMatrix
  simp only [Matrix.mulVec_diagonal]
  obtain ⟨i,hi⟩:∃i,v i≠0:=by
    by_contra! H;apply h;funext i;exact H i
  refine Finset.sum_pos' (fun j _=>?_) ⟨i,Finset.mem_univ _,?_⟩
  · have e:0<SO6.squashVector a j:=by unfold SO6.squashVector;split_ifs<;>positivity
    change 0≤v j*(SO6.squashVector a j*v j)
    nlinarith only [mul_nonneg e.le (sq_nonneg (v j))]
  · have e:0<SO6.squashVector a i:=by unfold SO6.squashVector;split_ifs<;>positivity
    change 0<v i*(SO6.squashVector a i*v i)
    nlinarith only [mul_pos e (sq_pos_of_ne_zero hi)]

theorem exact_quantized_total (st:CompactSphereStokes (SO6.squashMatrix SO6.squashScale)):
    (∫ω:AdS5CFT4.Moduli.FiveSphere,fluxDensity (SO6.squashMatrix SO6.squashScale) (fluxPoint ω)
      ∂AdS5CFT4.Moduli.sphereMeasure)=4*π^3:=
  (actual_total_magnetic_flux _ (positive_squash SO6.squashScale_pos) st).2
end Round
#print axioms magDensity_exact
#print axioms Round.actual_original_magnetic
#print axioms Round.exact_quantized_total
end AdS5CFT4.Gauge.SO5Uplift
