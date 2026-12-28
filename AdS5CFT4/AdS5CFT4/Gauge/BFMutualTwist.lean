import AdS5CFT4.Gauge.BFMutualGreen
/-! Actual rotated image-circle two-point kernel in the conformal
inverse map of a hemispherical cut, following Agón–Faulkner
arXiv:1511.07462 (4.16)–(4.20). For each real pair of distinct
rotated image points the normalized BF Green boundary limit is
computed from the same actual bulk angular measure. Finite
image sums and the real modular kernel are justified separately
from the physical replica analytic continuation assumption. -/
noncomputable section
namespace AdS5CFT4.Gauge.BFMutual
open Real Filter Set MeasureTheory
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Protected.Witten.BFExchange
open AdS4CFT3.DistantDiskFLM
open scoped Topology

def circle(R θ:ℝ):E4:=WithLp.toLp 2 ![-sin θ/(2*R),-cos θ/(2*R),0,0]
theorem actual_chord {R:ℝ}(hr:0<R)(θ φ:ℝ):
    dist (circle R θ) (circle R φ)^2=(2-2*cos (θ-φ))/(4*R^2):=by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq]
  norm_num [circle,Fin.sum_univ_four,Real.norm_eq_abs,sq_abs]
  rw [cos_sub]
  field_simp [hr.ne']
  linear_combination 4*(sin_sq_add_cos_sq θ) + 4*(sin_sq_add_cos_sq φ)
lemma chord_positive {R θ φ:ℝ}(hr:0<R)(hf:cos (θ-φ)<1):
    0<dist (circle R θ) (circle R φ)^2:=by
  rw [actual_chord hr]
  exact div_pos (by linarith) (by positivity)
theorem equal_depth_boundary {u v:E4}(h:u≠v):
    Tendsto (fun ε=>green ε u ε v/ε^4) (𝓝[>] (0:ℝ))
      (𝓝 (c/(dist u v)^4)):=by
  have B:0<dist v u:=dist_pos.mpr h.symm
  let e:=fun ε:ℝ=>BFExchange.E ε ε u v
  let disc:=fun ε:ℝ=>discriminant ε ε u v
  have E0:e 0=dist v u^2:=by simp [e,BFExchange.E]
  have D0:disc 0=dist v u^4:=by unfold disc discriminant BFExchange.E BFExchange.B;norm_num;ring
  have C1:Continuous e:=by unfold e BFExchange.E;fun_prop
  have C2:Continuous disc:=by unfold disc discriminant BFExchange.E BFExchange.B;fun_prop
  have DP:0<disc 0:=by rw [D0];positivity
  have D:(2*π^2*disc 0*sqrt (disc 0))≠0:=by positivity
  have T:ContinuousAt (fun ε=>e ε/(2*π^2*disc ε*sqrt (disc ε))) 0:=
    C1.continuousAt.div (((C2.const_mul (2*π^2)).mul C2.sqrt).continuousAt) D
  have J:=T.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have v0:e 0/(2*π^2*disc 0*sqrt (disc 0))=c/(dist u v)^4:=by
    rw [E0,D0,show dist v u^4=(dist v u^2)^2 by ring,sqrt_sq (sq_nonneg _),dist_comm u v]
    unfold c
    field_simp [show dist u v≠0 by exact (dist_pos.mpr h).ne',pi_ne_zero] <;>ring
  rw [v0] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hε
  have ep:0<ε:=hε
  rw [green_closed ep ep (Or.inr h)]
  unfold e disc
  field_simp [ep.ne'] <;>ring
theorem normalized_rotated_image {R θ φ:ℝ}(hr:0<R)(hf:cos (θ-φ)<1):
    Tendsto (fun ε=>green ε (circle R θ) ε (circle R φ)/ε^4) (𝓝[>] (0:ℝ))
      (𝓝 (c*(2*R)^4/(2-2*cos (θ-φ))^2)):=by
  have HP:=chord_positive hr hf
  have H:circle R θ≠circle R φ:=by
    intro E;rw [E,dist_self,zero_pow (by decide:(2:ℕ)≠0)] at HP
    linarith
  have T:=equal_depth_boundary H
  rw [show dist (circle R θ) (circle R φ)^4=(dist (circle R θ) (circle R φ)^2)^2 by ring,
    actual_chord hr] at T
  have Q:2-2*cos (θ-φ)≠0:=by linarith
  have V:c/((2-2*cos (θ-φ))/(4*R^2))^2=c*(2*R)^4/(2-2*cos (θ-φ))^2:=by
    set A:ℝ:=2-2*cos (θ-φ)
    field_simp [hr.ne',Q] <;>ring
  rwa [V] at T
/-- The literal finite image sum at integer quotient order m.
No continuation away from integer m is inferred from this. -/
theorem actual_integer_images {R θ φ:ℝ}(hr:0<R)(m:ℕ)
    (hangles:∀k:Fin m,cos (θ+2*π*(k:ℝ)/(m:ℝ)-φ)<1):
    Tendsto (fun ε=>∑k:Fin m,green ε (circle R (θ+2*π*(k:ℝ)/(m:ℝ))) ε (circle R φ)/ε^4)
      (𝓝[>] (0:ℝ)) (𝓝 (∑k:Fin m,c*(2*R)^4/(2-2*cos (θ+2*π*(k:ℝ)/(m:ℝ)-φ))^2)):=by
  exact tendsto_finsetSum Finset.univ (fun k _=>normalized_rotated_image hr (hangles k))
#print axioms actual_chord
#print axioms normalized_rotated_image
#print axioms actual_integer_images
end AdS5CFT4.Gauge.BFMutual
