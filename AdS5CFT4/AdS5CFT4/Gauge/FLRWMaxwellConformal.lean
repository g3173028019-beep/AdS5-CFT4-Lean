import AdS5CFT4.Gauge.FLRWMaxwellSource
/-! Actual conformal time derivatives, original Maxwell equations
and canonical energy density for one transverse free gauge mode.
No non-Abelian interaction or state-dependent quantum stress is
inferred. The exact a⁻⁴ scale compares conformal-time mode energy,
not arbitrary pointwise constant energy of a standing wave. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBLinear.GL.Static (diag_inv)

theorem actual_vector_time_jet {a η f g:ℝ→ℝ}{t:ℝ}
    (dη:HasDerivAt η (1/a t) t)(df:HasDerivAt f (g (η t)) (η t)):
    HasDerivAt (fun y=>f (η y)) (g (η t)/a t) t:=by
  simpa [div_eq_mul_inv,Function.comp_def] using df.comp t dη

theorem actual_vector_velocity_jet {a v η g:ℝ→ℝ}{t b:ℝ}
    (an:a t≠0)(da:HasDerivAt a (v t) t)(dη:HasDerivAt η (1/a t) t)
    (dg:HasDerivAt g b (η t)):
    HasDerivAt (fun y=>g (η y)/a y) ((b-v t*g (η t))/(a t)^2) t:=by
  apply ((dg.comp t dη).fun_div da an).congr_deriv
  simp only [Function.comp_apply]
  field_simp [an]

theorem actual_conformal_maxwell {a v η f g:ℝ→ℝ}
    (ap:∀t,0<a t)(dη:∀t,HasDerivAt η (1/a t) t)
    (df:∀s,HasDerivAt f (g s) s){x:X4}{b:ℝ}
    (da:HasDerivAt a (v (x 0)) (x 0))(dg:HasDerivAt g b (η (x 0)))(k:ℝ)(j:Ix4):
    originalMaxwell a (fun t=>f (η t)) k x j=
      if j=2 then -(b+k^2*f (η (x 0)))/a (x 0)*cos (k*x 1) else 0:=by
  have D(t:ℝ):HasDerivAt (fun y=>f (η y)) (g (η t)/a t) t:=
    actual_vector_time_jet (dη t) (df _)
  rw [actual_maxwell_equation ap D da (actual_vector_velocity_jet (ap _).ne' da (dη _) dg)]
  split_ifs <;>try rfl
  field_simp [(ap _).ne']
  ring

def actualMaxwellEnergy(a q:ℝ→ℝ)(k:ℝ)(x:X4):ℝ:=
  (∑i:Ix4,∑j:Ix4,curvature q k x 0 i*(frwMetric a x)⁻¹ i j*curvature q k x 0 j)-
    frwMetric a x 0 0/4*(∑i:Ix4,∑j:Ix4,curvature q k x i j*raisedCurvature a q k x i j)

theorem true_transverse_energy {a q u:ℝ→ℝ}{x:X4}(ap:0<a (x 0))
    (dq:∀t,HasDerivAt q (u t) t)(k:ℝ):
    actualMaxwellEnergy a q k x=
      ((u (x 0)*cos (k*x 1))^2/a (x 0)^2+(k*q (x 0)*sin (k*x 1))^2/a (x 0)^4)/2:=by
  have hn(i:Ix4):frwDiag a x i≠0:=by by_cases h:i=0 <;>simp [frwDiag,h,ap.ne']
  have ID:(frwMetric a x)⁻¹=Matrix.diagonal (fun i=>(frwDiag a x i)⁻¹):=diag_inv _ _ hn
  unfold actualMaxwellEnergy raisedCurvature
  rw [ID]
  simp_rw [actual_curvature dq]
  norm_num [Fin.sum_univ_succ,Matrix.diagonal_apply,frwDiag,frwMetric,
    AdS5CFT4.Gauge.IIBLinear.GL.Static.diagField,modePart] <;>
    field_simp [ap.ne'] <;>ring

theorem actual_radiation_energy_scale {a η f g:ℝ→ℝ}
    (ap:∀t,0<a t)(dη:∀t,HasDerivAt η (1/a t) t)(df:∀s,HasDerivAt f (g s) s)
    (x:X4)(k:ℝ):
    actualMaxwellEnergy a (fun t=>f (η t)) k x=
      ((g (η (x 0))*cos (k*x 1))^2+(k*f (η (x 0))*sin (k*x 1))^2)/(2*a (x 0)^4):=by
  have D(t:ℝ):HasDerivAt (fun y=>f (η y)) (g (η t)/a t) t:=
    actual_vector_time_jet (dη t) (df _)
  rw [true_transverse_energy (ap _) D]
  field_simp [(ap _).ne']

#print axioms actual_conformal_maxwell
#print axioms true_transverse_energy
#print axioms actual_radiation_energy_scale
end AdS5CFT4.Gauge.FLRW
