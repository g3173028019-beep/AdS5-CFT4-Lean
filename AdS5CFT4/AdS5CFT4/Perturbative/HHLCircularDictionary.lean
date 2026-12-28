import AdS5CFT4.Perturbative.HHLCircularVertex

/-! # Local non-BPS HHL comparison at fixed physical spin

Integrating the local normalized closed-string dilaton vertex and varying
the energy with fixed *integrated Noether charge* are a priori different
calculations. They give exactly the same OPE coefficient in the leading
classical equal-spin family for every integer winding and true boundary
geometry. This does not infer a quantum string dimension from its classical
value or extrapolate the classical saddle to weak coupling. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HHL
open AdS5CFT4.Protected.Witten Real Filter MeasureTheory CircularString
open scoped Topology
set_option linter.unusedSimpArgs false

def fixedEnergy (J m lam:ℝ):=sqrt (J^2+lam*m^2)
theorem fixed_charge_jet {lam J m:ℝ} (E:0<J^2+lam*m^2):
    HasDerivAt (fixedEnergy J m) (m^2/(2*fixedEnergy J m lam)) lam:=by
  have D:HasDerivAt (fun x:ℝ=>J^2+x*m^2) (m^2) lam:=by simpa using ((hasDerivAt_id lam).mul_const (m^2)).const_add (J^2)
  exact D.sqrt E.ne'
theorem noether_jet {lam κ:ℝ} (L:0<lam) (K:0<κ) (ω m:ℝ)
    (G:pullback κ ω m 0 0 1 0 1 0+pullback κ ω m 0 0 0 1 0 1=0):
    let J:=Jtotal (sqrt lam) ω m 0;let E:=Echarge (sqrt lam) κ 0
    fixedEnergy J m lam=E ∧ HasDerivAt (fixedEnergy J m) (m^2/(2*E)) lam ∧
    coupling lam κ m= -(lam*deriv (fixedEnergy J m) lam)/(2*π^2):=by
  let J:=Jtotal (sqrt lam) ω m 0
  let E:=Echarge (sqrt lam) κ 0
  have e:E=sqrt lam*κ:=(integrated (sqrt lam) κ ω m 0).1
  have EP:0<E:=by rw [e];positivity
  have S:E^2=J^2+lam*m^2:=by simpa only [E,J,sq_sqrt L.le] using string_dispersion (T:=sqrt lam) G
  have F:fixedEnergy J m lam=E:=by unfold fixedEnergy;rw [←S,sqrt_sq EP.le]
  have H:=fixed_charge_jet (show 0<J^2+lam*m^2 from S ▸ sq_pos_of_pos EP)
  rw [F] at H
  refine ⟨F,H,?_⟩
  change coupling lam κ m= -(lam*deriv (fixedEnergy J m) lam)/(2*π^2)
  unfold coupling;rw [H.deriv,e];field_simp [pi_ne_zero,K.ne',(sqrt_pos.mpr L).ne'];linear_combination -4*m^2*(sq_sqrt L.le)

theorem nonBPS_HHL {r κ lam:ℝ} (R:0<r) (K:0<κ) (L:0<lam)
    (ω:ℝ) (m:ℤ) (c v y:Vec) (V:normSq v=r^2)
    (A:0<squareDistance (heavy c v 1) y) (B:0<squareDistance (heavy c v (-1)) y)
    (G:pullback κ ω m 0 0 1 0 1 0+pullback κ ω m 0 0 0 1 0 1=0):
    let J:=Jtotal (sqrt lam) ω m 0
    vertex lam r κ ω m c v y=
      (-(lam*deriv (fixedEnergy J m) lam)/(2*π^2))*
      cftShape (cart (heavy c v 1)) (cart (heavy c v (-1))) (cart y):=by
  rw [circular_vertex R K lam ω _ c v y V A B G,(noether_jet L K ω _ G).2.2]

theorem cft_log_from_string {r κ lam:ℝ} (R:0<r) (K:0<κ) (L:0<lam)
    (ω:ℝ) (m:ℤ) (c v:Vec) (V:normSq v=r^2)
    (G:pullback κ ω m 0 0 1 0 1 0+pullback κ ω m 0 0 0 1 0 1=0)
    {offset:ℝ→ℝ} {O:ℝ} (N:HasDerivAt offset O lam):
    let J:=Jtotal (sqrt lam) ω m 0
    Tendsto (wardError (cart (heavy c v 1)) (cart (heavy c v (-1))) offset
      (fixedEnergy J m) lam (coupling lam κ m)) atTop (𝓝 0):=by
  have B:cart (heavy c v (-1))≠cart (heavy c v 1):=by
    intro T
    have Z: ∀i, v i=0:=by
      intro i;have X:=congrArg (fun x:E4=>x i) T;change c i+ -1*v i=c i+1*v i at X;linarith
    rw [show normSq v=0 by simp [normSq,Z]] at V;nlinarith
  let J:=Jtotal (sqrt lam) ω m 0
  obtain ⟨_,D,C⟩:=noether_jet L K ω m G
  exact (marginal_diagonal_iff B N D).mpr (D.deriv ▸ C)

end AdS5CFT4.Perturbative.HHL
#print axioms AdS5CFT4.Perturbative.HHL.nonBPS_HHL
#print axioms AdS5CFT4.Perturbative.HHL.cft_log_from_string
