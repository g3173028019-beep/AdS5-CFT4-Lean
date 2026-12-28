import AdS5CFT4.SUSY.RankGraphNormal
/-! Actual normal displacement φ=δX/y, y=√(1+q²)z,
in the open AdS4 radial coordinate; no angular-dependent graph or
gauge-field variation. The displacement mass is read by a genuine
boundary total derivative of the measured graph kinetic term. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankGraphNormal
open Real Matrix BigOperators
open AdS5CFT4.SUSY.RankNormal (c cpos)
open AdS5CFT4.Moduli.CoulombDilaton (Vec minkNorm sign)
def openJet(q:ℝ)(p:Vec):Vec:=![p 0,sqrt (c q)*p 1,p 2,p 3]
theorem actual_open_kinetic(q:ℝ)(p:Vec):
 minkNorm (openJet q p)-q^2*((openJet q p) 1)^2/c q=minkNorm p:=by
 simp [minkNorm,openJet,AdS5CFT4.Moduli.CoulombDilaton.sign,Fin.sum_univ_succ,mul_pow,sq_sqrt (cpos q).le]
 field_simp [(cpos q).ne']
 unfold c
 ring
lemma normal_jet(φ:ℝ→ℝ)(u y:ℝ)(H:HasDerivAt φ u y):
 HasDerivAt (fun z=>z*φ z) (φ y+y*u) y:=by
 simpa using (hasDerivAt_id' y).fun_mul H
theorem actual_mass_boundary(φ:ℝ→ℝ)(u par:ℝ){y:ℝ}(Y:0<y)(H:HasDerivAt φ u y):
 HasDerivAt (fun z=>φ z^2/z^3)
  (((φ y+y*u)^2+y^2*par)/y^4-
   ((u^2+par)/y^2+4*φ y^2/y^4)) y:=by
 have D:HasDerivAt (fun y:ℝ=>y^3) (3*y^2) y:=by
  simpa using hasDerivAt_pow 3 y
 apply ((H.pow 2).div D (pow_ne_zero 3 Y.ne')).congr_deriv
 simp only [Pi.pow_apply]
 field_simp [Y.ne'] <;>ring
theorem displacement_dimension(Δ:ℝ)(D:3/2≤Δ):Δ*(Δ-3)=4↔Δ=4:=by
 constructor
 · intro H
   have Q:(Δ-4)*(Δ+1)=0:=by nlinarith
   exact sub_eq_zero.mp ((mul_eq_zero.mp Q).resolve_right (by linarith))
 · rintro rfl;norm_num
#print axioms actual_open_kinetic
#print axioms actual_mass_boundary
#print axioms displacement_dimension
end AdS5CFT4.SUSY.RankGraphNormal
