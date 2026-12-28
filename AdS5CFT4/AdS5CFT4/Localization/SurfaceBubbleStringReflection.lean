import AdS5CFT4.Localization.SurfaceBubbleStringRay
/-! Actual Euclidean method-of-images path for the selected
reflected GW string. The extension of the full orbit geometry
through y=0 and the global instability are not proved here.
The unfolded and reflected paths have identical exact lengths. -/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.SurfaceBubbleString

theorem speed_scale(k:ℝ)(u:Fin 3 → ℝ):
    speed (fun i=>k*u i)=|k| * speed u:=by
  unfold speed sqLength
  simp_rw [mul_pow,←mul_sum]
  rw [sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]

theorem speed_mirror(p:Fin 3 → ℝ):speed (mirror p)=speed p:=by unfold speed;rw [mirror_sq]

def crossingTime(p q:Fin 3 → ℝ):ℝ:=p 2/(p 2+q 2)
def crossing(p q:Fin 3 → ℝ):Fin 3 → ℝ:=line (mirror p) q (crossingTime p q)

theorem crossing_interior(p q:Fin 3 → ℝ)(P:0 < p 2)(Q:0 < q 2):
    0 < crossingTime p q ∧ crossingTime p q < 1:=by
  unfold crossingTime
  exact ⟨div_pos P (add_pos P Q),(div_lt_one (add_pos P Q)).2 (by linarith)⟩

theorem crossing_plane(p q:Fin 3 → ℝ)(P:0 < p 2)(Q:0 < q 2):
    crossing p q 2=0:=by
  unfold crossing crossingTime line mirror
  simp
  field_simp [(add_pos P Q).ne']
  <;>ring

theorem fixed_crossing(p q:Fin 3 → ℝ)(P:0 < p 2)(Q:0 < q 2):
    mirror (crossing p q)=crossing p q:=by
  ext i
  fin_cases i <;>simp [mirror,crossing_plane p q P Q]

theorem reflecting_displacement(p q:Fin 3 → ℝ)(P:0 < p 2)(Q:0 < q 2):
    mirror (displacement p (crossing p q))=displacement (mirror p) (crossing p q):=by
  ext i
  fin_cases i <;>simp [mirror,displacement,crossing_plane p q P Q]

theorem first_segment(p q:Fin 3 → ℝ)(P:0 < p 2)(Q:0 < q 2):
    speed (displacement p (crossing p q))=crossingTime p q*speed (displacement (mirror p) q):=by
  rw [←speed_mirror,reflecting_displacement p q P Q]
  have E:displacement (mirror p) (crossing p q)=fun i=>crossingTime p q*displacement (mirror p) q i:=by
    ext i;unfold displacement crossing line;ring
  rw [E,speed_scale,abs_of_pos (crossing_interior p q P Q).1]

theorem second_segment(p q:Fin 3 → ℝ)(P:0 < p 2)(Q:0 < q 2):
    speed (displacement (crossing p q) q)=(1-crossingTime p q)*speed (displacement (mirror p) q):=by
  have E:displacement (crossing p q) q=fun i=>(1-crossingTime p q)*displacement (mirror p) q i:=by
    ext i;unfold displacement crossing line;ring
  rw [E,speed_scale,abs_of_pos (sub_pos.mpr (crossing_interior p q P Q).2)]

theorem actual_reflected_path(p q:Fin 3 → ℝ)(P:0 < p 2)(Q:0 < q 2):
    length (fun _=>displacement p (crossing p q))+
      length (fun _=>displacement (crossing p q) q)=speed (displacement (mirror p) q):=by
  rw [line_saturates,line_saturates,first_segment p q P Q,second_segment p q P Q]
  ring

#print axioms actual_reflected_path
end AdS5CFT4.Localization.SurfaceBubbleString
