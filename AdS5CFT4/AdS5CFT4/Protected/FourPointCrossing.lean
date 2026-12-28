import AdS5CFT4.Protected.FourPointD

/-! # Conformal covariance and the two crossing generators for the actual AdS₅ contact
The inversion acts on the *integrated* half-space, with its full 5-dimensional
Jacobian. The reduced equal-weight function is defined from the positive
position-space D diagram, not postulated to obey crossing. No exchange or loop
amplitude and no superconformal Ward identity are smuggled in. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four
open Real MeasureTheory Set Filter EuclideanGeometry
open scoped Topology
private def bulkD (d : ℝ) (x y w v : E4) (Z : Ambient 4) :=
  inverseVolume Z*leg d x Z*leg d y Z*leg d w Z*leg d v Z
private theorem bulkD_integral (d : ℝ) (x y w v : E4) :
    D d x y w v = ∫ Z in upper,bulkD d x y w v Z := by
  apply coord_transport
  intro Z hZ
  simp only [bulkD,density,inverseVolume,leg_realized d _ hZ]
  norm_num

def primary (d : ℝ) (c x : E4) := (dist x c)^(-2*d)

theorem inversion_covariance (d : ℝ) (c : E4) {x y w v : E4}
    (hx : x≠c) (hy : y≠c) (hw : w≠c) (hv : v≠c) :
    D d x y w v=primary d c x*primary d c y*primary d c w*primary d c v*
      D d (invBdy c x) (invBdy c y) (invBdy c w) (invBdy c v) := by
  rw [bulkD_integral, invert_integral c, bulkD_integral,←integral_const_mul]
  apply setIntegral_congr_fun upper_measurable
  intro Z hZ
  simp only [bulkD,primary,other_inverse_leg d hZ hx,other_inverse_leg d hZ hy,
    other_inverse_leg d hZ hw,other_inverse_leg d hZ hv]
  linear_combination (dist x c)^(-2*d)*(dist y c)^(-2*d)*(dist w c)^(-2*d)*(dist v c)^(-2*d)*
    leg d (invBdy c x) Z*leg d (invBdy c y) Z*leg d (invBdy c w) Z*leg d (invBdy c v) Z*
    volume_inverse hZ c

theorem swap12 (d : ℝ) (x y w v : E4) : D d y x w v=D d x y w v := by
  unfold D;apply integral_congr_ae;filter_upwards with P;unfold density;ring

theorem swap13 (d : ℝ) (x y w v : E4) : D d w y x v=D d x y w v := by
  unfold D;apply integral_congr_ae;filter_upwards with P;unfold density;ring

def U (x y w v : E4) := (dist x y*dist w v/(dist x w*dist y v))^2
def V (x y w v : E4) := (dist x v*dist y w/(dist x w*dist y v))^2
def reduced (d : ℝ) (x y w v : E4) := (dist x y*dist w v)^(2*d)*D d x y w v

theorem crossing12 (d : ℝ) {x y w v : E4} (h : separated x y w v) :
    U y x w v=U x y w v/V x y w v ∧ V y x w v=(V x y w v)⁻¹ ∧
    reduced d y x w v=reduced d x y w v := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
  constructor
  · unfold U V;rw [dist_comm y x];field_simp [(dist_pos.mpr ab).ne',(dist_pos.mpr ac).ne',
      (dist_pos.mpr ad).ne',(dist_pos.mpr bc).ne',(dist_pos.mpr bd).ne',(dist_pos.mpr cd).ne'] <;> ring
  constructor
  · unfold V;rw [←inv_pow,inv_div];ring
  · rw [reduced,reduced,swap12 d,dist_comm y x]

theorem crossing13 (d : ℝ) {x y w v : E4} (h : separated x y w v) :
    U w y x v=V x y w v ∧ V w y x v=U x y w v ∧
    reduced d w y x v=(V x y w v/U x y w v)^d*reduced d x y w v := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
  have R : V x y w v/U x y w v=((dist y w*dist x v)/(dist x y*dist w v))^2 := by
    unfold U V;field_simp [(dist_pos.mpr ab).ne',(dist_pos.mpr ac).ne',(dist_pos.mpr ad).ne',
      (dist_pos.mpr bc).ne',(dist_pos.mpr bd).ne',(dist_pos.mpr cd).ne'] <;> ring
  constructor
  · unfold U V;rw [dist_comm w y,dist_comm w x];ring
  constructor
  · unfold U V;rw [dist_comm y x,dist_comm w x];ring
  · rw [R,reduced,reduced,swap13 d,dist_comm w y,←rpow_two,←rpow_mul (by positivity)]
    rw [div_rpow (by positivity) (by positivity)]
    set F := (dist x y*dist w v)^(2*d)
    have hF : F≠0 := (rpow_pos_of_pos (mul_pos (dist_pos.mpr ab) (dist_pos.mpr cd)) _).ne'
    field_simp [hF]

end AdS5CFT4.Protected.Witten.Contact.Four
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.inversion_covariance
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.crossing13
