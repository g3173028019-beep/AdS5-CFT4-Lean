import AdS5CFT4.Localization.RamifiedTorusHarmonic
/-! # Six actual orthonormal flux components on rectangular T⁴
Orient complementary planes (01,23),(02,−13),(03,12).
Only the first normal component has subtraction α and only its
complementary tangent component has the η phase. -/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.RamifiedTorus
structure Rect where
  A1 : ℝ
  B1 : ℝ
  A2 : ℝ
  B2 : ℝ
  A3 : ℝ
  B3 : ℝ
  V : ℝ
  A1_pos : 0<A1
  B1_pos : 0<B1
  A2_pos : 0<A2
  B2_pos : 0<B2
  A3_pos : 0<A3
  B3_pos : 0<B3
  vol1 : V=A1*B1
  vol2 : V=A2*B2
  vol3 : V=A3*B3
def rectOfLengths (l0 l1 l2 l3 : ℝ) (h0 : 0<l0) (h1 : 0<l1) (h2 : 0<l2) (h3 : 0<l3) : Rect :=
  ⟨l0*l1,l2*l3,l0*l2,l1*l3,l0*l3,l1*l2,l0*l1*l2*l3,
    by positivity,by positivity,by positivity,by positivity,by positivity,by positivity,
    by ring,by ring,by ring⟩
def fullCurvature (u1 v1 u2 v2 u3 v3 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,u1,u2,u3;-u1,0,v3,-v2;-u2,-v3,0,v1;-u3,v2,-v1,0]
theorem full_norm (u1 v1 u2 v2 u3 v3 : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4,(fullCurvature u1 v1 u2 v2 u3 v3 i j)^2)=
      2*(u1^2+v1^2+u2^2+v2^2+u3^2+v3^2) := by
  simp [fullCurvature,Fin.sum_univ_succ]
  ring
theorem full_wedge (u1 v1 u2 v2 u3 v3 : ℝ) :
    wedge (fullCurvature u1 v1 u2 v2 u3 v3)=2*(u1*v1+u2*v2+u3*v3) := by
  simp [fullCurvature,wedge]
def fieldOfFlux (r : Rect) (a : ℝ) (m1 n1 m2 n2 m3 n3 : ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fullCurvature (2*π*((m1:ℝ)-a)/r.A1) (2*π*(n1:ℝ)/r.B1)
    (2*π*(m2:ℝ)/r.A2) (2*π*(n2:ℝ)/r.B2)
    (2*π*(m3:ℝ)/r.A3) (2*π*(n3:ℝ)/r.B3)
def fullAction (r : Rect) (g a : ℝ) (m1 n1 m2 n2 m3 n3 : ℤ) : ℝ :=
  r.V/(4*g)*(∑ i : Fin 4, ∑ j : Fin 4,(fieldOfFlux r a m1 n1 m2 n2 m3 n3 i j)^2)
def fullCharge (r : Rect) (a : ℝ) (m1 n1 m2 n2 m3 n3 : ℤ) : ℝ :=
  r.V/(8*π^2)*wedge (fieldOfFlux r a m1 n1 m2 n2 m3 n3)
theorem full_action_split (r : Rect) (g a : ℝ) (m1 n1 m2 n2 m3 n3 : ℤ) :
    fullAction r g a m1 n1 m2 n2 m3 n3 =
      action r.A1 r.B1 g a m1 n1+action r.A2 r.B2 g 0 m2 n2+action r.A3 r.B3 g 0 m3 n3 := by
  unfold fullAction fieldOfFlux
  rw [full_norm]
  unfold action curvature
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.of_apply,Matrix.head_cons,Matrix.tail_cons]
  rw [←r.vol1,←r.vol2,←r.vol3]
  ring
theorem full_charge_split (r : Rect) (a : ℝ) (m1 n1 m2 n2 m3 n3 : ℤ) :
    fullCharge r a m1 n1 m2 n2 m3 n3 =
      charge r.A1 r.B1 a m1 n1+charge r.A2 r.B2 0 m2 n2+charge r.A3 r.B3 0 m3 n3 := by
  unfold fullCharge fieldOfFlux charge curvature wedge
  simp [fullCurvature]
  rw [←r.vol1,←r.vol2,←r.vol3]
  ring
theorem full_charge_value (r : Rect) (a : ℝ) (m1 n1 m2 n2 m3 n3 : ℤ) :
    fullCharge r a m1 n1 m2 n2 m3 n3 = ((m1:ℝ)-a)*n1+(m2:ℝ)*n2+(m3:ℝ)*n3 := by
  rw [full_charge_split,actual_charge r.A1_pos r.B1_pos,actual_charge r.A2_pos r.B2_pos,
    actual_charge r.A3_pos r.B3_pos,sub_zero,sub_zero]
def fullWeight (r : Rect) (g θ a e : ℝ) (m1 n1 m2 n2 m3 n3 : ℤ) : ℂ :=
  Complex.exp (-((fullAction r g a m1 n1 m2 n2 m3 n3:ℝ):ℂ)+
    Complex.I*(θ:ℂ)*(fullCharge r a m1 n1 m2 n2 m3 n3:ℂ)-
    2*π*Complex.I*(e:ℂ)*(n1:ℂ))
theorem full_weight_split (r : Rect) {g : ℝ} (hg : 0<g) (θ a e : ℝ) (m1 n1 m2 n2 m3 n3 : ℤ) :
    fullWeight r g θ a e m1 n1 m2 n2 m3 n3 =
      weight (rho r.A1 r.B1) (θ/(2*π)) (2*π/g) a e m1 n1*
        (weight (rho r.A2 r.B2) (θ/(2*π)) (2*π/g) 0 0 m2 n2*
         weight (rho r.A3 r.B3) (θ/(2*π)) (2*π/g) 0 0 m3 n3) := by
  rw [weight_physical r.A1_pos r.B1_pos hg,weight_physical r.A2_pos r.B2_pos hg,
    weight_physical r.A3_pos r.B3_pos hg]
  unfold fullWeight
  rw [full_action_split,full_charge_split,←Complex.exp_add,←Complex.exp_add]
  push_cast
  congr 1;ring
#print axioms full_action_split
#print axioms full_charge_value
#print axioms full_weight_split
end AdS5CFT4.Localization.RamifiedTorus
