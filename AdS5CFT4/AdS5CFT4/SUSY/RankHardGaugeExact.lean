import AdS5CFT4.SUSY.RankHardGaugeCart
/-! Linearised gauge-exact hard mode on the negative Nahm pole.
Gauge parameter w(z) gives A_z=w′ and φ_i=i L_i w/z.
At fixed Euclidean parallel momentum squared p, the *original*
hard mass operator applied to these actual radial jets intertwines
the ghost radial differential operator, including its derivative
in the radial gauge slot. No complete BRST quotient asserted. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
open Complex Matrix BigOperators
variable {V:Type*}[AddCommGroup V][Module ℂ V]
variable (E F Z:Op V)
theorem original_spin_rows(v:Field V):
 spin4 sourceT E F Z v=
 ![I•(LX E F Z (v 3)+LY E F Z (v 2)-LZ E F Z (v 1)),
   I•(LY E F Z (v 3)+LZ E F Z (v 0)-LX E F Z (v 2)),
   I•(LZ E F Z (v 3)+LX E F Z (v 1)-LY E F Z (v 0)),
   (-I)•(LX E F Z (v 0)+LY E F Z (v 1)+LZ E F Z (v 2))]:=by
 simp_rw [spin4,actual_source]
 funext i
 fin_cases i <;>simp [fa,ca,T,T1,T2,T3,Fin.sum_univ_three,Fin.sum_univ_four,LX,LY,LZ,
  smul_add,smul_sub,smul_neg,neg_smul] <;>module
def gaugeJet(z:ℂ)(w u:V):Field V:=![(I/z)•LX E F Z w,(I/z)•LY E F Z w,(I/z)•LZ E F Z w,u]
def gaugeSecond(z:ℂ)(w u v r:V):Field V:=
 ![(I/z)•LX E F Z v-(2*I/z^2)•LX E F Z u+(2*I/z^3)•LX E F Z w,
   (I/z)•LY E F Z v-(2*I/z^2)•LY E F Z u+(2*I/z^3)•LY E F Z w,
   (I/z)•LZ E F Z v-(2*I/z^2)•LZ E F Z u+(2*I/z^3)•LZ E F Z w,r]
variable (hE:∀v,Z (E v)=E (Z v)+E v)
 (hF:∀v,Z (F v)=F (Z v)-F v)
 (hEF:∀v,E (F v)=F (E v)+(2:ℂ) • Z v)
include hE hF hEF
theorem actual_spin_gauge(z:ℂ)(w u:V):
 spin4 sourceT E F Z (gaugeJet E F Z z w u)=
 ![I•LX E F Z u-(I/z)•LX E F Z w,
   I•LY E F Z u-(I/z)•LY E F Z w,
   I•LZ E F Z u-(I/z)•LZ E F Z w,z⁻¹•orbital E F Z w]:=by
 rw [original_spin_rows]
 funext i
 fin_cases i
 · change I•(LX E F Z u+LY E F Z ((I/z)•LZ E F Z w)-LZ E F Z ((I/z)•LY E F Z w))=
    I•LX E F Z u-(I/z)•LX E F Z w
   simp only [map_smul,smul_add,smul_sub,smul_smul]
   rw [show LY E F Z (LZ E F Z w)=LZ E F Z (LY E F Z w)+I•LX E F Z w from
     (sub_eq_iff_eq_add.mp (cart23 E F Z hE hF w)).trans (add_comm _ _)]
   simp only [smul_add,smul_smul]
   match_scalars <;>ring_nf <;>norm_num [Complex.I_sq,Complex.I_pow_three]
 · change I•(LY E F Z u+LZ E F Z ((I/z)•LX E F Z w)-LX E F Z ((I/z)•LZ E F Z w))=
    I•LY E F Z u-(I/z)•LY E F Z w
   simp only [map_smul,smul_add,smul_sub,smul_smul]
   rw [show LZ E F Z (LX E F Z w)=LX E F Z (LZ E F Z w)+I•LY E F Z w from
     (sub_eq_iff_eq_add.mp (cart31 E F Z hE hF w)).trans (add_comm _ _)]
   simp only [smul_add,smul_smul]
   match_scalars <;>ring_nf <;>norm_num [Complex.I_sq,Complex.I_pow_three]
 · change I•(LZ E F Z u+LX E F Z ((I/z)•LY E F Z w)-LY E F Z ((I/z)•LX E F Z w))=
    I•LZ E F Z u-(I/z)•LZ E F Z w
   simp only [map_smul,smul_add,smul_sub,smul_smul]
   rw [show LX E F Z (LY E F Z w)=LY E F Z (LX E F Z w)+I•LZ E F Z w from
     (sub_eq_iff_eq_add.mp (cart12 E F Z hEF w)).trans (add_comm _ _)]
   simp only [smul_add,smul_smul]
   match_scalars <;>ring_nf <;>norm_num [Complex.I_sq,Complex.I_pow_three]
 · change (-I)•(LX E F Z ((I/z)•LX E F Z w)+LY E F Z ((I/z)•LY E F Z w)+LZ E F Z ((I/z)•LZ E F Z w))=z⁻¹•orbital E F Z w
   rw [orbital_cart E F Z hEF]
   simp only [map_smul,smul_add,smul_smul]
   match_scalars <;>ring_nf <;>norm_num [Complex.I_sq]
def ghost(z p:ℂ)(w v:V):V:= -v+p•w+(z^2)⁻¹•orbital E F Z w
def ghostD(z p:ℂ)(w u r:V):V:= -r+p•u+(z^2)⁻¹•orbital E F Z u-(2/z^3)•orbital E F Z w
theorem gauge_exact(z p:ℂ)(H:z≠0)(w u v r:V):
 -(gaugeSecond E F Z z w u v r)+p•gaugeJet E F Z z w u+
  (z^2)⁻¹•mass4 sourceT E F Z (gaugeJet E F Z z w u)=
 gaugeJet E F Z z (ghost E F Z z p w v) (ghostD E F Z z p w u r):=by
 unfold mass4
 rw [actual_spin_gauge E F Z hE hF hEF]
 funext i
 fin_cases i
 · change -((I/z)•LX E F Z v-(2*I/z^2)•LX E F Z u+(2*I/z^3)•LX E F Z w)+p•((I/z)•LX E F Z w)+
     (z^2)⁻¹•(orbital E F Z ((I/z)•LX E F Z w)-(2:ℂ)•(I•LX E F Z u-(I/z)•LX E F Z w))=
     (I/z)•LX E F Z (ghost E F Z z p w v)
   simp [ghost,map_smul,map_neg,map_add,smul_add,smul_neg,smul_sub,smul_smul,orbital_comm_x E F Z hE hF hEF]
   match_scalars <;>field_simp [H] <;>ring
 · change -((I/z)•LY E F Z v-(2*I/z^2)•LY E F Z u+(2*I/z^3)•LY E F Z w)+p•((I/z)•LY E F Z w)+
     (z^2)⁻¹•(orbital E F Z ((I/z)•LY E F Z w)-(2:ℂ)•(I•LY E F Z u-(I/z)•LY E F Z w))=
     (I/z)•LY E F Z (ghost E F Z z p w v)
   simp [ghost,map_smul,map_neg,map_add,smul_add,smul_neg,smul_sub,smul_smul,orbital_comm_y E F Z hE hF hEF]
   match_scalars <;>field_simp [H] <;>ring
 · change -((I/z)•LZ E F Z v-(2*I/z^2)•LZ E F Z u+(2*I/z^3)•LZ E F Z w)+p•((I/z)•LZ E F Z w)+
     (z^2)⁻¹•(orbital E F Z ((I/z)•LZ E F Z w)-(2:ℂ)•(I•LZ E F Z u-(I/z)•LZ E F Z w))=
     (I/z)•LZ E F Z (ghost E F Z z p w v)
   simp [ghost,map_smul,map_neg,map_add,smul_add,smul_neg,smul_sub,smul_smul,orbital_comm_z E F Z hE hF hEF]
   match_scalars <;>field_simp [H] <;>ring
 · change -r+p•u+(z^2)⁻¹•(orbital E F Z u-(2:ℂ)•(z⁻¹•orbital E F Z w))=
     ghostD E F Z z p w u r
   simp [ghostD,smul_add,smul_sub,smul_smul]
   match_scalars <;>field_simp [H] <;>ring
theorem ghost_on_shell(z p:ℂ)(H:z≠0)(w u v r:V)
 (G:ghost E F Z z p w v=0)(GD:ghostD E F Z z p w u r=0):
 -(gaugeSecond E F Z z w u v r)+p•gaugeJet E F Z z w u+
  (z^2)⁻¹•mass4 sourceT E F Z (gaugeJet E F Z z w u)=0:=by
 rw [gauge_exact E F Z hE hF hEF z p H,G,GD]
 funext i;fin_cases i <;>simp [gaugeJet]
#print axioms original_spin_rows
#print axioms actual_spin_gauge
#print axioms gauge_exact
#print axioms ghost_on_shell
end AdS5CFT4.SUSY.RankHard
