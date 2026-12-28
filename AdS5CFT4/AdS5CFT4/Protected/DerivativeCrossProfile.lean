import AdS5CFT4.Protected.DerivativeProjective
import AdS5CFT4.Protected.ContactMellinAmplitude

/-! # The marked contact as an actual function of physical cross-ratios
The marked physical pair is x₃,x₄. Its squared separation multiplies the
projective Schwinger coordinates for these two precise legs; hence the
canonical insertion is Uxy/Q rather than Vx/Q or a free postulate. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open Real MeasureTheory Set Filter Derivative

def fraction (U V:ℝ) (u:Shape) := U*u.2.2*u.1/Q U V u.2.2 u.1 u.2.1
def firstProfile (d U V:ℝ) := ∫ a,fraction U V a*shape d U V a ∂triples

namespace Six

lemma marked_calibration (s:Six) (d:ℝ) :
   (∫ u,(s.be*u.1*u.2.2/s.rawQ u)*s.raw d u ∂triples)=
   ((s.ab*s.ce)⁻¹)^d*firstProfile d s.crossU s.crossV := by
  have ha:0<s.sy:=div_pos s.h2 s.h4
  have hb:0<s.sz:=div_pos s.h1 s.h4
  have hc:0<s.sx:=div_pos s.h2 s.h6
  have hf:0<s.F:=div_pos (mul_pos s.h1 s.h2) s.h4
  have eq : s.be*s.sy*s.sx=s.crossU*s.F := by
    unfold sy sx crossU F;field_simp [s.h1.ne',s.h4.ne',s.h6.ne'] <;> ring
  rw [diagonal_integral ha hb hc, firstProfile,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [cone_ae] with u hu
  let v:Shape:=(s.sy*u.1,(s.sz*u.2.1,s.sx*u.2.2))
  have x:0<u.2.2:=hu.2.2;have y:0<u.1:=hu.1;have z:0<u.2.1:=hu.2.1
  have U:0<s.crossU:=div_pos (mul_pos s.h2 s.h5) (mul_pos s.h1 s.h6)
  have V:0<s.crossV:=div_pos (mul_pos s.h3 s.h4) (mul_pos s.h1 s.h6)
  have hq:0<Q s.crossU s.crossV u.2.2 u.1 u.2.1:=by unfold Q;positivity
  have ep:s.be*v.1*v.2.2/s.rawQ v=fraction s.crossU s.crossV u := by
    unfold v;rw [s.qcal,fraction];dsimp only;field_simp [hq.ne',hf.ne'];linear_combination eq
  change (s.sy*s.sz*s.sx)*((s.be*v.1*v.2.2/s.rawQ v)*s.raw d v)=_
  rw [ep]
  have hh:=s.calibration_point d hu
  change s.sy*s.sz*s.sx*s.raw d v=_ at hh
  linear_combination fraction s.crossU s.crossV u * hh
end Six

theorem physical_marked {d:ℝ} (hd:1<d) {x y w v:E4} (h:separated x y w v) :
    (∫ P,corr d x w y v P ∂halfSpace 4)=amplitude d*((2*d-2)/d^2)*(2*d*Gamma (2*d))*
    ((dist x w*dist y v)^2)⁻¹^d*firstProfile d (U x y w v) (V x y w v) := by
  have H : separated x w y v := ⟨h.2.1,h.1,h.2.2.1,h.2.2.2.1.symm,h.2.2.2.2.2,h.2.2.2.2.1⟩
  let s:=distances h
  have m (a:Shape) : markedShape d x w y v a=(s.be*a.1*a.2.2/s.rawQ a)*s.raw d a := by
    unfold markedShape projectiveDensity projectiveQ lengths coords pairsQ Six.raw Six.rawQ s distances
    dsimp only;rw [one_rpow];ring
  have U1:s.crossU=U x y w v:=by unfold s distances Six.crossU U;dsimp;ring
  have V1:s.crossV=V x y w v:=by unfold s distances Six.crossV V;dsimp;rw [dist_comm w y];ring
  rw [corr_projective hd H];simp_rw [m];rw [s.marked_calibration,U1,V1]
  change _*(((dist x w^2*dist y v^2)⁻¹)^d*_)=_
  rw [←mul_pow];unfold amplitude;ring

def derivativeProfile (d U V:ℝ) := (amplitude d*Gamma (2*d))*
  (d^2*profile d U V-4*d*(2*d-2)*firstProfile d U V)

theorem physical_vertex {d:ℝ} (hd:1<d) {x y w v:E4} (h:separated x y w v) :
    (∫ P,vertex d x w y v P ∂halfSpace 4)=((dist x w*dist y v)^2)⁻¹^d*
      derivativeProfile d (U x y w v) (V x y w v) := by
  have H : separated x w y v := ⟨h.2.1,h.1,h.2.2.1,h.2.2.2.1.symm,h.2.2.2.2.2,h.2.2.2.2.1⟩
  have sw : D d x w y v=D d x y w v := by unfold D;apply integral_congr_ae;filter_upwards with P;unfold density;ring
  rw [integrated_vertex hd H,sw,physical_contact hd h,physical_marked hd h,derivativeProfile,contactProfile]
  field_simp [show d≠0 by linarith];ring

end AdS5CFT4.Protected.Witten.Contact.Four.Mellin
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.Mellin.physical_vertex
