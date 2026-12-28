import AdS5CFT4.Protected.BFExchangeProjective
import AdS5CFT4.Protected.DerivativeCrossProfile

/-! # Apparent inverse marked monomial from the on-shell exchanged BF field
After exchanging the two bare BF legs of labels 3 and 4, the physical
conformal shape carries Q/(Uxy), not a prescribed Mellin denominator. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open Real MeasureTheory Set Filter Contact Four Mellin
def invProfile (d U V:ℝ) := ∫ a,(fraction U V a)⁻¹*shape d U V a ∂triples

lemma calibrate_inverse (s:Six) :
   (∫ u,(s.be*u.1*u.2.2/s.rawQ u)⁻¹*s.raw 2 u ∂triples)=
   ((s.ab*s.ce)⁻¹)^(2:ℝ)*invProfile 2 s.crossU s.crossV := by
  have ha:0<s.sy:=div_pos s.h2 s.h4;have hb:0<s.sz:=div_pos s.h1 s.h4;have hc:0<s.sx:=div_pos s.h2 s.h6
  have hf:0<s.F:=div_pos (mul_pos s.h1 s.h2) s.h4
  have e:s.be*s.sy*s.sx=s.crossU*s.F := by unfold Six.sy Six.sx Six.crossU Six.F;field_simp [s.h1.ne',s.h4.ne',s.h6.ne'] <;> ring
  rw [diagonal_integral ha hb hc,invProfile,←integral_const_mul];apply integral_congr_ae
  filter_upwards [cone_ae] with u hu
  let v:Shape:=(s.sy*u.1,(s.sz*u.2.1,s.sx*u.2.2))
  have y:0<u.1:=hu.1;have z:0<u.2.1:=hu.2.1;have x:0<u.2.2:=hu.2.2
  have U:0<s.crossU:=div_pos (mul_pos s.h2 s.h5) (mul_pos s.h1 s.h6)
  have V:0<s.crossV:=div_pos (mul_pos s.h3 s.h4) (mul_pos s.h1 s.h6)
  have hq:0<Q s.crossU s.crossV u.2.2 u.1 u.2.1:=by unfold Q;positivity
  have ep:s.be*v.1*v.2.2/s.rawQ v=fraction s.crossU s.crossV u := by
    unfold v;rw [s.qcal,fraction];dsimp only;field_simp [hq.ne',hf.ne'];linear_combination e
  change (s.sy*s.sz*s.sx)*((s.be*v.1*v.2.2/s.rawQ v)⁻¹*s.raw 2 v)=_
  rw [ep];have hh:=s.calibration_point 2 hu
  change s.sy*s.sz*s.sx*s.raw 2 v=_ at hh
  linear_combination (fraction s.crossU s.crossV u)⁻¹*hh

theorem physical_exchange {x y w v:E4} (h:separated x y w v) :
    exchangeDiagram x w y v=((dist x w*dist y v)^2)⁻¹^2*
      (π^2/4*invProfile 2 (U x y w v) (V x y w v)) := by
  have H : separated x w y v := ⟨h.2.1,h.1,h.2.2.1,h.2.2.2.1.symm,h.2.2.2.2.2,h.2.2.2.2.1⟩
  let s:=distances h
  have eQ (u:Shape) : projectiveQ x w y v u=s.rawQ u := by
    unfold projectiveQ coords pairsQ s distances Six.rawQ;dsimp only;ring
  have M: (fun u=>shapeM x w y v u/(dist w v^2))=ᵐ[triples] fun u=>(s.be*u.1*u.2.2/s.rawQ u)⁻¹*s.raw 2 u := by
    filter_upwards [cone_ae] with u hu
    have hz:0<s.rawQ u:=eQ u ▸ projectiveQ_pos H hu
    have hy:0<u.1:=hu.1;have hx:0<u.2.2:=hu.2.2;have hb:=s.h5
    change u.2.1/(projectiveQ x w y v u)^3/s.be=_;rw [eQ,Six.raw]
    norm_num [rpow_neg_eq_inv_rpow];field_simp [hy.ne',hx.ne',hb.ne',hz.ne'] <;> ring
  have U1:s.crossU=U x y w v:=by unfold s distances Six.crossU U;dsimp;ring
  have V1:s.crossV=V x y w v:=by unfold s distances Six.crossV V;dsimp;rw [dist_comm w y];ring
  rw [exchange_projective H]
  calc
    _=π^2/4*∫ u,shapeM x w y v u/dist w v^2 ∂triples := by rw [integral_div];ring
    _=_ := by
      rw [integral_congr_ae M,calibrate_inverse,U1,V1,rpow_two]
      change π^2/4*(((dist x w^2*dist y v^2)⁻¹)^2*_)=_
      rw [←mul_pow];ring

end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.physical_exchange
