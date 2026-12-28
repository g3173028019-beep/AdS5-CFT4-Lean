import AdS5CFT4.Protected.UnequalFourMarkedStrip

/-! Actual position and Mellin normalization when a marked pair is
multiplied by its squared boundary distance. The positive diagonal
calibration cancels that distance against all shifted external
powers, leaving U or V only for their corresponding monomials.
The strict real Mellin transform then shifts exactly the corresponding
six-Gamma edge. Applies to the previously kernel-checked local mixed
vector/tensor exchange reductions with their independent marked L1. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open Real MeasureTheory Set Filter Mellin

def edgeDist(s:Six):Edge→ℝ|.ab=>s.ab|.ac=>s.ac|.ae=>s.ae|.bc=>s.bc|.be=>s.be|.ce=>s.ce
def bias(e:Edge)(U V:ℝ):ℝ:=U^(e.mark .be)*V^(e.mark .ae)
lemma externalScale_raised(w:Weights)(s:Six)(e:Edge):
 externalScale (raised w e) s=externalScale w s*(s.sy^e.incB*s.sz^e.incC*s.sx^e.incE*s.F^(-(1:ℝ))) :=by
 have Sy:0<s.sy:=div_pos s.h2 s.h4
 have Sz:0<s.sz:=div_pos s.h1 s.h4
 have Sx:0<s.sx:=div_pos s.h2 s.h6
 have F:0<s.F:=div_pos (mul_pos s.h1 s.h2) s.h4
 unfold externalScale
 rw [raised_D]
 change s.sy^(w.b+e.incB)*s.sz^(w.c+e.incC)*s.sx^(w.e+e.incE)*s.F^(-(w.D+1))=_
 rw [rpow_add Sy,rpow_add Sz,rpow_add Sx,show -(w.D+1)= -w.D+(-1) by ring,rpow_add F];ring
lemma actual_edge_distance_calibration(s:Six)(e:Edge):
 edgeDist s e*(s.sy^e.incB*s.sz^e.incC*s.sx^e.incE*s.F^(-(1:ℝ)))=bias e s.crossU s.crossV:=by
 cases e <;>simp [edgeDist,bias,Edge.mark,Edge.incB,Edge.incC,Edge.incE,rpow_neg_one,Six.sy,Six.sz,Six.sx,Six.F,Six.crossU,Six.crossV] <;>
 field_simp [s.h1.ne',s.h2.ne',s.h3.ne',s.h4.ne',s.h5.ne',s.h6.ne'] <;>ring

def markedProfile(w:Weights)(e:Edge)(U V:ℝ):ℝ:=bias e U V*profile (raised w e) U V

theorem actual_marked_position(w:Weights)(e0:Edge){a b c e:E4}(h:separated a b c e)
 (hL:Integrable (density (raised w e0) a b c e) (halfSpace 4)):
 let s:=orderedSix h
 edgeDist s e0*Dfun (raised w e0) a b c e=
 amplitudeScale (raised w e0)*externalScale w s*markedProfile w e0 s.crossU s.crossV:=by
 dsimp only
 let s:=orderedSix h
 rw [actual_unequal_profile _ h hL]
 change edgeDist s e0*(amplitudeScale (raised w e0)*externalScale (raised w e0) s*profile (raised w e0) s.crossU s.crossV)=_
 rw [externalScale_raised]
 calc _=amplitudeScale (raised w e0)*externalScale w s*(edgeDist s e0*(s.sy^e0.incB*s.sz^e0.incC*s.sx^e0.incE*s.F^(-(1:ℝ))))*profile (raised w e0) s.crossU s.crossV:=by ring
      _=_:=by rw [actual_edge_distance_calibration];unfold markedProfile;ring

def markedTransform(b:RealStrip)(e:Edge):ℝ:=∫uv:Pair,uv.1^(b.s-1)*uv.2^(b.t-1)*markedProfile b.w e uv.1 uv.2 ∂pairs

theorem actual_marked_transform(b:RealStrip)(e:Edge):markedTransform b e=transform (rise b e):=by
 unfold markedTransform transform
 apply integral_congr_ae
 filter_upwards [uvPositive] with uv H
 obtain ⟨hU,hV⟩:=H
 unfold markedProfile bias
 change uv.1^(b.s-1)*uv.2^(b.t-1)*(uv.1^(e.mark .be)*uv.2^(e.mark .ae)*profile (raised b.w e) uv.1 uv.2)=
   uv.1^(riseS b e-1)*uv.2^(riseT b e-1)*profile (raised b.w e) uv.1 uv.2
 unfold riseS riseT
 rw [show b.s+e.mark .be-1=(b.s-1)+e.mark .be by ring,show b.t+e.mark .ae-1=(b.t-1)+e.mark .ae by ring,rpow_add hU,rpow_add hV];ring

theorem actual_marked_mellin_coefficient(b:RealStrip)(e:Edge):
 amplitudeScale (raised b.w e)*markedTransform b e=mellinConstant (raised b.w e)*gammaSix b*delta b e:=by
 rw [actual_marked_transform]
 change amplitudeScale (rise b e).w*transform (rise b e)=mellinConstant (rise b e).w*gammaSix b*delta b e
 rw [actual_unequal_mellin_coefficient,actual_gamma_raised];ring

/-- The exchanged pair is restored by one edge shift; if a distinct
pair is marked in the actual reduced contact, its Mellin factor in
the original external six slots is this exact ratio. -/
theorem relative_marked_coefficient(b:RealStrip)(ex e:Edge)(hne:ex≠e):
 amplitudeScale (raised b.w e)*markedTransform b e=
 mellinConstant (raised b.w e)*gammaSix (rise b ex)*(delta (rise b ex) e/(delta (rise b ex) ex-1)):=by
 rw [actual_marked_mellin_coefficient,actual_gamma_raised,exact_marked_slot,exact_marked_slot]
 simp [Edge.mark,hne]
 field_simp [(delta_pos b ex).ne']
#print axioms actual_marked_position
#print axioms actual_marked_mellin_coefficient
#print axioms relative_marked_coefficient
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal
