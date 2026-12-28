import AdS5CFT4.SUSY.ShortRecombineDoubleWall

/-! Physical lowest-state weights of the double-wall
prospective children. For paired BPS scalar OPEs the
separate source SU(4) tensor product allows [a,b,a]
and equal Lorentz spins. A single nonzero extremal
descendant cannot supply such a lowest state; this is
only a channel statement for the specified paired OPE,
not a claim about the complete exchanged multiplets. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open BPS
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}{R:Rep side V}{v:V}{k j:ℝ}(p:Primary R v k j)

lemma spin_from_HH(w:V)(lam mu:ℝ)
 (h0:HH R 0 w=(lam:ℂ) • w)(h1:HH R 1 w=(mu:ℂ) • w):
 R.op (spin side) w=(((lam-mu)/2:ℝ):ℂ) • w:=by
 unfold spin
 rw [map_smul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply]
 change (1/2:ℂ) • (HH R 0 w-HH R 1 w)=_
 rw [h0,h1]
 push_cast;module

include p
lemma low_spin_read:R.op (spin side) (lowDesc R v j)=((j-1/2:ℝ):ℂ) • lowDesc R v j:=by
 rw [spin_from_HH (lowDesc R v j) _ _ (low_h0 p) (low_h1 p)]
 congr 1;push_cast;ring
lemma second_spin_read:R.op (spin side) (secondDesc R v)=(j:ℂ) • secondDesc R v:=by
 rw [spin_from_HH (secondDesc R v) _ _ (second_h0 p) (second_h1 p)]
 congr 1;push_cast;ring

omit p
def outerEqual(w:V):Prop:=CX R .R0 w=CX R .R2 w

theorem single_low_not_paired(E:ExtLaw R)(Δ a b s:ℝ)
 (h:physicalLabels R v Δ a b a s)(nz:lowDesc R v j≠0):
 ¬outerEqual (R:=R) (lowDesc R v j):=by
 have H:=physical_low_labels R E v j Δ a b a s h
 intro w
 unfold outerEqual at w
 rw [H .R0,H .R2] at w
 have F:=sub_eq_zero.mpr w
 rw [←sub_smul] at F
 refine (smul_eq_zero.mp F).elim ?_ nz
 cases side <;>norm_num [values] <;>push_cast <;>ring

theorem single_second_not_paired(E:ExtLaw R)(Δ a b s:ℝ)
 (h:physicalLabels R v Δ a b a s)(nz:secondDesc R v≠0):
 ¬outerEqual (R:=R) (secondDesc R v):=by
 have H:=physical_second_labels R E v Δ a b a s h
 intro w
 unfold outerEqual at w
 rw [H .R0,H .R2] at w
 have F:=sub_eq_zero.mpr w
 rw [←sub_smul] at F
 refine (smul_eq_zero.mp F).elim ?_ nz
 cases side <;>norm_num [values] <;>push_cast <;>ring

variable {A:Rep false V}{B:Rep true V}(M:JointLaw A B)
include M
lemma transfer_labels(w:V)(Δ a b c sw se:ℝ)
 (h:physicalLabels A w Δ a b c sw)(hspin:A.op (spin false) w=(se:ℂ) • w):
 physicalLabels B w Δ a b c se:=by
 intro r
 cases r
 · simpa [CX,extCartan,values,←M.common] using h .E
 · simpa [CX,extCartan,values,←M.common] using h .R0
 · simpa [CX,extCartan,values,←M.common] using h .R1
 · simpa [CX,extCartan,values,←M.common] using h .R2
 · change B.op (spin false) w=(se:ℂ) • w
   rw [←M.common];exact hspin

variable (E:ExtLaw A)(F:ExtLaw B){m Δ a b:ℝ}
variable (pA:Primary A v k j)(pB:Primary B v m j)
variable (h:physicalLabels A v Δ a b a j)

include M E F pA pB h
/-- The genuine double odd descendant has both outer weights
raised once and both spins lowered by one half. -/
theorem double_low_actual_labels:
 physicalLabels B (lowDesc B (lowDesc A v j) j) (Δ+1) (a+1) b (a+1) (j-1/2) ∧
 B.op (spin true) (lowDesc B (lowDesc A v j) j)=((j-1/2:ℝ):ℂ) • lowDesc B (lowDesc A v j) j:=by
 have H:physicalLabels A (lowDesc A v j) (Δ+1/2) a b (a+1) j:=by
  simpa using physical_low_labels A E v j Δ a b a j h
 have T:=transfer_labels M _ _ _ _ _ _ _ H (low_spin_read pA)
 have S:=physical_low_labels B F _ j _ _ _ _ _ T
 have O:=low_preserves_other_primary A B M pB j
 constructor
 · convert S using 1 <;>try simp <;>ring
 · exact low_spin_read O

/-- For the scalar parent j=0 the genuine B/B candidate
has +2 conformal energy, both outer weights +2, both spins
unchanged. Its protected scalar interpretation is only at
the actual threshold. -/
theorem double_second_actual_labels:
 physicalLabels B (secondDesc B (secondDesc A v)) (Δ+2) (a+2) b (a+2) j ∧
 B.op (spin true) (secondDesc B (secondDesc A v))=(j:ℂ) • secondDesc B (secondDesc A v):=by
 have H:physicalLabels A (secondDesc A v) (Δ+1) a b (a+2) j:=by
  simpa using physical_second_labels A E v Δ a b a j h
 have T:=transfer_labels M _ _ _ _ _ _ _ H (second_spin_read pA)
 have S:=physical_second_labels B F _ _ _ _ _ _ T
 have O:=second_preserves_other_primary A B M pB
 constructor
 · simp at S
   rw [show Δ+1+1=Δ+2 by ring] at S
   exact S
 · exact second_spin_read O

#print axioms single_low_not_paired
#print axioms single_second_not_paired
#print axioms double_low_actual_labels
#print axioms double_second_actual_labels
end AdS5CFT4.SUSY.Super.Gap
