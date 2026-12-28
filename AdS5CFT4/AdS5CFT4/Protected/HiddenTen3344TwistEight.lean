import AdS5CFT4.Protected.HiddenTen3344Density
import AdS5CFT4.Protected.HiddenTen4444SpinZero
/-! The independent 33→44 tree entry at the first genuine
twist-eight 44 long shell. Each of the three actual unequal
terms is measure-identical to a previously integrated 4444
term with i raised by one and the t contour shifted by one.
The unequal outer Γ(w−1)Γ(w) sign and different edge factorial
are retained. Again the physical termwise contour and absence
of lower-twist generalized-free 44 overlap are stated inputs. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.FourRow
open Complex MeasureTheory Filter
open AdS5CFT4.Protected.HiddenTen AdS5CFT4.SUSY.RChannel
open AdS5CFT4.SUSY.BetaContour AdS5CFT4.SUSY.Hahn
open scoped Topology

def uplift34(t:Triple34):Triple:=(⟨t.1.val+1,by omega⟩,⟨t.2.1.val,by omega⟩,⟨t.2.2.val,by omega⟩)
lemma uplift_composition(t:Triple34)(h:t∈comp34):uplift34 t∈compositions:=by
 apply (composition_degree _).mpr
 have E:=(degree34_eq _).mp h
 change t.1.val+1+t.2.1.val+t.2.2.val=2
 omega

def line34(y:ℝ):ℂ:=1+2*freq y
def mixedBase34(y:ℝ):ℂ:=Gamma ((7-line34 y)/2)^2*Gamma ((8+line34 y-3)/2)^2
def mixedAmp34(t:Triple34)(y:ℝ):ℂ:=
 1/((8-4+2*t.1.val)*(line34 y-5+2*t.2.1.val)*(rzU34 8 (line34 y)-5+2*t.2.2.val))

lemma uplift_line(t:Triple34)(y:ℝ):line44 (uplift34 t) y=line34 y+1:=by
 have J:(uplift34 t).2.1≠2:=by intro H;have A:=congrArg Fin.val H;change t.2.1.val=2 at A;omega
 have K:(uplift34 t).2.2≠2:=by intro H;have A:=congrArg Fin.val H;change t.2.2.val=2 at A;omega
 unfold line44 t0 line34
 rw [if_neg J,if_neg K]
 push_cast;ring

theorem true_Barnes_bridge(t:Triple34)(y:ℝ):
 mixedBase34 y*mixedAmp34 t y=base44 (uplift34 t) y*amp44 (uplift34 t) y:=by
 rw [←physical_t_gamma]
 unfold mixedBase34 mixedAmp34 amp44
 rw [uplift_line]
 have a:(7-line34 y)/2=4-(line34 y+1)/2:=by ring
 have b:(8+line34 y-3)/2=(8+(line34 y+1)-4)/2:=by ring
 rw [a,b]
 have E:(8-4+2*(t.1.val:ℂ))*(line34 y-5+2*t.2.1.val)*(rzU34 8 (line34 y)-5+2*t.2.2.val)=
   (8-6+2*((uplift34 t).1.val:ℂ))*((line34 y+1)-6+2*(uplift34 t).2.1.val)*
   (rzU44 8 (line34 y+1)-6+2*(uplift34 t).2.2.val):=by
     unfold rzU34 rzU44 uplift34
     push_cast
     ring
 rw [E]

theorem actual_three_integrals34:
 (∫y,mixedBase34 y*mixedAmp34 (1,0,0) y)=(1/21:ℂ) ∧
 (∫y,mixedBase34 y*mixedAmp34 (0,1,0) y)=(1/8:ℂ) ∧
 (∫y,mixedBase34 y*mixedAmp34 (0,0,1) y)=(1/8:ℂ):=by
 simp_rw [true_Barnes_bridge]
 change (∫y,base44 (2,0,0) y*amp44 (2,0,0) y)=(1/21:ℂ)∧
  (∫y,base44 (1,1,0) y*amp44 (1,1,0) y)=(1/8:ℂ)∧
  (∫y,base44 (1,0,1) y*amp44 (1,0,1) y)=(1/8:ℂ)
 exact ⟨six_integral_values.1,six_integral_values.2.1,six_integral_values.2.2.1⟩

def row34(t:Triple34):ℝ:=(coeff34 t*(∫y,mixedBase34 y*mixedAmp34 t y)).re
def physicalRow34:ℝ→ℝ→ℝ:=polynomial44 (row34 (1,0,0)) (row34 (0,0,1)) (row34 (0,1,0)) 0 0 0

theorem actual_three_rows34:row34 (1,0,0)=1/42∧row34 (0,1,0)=1/8∧row34 (0,0,1)=1/8:=by
 unfold row34
 rw [actual_three_integrals34.1,actual_three_integrals34.2.1,actual_three_integrals34.2.2]
 norm_num [coeff34,Nat.factorial,Complex.mul_re,Complex.div_re]

theorem actual_singlet34: -2*projection 0 0 physicalRow34=11/168:=by
 unfold physicalRow34
 rw [actual_singlet_projection44,actual_three_rows34.1,actual_three_rows34.2.1,actual_three_rows34.2.2]
 norm_num

theorem outer_mixed_double_pole:
 Tendsto (fun w:ℂ=>w^2*Gamma (w-1)*Gamma w) (𝓝[≠] 0) (𝓝 (-1)):=
 AdS5CFT4.Protected.HiddenTen.ThreeRow.mixed_double_pole

/-- Physical CHT unit-external 2sqrt(3²4²)=24 and the right
closing local double-pole sign: now the outer residue is −1. -/
def unitMixed34:ℝ:=24*(-2*projection 0 0 physicalRow34)
theorem measured_3344_spin_zero_log:unitMixed34=11/7:=by
 rw [unitMixed34,actual_singlet34]
 norm_num

def sourceMoment34:ℝ:=(4*(3*4):ℝ)*unitMixed34/commonEight
theorem measured_m34_source_units:sourceMoment34=19008:=by
 rw [sourceMoment34,measured_3344_spin_zero_log]
 norm_num [commonEight,Nat.factorial]

#print axioms true_Barnes_bridge
#print axioms measured_3344_spin_zero_log
#print axioms measured_m34_source_units
end AdS5CFT4.Protected.HiddenTen.FourRow
