import AdS5CFT4.Protected.HiddenTen4444BarnesValue
import AdS5CFT4.Protected.HiddenTen4444Singlet
import AdS5CFT4.Protected.HiddenTen3333SpinZero
/-! Independent diagonal twist-eight spin-zero singlet log
from the actual hidden-10d charge-four tree seed. The six
positive Barnes contributions are independently computed on
their strictly separating termwise contours. The physical
tree convention is the same external CHT norm as the prior
2233/3333 measurement. At the first 44 generalized-free
long shell there is no lower-twist long 44 overlap; this
OPE statement and physical resummation of the shifted
contours remain explicit inputs, not proved contour shifts. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.FourRow
open Complex MeasureTheory Filter
open AdS5CFT4.SUSY.RChannel
open AdS5CFT4.Protected.HiddenTen
open scoped Topology

def row(t:Triple):ℝ:=(coeff4444 t*(∫y,base44 t y*amp44 t y)).re
def physicalRow44:ℝ→ℝ→ℝ:=
 polynomial44 (row (2,0,0)) (row (1,0,1)) (row (1,1,0))
   (row (0,0,2)) (row (0,1,1)) (row (0,2,0))

theorem six_measured_rows:
 row (2,0,0)=1/84 ∧ row (1,0,1)=1/8 ∧ row (1,1,0)=1/8 ∧
 row (0,0,2)=9/56 ∧ row (0,1,1)=13/28 ∧ row (0,2,0)=9/56:=by
 unfold row
 obtain ⟨A,B,C,D,E,F⟩:=six_integral_values
 rw [A,B,C,D,E,F]
 norm_num [coeff4444,Nat.factorial,Complex.div_re,Complex.mul_re]

theorem measured_unit_singlet_row: -2*projection 0 0 physicalRow44=13/168:=by
 unfold physicalRow44
 rw [actual_singlet_projection44]
 obtain ⟨A,B,C,D,E,F⟩:=six_measured_rows
 rw [A,B,C,D,E,F]
 norm_num

/-- The outer double-pole local coordinate at s/2=4 is
w=4−s/2. The two same-charge Gamma factors yield +1.
The right-closing inverse-Mellin orientation supplies the
minus logarithm. -/
theorem physical_double_pole:
 Tendsto (fun w:ℂ=>w^2*Gamma w^2) (𝓝[≠] 0) (𝓝 1):=
 AdS5CFT4.Protected.HiddenTen.ThreeRow.same_double_pole

def unitSame44:ℝ:= -32*(-2*projection 0 0 physicalRow44)

theorem measured_4444_spin_zero_log:unitSame44= -52/21:=by
 rw [unitSame44,measured_unit_singlet_row]
 norm_num

/-- Restore the raw external 4·4 norm, a=1/(4c) and strip the
common spin-zero collinear normalization (5!)²/10! in the
twist-eight source units. This convention is the explicit
higher-twist extension of the independently used twist-six
units; the local measured unit-external log above is the
primary result. -/
def commonEight:ℝ:=((Nat.factorial 5:ℝ)^2)/(Nat.factorial 10:ℝ)
def sourceMoment44:ℝ:=(4*(4*4):ℝ)*unitSame44/commonEight
theorem measured_m44_source_units:sourceMoment44= -39936:=by
 rw [sourceMoment44,measured_4444_spin_zero_log]
 norm_num [commonEight,Nat.factorial]

#print axioms measured_unit_singlet_row
#print axioms physical_double_pole
#print axioms measured_4444_spin_zero_log
#print axioms measured_m44_source_units
end AdS5CFT4.Protected.HiddenTen.FourRow
