import AdS5CFT4.Protected.HiddenTenMellinShift
import AdS5CFT4.Protected.HiddenTen4444SpinZero
import AdS5CFT4.Protected.HiddenTen3333LocalLog
/-! Independent 22→44 spin-zero first twist-eight long row. The
literal unique degree-(0,0,2,2) Taylor term is already measured by
the arbitrary 22pp jet; its two cross Gamma pairs and scalar
denominator on a separating Re t=0 line match exactly the (2,0,0)
term of the independently integrated 4444 row. No contour movement
or lower-twist long 44 GFF coefficient is invented. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.FourRow
open Complex MeasureTheory Filter
open AdS5CFT4.Protected.HiddenTen AdS5CFT4.SUSY.RChannel
open AdS5CFT4.SUSY.BetaContour AdS5CFT4.SUSY.Hahn
open AdS5CFT4.Perturbative.Sphere
open scoped Topology

def line24 (y:ℝ):ℂ:=2*freq y
def mixedBase24(y:ℝ):ℂ:=Gamma ((6-line24 y)/2)^2*Gamma ((8+line24 y-2)/2)^2
def mixedAmp24(s t:ℂ):ℂ:=1/((s-2)*(t-4)*(8-s-t-4))

theorem actual_density24(s t U V S T:ℂ):
 density22 2 s (t-2) U V S T=
  mon22 2 s t U V*commonGamma22 2 s t*mixedAmp24 s t:=by
 rw [literal_22pp_density,show gamma22 2 s (t-2)=commonGamma22 2 s t by simpa using gamma22_align 2 s t]
 unfold baseMon mon22 baseDen mixedAmp24
 norm_num [Nat.factorial]
 rw [show (t-2)/2-2=(t-2-4)/2 by ring,
   show t-2-2=t-4 by ring,
   show s+(t-2)-2= -(8-s-t-4) by ring]
 simp only [mul_neg,div_neg,div_eq_mul_inv,mul_inv_rev,inv_neg]
 ring

theorem true_Barnes_bridge24(y:ℝ):
 mixedBase24 y*mixedAmp24 8 (line24 y)=base44 (2,0,0) y*amp44 (2,0,0) y:=by
 rw [←physical_t_gamma]
 have E:line44 (2,0,0) y=line24 y+2:=by unfold line44 t0 line24;norm_num;ring
 unfold mixedBase24 mixedAmp24 amp44
 rw [E]
 norm_num
 rw [show (6-line24 y)/2=4-(line24 y+2)/2 by ring,
     show (8+line24 y-2)/2=(8+(line24 y+2)-4)/2 by ring]
 unfold rzU44
 rw [show line24 y+2-6=line24 y-4 by ring]
 ring_nf

theorem actual_integral24:(∫y,mixedBase24 y*mixedAmp24 8 (line24 y))=1/21:=by
 simp_rw [true_Barnes_bridge24]
 exact six_integral_values.1

def physicalRow24:ℝ→ℝ→ℝ:=polynomial44 (((1/2:ℂ)*(∫y,mixedBase24 y*mixedAmp24 8 (line24 y))).re) 0 0 0 0 0

theorem actual_singlet24: -2*projection 0 0 physicalRow24=1/42:=by
 unfold physicalRow24
 rw [actual_singlet_projection44,actual_integral24]
 norm_num [Complex.div_re,Complex.mul_re]

theorem outer_mixed24:
 Tendsto (fun w:ℂ=>w^2*Gamma (w-2)*Gamma w) (𝓝[≠] 0) (𝓝 (1/2)):=by
 have A:=gamma_pole 2
 have B:=gamma_pole 0
 norm_num [puncturedGamma,Nat.factorial] at A B
 have H:=A.mul B
 norm_num at H
 exact H.congr' (Eventually.of_forall (fun w=>by simp [puncturedGamma] <;>ring))

theorem actual_mixed24_log(L:ℂ):
 Tendsto (fun w:ℂ=>w^2*Gamma (w-2)*Gamma w*ThreeRow.logCharacter L w) (𝓝[≠] 0) (𝓝 (-L/2)):=by
 convert outer_mixed24.mul (ThreeRow.actual_character L) using 1 <;>ring

/-- Explicit physical CHT external coefficient 2√(2²4²)=16,
Taylor 1/2!, outer residue 1/2, right-closed sign. -/
def unitMixed24:ℝ:= -16/2*(-2*projection 0 0 physicalRow24)
theorem measured_2244_spin_zero_log:unitMixed24= -4/21:=by
 rw [unitMixed24,actual_singlet24]
 norm_num

def sourceMoment24:ℝ:=(4*(2*4):ℝ)*unitMixed24/commonEight
theorem measured_m24_source_units:sourceMoment24= -1536:=by
 rw [sourceMoment24,measured_2244_spin_zero_log]
 norm_num [commonEight,Nat.factorial]

#print axioms actual_density24
#print axioms true_Barnes_bridge24
#print axioms actual_mixed24_log
#print axioms measured_m24_source_units
end AdS5CFT4.Protected.HiddenTen.FourRow
