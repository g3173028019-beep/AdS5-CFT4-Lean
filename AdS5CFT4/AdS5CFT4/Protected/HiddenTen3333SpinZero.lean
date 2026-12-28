import AdS5CFT4.Protected.HiddenTen3333Barnes
import AdS5CFT4.Perturbative.SphereGammaPole

/-! Actual local logarithmic residues at p=s/2=3. The inverse
Mellin closing orientation gives minus the double-pole logarithm.
For 2233 the outer two actual Γ's at w=3−p are Γ(w−1)Γ(w), and
for 3333 Γ(w)², so the signs differ. The 2233 unit-external source
has numerator 12; the same hidden-ten-dimensional charge jet with
CHT's sqrt(p1 p2 p3 p4) external normalization gives 18 for 3333.
This tree-normalization and physical identification are inputs;
the integral and pole signs are measured independently. The spin
zero coefficient at V=1 is the reduced long-block leading value:
(z^ℓ times an analytic normalized factor at z=1−V) eliminates
ℓ>0. The physical absence of lower-twist long 33 overlap in the
leading generalized-free channel remains the stated OPE input. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.ThreeRow
open Complex MeasureTheory Filter Set
open scoped Topology
open AdS5CFT4.SUSY.BetaContour AdS5CFT4.SUSY.StrongIntegrated
open AdS5CFT4.Perturbative.Sphere

def mixedAmp(s t:ℂ):ℂ:=1/((s-2)*(t-3)*(6-s-t-3))
def mixedBase(y:ℝ):ℂ:=(pair 3 2 y)^2

lemma mixed_actual_gamma(y:ℝ):
 Gamma ((5-line y)/2)^2*Gamma ((6+line y-1)/2)^2=mixedBase y:=by
 unfold line mixedBase pair
 rw [show (5-(1+2*freq y))/2=2-freq y by ring,
     show (6+(1+2*freq y)-1)/2=3+freq y by ring]
 norm_num
 ring

lemma mixed_rational(y:ℝ):mixedAmp 6 (line y)=1/(16*(2+freq y)*(1-freq y)):=by
 unfold mixedAmp line
 congr 1
 ring

theorem mixed_measured(y:ℝ):
 mixedBase y*mixedAmp 6 (line y)=pair 3 2 y*pair 2 1 y/16:=by
 rw [mixed_rational]
 unfold mixedBase
 rw [pow_two]
 have T:=shift_pair (a:=2) (b:=1) (by norm_num) (by norm_num) y
 norm_num at T
 nth_rw 2 [T]
 exact cancel_pair _ _ _ _ _ (plus_ne 2 (by norm_num) y) (minus_ne 1 (by norm_num) y) (by norm_num)

theorem mixed_integral:(∫y,mixedBase y*mixedAmp 6 (line y))=3/140:=by
 simp_rw [mixed_measured]
 rw [integral_div,barnes (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
 unfold four
 norm_num [show Real.Gamma (5:ℝ)=24 by rw [show (5:ℝ)=((4:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial],
  show Real.Gamma (3:ℝ)=2 by simp [Nat.factorial],
  show Real.Gamma (4:ℝ)=6 by rw [show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial],
  show Real.Gamma (8:ℝ)=5040 by rw [show (8:ℝ)=((7:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial]]

theorem same_double_pole:
 Tendsto (fun w:ℂ=>w^2*Gamma w^2) (𝓝[≠] 0) (𝓝 1):=by
 have T:=gamma_pole 0
 norm_num [puncturedGamma] at T
 have D:=T.pow 2
 norm_num at D
 exact D.congr' (Eventually.of_forall (fun w=>by simp [puncturedGamma] <;> ring))

theorem mixed_double_pole:
 Tendsto (fun w:ℂ=>w^2*Gamma (w-1)*Gamma w) (𝓝[≠] 0) (𝓝 (-1)):=by
 have A:=gamma_pole 1
 have B:=gamma_pole 0
 norm_num [puncturedGamma] at A B
 have T:=A.mul B
 norm_num at T
 exact T.congr' (Eventually.of_forall (fun w=>by simp [puncturedGamma] <;> ring))

def unitMixed:ℂ:=12*(∫y,mixedBase y*mixedAmp 6 (line y))
def unitSame:ℂ:= -18*(∫y,base y*singlet 6 (line y))

theorem actual_unit_rows:
 unitMixed=9/35 ∧ unitSame= -33/35:=by
 unfold unitMixed unitSame
 rw [mixed_integral,singlet_integral]
 norm_num

/-- Actual extraction, then the independent source comparison:
restoring the two raw external norms and a=1/(4c), and stripping
the spin-zero common factorial (4!)²/8!, gives the published
off-diagonal 432 and the previously independent diagonal −2376.
Neither of these values is used in the integrand. -/
theorem moment_read:
 unitSame=-(11/3:ℂ)*unitMixed ∧
 (4*(2*3):ℂ)*unitMixed/((Nat.factorial 4:ℂ)^2/Nat.factorial 8)=432 ∧
 (4*(3*3):ℂ)*unitSame/((Nat.factorial 4:ℂ)^2/Nat.factorial 8)= -2376:=by
 rw [actual_unit_rows.1,actual_unit_rows.2]
 norm_num [Nat.factorial]

/-- At z=1−V=0 only spin zero survives for any collection of the
normalized analytic collinear factors. This no-subtraction condition
is used solely on the first genuine 33 long double-trace shell. -/
lemma spin_zero {f:ℕ→ℝ→ℂ}(H:f 0 0=1)(l:ℕ):
 (0:ℂ)^l*f l 0=if l=0 then 1 else 0:=by
 by_cases E:l=0
 · subst l;simp [H]
 · simp [zero_pow E,E]

#print axioms moment_read
#print axioms same_double_pole
#print axioms mixed_double_pole
end AdS5CFT4.Protected.HiddenTen.ThreeRow
