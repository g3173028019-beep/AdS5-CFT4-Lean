import AdS5CFT4.Gauge.IIBShearJet
import AdS5CFT4.Gauge.IIBShearOrbit5
import AdS5CFT4.Gauge.IIBShearOrbit10
/-! # Second variation of the genuine quartic Weyl action
Independent radial-space, time-space and spatial shear strains are
combined *after* contracting all their individual polarizations. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open AdS5CFT4.Localization BlackStringWeyl BlackStringProduct
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem castL (a b:Weight ι ℤ):L4 (realW a) (realW b)=((L4 a b:ℤ):ℝ):=L_map (Int.castRingHom ℝ) a b
theorem castB (a b c:Weight ι ℤ):B4 (realW a) (realW b) (realW c)=((B4 a b c:ℤ):ℝ):=B_map (Int.castRingHom ℝ) a b c
def R1 (key:ι→ℕ) (p q t:ℝ):Weight ι ℝ:=p • realW (raw key .P)+q • realW (raw key .Q)+t • realW (raw key .T)
def R2 (key:ι→ℕ) (u:ℝ):Weight ι ℝ:=u • realW (raw key .U)
def W2 (d:ℝ) (key:ι→ℕ) (base:Weight ι ℤ) (x p q t u:ℝ):=(response (x • realW base) (weyl d (R1 key p q t)) (weyl d (R2 key u))).coeff 2
def shear5 (x p q t u:ℝ):=16*x^2*(p^2+q^2+t^2-p*q-p*t-q*t)-120*x^3*u
theorem variation5 (x p q t u:ℝ):W2 5 code5 weights x p q t u=shear5 x p q t u:=by
  unfold W2;rw [(coefficients _ _ _).2];unfold R1 R2 shear5
  simp only [weyl_add,weyl_scale,projected5,L_base,B_base,L_scale,B_left,B_right,B_scalel,B_scaler,castL,castB]
  change _= _
  rw [show L4 weights (direction 5 code5 .U)=orbitLinear5 .U from linearOrbit5 .U];
  rw [show B4 weights (direction 5 code5 .P) (direction 5 code5 .P)=orbit5P 0 from pair5P 0]
  rw [show B4 weights (direction 5 code5 .P) (direction 5 code5 .Q)=orbit5P 1 from pair5P 1]
  rw [show B4 weights (direction 5 code5 .P) (direction 5 code5 .T)=orbit5P 2 from pair5P 2]
  rw [show B4 weights (direction 5 code5 .Q) (direction 5 code5 .P)=orbit5Q 0 from pair5Q 0]
  rw [show B4 weights (direction 5 code5 .Q) (direction 5 code5 .Q)=orbit5Q 1 from pair5Q 1]
  rw [show B4 weights (direction 5 code5 .Q) (direction 5 code5 .T)=orbit5Q 2 from pair5Q 2]
  rw [show B4 weights (direction 5 code5 .T) (direction 5 code5 .P)=orbit5T 0 from pair5T 0]
  rw [show B4 weights (direction 5 code5 .T) (direction 5 code5 .Q)=orbit5T 1 from pair5T 1]
  rw [show B4 weights (direction 5 code5 .T) (direction 5 code5 .T)=orbit5T 2 from pair5T 2]
  norm_num [orbitLinear5,orbit5P,orbit5Q,orbit5T];ring
theorem variation10 (x p q t u:ℝ):W2 10 code10 extweight x p q t u=shear5 x p q t u+(5/2)*x^2*(p+q+t)^2:=by
  unfold W2;rw [(coefficients _ _ _).2];unfold R1 R2 shear5
  simp only [weyl_add,weyl_scale,projected10,L_base,B_base,L_scale,B_left,B_right,B_scalel,B_scaler,castL,castB]
  change _= _
  rw [show L4 extweight (direction 10 code10 .U)=orbitLinear10 .U from linearOrbit10 .U];
  rw [show B4 extweight (direction 10 code10 .P) (direction 10 code10 .P)=orbit10P 0 from pair10P 0]
  rw [show B4 extweight (direction 10 code10 .P) (direction 10 code10 .Q)=orbit10P 1 from pair10P 1]
  rw [show B4 extweight (direction 10 code10 .P) (direction 10 code10 .T)=orbit10P 2 from pair10P 2]
  rw [show B4 extweight (direction 10 code10 .Q) (direction 10 code10 .P)=orbit10Q 0 from pair10Q 0]
  rw [show B4 extweight (direction 10 code10 .Q) (direction 10 code10 .Q)=orbit10Q 1 from pair10Q 1]
  rw [show B4 extweight (direction 10 code10 .Q) (direction 10 code10 .T)=orbit10Q 2 from pair10Q 2]
  rw [show B4 extweight (direction 10 code10 .T) (direction 10 code10 .P)=orbit10T 0 from pair10T 0]
  rw [show B4 extweight (direction 10 code10 .T) (direction 10 code10 .Q)=orbit10T 1 from pair10T 1]
  rw [show B4 extweight (direction 10 code10 .T) (direction 10 code10 .T)=orbit10T 2 from pair10T 2]
  norm_num [orbitLinear10,orbit10P,orbit10Q,orbit10T];ring
/-- Reducing ten-dimensional Weyl to five-dimensional Weyl *off shell*
would be false. The difference is an explicitly exhibited Einstein-row
square and its first variation vanishes at a two-derivative solution. -/
theorem scheme_difference (x p q t u:ℝ):
    W2 10 code10 extweight x p q t u-W2 5 code5 weights x p q t u=(5/2)*x^2*(p+q+t)^2:=by
  rw [variation5,variation10];ring
#print axioms scheme_difference
end AdS5CFT4.Gauge.IIBShear
