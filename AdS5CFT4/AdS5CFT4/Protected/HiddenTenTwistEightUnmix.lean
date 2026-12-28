import AdS5CFT4.Protected.HiddenTenPairPrimaryEight
import AdS5CFT4.Protected.HiddenTen3333PrimarySubtraction
import AdS5CFT4.Protected.HiddenTen3344TwistEight
/-! Fully populated selected twist-eight spin-zero singlet tree
matrix, with each of its six entries derived from independent
actual hidden-ten Mellin sources and actual primary subtraction
where necessary. The disconnected long GFF Gram in Alday
1812.11783 Eq.(15) is the stated physical input; it is not
deduced from the interacting Mellin amplitude. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.EightUnmix
open Matrix Finset
open AdS5CFT4.Protected.HiddenTen.PairShell
open AdS5CFT4.Protected.HiddenTen.ThreeRow
open AdS5CFT4.Protected.HiddenTen.FourRow

def read33(x y:ℝ):ℝ:=(rawJet x y-ancestor x y).coeff 5
def actual33:ℝ:=(78*read33 2 1-14*read33 3 1)/60
theorem measured33:actual33= -47/42:=by
 unfold actual33 read33
 rw [true_subtracted_primary_jet,true_subtracted_primary_jet]
 norm_num
def observed:Matrix (Fin 3) (Fin 3) ℝ:=
 !![(primaryEight 0:ℝ),(primaryEight 1:ℝ),(primaryEight 2:ℝ);
    (primaryEight 1:ℝ),actual33,unitMixed34;
    (primaryEight 2:ℝ),unitMixed34,unitSame44]

theorem all_six:
 observed=!![-1/49,1/7,-4/21;1/7,-47/42,11/7;-4/21,11/7,-52/21]:=by
 unfold observed
 rw [measured_first_row.1,measured_first_row.2.1,measured_first_row.2.2,
     measured33,measured_3344_spin_zero_log,measured_4444_spin_zero_log]
 ext i j;fin_cases i <;>fin_cases j <;>norm_num

/-- Specialization of the disconnected singlet double-trace Gram
(Alday 1812.11783 (15); also the independent earlier ChargeGravityCut
gram formula). This physical normalization is kept explicit. -/
def gff(r:ℕ):ℝ:=
 24*(Nat.factorial 2:ℝ)*(10:ℝ)*(Nat.factorial 4:ℝ)^2*(Nat.factorial 3:ℝ)*(Nat.factorial 5:ℝ)^2*
 ((r+6).factorial:ℝ)*((r+7).factorial:ℝ)/
 (((r:ℝ)+2)^2*(r+3)*(Nat.factorial 6:ℝ)*(Nat.factorial 8:ℝ)*(r.factorial:ℝ)*
  ((r+1).factorial:ℝ)^3*(Nat.factorial 7:ℝ)*(Nat.factorial 10:ℝ)*
  ((2-r).factorial:ℝ)*((3-r).factorial:ℝ))
theorem gff_values:gff 0=1/882 ∧ gff 1=1/63 ∧ gff 2=2/105:=by
 norm_num [gff,Nat.factorial]
def G:Matrix (Fin 3) (Fin 3) ℝ:=diagonal (fun i=>gff i)
def reducedH:Matrix (Fin 3) (Fin 3) ℝ:=
 !![-18,126,-168;9,-141/2,99;-10,165/2,-130]
def modes:Matrix (Fin 3) (Fin 3) ℝ:=!![7,-4,84;-4,1,18;5,1,5]
def energies:Fin 3→ℝ:=![-210,-15/2,-1]
def norms:Fin 3→ℝ:=![11/14,13/245,286/21]

theorem G_positive(i:Fin 3):0<gff i:=by fin_cases i <;>norm_num [gff_values.1,gff_values.2.1,gff_values.2.2]
theorem actual_dimension_matrix:G*reducedH=observed:=by
 rw [all_six]
 ext i j;fin_cases i <;>fin_cases j <;>
  norm_num [G,reducedH,Matrix.mul_apply,Fin.sum_univ_succ,gff_values.1,gff_values.2.1,gff_values.2.2]
theorem weighted_selfadjoint:reducedH.transpose*G=G*reducedH:=by
 ext i j;fin_cases i <;>fin_cases j <;>
  norm_num [G,reducedH,Matrix.mul_apply,Fin.sum_univ_succ,gff_values.1,gff_values.2.1,gff_values.2.2]
theorem exact_eigenmodes:reducedH*modes=modes*diagonal energies:=by
 ext i j;fin_cases i <;>fin_cases j <;>
  norm_num [reducedH,modes,energies,Matrix.mul_apply,Fin.sum_univ_succ]
theorem exact_positive_orthogonality:modes.transpose*G*modes=diagonal norms:=by
 ext i j;fin_cases i <;>fin_cases j <;>
  norm_num [G,modes,norms,Matrix.mul_apply,Fin.sum_univ_succ,gff_values.1,gff_values.2.1,gff_values.2.2]
theorem complete_modes:modes.det≠0:=by
 norm_num [modes,Matrix.det_fin_three]
theorem characteristic(t:ℝ):(reducedH-diagonal (fun _=>t)).det=
 (-210-t)*(-15/2-t)*(-1-t):=by
 norm_num [reducedH,Matrix.det_fin_three,Matrix.diagonal_apply]
 ring

/-- Exact measured reconstruction of every independent OPE moment
from the three orthogonal eigenstates; the overlap signs are fixed
by the given arbitrary real mode orientations. -/
def overlap(p a:Fin 3):ℝ:=gff p*modes p a
theorem reconstructed_gram(p q:Fin 3):
 (∑a:Fin 3,overlap p a*overlap q a/norms a)=G p q:=by
 fin_cases p <;>fin_cases q <;>
   norm_num [overlap,modes,norms,G,Fin.sum_univ_succ,gff_values.1,gff_values.2.1,gff_values.2.2]
theorem reconstructed_moment(p q:Fin 3):
 (∑a:Fin 3,energies a*overlap p a*overlap q a/norms a)=observed p q:=by
 rw [all_six]
 fin_cases p <;>fin_cases q <;>
   norm_num [overlap,modes,norms,energies,Fin.sum_univ_succ,gff_values.1,gff_values.2.1,gff_values.2.2]

/-- Relation to the published a=1/(4c) convention: the log moment
is γ/2, with global 1/c; η is in Δ=Δ₀+2aη+.... -/
theorem source_eta: (fun i=>4*energies i)=(![-840,-30,-4]:Fin 3→ℝ):=by
 funext i;fin_cases i <;>norm_num [energies]
theorem physical_eta(c:ℝ)(i:Fin 3):2*energies i/c=2*(1/(4*c))*(4*energies i):=by
 by_cases H:c=0
 · simp [H]
 · field_simp [H] <;>ring

#print axioms all_six
#print axioms exact_eigenmodes
#print axioms exact_positive_orthogonality
#print axioms complete_modes
#print axioms reconstructed_moment
#print axioms source_eta
end AdS5CFT4.Protected.HiddenTen.EightUnmix
