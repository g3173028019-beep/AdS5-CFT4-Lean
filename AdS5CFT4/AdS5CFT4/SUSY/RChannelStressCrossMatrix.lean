import AdS5CFT4.SUSY.RChannelStressProjection

/-! Six-channel crossing matrices for the original homogeneous
R-polarization numerator of the stress correlator. The three
physical pairings p=Y12Y34, q=Y13Y24, r=Y14Y23 are permuted
by 12,13,14. Homogeneous degree two retains the normalization
prefactor and removes fake division singularities. Matrices
act on column vectors of coefficients in the checked Y_nm
normalization, in order 00,10,11,20,21,22. -/
noncomputable section
open Matrix BigOperators
open scoped Matrix
namespace AdS5CFT4.SUSY.RChannel
abbrev I6:=Fin 6
abbrev M6:=Matrix I6 I6 ℝ
def lab:I6→Label:=![(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)]

def homogeneous(p q r:ℝ):I6→ℝ:=
 ![-2*p^2,6*p*q-6*p*r,-6*p*q-6*p*r+2*p^2,
   -20*q^2+40*q*r+10*p*q-20*r^2+10*p*r-2*p^2,
   20*q^2-10*p*q-20*r^2+10*p*r,
   -20*q^2-80*q*r+16*p*q-20*r^2+16*p*r-2*p^2]

def M12:M6:=!![1,0,0,0,0,0;0,-1,0,0,0,0;0,0,1,0,0,0;0,0,0,1,0,0;0,0,0,0,-1,0;0,0,0,0,0,1]
def M13:M6:=
 !![1/20,9/20,1/2,63/10,35/4,63/4;
  1/12,1/2,5/12,7/4,0,-35/4;
  1/10,9/20,9/20,-63/20,-7/4,63/10;
  1/30,1/20,-1/12,9/20,-5/12,1/2;
  1/20,0,-1/20,-9/20,1/2,-9/20;
  1/60,-1/20,1/30,1/10,-1/12,1/20]
def M14:M6:=
 !![1/20,-9/20,1/2,63/10,-35/4,63/4;
  -1/12,1/2,-5/12,-7/4,0,35/4;
  1/10,-9/20,9/20,-63/20,7/4,63/10;
  1/30,-1/20,-1/12,9/20,5/12,1/2;
  -1/20,0,1/20,9/20,1/2,9/20;
  1/60,1/20,1/30,1/10,1/12,1/20]

theorem actual_harmonics(a b:ℝ)(i:I6):
 homogeneous 1 (rs a b) (rt a b) i=realHarm (lab i).1 (lab i).2 a b:=by
 fin_cases i <;>
  norm_num [homogeneous,lab,realHarm00,realHarm10,realHarm11,realHarm20,realHarm21,realHarm22]

theorem swap12(p q r:ℝ)(i:I6):
 homogeneous p r q i=∑j:I6,homogeneous p q r j*M12 j i:=by
 fin_cases i <;> norm_num [homogeneous,M12,Fin.sum_univ_succ] <;>ring
theorem swap13(p q r:ℝ)(i:I6):
 homogeneous r q p i=∑j:I6,homogeneous p q r j*M13 j i:=by
 fin_cases i <;> norm_num [homogeneous,M13,Fin.sum_univ_succ] <;>ring
theorem swap14(p q r:ℝ)(i:I6):
 homogeneous q p r i=∑j:I6,homogeneous p q r j*M14 j i:=by
 fin_cases i <;> norm_num [homogeneous,M14,Fin.sum_univ_succ] <;>ring

/-- No rational prefactor is dropped: normalized 13 exchange
at a genuine internal source chart r=τ yields τ² Y(σ/τ,1/τ). -/
theorem actual_normalized13(a b:ℝ)(ha:a≠1)(hb:b≠1)(i:I6):
 (rt a b)^2*realHarm (lab i).1 (lab i).2 (a/(a-1)) (b/(b-1))=
 ∑j:I6,realHarm (lab j).1 (lab j).2 a b*M13 j i:=by
 have S:rs (a/(a-1)) (b/(b-1))=rs a b/rt a b:=by
  unfold rs rt
  field_simp [sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,sub_ne_zero.mpr ha.symm,sub_ne_zero.mpr hb.symm];ring
 have T:rt (a/(a-1)) (b/(b-1))=1/rt a b:=by
  unfold rt
  field_simp [sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,sub_ne_zero.mpr ha.symm,sub_ne_zero.mpr hb.symm];ring
 have hn:rt a b≠0:=mul_ne_zero (sub_ne_zero.mpr ha.symm) (sub_ne_zero.mpr hb.symm)
 rw [←actual_harmonics,S,T]
 simp_rw [←actual_harmonics]
 rw [←swap13]
 fin_cases i <;> norm_num [homogeneous] <;>field_simp [hn] <;>ring

/-- The two involutions and their third transposition give
the actual S3 action on this normalized channel basis. -/
theorem square12:M12*M12=1:=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [M12,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]
theorem square13:M13*M13=1:=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [M13,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]
lemma M12_diag:M12=Matrix.diagonal (![1,-1,1,1,-1,1]:I6→ℝ):=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [M12,Matrix.diagonal_apply]
theorem braid121:M12*M13*M12=M14:=by
 rw [M12_diag]
 ext i j
 rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
 fin_cases i <;>fin_cases j <;>norm_num [M13,M14]
theorem braid131:M13*M12*M13=M14:=by
 rw [M12_diag]
 ext i j
 rw [Matrix.mul_apply]
 simp only [Matrix.mul_diagonal]
 fin_cases i <;>fin_cases j <;>norm_num [M13,M14,Fin.sum_univ_succ]

#print axioms swap13
#print axioms actual_normalized13
#print axioms square12
#print axioms square13
#print axioms braid121
#print axioms braid131
end AdS5CFT4.SUSY.RChannel
