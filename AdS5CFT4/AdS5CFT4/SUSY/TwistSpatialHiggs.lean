import AdS5CFT4.SUSY.TwistSpatialKK
/-! Literal SU(3) color holonomy root of the twisted compactification,
arXiv:2405.03739 (2.31)–(2.34). All integer circle harmonics are
included in the massless-position theorem. The D-flat condition
is included explicitly when constructing an actual classical
supersymmetric cyclic branch; proportional matrices alone only
guarantee the F-flat commutators. -/
noncomputable section
open Matrix
open scoped Matrix
namespace AdS5CFT4.SUSY.SpatialTwist
abbrev C3:=Matrix (Fin 3) (Fin 3) ℂ
def J(i:Fin 3):ℤ:=![1,0,-1] i
def Θ(R:ℝ):C3:=diagonal (fun i=>(J i:ℂ)/(3*(R:ℂ)))
def wt(n:ℤ)(i j:Fin 3):ℤ:=J i-J j+1-3*n
def kOp(R:ℝ)(n:ℤ)(Y:C3):C3:=
 Θ R*Y-Y*Θ R+((1-3*(n:ℂ))/(3*(R:ℂ))) • Y
theorem k_entry(R:ℝ)(n:ℤ)(Y:C3)(i j:Fin 3):
 kOp R n Y i j=((wt n i j:ℂ)/(3*(R:ℂ)))*Y i j:=by
 simp [kOp,Θ,Matrix.diagonal_mul,Matrix.mul_diagonal,wt,sub_div,add_div,mul_assoc,
       Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply]
 ring
theorem zero_positions(n:ℤ)(i j:Fin 3):
 wt n i j=0 ↔
   (n=0 ∧ ((i=1 ∧ j=0) ∨ (i=2 ∧ j=1))) ∨ (n=1 ∧ i=0 ∧ j=2):=by
 fin_cases i<;>fin_cases j<;>norm_num [wt,J]<;>omega
theorem zero_mode_support{R:ℝ}(hR:0<R)(n:ℤ)(Y:C3):
 kOp R n Y=0 ↔ ∀i j,wt n i j≠0→Y i j=0:=by
 constructor
 · intro E i j H
   have Q:=congrArg (fun A:C3=>A i j) E
   rw [k_entry] at Q
   have C:(wt n i j:ℂ)/(3*(R:ℂ))≠0:=div_ne_zero (by exact_mod_cast H) (mul_ne_zero (by norm_num) (by exact_mod_cast hR.ne'))
   exact (mul_eq_zero.mp Q).resolve_left C
 · intro H;ext i j
   rw [k_entry]
   by_cases E:wt n i j=0
   · rw [E];simp
   · rw [H i j E,mul_zero];rfl
def Y0(a b:ℂ):C3:=!![0,0,0;a,0,0;0,b,0]
def Y1(c:ℂ):C3:=!![0,0,c;0,0,0;0,0,0]
def cyclic(a b c p:ℂ):C3:=Y0 a b+p • Y1 c
theorem exact_modes{R:ℝ}(hR:0<R)(a b c:ℂ):kOp R 0 (Y0 a b)=0 ∧ kOp R 1 (Y1 c)=0:=by
 constructor<;>rw [zero_mode_support hR]<;>intro i j H<;>fin_cases i<;>fin_cases j<;>
 simp [Y0,Y1,wt,J] at H ⊢
lemma cyc_entries(a b c p:ℂ):
 cyclic a b c p=!![0,0,p*c;a,0,0;0,b,0]:=by
 ext i j;fin_cases i<;>fin_cases j<;>simp [cyclic,Y0,Y1]
theorem cyclic_cube(a b c p:ℂ):
 cyclic a b c p*cyclic a b c p*cyclic a b c p=(a*b*c*p) • (1:C3):=by
 rw [cyc_entries]
 ext i j;fin_cases i<;>fin_cases j<;>
 norm_num [Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;>ring
theorem cyclic_Fflat(a b c p u v:ℂ):
 (u • cyclic a b c p)*(v • cyclic a b c p)=(v • cyclic a b c p)*(u • cyclic a b c p):=by
 simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm u v]
theorem cyclic_Dflat(a b c p:ℂ):
 cyclic a b c p*(cyclic a b c p)ᴴ=(cyclic a b c p)ᴴ*cyclic a b c p ↔
 a*star a=b*star b ∧ b*star b=(p*c)*star (p*c):=by
 rw [cyc_entries]
 constructor
 · intro H
   have E:=congrArg (fun A:C3=>A 1 1) H
   have G:=congrArg (fun A:C3=>A 2 2) H
   simp [Matrix.mul_apply,Fin.sum_univ_three,Matrix.conjTranspose_apply,mul_comm] at E G
   exact ⟨E,by simpa [star_mul,mul_assoc,mul_left_comm,mul_comm] using G⟩
 · rintro ⟨E,G⟩
   ext i j;fin_cases i<;>fin_cases j<;>
   simp [Matrix.mul_apply,Fin.sum_univ_three,Matrix.conjTranspose_apply,mul_comm] <;>
   first | simpa [star_mul,mul_assoc,mul_left_comm,mul_comm] using E
         | simpa [star_mul,mul_assoc,mul_left_comm,mul_comm] using G
         | simpa [star_mul,mul_assoc,mul_left_comm,mul_comm] using (E.trans G).symm
theorem Dflat_example(a p:ℂ)(hp:p*star p=1):
 cyclic a a a p*(cyclic a a a p)ᴴ=(cyclic a a a p)ᴴ*cyclic a a a p:=by
 rw [cyclic_Dflat]
 constructor
 · rfl
 · rw [star_mul]
   calc
    _=(p*star p)*(a*star a):=by rw [hp,one_mul]
    _=_:=by ring
/-- An explicit reason to keep the D-term when reading proportional
VEVs: F-flat alone is not D-flat, even for a literal allowed color
harmonic. This is not a contradiction of the paper's Higgs branch
after imposing the gauge D-flat conditions. -/
theorem F_not_sufficient:
 cyclic 1 0 0 1*(cyclic 1 0 0 1)ᴴ≠(cyclic 1 0 0 1)ᴴ*cyclic 1 0 0 1:=by
 intro H
 have E: (1:ℂ)*star 1=0*star 0:=(cyclic_Dflat 1 0 0 1).mp H |>.1
 norm_num at E
#print axioms k_entry
#print axioms zero_positions
#print axioms exact_modes
#print axioms cyclic_cube
#print axioms cyclic_Dflat
#print axioms Dflat_example
#print axioms F_not_sufficient
end AdS5CFT4.SUSY.SpatialTwist
