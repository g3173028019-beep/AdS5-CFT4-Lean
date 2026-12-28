import AdS5CFT4.SUSY.SchurD3KappaParallel
/-! Genuine rotating spherical giant: S5 is embedded in real six
coordinates, n,p are an orthonormal plane and m lies in its unit
orthogonal complement. The position x=c n+s m and unit θ tangent
v=−s n+c m obey intrinsic Clifford relations in the actual positive
chiral Spin(6) bundle. This avoids treating the sixth labels as
a fictitious global tangent coordinate frame. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin
open SphereSpin
abbrev SV:=SphereSpin.Vec
abbrev SM8:=SphereSpin.Mat6
def scalarPos(c s:ℝ)(n m:SV):SV:=(c:ℂ) • n+(s:ℂ) • m
def thetaVec(c s:ℝ)(n m:SV):SV:=(-(s:ℂ)) • n+(c:ℂ) • m

lemma inn_add(x y z:SV):SphereSpin.inner x (y+z)=SphereSpin.inner x y+SphereSpin.inner x z:=by
 simp [SphereSpin.inner,Pi.add_apply,mul_add,Finset.sum_add_distrib]
lemma inn_smul(x y:SV)(a:ℂ):SphereSpin.inner x (a • y)=a*SphereSpin.inner x y:=by
 unfold SphereSpin.inner
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i hi
 simp [Pi.smul_apply,smul_eq_mul]
 ring
lemma inn_add_left(x y z:SV):SphereSpin.inner (x+y) z=SphereSpin.inner x z+SphereSpin.inner y z:=by
 rw [inner_symm,inn_add,inner_symm z x,inner_symm z y]
lemma inn_smul_left(x y:SV)(a:ℂ):SphereSpin.inner (a • x) y=a*SphereSpin.inner x y:=by
 rw [inner_symm,inn_smul,inner_symm y x]
lemma position_unit(c s:ℝ)(n m:SV)(h:c^2+s^2=1)
 (hn:SphereSpin.inner n n=1)(hm:SphereSpin.inner m m=1)(hnm:SphereSpin.inner n m=0):
 SphereSpin.inner (scalarPos c s n m) (scalarPos c s n m)=1:=by
 unfold scalarPos
 simp_rw [inn_add,inn_add_left,inn_smul,inn_smul_left]
 rw [hn,hm,hnm,inner_symm m n,hnm]
 have E:(c:ℂ)^2+(s:ℂ)^2=1:=by exact_mod_cast h
 linear_combination E
lemma theta_unit(c s:ℝ)(n m:SV)(h:c^2+s^2=1)
 (hn:SphereSpin.inner n n=1)(hm:SphereSpin.inner m m=1)(hnm:SphereSpin.inner n m=0):
 SphereSpin.inner (thetaVec c s n m) (thetaVec c s n m)=1:=by
 unfold thetaVec
 simp_rw [inn_add,inn_add_left,inn_smul,inn_smul_left]
 rw [hn,hm,hnm,inner_symm m n,hnm]
 have E:(c:ℂ)^2+(s:ℂ)^2=1:=by exact_mod_cast h
 linear_combination E
lemma theta_tangent(c s:ℝ)(n m:SV)
 (hn:SphereSpin.inner n n=1)(hm:SphereSpin.inner m m=1)(hnm:SphereSpin.inner n m=0):
 SphereSpin.inner (scalarPos c s n m) (thetaVec c s n m)=0:=by
 unfold scalarPos thetaVec
 simp_rw [inn_add,inn_add_left,inn_smul,inn_smul_left]
 rw [hn,hm,hnm,inner_symm m n,hnm]
 ring
lemma phi_tangent(c s:ℝ)(n m p:SV)(hnp:SphereSpin.inner n p=0)(hmp:SphereSpin.inner m p=0):
 SphereSpin.inner (scalarPos c s n m) p=0:=by
 unfold scalarPos
 rw [inn_add_left,inn_smul_left,inn_smul_left,hnp,hmp,mul_zero,mul_zero,add_zero]
lemma unit_normal_theta_cliff(c s:ℝ)(n m:SV)(h:c^2+s^2=1)
 (hn:SphereSpin.inner n n=1)(hm:SphereSpin.inner m m=1)(hnm:SphereSpin.inner n m=0):
 SphereSpin.c (scalarPos c s n m) (thetaVec c s n m)=slash n*slash m:=by
 have E:(c:ℂ)^2+(s:ℂ)^2=1:=by exact_mod_cast h
 unfold SphereSpin.c scalarPos thetaVec
 rw [slash_add,slash_add,slash_smul,slash_smul,slash_smul,slash_smul]
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [normal_square n hn,normal_square m hm,tangent_anti n m hnm]
 simp only [smul_neg]
 have J:(c:ℂ)*(c:ℂ)+(s:ℂ)*(s:ℂ)=1:=by linear_combination E
 have Z:(-(s:ℂ))*(c:ℂ)+(c:ℂ)*(s:ℂ)=0:=by ring
 calc
  _=((c:ℂ)*(c:ℂ)+(s:ℂ)*(s:ℂ)) • (slash n*slash m):=by module
  _=_:=by rw [J,one_smul]

def τdir(x w:SV):M:=upper (Complex.I • SphereSpin.c x w)
def pairSlash(n m:SV):M:=upper (slash n*slash m)
lemma pairSlash_even(n m:SV):even (slash n*slash m):=c_even n m
theorem gamma_pair(x u v:SV)(hx:SphereSpin.inner x x=1)
 (hu:SphereSpin.inner x u=0)(hv:SphereSpin.inner x v=0):
 τdir x u*τdir x v=pairSlash u v:=by
 have T:SphereSpin.c x u*SphereSpin.c x v= -(slash u*slash v):=by
  unfold SphereSpin.c
  rw [show (slash x*slash u)*(slash x*slash v)=slash x*(slash u*slash x)*slash v by noncomm_ring,
   tangent_anti x u hu,mul_neg,neg_mul,←mul_assoc,normal_square x hx,one_mul]
 unfold τdir pairSlash
 rw [←even_upper_mul _ _ (even_smul _ _ (c_even x u))]
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,T,neg_smul,smul_neg,one_smul,neg_neg]
lemma τdir_square(x u:SV)(hx:SphereSpin.inner x x=1)
 (hu:SphereSpin.inner x u=0)(huu:SphereSpin.inner u u=1):τdir x u*τdir x u=1:=by
 rw [gamma_pair x u u hx hu hu,pairSlash,normal_square u huu,upper_one]
lemma pairSlash_anti(n m:SV)(h:SphereSpin.inner n m=0):
 pairSlash m n= -pairSlash n m:=by
 unfold pairSlash
 rw [tangent_anti n m h]
 rfl
theorem theta_dir(c s:ℝ)(n m:SV)(h:c^2+s^2=1)
 (hn:SphereSpin.inner n n=1)(hm:SphereSpin.inner m m=1)(hnm:SphereSpin.inner n m=0):
 τdir (scalarPos c s n m) (thetaVec c s n m)=Complex.I • pairSlash n m:=by
 unfold τdir pairSlash
 rw [unit_normal_theta_cliff c s n m h hn hm hnm,upper_smul]
#print axioms position_unit
#print axioms theta_tangent
#print axioms unit_normal_theta_cliff
#print axioms gamma_pair
#print axioms theta_dir
end AdS5CFT4.SUSY.IIBSpin
