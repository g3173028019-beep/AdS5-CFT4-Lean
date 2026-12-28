import AdS5CFT4.Perturbative.CuspNormalJets

/-! # Exact deformed Gram determinant, before any small-fluctuation expansion -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp.Q
open Real Filter Penrose
open scoped Topology
set_option linter.unusedSimpArgs false

def gij (s y t : ℝ) (d : Data) (a b : Dir) :=
 amb (tangent s y t d a) (tangent s y t d b)+dot (sphereTan t d a) (sphereTan t d b)
def kin (a b : Dir) := -a.f*b.f+dot a.h b.h+dot a.w b.w
def upper (d : Data) (a b : Dir) (t : ℝ) :=
   -(kNum d a*kNum d b)/(root d t)^2+(lNum d a*lNum d b)/(cap d t)^2
def regKin (d : Data) (a b : Dir) (t : ℝ) :=kin a b+t^2*upper d a b t
def gp (d : Data) (t : ℝ) := (root d t+t*d.f)^2/2
def gm (d : Data) (t : ℝ) := (root d t-t*d.f)^2/2

theorem gij_exact (s y t : ℝ) (d : Data) (a b : Dir) :
    gij s y t d a b = gp d t*a.s*b.s+gm d t*a.y*b.y+t^2*regKin d a b t :=by
  unfold gij tangent;rw [basis_pair,dot_scale]
  have F : dot (sphereTan t d a) (sphereTan t d b) =
      (t^2*lNum d a/cap d t)*(t^2*lNum d b/cap d t)+dot (scale t a.w) (scale t b.w) :=by
    unfold dot sphereTan;rw [Fin.sum_univ_succ];rfl
  rw [F,dot_scale];unfold gp gm regKin upper kin
  simp only [div_eq_mul_inv,inv_pow];ring

theorem root_zero (d : Data) : root d 0=1 := by simp [root,K]
theorem cap_zero (d : Data) : cap d 0=1 := by simp [cap,L]
theorem root_cont (d : Data) : Continuous (root d) :=by unfold root K;fun_prop
theorem cap_cont (d : Data) : Continuous (cap d) :=by unfold cap L;fun_prop
theorem kin_limit (d : Data) (a b : Dir) : ContinuousAt (regKin d a b) 0 :=by
  have r : root d 0≠0:=by rw [root_zero];norm_num
  have c : cap d 0≠0:=by rw [cap_zero];norm_num
  unfold regKin upper root cap K L;fun_prop (disch:=norm_num)

def detG (s y t : ℝ) (d : Data) (a b : Dir) :=gij s y t d a a*gij s y t d b b-(gij s y t d a b)^2
def mass (d : Data) :=dot d.h d.h-2*d.f^2

def remainder (d : Data) (a b : Dir) (t : ℝ) :=
 mass d/2+t^2*(mass d)^2/4+gp d t*regKin d b b t+gm d t*regKin d a a t+
 t^2*(regKin d a a t*regKin d b b t-(regKin d a b t)^2)

theorem det_exact (s y t : ℝ) (d : Data) (a b : Dir)
    (as' : a.s=1) (ay : a.y=0) (bs : b.s=0) (by' : b.y=1)
    (realPatch : 0≤1+t^2*(dot d.h d.h-d.f^2)) :
    detG s y t d a b=1/4+t^2*remainder d a b t :=by
  have pos : (root d t)^2=1+t^2*(dot d.h d.h-d.f^2) :=Real.sq_sqrt realPatch
  have G : gp d t*gm d t=(1+t^2*mass d)^2/4 :=by
    unfold gp gm
    rw [show (root d t+t*d.f)^2/2*((root d t-t*d.f)^2/2)=((root d t)^2-(t*d.f)^2)^2/4 by ring,pos]
    unfold mass;ring
  unfold detG;rw [gij_exact,gij_exact,gij_exact,as',ay,bs,by']
  simp only [mul_one,mul_zero,add_zero,zero_add]
  unfold remainder;linear_combination (norm:=ring) G

theorem remainder_cont (d : Data) (a b : Dir) : ContinuousAt (remainder d a b) 0 :=by
  have aa:=kin_limit d a a
  have bb:=kin_limit d b b
  have ab:=kin_limit d a b
  unfold remainder gp gm root K;fun_prop (disch:=norm_num)

theorem remainder_zero (d : Data) (a b : Dir) :
    remainder d a b 0=(mass d+kin a a+kin b b)/2 :=by
  simp [remainder,gp,gm,regKin,root_zero];ring

end AdS5CFT4.Perturbative.NullCusp.Q
#print axioms AdS5CFT4.Perturbative.NullCusp.Q.det_exact
