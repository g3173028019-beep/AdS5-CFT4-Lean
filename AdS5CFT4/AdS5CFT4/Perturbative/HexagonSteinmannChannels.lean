import AdS5CFT4.Perturbative.HexagonSteinmannBranch

/-! Actual six-point inverse cross ratios on their logarithmic cover
in the large-cross-ratio region, from 1609.00669v2 Eq.1. The independent
channel variables A,B,C lift s123,s234,s345; c_u,c_v,c_w lift the
inverse of the fixed two-particle-invariant products. The selected
overlap s234--s345 has genuine analytic one-loop continuation.
This is a local analytic invariant chart, not a proof of global
physical momentum-sheet accessibility of all loops. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HexagonSteinmann
open Real Complex
open AdS5CFT4.Perturbative.NMHV.Dilog (D)
set_option backward.isDefEq.respectTransparency false

def uarg(c A C:ℂ):ℂ:=c+A+C
def varg(c A B:ℂ):ℂ:=c+A+B
def warg(c B C:ℂ):ℂ:=c+B+C

theorem inverse_cross_ratio(c A B:ℂ):
    Complex.exp (c+A+B)=Complex.exp A*Complex.exp B/Complex.exp (-c):=by
  rw [Complex.exp_add,Complex.exp_add,Complex.exp_neg,div_inv_eq_mul]
  ring

def Eone(cu cv cw A B C:ℂ):ℂ:=
  branch (uarg cu A C)+branch (varg cv A B)+branch (warg cw B C)

def good(cu cv cw A B C:ℂ):Prop:=
  (uarg cu A C).re<0 ∧ (varg cv A B).re<0 ∧ (warg cw B C).re<0

theorem canonical_real_branch(t:ℝ)(T:t<0):
    branch (t:ℂ)=(D (1-Real.exp t):ℂ):=by
  simpa only [Real.log_exp] using canonical_germ (Real.exp_pos t) (Real.exp_lt_one_iff.mpr T)

theorem actual_canonical(cu cv cw A B C:ℝ)
    (U:cu+A+C<0)(V:cv+A+B<0)(W:cw+B+C<0):
    Eone cu cv cw A B C=
      ((D (1-Real.exp (cu+A+C))+D (1-Real.exp (cv+A+B))+D (1-Real.exp (cw+B+C)):ℝ):ℂ):=by
  unfold Eone uarg varg warg
  simp only [←Complex.ofReal_add]
  rw [canonical_real_branch _ U,canonical_real_branch _ V,canonical_real_branch _ W]
  simp only [Complex.ofReal_add]

theorem holomorphic_B {cu cv cw A B C:ℂ}(H:good cu cv cw A B C):
    DifferentiableAt ℂ (fun b=>Eone cu cv cw A b C) B:=by
  unfold Eone
  have V:DifferentiableAt ℂ (fun b=>varg cv A b) B:=by unfold varg;fun_prop
  have W:DifferentiableAt ℂ (fun b=>warg cw b C) B:=by unfold warg;fun_prop
  have V':DifferentiableAt ℂ (fun b=>branch (varg cv A b)) B:=
    (branch_jet H.2.1).differentiableAt.comp B V
  have L:DifferentiableAt ℂ branch (warg cw B C):=(branch_jet H.2.2).differentiableAt
  have W':DifferentiableAt ℂ (fun b=>branch (warg cw b C)) B:=DifferentiableAt.fun_comp' B L W
  exact ((differentiableAt_const (branch (uarg cu A C))).add V').add W' 

theorem holomorphic_C {cu cv cw A B C:ℂ}(H:good cu cv cw A B C):
    DifferentiableAt ℂ (fun c=>Eone cu cv cw A B c) C:=by
  unfold Eone
  have U:DifferentiableAt ℂ (fun c=>uarg cu A c) C:=by unfold uarg;fun_prop
  have W:DifferentiableAt ℂ (fun c=>warg cw B c) C:=by unfold warg;fun_prop
  exact (((branch_jet H.1).differentiableAt.comp C U).add (differentiableAt_const _)).add
    ((branch_jet H.2.2).differentiableAt.comp C W)

theorem shifted_re(z:ℂ)(t:ℝ):(z+(t:ℂ)*period).re=z.re:=by
  have P:period.re=0:=by unfold period;simp [Complex.mul_re]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,P,mul_zero,zero_mul,sub_zero,add_zero]

theorem path_B {cu cv cw A B C:ℂ}(H:good cu cv cw A B C)(t:ℝ):
    good cu cv cw A (B+(t:ℂ)*period) C:=by
  unfold good uarg varg warg at *
  rw [show cv+A+(B+(t:ℂ)*period)=(cv+A+B)+(t:ℂ)*period by ring,
    show cw+(B+(t:ℂ)*period)+C=(cw+B+C)+(t:ℂ)*period by ring,shifted_re,shifted_re]
  exact H

theorem path_C {cu cv cw A B C:ℂ}(H:good cu cv cw A B C)(t:ℝ):
    good cu cv cw A B (C+(t:ℂ)*period):=by
  unfold good uarg varg warg at *
  rw [show cu+A+(C+(t:ℂ)*period)=(cu+A+C)+(t:ℂ)*period by ring,
    show cw+B+(C+(t:ℂ)*period)=(cw+B+C)+(t:ℂ)*period by ring,shifted_re,shifted_re]
  exact H

def discB(f:ℂ→ℂ→ℂ)(B C:ℂ):ℂ:=f (B+period) C-f B C

def discC(f:ℂ→ℂ→ℂ)(B C:ℂ):ℂ:=f B (C+period)-f B C

def ell(t:ℂ):ℂ:=Complex.log (1-Complex.exp t)

theorem discB_one(cu cv cw A B C:ℂ):
    discB (Eone cu cv cw A) B C= -period*(ell (varg cv A B)+ell (warg cw B C)):=by
  unfold discB Eone uarg varg warg ell
  rw [show cv+A+(B+period)=cv+A+B+period by ring,
    show cw+(B+period)+C=cw+B+C+period by ring]
  linear_combination branch_step (cv+A+B)+branch_step (cw+B+C)

theorem discC_one(cu cv cw A B C:ℂ):
    discC (Eone cu cv cw A) B C= -period*(ell (uarg cu A C)+ell (warg cw B C)):=by
  unfold discC Eone uarg varg warg ell
  rw [show cu+A+(C+period)=cu+A+C+period by ring,
    show cw+B+(C+period)=cw+B+C+period by ring]
  linear_combination branch_step (cu+A+C)+branch_step (cw+B+C)

theorem ell_period(t:ℂ):ell (t+period)=ell t:=increment_invariant t

theorem actual_steinmann_BC(cu cv cw A B C:ℂ):
    discC (discB (Eone cu cv cw A)) B C=0:=by
  unfold discC
  rw [discB_one,discB_one]
  unfold warg
  rw [show cw+B+(C+period)=cw+B+C+period by ring,ell_period,sub_self]

theorem actual_steinmann_CB(cu cv cw A B C:ℂ):
    discB (discC (Eone cu cv cw A)) B C=0:=by
  unfold discB
  rw [discC_one,discC_one]
  unfold warg
  rw [show cw+(B+period)+C=cw+B+C+period by ring,ell_period,sub_self]

#print axioms holomorphic_B
#print axioms actual_canonical
#print axioms actual_steinmann_BC
#print axioms actual_steinmann_CB
end AdS5CFT4.Perturbative.HexagonSteinmann
