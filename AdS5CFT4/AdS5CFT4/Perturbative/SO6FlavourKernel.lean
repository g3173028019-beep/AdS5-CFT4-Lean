import AdS5CFT4.Perturbative.SO6QuarticRim
/-! # Six-flavour planar quartic density on polarized two-site states
The pairing is the bilinear SO(6) invariant. Keeping it gives the trace
operator K; it drops out only on an isotropic subsector. A flavor-blind
gluon/wavefunction contribution is left as a single unknown coefficient.
We solve it using just the chiral primary Ward condition. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6
open Matrix AdS5CFT4.SUSY.Polarized AdS5CFT4.Gauge
open AdS5CFT4.Protected.KK.S5 (polar)
open scoped BigOperators
set_option linter.unusedSimpArgs false
abbrev State:=Matrix F F ℂ
def pure (u v:Source):State:=fun i j=>u i*v j
def read (T:State) (w z:Source):=∑i:F,∑j:F,T i j*(w i*z j)
def sing (T:State):State:=T.trace • (1:State)
def potential (T:State):State:=T+sing T-(2:ℂ) • T.transpose
def completed (b:ℂ) (T:State):State:=potential T+b • T
def density (T:State):State:=(2:ℂ) • T+sing T-(2:ℂ) • T.transpose
theorem trace_pure (u v:Source):(pure u v).trace=dot6 u v:=rfl
theorem transpose_pure (u v:Source):(pure u v).transpose=pure v u:=by ext i j;simp [pure,mul_comm]
theorem read_pure (u v w z:Source):read (pure u v) w z=dot6 u w*dot6 v z:=by
  unfold read pure dot6;rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _=>by ring)
theorem read_one (w z:Source):read 1 w z=dot6 w z:=by
  unfold read dot6;simp [Matrix.one_apply,ite_mul,Finset.sum_ite_eq]
theorem read_linear (a:ℂ) (T U:State) (w z:Source):
    read (T+U) w z=read T w z+read U w z ∧ read (T-U) w z=read T w z-read U w z ∧
    read (a • T) w z=a*read T w z:=by
  simp only [read,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,add_mul,sub_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc];simp
theorem read_add (T U:State) (w z:Source):read (T+U) w z=read T w z+read U w z:=(read_linear 0 T U w z).1
theorem read_sub (T U:State) (w z:Source):read (T-U) w z=read T w z-read U w z:=(read_linear 0 T U w z).2.1
theorem read_smul (a:ℂ) (T:State) (w z:Source):read (a • T) w z=a*read T w z:=(read_linear a T 0 w z).2.2
theorem actual_tensor (u v w z:Source):
    -(1/4:ℂ)*potentialSquare (fields ![u,v,z,w])=read (potential (pure u v)) w z:=by
  simp only [original_density,potential,read_sub,read_add,read_smul,transpose_pure,sing,trace_pure,
    read_one,read_pure,quartic];ring
theorem null_polar:dot6 polar polar=0:=by norm_num [dot6,polar,Fin.sum_univ_succ,Complex.I_sq]
theorem on_highest (b:ℂ):completed b (pure polar polar)=(b-1) • pure polar polar:=by
  unfold completed potential sing;rw [trace_pure,null_polar,zero_smul,add_zero,transpose_pure]
  ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
theorem ward_coeff (b:ℂ) (W:(completed b (pure polar polar)) 0 0=0):b=1:=by
  rw [on_highest] at W;apply sub_eq_zero.mp;simpa [pure,polar] using W
theorem fixed_by_primary {b:ℂ} (W:(completed b (pure polar polar)) 0 0=0) (T:State):
    completed b T=density T:=by
  rw [ward_coeff b W];unfold completed potential density;ext i j;simp;ring
theorem antisymmetric {T:State} (Q:T.transpose= -T):density T=(4:ℂ) • T:=by
  have Z:T.trace=0:=by have H:=congrArg Matrix.trace Q;simp only [trace_transpose,trace_neg] at H;linear_combination (1/2:ℂ)*H
  unfold density sing;rw [Q,Z];ext i j;simp;ring
theorem symmetric_traceless {T:State} (Q:T.transpose=T) (Z:T.trace=0):density T=0:=by unfold density sing;rw [Q,Z];simp
theorem singlet:density 1=(6:ℂ) • (1:State):=by
  unfold density sing;simp only [trace_one, Fintype.card_fin,transpose_one];abel
theorem closed_holomorphic {u v:Source} (Z:dot6 u v=0):
    density (pure u v)=(2:ℂ) • (pure u v-pure v u):=by
  unfold density sing;rw [trace_pure,Z,zero_smul,add_zero,transpose_pure,smul_sub]
end AdS5CFT4.Perturbative.SO6
#print axioms AdS5CFT4.Perturbative.SO6.actual_tensor
#print axioms AdS5CFT4.Perturbative.SO6.fixed_by_primary
