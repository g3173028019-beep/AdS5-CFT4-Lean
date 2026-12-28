import AdS5CFT4.Localization.WilsonBoundarySGAlgebra
/-! The exact stationary-boundary branch of the original
three-soliton τ function: a₁=a₃=log(1−s), b=log K,
ε₁=ε₃=+1, ε₀=−1. On the physical half-line the real part
is strictly positive, so no arctan branch pathology. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonBoundarySG

def u(s x t:ℝ):ℝ:=Real.exp (-x-t)/(1-s)
def w(s x t:ℝ):ℝ:=Real.exp (-x+t)/(1-s)
def z(s x:ℝ):ℝ:= -Real.exp (-s*x)/K s
def realPart(s x t:ℝ):ℝ:=r s (K s) (u s x t) (w s x t) (z s x)
def imagPart(s x t:ℝ):ℝ:=i s (K s) (u s x t) (w s x t) (z s x)
def field(s x t:ℝ):ℝ:=4*Real.arctan (imagPart s x t/realPart s x t)

lemma u_pos{s:ℝ}(H:s<1)(x t:ℝ):0<u s x t:=div_pos (Real.exp_pos _) (sub_pos.2 H)
lemma w_pos{s:ℝ}(H:s<1)(x t:ℝ):0<w s x t:=div_pos (Real.exp_pos _) (sub_pos.2 H)
lemma z_neg{s:ℝ}(S:0<s)(H:s<1)(x:ℝ):z s x<0:=div_neg_of_neg_of_pos (neg_lt_zero.2 (Real.exp_pos _)) (K_pos S H)
lemma uw(s x t:ℝ):u s x t*w s x t=Real.exp (-2*x)/(1-s)^2:=by
  unfold u w
  rw [div_mul_div_comm,←Real.exp_add,show -x-t+(-x+t)= -2*x by ring,pow_two]
lemma zK{s:ℝ}(S:0<s)(H:s<1)(x:ℝ):K s*z s x= -Real.exp (-s*x):=by unfold z;field_simp [(K_pos S H).ne']
lemma vv_ratio{s:ℝ}(S:0<s)(H:s<1):vv s/(1-s)^2=(1+s)/(1-s):=by
  unfold vv
  field_simp [show 1-s≠0 by linarith]
  ring
lemma vv_uw{s:ℝ}(S:0<s)(H:s<1)(x t:ℝ):
    vv s*u s x t*w s x t=(1+s)/(1-s)*Real.exp (-2*x):=by
  rw [mul_assoc,uw]
  rw [div_eq_mul_inv,mul_comm (Real.exp (-2*x)),←mul_assoc,←div_eq_mul_inv,vv_ratio S H]
lemma u_plus_w{s:ℝ}(H:s<1)(x t:ℝ):
    2*Real.exp (-x)/(1-s)≤u s x t+w s x t:=by
  have J:2≤Real.exp (-t)+Real.exp t:=by
    have E:=Real.one_le_cosh t
    rw [Real.cosh_eq] at E
    linarith
  unfold u w
  rw [Real.exp_add,show -x-t= -x+ -t by ring,Real.exp_add,←add_div,←mul_add]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.2 H.le)
  calc _=Real.exp (-x)*2:=by ring
       _≤_:=mul_le_mul_of_nonneg_left J (Real.exp_pos _).le

lemma halfline_R_bound{s x:ℝ}(S:0<s)(H:s<1)(X:0≤x)(t:ℝ):
    1+Real.exp (-2*x)≤realPart s x t:=by
  have J:Real.exp (-2*x)≤Real.exp (-(1+s)*x):=Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 H.le) X])
  have D:0<1-s:=sub_pos.2 H
  unfold realPart r
  rw [vv_uw S H,zK S H,show -Real.exp (-s*x)*(u s x t+w s x t)= -(Real.exp (-s*x)*(u s x t+w s x t)) by ring,sub_neg_eq_add]
  have L:=mul_le_mul_of_nonneg_left (u_plus_w H x t) (Real.exp_pos (-s*x)).le
  have M:Real.exp (-s*x)*(2*Real.exp (-x)/(1-s))=2*Real.exp (-(1+s)*x)/(1-s):=by
    rw [show -(1+s)*x= -s*x+ -x by ring,Real.exp_add]
    ring
  rw [M] at L
  have N:2*Real.exp (-2*x)/(1-s)≤2*Real.exp (-(1+s)*x)/(1-s):=div_le_div_of_nonneg_right (by linarith) D.le
  have P:1-((1+s)/(1-s))*Real.exp (-2*x)+2*Real.exp (-2*x)/(1-s)=1+Real.exp (-2*x):=by
    field_simp [D.ne']
    ring
  rw [←P]
  linarith

lemma R_pos{s x:ℝ}(S:0<s)(H:s<1)(X:0≤x)(t:ℝ):0<realPart s x t:=
  (show 0<1+Real.exp (-2*x) by positivity).trans_le (halfline_R_bound S H X t)

lemma boundary_equal{s:ℝ}(S:0<s)(H:s<1)(t:ℝ):imagPart s 0 t=realPart s 0 t:=by
  have J:vv s*u s 0 t*w s 0 t=1/K s:=by
    rw [vv_uw S H]
    simp [K,div_eq_mul_inv,mul_comm,inv_mul_cancel₀ (show 1+s≠0 by linarith)]
    <;>ring
  have Z:z s 0= -(K s)⁻¹:=by unfold z;ring_nf;norm_num [Real.exp_zero]
  have P:K s≠0:=(K_pos S H).ne'
  unfold imagPart realPart i r
  rw [Z,J,show vv s*K s^2*u s 0 t*w s 0 t=K s^2*(vv s*u s 0 t*w s 0 t) by ring,J]
  field_simp [P]
  ring

theorem fixed_boundary{s:ℝ}(S:0<s)(H:s<1)(t:ℝ):field s 0 t=π:=by
  unfold field
  rw [boundary_equal S H,div_self (R_pos S H le_rfl t).ne',Real.arctan_one]
  ring

#print axioms halfline_R_bound
#print axioms fixed_boundary
end AdS5CFT4.Localization.WilsonBoundarySG
