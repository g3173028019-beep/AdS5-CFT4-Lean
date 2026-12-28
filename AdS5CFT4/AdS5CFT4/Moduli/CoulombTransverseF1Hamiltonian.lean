import AdS5CFT4.Moduli.CoulombTransverseF1NormalBound
/-! Actual instantaneous NG canonical density for a velocity in a
unit normal direction to the string strand. Spatial variation of
H and the shape is not dropped from a claimed full-string action;
this is the pointwise canonical derivative at fixed regular jets. -/
noncomputable section
namespace AdS5CFT4.Moduli.TransverseF1
open Real Filter Set
open scoped Topology

def normalLag(α H:ℝ)(n d:D3Transverse)(v:ℝ):ℝ:=
  -stringTension α*sqrt (-(gram H (v • n) d).det)
def normalMomentum(m H v:ℝ):ℝ:=m*H*v/sqrt (1-H*v^2)
def simpleLag(m H v:ℝ):ℝ:= -m*sqrt (1-H*v^2)

theorem true_normal_lag {H:ℝ}(Hp:0<H)(α:ℝ)(n d:D3Transverse)(nn:‖n‖=1)(ort:inner ℝ n d=0)
    {v:ℝ}(hv:H*v^2≤1):normalLag α H n d v=simpleLag (stringTension α*‖d‖) H v:=by
  rw [normalLag,actual_det Hp,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,nn,one_pow,mul_one,
    real_inner_smul_left,ort,mul_zero,zero_pow (by decide:2≠0),mul_zero,add_zero,
    sqrt_mul (sq_nonneg ‖d‖),sqrt_sq (norm_nonneg _),simpleLag]
  ring

theorem normal_jet_aux(m H v:ℝ)(hv:H*v^2<1):HasDerivAt (simpleLag m H) (normalMomentum m H v) v:=by
  have V:0<1-H*v^2:=sub_pos.mpr hv
  have D0:HasDerivAt (fun z:ℝ=>1-H*z^2) (-2*H*v) v:=by
    apply ((hasDerivAt_const v (1:ℝ)).fun_sub ((hasDerivAt_pow 2 v).const_mul H)).congr_deriv
    ring
  have D:=(D0.sqrt V.ne').const_mul (-m)
  apply D.congr_deriv
  unfold normalMomentum
  field_simp [(sqrt_pos.mpr V).ne'] <;>ring

theorem real_normal_momentum {H:ℝ}(Hp:0<H)(α:ℝ)(n d:D3Transverse)(nn:‖n‖=1)(ort:inner ℝ n d=0)
    {v:ℝ}(hv:H*v^2<1):HasDerivAt (normalLag α H n d) (normalMomentum (stringTension α*‖d‖) H v) v:=by
  apply (normal_jet_aux (stringTension α*‖d‖) H v hv).congr_of_eventuallyEq
  have C:Continuous (fun v:ℝ=>H*v^2):=by fun_prop
  filter_upwards [C.continuousAt.eventually (Iio_mem_nhds hv)] with z hz
  exact true_normal_lag Hp α n d nn ort hz.le

theorem normal_hamiltonian_exact(m H v:ℝ)(hv:H*v^2<1):
    v*normalMomentum m H v-simpleLag m H v=m/sqrt (1-H*v^2):=by
  have V:0<1-H*v^2:=sub_pos.mpr hv
  let p:=sqrt (1-H*v^2)
  have P:p^2=1-H*v^2:=sq_sqrt V.le
  have pp:0<p:=sqrt_pos.mpr V
  change v*(m*H*v/p)-(-m*p)=m/p
  field_simp [pp.ne']
  rw [P];ring

theorem true_local_mass_shell {H:ℝ}(Hp:0<H)(α:ℝ)(n d:D3Transverse)(nn:‖n‖=1)
    (ort:inner ℝ n d=0){v:ℝ}(hv:H*v^2<1):
    (v*deriv (normalLag α H n d) v-normalLag α H n d v)^2-
      (deriv (normalLag α H n d) v)^2/H=(stringTension α*‖d‖)^2:=by
  rw [(real_normal_momentum Hp α n d nn ort hv).deriv,true_normal_lag Hp α n d nn ort hv.le,
    normal_hamiltonian_exact _ H v hv]
  unfold normalMomentum
  have V:0<1-H*v^2:=sub_pos.mpr hv
  field_simp [Hp.ne',(sqrt_pos.mpr V).ne']
  rw [sq_sqrt V.le] <;>ring

#print axioms real_normal_momentum
#print axioms true_local_mass_shell
end AdS5CFT4.Moduli.TransverseF1
