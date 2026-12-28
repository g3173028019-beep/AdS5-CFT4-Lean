import AdS5CFT4.Gauge.STUCriticalBulkFields
/-! Actual ordinary parameter derivatives of the original
horizon-fixed EF metric, scalar and electric potential. No
linearized profile is assumed or reconstructed from the
boundary thermodynamic zero mode alone. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real AdS5CFT4.Moduli.STU
def Hp(T R x:ℝ):ℝ:=H0 (qPath T x) (rPath T R x)
def HDp(T R x:ℝ):ℝ:=qD T x/(rPath T R x)^2-2*qPath T x*hD T x/(rPath T R x)^3
def Xp(T R x:ℝ):ℝ:=spatial0 (qPath T x) (rPath T R x)
def Cp(T R x:ℝ):ℝ:=cross0 (qPath T x) (rPath T R x)
def Fp(T R x:ℝ):ℝ:=lapse0 (qPath T x) (MPath T x) (rPath T R x)
def Lp(T R x:ℝ)(i:Fin 3):ℝ:=scalar0 (qPath T x) (rPath T R x) i
def Jp(T x:ℝ):ℝ:=8*π*fixedT_rho 1 T x
def JDp(T x:ℝ):ℝ:=8*π*(densityScale 1 T*rhoShapeD x)
def Bp(T R x:ℝ):ℝ:=(rPath T R x)^2+qPath T x
def BDp(T R x:ℝ):ℝ:=2*rPath T R x*hD T x+qD T x
def Ap(T R x:ℝ):ℝ:=fixedT_mu T x-Jp T x/Bp T R x
def XDp(T R x:ℝ):ℝ:=2*rPath T R x*hD T x*(Hp T R x)^(1/3:ℝ)+
  (rPath T R x)^2*HDp T R x/3*(Hp T R x)^(-2/3:ℝ)
def CDp(T R x:ℝ):ℝ:= -(HDp T R x/6)*(Hp T R x)^(-7/6:ℝ)
def FDp(T R x:ℝ):ℝ:=
  (2*rPath T R x*hD T x*Hp T R x+(rPath T R x)^2*HDp T R x-
    MD T x/(rPath T R x)^2+2*MPath T x*hD T x/(rPath T R x)^3)*(Hp T R x)^(-2/3:ℝ)-
  ((rPath T R x)^2*Hp T R x-MPath T x/(rPath T R x)^2)*(2/3)*HDp T R x*(Hp T R x)^(-5/3:ℝ)
def LDp(T R x:ℝ)(i:Fin 3):ℝ:=chargeFactor i*HDp T R x/Hp T R x
def ADp(T R x:ℝ):ℝ:=
  T*(2*π*(2-x^2)/(2+x^2)^2)-(JDp T x*Bp T R x-Jp T x*BDp T R x)/(Bp T R x)^2
theorem rPath_pos {T R:ℝ}(tp:0<T)(Rp:0≤R)(x:ℝ):0<rPath T R x:=by unfold rPath;positivity [hPath_pos tp x]
theorem Hp_pos {T R:ℝ}(tp:0<T)(Rp:0≤R)(x:ℝ):0<Hp T R x:=H0_pos (by unfold qPath;positivity) (rPath_pos tp Rp x)
theorem actual_Hp_jet {T R:ℝ}(tp:0<T)(Rp:0≤R)(x:ℝ):
    HasDerivAt (Hp T R) (HDp T R x) x:=by
  have P:=rPath_pos tp Rp x
  unfold Hp H0 HDp
  apply (((actual_q_jet T x).div ((actual_r_jet T R x).pow 2) (pow_ne_zero _ P.ne')).const_add 1).congr_deriv
  norm_num
  field_simp [P.ne']
  <;>ring
theorem actual_Xp_jet {T R:ℝ}(tp:0<T)(Rp:0≤R)(x:ℝ):HasDerivAt (Xp T R) (XDp T R x) x:=by
  unfold Xp spatial0 XDp
  have J:= (actual_Hp_jet tp Rp x).rpow_const (p:=1/3) (Or.inl (Hp_pos tp Rp x).ne')
  apply (((actual_r_jet T R x).pow 2).mul J).congr_deriv
  rw [show (1/3:ℝ)-1= -2/3 by ring]
  norm_num
  ring
theorem actual_Cp_jet {T R:ℝ}(tp:0<T)(Rp:0≤R)(x:ℝ):HasDerivAt (Cp T R) (CDp T R x) x:=by
  unfold Cp cross0 CDp
  apply ((actual_Hp_jet tp Rp x).rpow_const (p:=-1/6) (Or.inl (Hp_pos tp Rp x).ne')).congr_deriv
  rw [show (-1/6:ℝ)-1= -7/6 by ring]
  ring
theorem actual_Fp_jet {T R:ℝ}(tp:0<T)(Rp:0≤R)(x:ℝ):HasDerivAt (Fp T R) (FDp T R x) x:=by
  have Z:=rPath_pos tp Rp x
  have rj:=(actual_r_jet T R x).pow 2
  have Hj:=actual_Hp_jet tp Rp x
  have Mj:=actual_M_jet T x
  have J:=((rj.mul Hj).sub (Mj.div rj (pow_ne_zero _ Z.ne'))).mul
    (Hj.rpow_const (p:=-2/3) (Or.inl (Hp_pos tp Rp x).ne'))
  unfold Fp lapse0 FDp
  apply J.congr_deriv
  simp only [Pi.sub_apply,Pi.mul_apply]
  rw [show (-2/3:ℝ)-1= -5/3 by ring]
  norm_num
  field_simp [Z.ne']
  <;>ring
theorem actual_Lp_jet {T R:ℝ}(tp:0<T)(Rp:0≤R)(x:ℝ)(i:Fin 3):
    HasDerivAt (fun t=>Lp T R t i) (LDp T R x i) x:=by
  unfold Lp scalar0 LDp
  apply (((actual_Hp_jet tp Rp x).log (Hp_pos tp Rp x).ne').const_mul (chargeFactor i)).congr_deriv
  ring
theorem actual_Jp_jet(T x:ℝ):HasDerivAt (Jp T) (JDp T x) x:=
  (actual_fixedT_rho_jet 1 T x).const_mul _
theorem actual_Bp_jet(T R x:ℝ):HasDerivAt (Bp T R) (BDp T R x) x:=by
  unfold Bp BDp
  apply (((actual_r_jet T R x).pow 2).add (actual_q_jet T x)).congr_deriv
  norm_num
theorem actual_Ap_jet {T R:ℝ}(tp:0<T)(Rp:0≤R)(x:ℝ):HasDerivAt (Ap T R) (ADp T R x) x:=by
  have P:0<Bp T R x:=by unfold Bp qPath;positivity [rPath_pos tp Rp x]
  unfold Ap ADp
  exact (actual_fixedT_mu_jet tp x).sub ((actual_Jp_jet T x).div (actual_Bp_jet T R x) P.ne')
theorem actual_Ap_is_original {T R x:ℝ}(tp:0<T)(Rp:0≤R)(xp:0<x):
    Ap T R x=electro0 (hPath T x) x (rPath T R x):=by
  have h:=hPath_pos tp x
  have rr:root x^2=1+x^2:=sq_sqrt (by positivity)
  unfold Ap Jp Bp qPath electro0 fixedT_rho rho fixedT_mu mu
  field_simp [(root_pos x).ne',h.ne',pi_ne_zero,show 1+x^2≠0 by positivity,show rPath T R x^2+hPath T x^2*x^2≠0 by positivity [rPath_pos tp Rp x]]
  rw [rr]
  simp only [hPath]
  ring
#print axioms actual_Fp_jet
#print axioms actual_Lp_jet
#print axioms actual_Ap_jet
#print axioms actual_Ap_is_original
end AdS5CFT4.Gauge.STUCritical
