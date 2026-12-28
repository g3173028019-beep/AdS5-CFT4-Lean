import AdS5CFT4.Gauge.STUCriticalBulkHorizon
/-! True UV compactification of the horizon-fixed tangent. With
z=1/R the functions below extend continuously to z=0. Scalar
and electric normalizable coefficients are computed after the
actual z⁻² rescaling, not inferred from a vanishing source alone. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real Filter Set
open scoped Topology
def Uv(T x z:ℝ):ℝ:=1+hPath T x*z
def Hv(T x z:ℝ):ℝ:=1+qPath T x*z^2/(Uv T x z)^2
def HDv(T x z:ℝ):ℝ:=qD T x/(Uv T x z)^2-2*qPath T x*hD T x*z/(Uv T x z)^3
def Bv(T x z:ℝ):ℝ:=(Uv T x z)^2+qPath T x*z^2
def BDv(T x z:ℝ):ℝ:=2*Uv T x z*hD T x+qD T x*z
def LV(T x z:ℝ)(i:Fin 3):ℝ:=chargeFactor i*HDv T x z/Hv T x z
def AV(T z:ℝ):ℝ:= -(JDp T criticalX*Bv T criticalX z-
  Jp T criticalX*z*BDv T criticalX z)/(Bv T criticalX z)^2
def XV(T x z:ℝ):ℝ:=2*Uv T x z*hD T x*z*(Hv T x z)^(1/3:ℝ)+
    (Uv T x z)^2*HDv T x z*z^2/3*(Hv T x z)^(-2/3:ℝ)
def CV(T x z:ℝ):ℝ:= -(HDv T x z*z^2/6)*(Hv T x z)^(-7/6:ℝ)
def FV(T x z:ℝ):ℝ:=
 (2*Uv T x z*hD T x*z*Hv T x z+(Uv T x z)^2*HDv T x z*z^2-
   MD T x*z^4/(Uv T x z)^2+2*MPath T x*hD T x*z^5/(Uv T x z)^3)*
      (Hv T x z)^(-2/3:ℝ)-
 ((Uv T x z)^2*Hv T x z-MPath T x*z^4/(Uv T x z)^2)*
     (2/3)*HDv T x z*z^2*(Hv T x z)^(-5/3:ℝ)
theorem true_UV_radius {T z:ℝ}(tp:0<T)(zp:0<z)(x:ℝ):
    0<Uv T x z∧rPath T (1/z) x=Uv T x z/z:=by
  refine ⟨by unfold Uv;positivity [hPath_pos tp x],?_⟩
  unfold Uv rPath
  field_simp [zp.ne']
theorem actual_UV_H {T z:ℝ}(tp:0<T)(zp:0<z)(x:ℝ):
    Hp T (1/z) x=Hv T x z∧HDp T (1/z) x=HDv T x z*z^2:=by
  have E:=true_UV_radius tp zp x
  constructor
  · unfold Hp H0 Hv
    rw [E.2]
    field_simp [zp.ne',E.1.ne']
  · unfold HDp HDv
    rw [E.2]
    field_simp [zp.ne',E.1.ne']
theorem actual_UV_B {T z:ℝ}(tp:0<T)(zp:0<z)(x:ℝ):
    Bp T (1/z) x=Bv T x z/z^2∧BDp T (1/z) x=BDv T x z/z:=by
  have E:=true_UV_radius tp zp x
  constructor
  · unfold Bp Bv;rw [E.2];field_simp [zp.ne']
  · unfold BDp BDv;rw [E.2];field_simp [zp.ne']
theorem actual_UV_tangent {T z:ℝ}(tp:0<T)(zp:0<z):
    z^2*XDp T (1/z) criticalX=XV T criticalX z∧
    CDp T (1/z) criticalX=CV T criticalX z∧
    z^2*FDp T (1/z) criticalX=FV T criticalX z∧
    (∀i,LDp T (1/z) criticalX i/z^2=LV T criticalX z i)∧
    ADp T (1/z) criticalX/z^2=AV T z:=by
  have R:=true_UV_radius tp zp criticalX
  have H:=actual_UV_H tp zp criticalX
  have B:=actual_UV_B tp zp criticalX
  have Bp:0<Bv T criticalX z:=by unfold Bv qPath;positivity [R.1]
  have HH:0<Hv T criticalX z:=by unfold Hv qPath;positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold XDp XV
    rw [R.2,H.1,H.2]
    field_simp [zp.ne'] <;>ring
  · unfold CDp CV;rw [H.1,H.2]
  · unfold FDp FV
    rw [R.2,H.1,H.2]
    field_simp [zp.ne',R.1.ne']
    <;>ring
  · intro i
    unfold LDp LV
    rw [H.1,H.2]
    field_simp [zp.ne',HH.ne']
  · unfold ADp AV
    rw [criticalX_sq,B.1,B.2]
    field_simp [zp.ne',Bp.ne']
    <;>ring
theorem Uv_zero(T x:ℝ):Uv T x 0=1:=by simp [Uv]
theorem Hv_zero(T x:ℝ):Hv T x 0=1:=by simp [Hv]
theorem Bv_zero(T x:ℝ):Bv T x 0=1:=by simp [Bv,Uv]
theorem HDv_zero(T x:ℝ):HDv T x 0=qD T x:=by simp [HDv,Uv]
theorem actual_UV_readout(T:ℝ):
    XV T criticalX 0=0∧CV T criticalX 0=0∧FV T criticalX 0=0∧
    (∀i,LV T criticalX 0 i=chargeFactor i*qD T criticalX)∧
    AV T 0= -JDp T criticalX:=by
  simp [XV,CV,FV,LV,AV,HDv_zero,Hv_zero,Uv_zero,Bv_zero]
theorem continuous_Uv(T x:ℝ):ContinuousAt (Uv T x) 0:=by unfold Uv;fun_prop
theorem continuous_Hv(T x:ℝ):ContinuousAt (Hv T x) 0:=by
  have U:=continuous_Uv T x
  unfold Hv
  fun_prop (disch:=simp [Uv_zero])
theorem continuous_HDv(T x:ℝ):ContinuousAt (HDv T x) 0:=by
  have U:=continuous_Uv T x
  unfold HDv
  fun_prop (disch:=simp [Uv_zero])
theorem continuous_UV_metric(T x:ℝ):
    ContinuousAt (XV T x) 0∧ContinuousAt (CV T x) 0∧ContinuousAt (FV T x) 0:=by
  have U:=continuous_Uv T x
  have H:=continuous_Hv T x
  have D:=continuous_HDv T x
  have Z:ContinuousAt (fun z:ℝ=>z) 0:=continuousAt_id
  have U2:Uv T x 0^2≠0:=by simp [Uv_zero]
  have U3:Uv T x 0^3≠0:=by simp [Uv_zero]
  have P:Hv T x 0≠0:=by simp [Hv_zero]
  have H1:=H.rpow_const (p:=1/3) (Or.inl P)
  have H2:=H.rpow_const (p:=-2/3) (Or.inl P)
  have H5:=H.rpow_const (p:=-5/3) (Or.inl P)
  have H7:=H.rpow_const (p:=-7/6) (Or.inl P)
  have C:ContinuousAt (fun z=>2*Uv T x z*hD T x*z) 0:=
    (((continuousAt_const.mul U).mul continuousAt_const).mul Z)
  have A:ContinuousAt (fun z=>(Uv T x z)^2*HDv T x z*z^2) 0:=
    ((U.pow 2).mul D).mul (Z.pow 2)
  have E:ContinuousAt (fun z=>MD T x*z^4/(Uv T x z)^2) 0:=
    ((Z.pow 4).const_mul _).div (U.pow 2) U2
  have F:ContinuousAt (fun z=>2*MPath T x*hD T x*z^5/(Uv T x z)^3) 0:=
    ((Z.pow 5).const_mul _).div (U.pow 3) U3
  have G:ContinuousAt (fun z=>(Uv T x z)^2*Hv T x z-MPath T x*z^4/(Uv T x z)^2) 0:=
    ((U.pow 2).mul H).sub (((Z.pow 4).const_mul _).div (U.pow 2) U2)
  refine ⟨?_,?_,?_⟩
  · unfold XV
    exact (C.mul H1).add ((A.div_const 3).mul H2)
  · unfold CV
    exact ((D.mul (Z.pow 2)).div_const 6).neg.mul H7
  · unfold FV
    exact (((C.mul H).add A).sub E |>.add F |>.mul H2).sub
      ((((G.mul continuousAt_const).mul D).mul (Z.pow 2)).mul H5)
theorem continuous_UV_data(T x:ℝ):
    ContinuousAt (XV T x) 0∧ContinuousAt (CV T x) 0∧ContinuousAt (FV T x) 0∧
    (∀i,ContinuousAt (fun z=>LV T x z i) 0)∧ContinuousAt (AV T) 0:=by
  have H:=continuous_Hv T x
  have D:=continuous_HDv T x
  have P:Hv T x 0≠0:=by simp [Hv_zero]
  obtain ⟨X,C,F⟩:=continuous_UV_metric T x
  refine ⟨X,C,F,?_,?_⟩
  · intro i;exact (D.const_mul (chargeFactor i)).div H P
  · have U:=continuous_Uv T criticalX
    have B:ContinuousAt (Bv T criticalX) 0:=by unfold Bv;fun_prop
    have D:ContinuousAt (BDv T criticalX) 0:=by unfold BDv;fun_prop
    have BN:Bv T criticalX 0^2≠0:=by simp [Bv_zero]
    have Z:ContinuousAt (fun z:ℝ=>z) 0:=continuousAt_id
    unfold AV
    exact (((B.const_mul (JDp T criticalX)).sub ((Z.const_mul (Jp T criticalX)).mul D)).neg).div (B.pow 2) BN
#print axioms actual_UV_tangent
#print axioms actual_UV_readout
#print axioms continuous_UV_data
end AdS5CFT4.Gauge.STUCritical
