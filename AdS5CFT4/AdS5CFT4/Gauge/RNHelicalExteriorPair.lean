import AdS5CFT4.Gauge.RNHelicalExteriorScalar
/-! Actual two original charged helical curl amplitudes. A
constant, real eigenprojection commutes with the physical
radial derivatives and the exact EF time factor. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelicalExterior
open Real Complex Set Filter
open scoped Topology
structure HelicalField (q k:ℝ)(hk:k≠0)(s:ℂ) where
  U : ℝ→ℂ
  D : ℝ→ℂ
  jet : ∀u∈exterior,HasDerivAt U (D u) u
  diff : ∀u∈exterior,DifferentiableAt ℝ D u
  V0 : ℂ
  Qh : ℂ
  Dh : ℂ
  uv : Tendsto U (𝓝[>] 0) (𝓝 V0)
  uvd : Tendsto (fun u:ℝ=>(u:ℂ)^3*D u) (𝓝[>] 0) (𝓝 0)
  ir : Tendsto (KICharged.EFfield (P q k hk) s U) (𝓝[<] 1) (𝓝 Qh)
  ird : Tendsto (KICharged.EFderiv (P q k hk) s U D) (𝓝[<] 1) (𝓝 Dh)
def linear(q k:ℝ)(hk:k≠0)(s C D:ℂ)(X Y:HelicalField q k hk s):HelicalField q k hk s where
  U u:=C*X.U u+D*Y.U u
  D u:=C*X.D u+D*Y.D u
  jet u hu:=((X.jet u hu).const_mul C).add ((Y.jet u hu).const_mul D)
  diff u hu:=((X.diff u hu).const_mul C).add ((Y.diff u hu).const_mul D)
  V0:=C*X.V0+D*Y.V0
  Qh:=C*X.Qh+D*Y.Qh
  Dh:=C*X.Dh+D*Y.Dh
  uv:=(X.uv.const_mul C).add (Y.uv.const_mul D)
  uvd:=by
    have E:=(X.uvd.const_mul C).add (Y.uvd.const_mul D)
    simp only [mul_zero,add_zero] at E
    apply E.congr
    intro u;ring
  ir:=by
    apply ((X.ir.const_mul C).add (Y.ir.const_mul D)).congr
    intro u;unfold KICharged.EFfield;ring
  ird:=by
    apply ((X.ird.const_mul C).add (Y.ird.const_mul D)).congr
    intro u;unfold KICharged.EFderiv;ring
theorem linear_second(q k:ℝ)(hk:k≠0)(s C D:ℂ)(X Y:HelicalField q k hk s){u:ℝ}(hu:u∈exterior):
    deriv (linear q k hk s C D X Y).D u=C*deriv X.D u+D*deriv Y.D u:=
  (((X.diff u hu).hasDerivAt.const_mul C).add ((Y.diff u hu).hasDerivAt.const_mul D)).deriv
def Rows(q k:ℝ)(hk:k≠0)(s:ℂ)(X Y:HelicalField q k hk s):Prop:=
  ∀u∈exterior,
    smfirst q k u s (X.U u) (X.D u) (deriv X.D u) (Y.U u)=0 ∧
    smsecond q k u s (X.U u) (Y.U u) (Y.D u) (deriv Y.D u)=0
theorem projection_zero(q k c:ℝ)(hk:k≠0)(hA:q^2<2){s:ℂ}(hs:0<s.re)
    (X Y:HelicalField q k hk s)(R:Rows q k hk s X Y)
    (rc:c^2-A q k*c-(b q k)^2=0)
    (Pos:∀u∈exterior,0<k^2+u^2*c):
    ∀u∈exterior,(c:ℂ)*X.U u+(b q k:ℝ)*Y.U u=0:=by
  let Z:=linear q k hk s (c:ℂ) (b q k:ℝ) X Y
  have L:∀u∈exterior,diagonal q k c u s (Z.U u) (Z.D u) (deriv Z.D u)=0:=by
    intro u hu
    rw [show deriv Z.D u=(c:ℂ)*deriv X.D u+(b q k:ℝ)*deriv Y.D u from linear_second q k hk s _ _ X Y hu]
    change diagonal q k c u s ((c:ℂ)*X.U u+(b q k:ℝ)*Y.U u)
      ((c:ℂ)*X.D u+(b q k:ℝ)*Y.D u) _=0
    rw [left_eigen q k c u rc,(R u hu).1,(R u hu).2,mul_zero,mul_zero,add_zero]
  exact diagonal_no_growth q k c hk hA hs Z.jet Z.diff L Pos Z.uv Z.uvd Z.ir Z.ird
theorem pair_no_growth(q k:ℝ)(hk:k≠0)(hA:q^2≤1){s:ℂ}(hs:0<s.re)
    (X Y:HelicalField q k hk s)(R:Rows q k hk s X Y):
    ∀u∈exterior,X.U u=0∧Y.U u=0:=by
  have hA':q^2<2:=by linarith
  by_cases hq:q=0
  · have BX:b q k=0:=by simp [b,hq]
    have AX:A q k=8:=by simp [A,hq]
    have E1:∀u∈exterior,diagonal q k 8 u s (X.U u) (X.D u) (deriv X.D u)=0:=by
      intro u hu
      have D:=(R u hu).1
      unfold smfirst at D
      simpa [diagonal,BX,AX,mul_assoc] using D
    have E2:∀u∈exterior,diagonal q k 0 u s (Y.U u) (Y.D u) (deriv Y.D u)=0:=by
      intro u hu
      have D:=(R u hu).2
      unfold smsecond at D
      simpa [diagonal,BX] using D
    have X0:=diagonal_no_growth q k 8 hk hA' hs X.jet X.diff E1
      (fun u hu=>add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hk) (by positivity)) X.uv X.uvd X.ir X.ird
    have Y0:=diagonal_no_growth q k 0 hk hA' hs Y.jet Y.diff E2
      (fun u hu=>by simpa using sq_pos_of_ne_zero hk) Y.uv Y.uvd Y.ir Y.ird
    exact fun u hu=>⟨X0 u hu,Y0 u hu⟩
  · have B0:(b q k:ℂ)≠0:=by
      apply ofReal_ne_zero.mpr
      unfold b
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Real.sqrt_ne_zero'.mpr (by norm_num))) hq) hk
    have G:(lamplus q k:ℂ)-(lamminus q k:ℂ)≠0:=by
      exact_mod_cast (lamgap hq hk).ne'
    have Xp:=projection_zero q k (lamplus q k) hk hA' hs X Y R (lamroot_plus q k)
      (fun u hu=>(branch_positive hA hk hu).1)
    have Xm:=projection_zero q k (lamminus q k) hk hA' hs X Y R (lamroot_minus q k)
      (fun u hu=>(branch_positive hA hk hu).2)
    intro u hu
    have E:((lamplus q k:ℂ)-(lamminus q k:ℂ))*X.U u=0:=by
      linear_combination Xp u hu-Xm u hu
    have F0: X.U u=0:=(mul_eq_zero.mp E).resolve_left G
    have E2:=Xp u hu
    rw [F0,mul_zero,zero_add] at E2
    exact ⟨F0,(mul_eq_zero.mp E2).resolve_left B0⟩
#print axioms projection_zero
#print axioms pair_no_growth
end AdS5CFT4.Gauge.RNHelicalExterior
