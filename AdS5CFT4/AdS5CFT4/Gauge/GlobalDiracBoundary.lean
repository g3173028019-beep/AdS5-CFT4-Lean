import AdS5CFT4.Gauge.GlobalDiracModes
/-! Regular lower-component behavior follows from the original
first-order reconstruction, not a separately tuned polynomial.
With x=sin²ρ, β=mL/2=3/4, the lower component is
sqrt((1−x)/x)·x^α(1−x)^β Q(x)/(ε+μ+κ),
Q=(κ−2α)P−2xP′. Its UV leading mass source is absent; the
radial norm is finite with polynomial lower density
½ x^(ℓ_eff)(1−x)^2 (Q/(ε+μ+κ))². -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalDirac.Regular
open Real Set Filter Polynomial MeasureTheory
open scoped Topology Polynomial
open GlobalGraviton (Kind alpha beta shape P mode modeD angleX angleD)
def qpoly(neg:Bool)(l n:ℕ):ℝ[X]:=
    Polynomial.C (kappa neg l-2*alpha (eff neg l))*P .vector (eff neg l) n-
      Polynomial.C 2*Polynomial.X*(P .vector (eff neg l) n).derivative
def lowerProfile(neg:Bool)(l n:ℕ)(x:ℝ):ℝ:=
    sqrt ((1-x)/x)*shape (alpha (eff neg l)) (beta .vector) x*(qpoly neg l n).eval x/denom neg l n

theorem actual_lower_profile(neg:Bool)(l n:ℕ){ρ:ℝ}(sp:0<sin ρ)(cp:0<cos ρ):
    lower neg l n ρ=lowerProfile neg l n (angleX ρ):=by
  have xp:0<angleX ρ:=by unfold angleX;positivity
  have xh:angleX ρ<1:=by unfold angleX;nlinarith [sin_sq_add_cos_sq ρ,sq_pos_of_pos cp]
  have A:=GlobalGraviton.actual_phi_first .vector (eff neg l) n xp xh
  have E:1-angleX ρ=(cos ρ)^2:=by unfold angleX;linarith [sin_sq_add_cos_sq ρ]
  have R:sqrt ((1-angleX ρ)/angleX ρ)=cos ρ/sin ρ:=by
    rw [E,show angleX ρ=sin ρ^2 from rfl,←div_pow,Real.sqrt_sq (div_nonneg cp.le sp.le)]
  unfold lowerProfile
  rw [R]
  unfold qpoly
  simp only [eval_sub,eval_mul,eval_C,eval_X]
  have H:deriv (upper neg l n) ρ=modeD .vector (eff neg l) n (angleX ρ)*angleD ρ:=A.deriv
  unfold lower
  rw [H]
  unfold upper GlobalGraviton.actualPhi mode modeD W GlobalGraviton.slope angleD
  rw [E,show angleX ρ=sin ρ^2 from rfl]
  simp only [beta,GlobalGraviton.nu,massDimensionless,Nat.cast_one]
  field_simp [sp.ne',cp.ne',(denom_positive neg l n).ne'] <;>ring

theorem lower_branch_ratio(neg:Bool)(l n:ℕ):
    Tendsto (fun x=>lowerProfile neg l n x/(1-x)^(beta .vector))
      (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have C:ContinuousAt (fun x:ℝ=>sqrt ((1-x)/x)*x^(alpha (eff neg l))*(qpoly neg l n).eval x/denom neg l n) 1:=by
    apply ContinuousAt.div_const
    apply ContinuousAt.mul _ (qpoly neg l n).differentiable.continuous.continuousAt
    apply ContinuousAt.mul
    · exact ((continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero).sqrt
    · exact continuousAt_id.rpow_const (Or.inl one_ne_zero)
  have H:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  simp only [sub_self,zero_div,sqrt_zero,zero_mul] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have xh:x<1:=hx
  unfold lowerProfile shape
  field_simp [(rpow_pos_of_pos (sub_pos.mpr xh) _).ne',(denom_positive neg l n).ne'] <;>ring

def lowerDensity(neg:Bool)(l n:ℕ)(x:ℝ):ℝ:=
    1/2*x^(-1/2:ℝ)*(1-x)^(-1/2:ℝ)*(lowerProfile neg l n x)^2
private theorem square_weight {x:ℝ}(xp:0<x)(k:ℕ):
    x^(-1/2:ℝ)*(x^((k:ℝ)/2+1/4))^2=x^k:=by
  rw [pow_two,←mul_assoc,←rpow_add xp,←rpow_add xp]
  rw [show (-1/2:ℝ)+((k:ℝ)/2+1/4)+((k:ℝ)/2+1/4)=(k:ℝ) by ring,rpow_natCast]
theorem actual_lower_norm_density(neg:Bool)(l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    lowerDensity neg l n x=1/2*x^(eff neg l)*(1-x)^2*((qpoly neg l n).eval x/denom neg l n)^2:=by
  unfold lowerDensity lowerProfile shape
  rw [div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (div_nonneg (sub_pos.mpr xh).le xp.le)]
  have E:alpha (eff neg l)=((eff neg l+1:ℕ):ℝ)/2+1/4:=by unfold alpha;push_cast;ring
  have F:beta .vector=((1:ℕ):ℝ)/2+1/4:=by norm_num [beta,GlobalGraviton.nu]
  rw [E,F]
  calc
    _=1/2*((1-x)/x)*(x^(-1/2:ℝ)*(x^(((eff neg l+1:ℕ):ℝ)/2+1/4))^2)*
      ((1-x)^(-1/2:ℝ)*((1-x)^((1:ℝ)/2+1/4))^2)*((qpoly neg l n).eval x/denom neg l n)^2:=by ring
    _=_:=by
      have H:(1-x)^(-1/2:ℝ)*((1-x)^((1:ℝ)/2+1/4))^2=1-x:=by
        simpa only [Nat.cast_one,pow_one] using square_weight (sub_pos.mpr xh) 1
      rw [square_weight xp,H,pow_succ]
      field_simp [xp.ne'] <;>ring

theorem actual_finite_spinor_norm(neg:Bool)(l n:ℕ):
    IntegrableOn (GlobalGraviton.normDensity .vector (eff neg l) n) (Ioo (0:ℝ) 1) ∧
    IntegrableOn (lowerDensity neg l n) (Ioo (0:ℝ) 1):=by
  refine ⟨GlobalGraviton.finite_actual_master_norm .vector _ _,?_⟩
  have C:Continuous (fun x:ℝ=>1/2*x^(eff neg l)*(1-x)^2*((qpoly neg l n).eval x/denom neg l n)^2):=by
    exact (((continuous_const.mul (continuous_id.pow _)).mul ((continuous_const.sub continuous_id).pow _)).mul
      (((qpoly neg l n).differentiable.continuous.div_const _).pow 2))
  exact C.integrableOn_Icc.mono_set Ioo_subset_Icc_self |>.congr_fun
      (fun x hx=>(actual_lower_norm_density neg l n hx.1 hx.2).symm) measurableSet_Ioo
#print axioms actual_lower_profile
#print axioms lower_branch_ratio
#print axioms actual_finite_spinor_norm
end AdS5CFT4.Gauge.GlobalDirac.Regular
