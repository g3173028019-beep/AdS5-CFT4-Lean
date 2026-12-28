import AdS5CFT4.Gauge.CoulombDiskJostSource
/-! The actual derivative Gauss series has gap one. Its finite UV
limit is proved by the same independent telescoping series, not
assumed differentiability at the boundary of the unit disk. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskJost
open Complex Real Filter Set Finset FormalMultilinearSeries
open AdS5CFT4.SUSY.Blocks (slope slope_coeff slope_radius gauss_radius powers)
open AdS5CFT4.Gauge.ROptics.Source (rise rise_first rn clear term connection actual_source)
open scoped Topology ENNReal
theorem actual_slope_coeff(p:ℝ)(n:ℕ):
    (slope (series p)).coeff n=
      aParam*bParam p/cParam p*term (1+aParam) (1+bParam p) n:=by
  let a:=aParam
  let b:=bParam p
  let c:=cParam p
  have E:c=2+a+b:=c_relation p
  have hc:clear c:=(param_clear p).2.2.2.2
  have hc1:clear (1+c):=clear_positive (by unfold c cParam;simp [Complex.mul_re])
  have n0:c≠0:=by simpa using hc 0
  have fn:(n.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have sn:((n:ℂ)+1)≠0:=by exact_mod_cast (Nat.succ_ne_zero n)
  rw [slope_coeff]
  unfold series
  rw [c_relation,actual_series_coeff,←c_relation p]
  change ((n:ℂ)+1)*coefficient2 a b (n+1)=a*b/c*term (1+a) (1+b) n
  unfold coefficient2 term
  rw [←E,show 1+(1+a)+(1+b)=1+c by rw [E];ring, Nat.factorial_succ]
  push_cast
  rw [rise_first a n,rise_first b n,rise_first c n]
  field_simp [n0,fn,sn,rn hc1 n] <;>ring
theorem actual_slope_Abel(p:ℝ):
    Tendsto (H1 p) (𝓝[<] (1:ℝ)) (𝓝 (aParam*bParam p*uvAmp p)):=by
  let a:=aParam
  let b:=bParam p
  let c:=cParam p
  have C:=param_clear p
  have A:clear (1+(1+a)):=by convert C.2.2.1 using 1;dsimp [a];ring
  have B:clear (1+(1+b)):=by convert C.2.2.2.1 using 1;dsimp [b];ring
  have c1:1+(1+a)+(1+b)=c+1:=by dsimp [a,b,c];rw [c_relation];ring
  have D:clear (1+(1+a)+(1+b)):=by rw [c1];apply clear_positive;dsimp [c,cParam];simp [Complex.mul_re]
  have J:=actual_source A B D
  have K:=J.const_mul (a*b/c)
  have cn:c≠0:=by simpa [c] using C.2.2.2.2 0
  have E:(a*b/c)*connection (1+a) (1+b)=a*b*uvAmp p:=by
    unfold connection uvAmp connection2
    change a*b/c*(Gamma (1+(1+a)+(1+b))/(Gamma (1+(1+a))*Gamma (1+(1+b))))=a*b*(Gamma (2+a+b)/(Gamma (a+2)*Gamma (b+2)))
    rw [c1,Gamma_add_one _ cn,show 1+(1+a)=a+2 by ring,show 1+(1+b)=b+2 by ring,←show c=2+a+b from c_relation p]
    field_simp [cn] <;>ring
  rw [E] at K
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with s su sp
  have R:AdS5CFT4.SUSY.Blocks.Regular (cParam p):=by intro n e;exact C.2.2.2.2 n (eq_neg_of_add_eq_zero_left e)
  have X:‖(s:ℂ)‖ₑ<1:=by apply ENNReal.coe_lt_coe.mpr;change ‖(s:ℂ)‖<1;simpa [Complex.norm_real,abs_of_pos (show 0<s from sp)] using (show s<1 from su)
  have N:‖(s:ℂ)‖ₑ<(slope (series p)).radius:=X.trans_le ((gauss_radius _ _ _ R).trans (slope_radius _))
  have Z:HasSum (fun n=>(s:ℂ)^n*(slope (series p)).coeff n) (H1 p s):=powers _ N
  rw [←Z.tsum_eq,←tsum_mul_left]
  apply tsum_congr
  intro n
  rw [actual_slope_coeff]
  dsimp [a,b,c]
  ring
#print axioms actual_slope_coeff
#print axioms actual_slope_Abel
end AdS5CFT4.Gauge.CoulombDiskJost
