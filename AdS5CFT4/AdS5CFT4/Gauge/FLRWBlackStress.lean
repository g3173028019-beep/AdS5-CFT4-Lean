import AdS5CFT4.Gauge.FLRWBlackFGJets
import AdS5CFT4.Gauge.FLRWWard
/-! Actual finite-mass FLRW FG coefficient readout and the genuine
four-dimensional holographic stress tensor under the standard
renormalization formula (Tetradis arXiv:0905.2763 Eq.2.12).
The normalizable mass term supplies traceless radiation μ/a⁴;
the curvature anomaly is independently the previously checked
Brown--York pure AdS contribution. No time-dependent thermal
equilibrium or black-hole entropy identification is inferred. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Matrix Real
open scoped BigOperators

def fg2(a v w:ℝ):M4:=Matrix.diagonal ![n2 a v w,s2 a v,s2 a v,s2 a v]
def fg4(μ a v w:ℝ):M4:=Matrix.diagonal ![n4 μ a v w,s4 μ a v,s4 μ a v,s4 μ a v]
def holographicFGStress(L G μ a v w:ℝ):M4:=
  (L^3/(4*π*G):ℝ)•(fg4 μ a v w-(1/2:ℝ)•(fg2 a v w*fg2 a v w)+
    ((fg2 a v w).trace/4)•fg2 a v w-
    (((fg2 a v w).trace^2-(fg2 a v w*fg2 a v w).trace)/8)•1)

def radiation(L G μ a:ℝ):ℝ:=L^3*μ/(16*π*G*a^4)
def blackEnergy(L G μ a v:ℝ):ℝ:=energy L G a v+3*radiation L G μ a
def blackPressure(L G μ a v w:ℝ):ℝ:=pressure L G a v w+radiation L G μ a

theorem actual_FG_stress_read(L μ v w:ℝ){G a:ℝ}(gn:G≠0)(an:a≠0):
    holographicFGStress L G μ a v w=
      Matrix.diagonal ![-blackEnergy L G μ a v,blackPressure L G μ a v w,
        blackPressure L G μ a v w,blackPressure L G μ a v w]:=by
  unfold holographicFGStress fg2 fg4 blackEnergy blackPressure radiation energy pressure
  simp only [Matrix.diagonal_mul_diagonal,Matrix.trace,Matrix.diag]
  ext i j
  fin_cases i <;>fin_cases j <;>
    norm_num [Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,
      n2,n4,s2,s4,quarticCoeff] <;>field_simp [gn,an,pi_ne_zero] <;>ring

theorem state_trace_independent(L μ a v w G:ℝ):
    -blackEnergy L G μ a v+3*blackPressure L G μ a v w=
      -energy L G a v+3*pressure L G a v w:=by
  unfold blackEnergy blackPressure
  ring

theorem radiation_actual_jet(L μ:ℝ){G:ℝ}{a v:ℝ→ℝ}{t:ℝ}
    (gn:G≠0)(an:a t≠0)(dA:HasDerivAt a (v t) t):
    HasDerivAt (fun t=>radiation L G μ (a t))
      (-4*v t/a t*radiation L G μ (a t)) t:=by
  unfold radiation
  have D:HasDerivAt (fun y=>16*π*G*(a y)^4) (16*π*G*(4*(a t)^3*v t)) t:=by
    have A:=((dA.pow 4).const_mul (16*π*G))
    change HasDerivAt (fun y=>16*π*G*(a y)^4) _ t at A
    simpa using A
  apply ((hasDerivAt_const t (L^3*μ)).fun_div D
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) pi_ne_zero) gn) (pow_ne_zero _ an))).congr_deriv
  field_simp [gn,an,pi_ne_zero]
  ring

theorem actual_black_energy_jet {L G μ:ℝ}{a v:ℝ→ℝ}{t w:ℝ}
    (gn:G≠0)(an:a t≠0)(da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t):
    HasDerivAt (fun y=>blackEnergy L G μ (a y) (v y))
      (-(3*v t/(a t))*(blackEnergy L G μ (a t) (v t)+
        blackPressure L G μ (a t) (v t) w)) t:=by
  unfold blackEnergy
  apply ((actual_energy_time_jet (L:=L) gn an da dv).fun_add
    ((radiation_actual_jet L μ gn an da).const_mul 3)).congr_deriv
  unfold blackPressure energy pressure
  field_simp [gn,an,pi_ne_zero]
  ring

theorem actual_black_CFT_divergence {L G μ:ℝ}{a v w:ℝ→ℝ}{t dp:ℝ}
    (gn:G≠0)(an:a t≠0)(da:HasDerivAt a (v t) t)(dv:HasDerivAt v (w t) t)
    (dP:HasDerivAt (fun y=>blackPressure L G μ (a y) (v y) (w y)) dp t)
    (x:X4)(ht:x 0=t)(b:Ix4):
    AdS5CFT4.Gauge.IIBLinear.GL.Static.mixedDivergence (frwMetric a)
      (AdS5CFT4.Gauge.IIBLinear.GL.Static.diagField
       (stressDiag (fun y=>blackEnergy L G μ (a y) (v y))
        (fun y=>blackPressure L G μ (a y) (v y) (w y)))) x b=0:=by
  have D:=actual_black_energy_jet (L:=L) (μ:=μ) gn an da dv
  rw [←ht] at an da dv D dP
  rw [actual_FRW_stress_divergence an da D dP]
  split_ifs <;>ring

#print axioms actual_FG_stress_read
#print axioms state_trace_independent
#print axioms radiation_actual_jet
#print axioms actual_black_CFT_divergence
end AdS5CFT4.Gauge.FLRW
