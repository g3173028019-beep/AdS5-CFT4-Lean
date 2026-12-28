import AdS5CFT4.Moduli.GlobalRNSpinodal
/-! Analytic parametrization of the two fixed-charge spherical RN
saddles with equal temperature and Helmholtz free energy. x is their
actual radius ratio. The rational formulas solve the two original
thermal equality equations; positivity and range are independent
of simply asserting an equal-area rule. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Real Set Filter
open scoped Topology

def coexD(x:ℝ):ℝ:=x^4+3*x^3+7*x^2+3*x+1
def coexN(x:ℝ):ℝ:=x^2+3*x+1
def coexY(x:ℝ):ℝ:=coexN x/coexD x
def coexC(x:ℝ):ℝ:=x^4*(coexN x)^2/(coexD x)^3

theorem coexD_pos {x:ℝ}(xp:0≤x):0<coexD x:=by unfold coexD;positivity
theorem coexN_pos {x:ℝ}(xp:0≤x):0<coexN x:=by unfold coexN;positivity
theorem coexY_pos {x:ℝ}(xp:0≤x):0<coexY x:=div_pos (coexN_pos xp) (coexD_pos xp)
theorem coexC_pos {x:ℝ}(xp:0<x):0<coexC x:=by
  unfold coexC
  exact div_pos (mul_pos (pow_pos xp _) (sq_pos_of_pos (coexN_pos xp.le))) (pow_pos (coexD_pos xp.le) _)

theorem coexC_endpoints:coexC 0=0 ∧ coexC 1=1/135:=by norm_num [coexC,coexD,coexN]

theorem coexC_cont:ContinuousOn coexC (Icc 0 1):=by
  unfold coexC
  have C1:Continuous (fun x:ℝ=>x^4*(coexN x)^2):=by unfold coexN;fun_prop
  have C2:Continuous (fun x:ℝ=>(coexD x)^3):=by unfold coexD;fun_prop
  exact C1.continuousOn.div C2.continuousOn
    (fun x hx=>pow_ne_zero _ (coexD_pos hx.1).ne')

theorem all_subcritical_param {c:ℝ}(cp:0<c)(c1:c<1/135):
    ∃x:ℝ,0<x ∧ x<1 ∧ coexC x=c:=by
  have mem:c∈Icc (coexC 0) (coexC 1):=by
    rw [coexC_endpoints.1,coexC_endpoints.2]
    exact ⟨cp.le,c1.le⟩
  obtain ⟨x,hx,E⟩:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) coexC_cont mem
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_,E⟩
  · intro h;rw [←h,coexC_endpoints.1] at E;linarith
  · intro h;rw [h,coexC_endpoints.2] at E;linarith

def scaledBracket(c X:ℝ):ℝ:=1+2*X-c/X^2
def scaledFree(c X:ℝ):ℝ:=X-X^2+5*c/X

theorem coex_brackets {x:ℝ}(xp:0<x):
    scaledBracket (coexC x) (x^2*coexY x)=3*x*(1+x)^3/coexD x ∧
    scaledBracket (coexC x) (coexY x)=3*(1+x)^3/coexD x:=by
  have D:=coexD_pos xp.le
  have N:=coexN_pos xp.le
  constructor <;>unfold scaledBracket coexC coexY <;>
    field_simp [D.ne',N.ne',xp.ne'] <;>unfold coexD coexN <;>ring

theorem coex_free_equal {x:ℝ}(xp:0<x):
    scaledFree (coexC x) (x^2*coexY x)=scaledFree (coexC x) (coexY x):=by
  have D:=coexD_pos xp.le
  have N:=coexN_pos xp.le
  unfold scaledFree coexC coexY
  field_simp [D.ne',N.ne',xp.ne']
  unfold coexD coexN
  ring

theorem coex_slope_factors {x:ℝ}(xp:0<x):
    slopePoly (coexC x) (x^2*coexY x)=x^4*(x-1)^2*(x+1)*(x+4)*(coexN x)^2/(coexD x)^3 ∧
    slopePoly (coexC x) (coexY x)=(x-1)^2*(x+1)*(4*x+1)*(coexN x)^2/(coexD x)^3:=by
  have D:=coexD_pos xp.le
  constructor <;>unfold slopePoly coexC coexY <;>field_simp [D.ne'] <;>unfold coexD coexN <;>ring

theorem coex_positive_slope {x:ℝ}(xp:0<x)(x1:x<1):
    0<slopePoly (coexC x) (x^2*coexY x) ∧ 0<slopePoly (coexC x) (coexY x):=by
  rw [(coex_slope_factors xp).1,(coex_slope_factors xp).2]
  have D:=coexD_pos xp.le
  have N:=coexN_pos xp.le
  have K:0<(x-1)^2:=sq_pos_of_ne_zero (sub_ne_zero.mpr x1.ne)
  constructor <;>positivity

#print axioms all_subcritical_param
#print axioms coex_brackets
#print axioms coex_free_equal
#print axioms coex_positive_slope
end AdS5CFT4.Moduli.Global.RN
