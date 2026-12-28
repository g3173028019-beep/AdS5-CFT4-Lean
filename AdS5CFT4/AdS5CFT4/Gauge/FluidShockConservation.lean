import AdS5CFT4.Gauge.FluidShockVelocity
/-! Exact stationary 4d conformal Landau hydrodynamic constraints,
Rankine–Hugoniot roots and pressure reconstruction. The two
fluxes are from the original stress, not inferred from target
shock velocities. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidShock
open Real Set
def pOf(F G v:ℝ):ℝ:=(F/v-G)/3
def drive(F G v:ℝ):ℝ:=F*(1+3*v^2)/(4*v)-G
def momentumRatio(a b:ℝ):ℝ:=3*(a+b)/4
theorem flux_elimination {v d p η F G:ℝ}(hv:0<v)(hv1:v<1):
    (stress (wOf v) d p η 1 0=F ∧ stress (wOf v) d p η 1 1=G) ↔
      p=pOf F G v ∧ η*d=drive F G v:=by
  have A:=actual_v_flux (d:=d) (p:=p) (η:=η) hv hv1
  rw [A.1,A.2]
  have P:0<1-v^2:=sqrt_pos.mp (bpos hv hv1)
  unfold pOf drive
  constructor
  · rintro ⟨E,H⟩
    have E':v*(4*p-4*η*d/3)=F*(1-v^2):=by
      apply (div_eq_iff P.ne').mp
      convert E using 1 <;>ring
    have H':(4*v^2+(1-v^2))*p-4*η*d/3=G*(1-v^2):=by
      apply (div_eq_iff P.ne').mp
      convert H using 1 <;>field_simp [P.ne'] <;>ring
    have E0:3*v*p=F-v*G:=by
      -- eliminate after using the nonzero 1-v² factor
      have X:(1-v^2)*(3*v*p-F+v*G)=0:=by linear_combination E'-v*H'
      exact (mul_eq_zero.mp X).resolve_left P.ne' |> fun Z=>by linarith
    have pE:p=(F/v-G)/3:=by field_simp [hv.ne'];linear_combination E0
    refine ⟨pE,?_⟩
    have J:4*p-4*η*d/3=F*(1-v^2)/v:=(eq_div_iff hv.ne').mpr (by linear_combination E')
    calc
      _=3*p-3/4*(F*(1-v^2)/v):=by linarith only [J]
      _=_:=by rw [pE];field_simp [hv.ne'] <;>ring
  · rintro ⟨E,H⟩
    -- Only products ηd enter the original fluxes.
    have H0:4*η*d/3=4/3*(F*(1+3*v^2)/(4*v)-G):=by linear_combination (4/3)*H
    rw [E,H0,show 4*η*d/(3*(1-v^2))=4*(η*d)/(3*(1-v^2)) by ring,H]
    constructor <;>field_simp [hv.ne',P.ne'] <;>ring

theorem drive_factored {a b F v:ℝ}(hv:0<v)(hab:a*b=1/3):
    drive F (F*momentumRatio a b) v=3*F/(4*v)*(v-a)*(v-b):=by
  unfold drive momentumRatio
  field_simp [hv.ne']
  linear_combination -3*F*hab

theorem positive_pressure {a b F v:ℝ}(ha:0<a)(hb:b<1)(hF:0<F)(hv:v∈Icc a b)(hab:a*b=1/3):
    0<pOf F (F*momentumRatio a b) v:=by
  have hp:0<v:=ha.trans_le hv.1
  have bp:0<b:=hp.trans_le hv.2
  have P:pOf F (F*momentumRatio a b) b=F*(1-b^2)/(4*b):=by
    unfold pOf momentumRatio
    field_simp [bp.ne']
    linear_combination -3*hab
  have R:0<1-b^2:=sqrt_pos.mp (bpos bp hb)
  have Q:0<pOf F (F*momentumRatio a b) b:=by rw [P];positivity
  apply Q.trans_le
  unfold pOf
  have H:1/b≤1/v:=one_div_le_one_div_of_le hp hv.2
  have N:=mul_le_mul_of_nonneg_left H hF.le
  simp only [mul_one_div] at N
  linarith
theorem actual_endpoint_pressure {a b F:ℝ}(ha:0<a)(hb:0<b)(hab:a*b=1/3):
    pOf F (F*momentumRatio a b) a=F*(1-a^2)/(4*a) ∧
    pOf F (F*momentumRatio a b) b=F*(1-b^2)/(4*b):=by
  unfold pOf momentumRatio
  constructor <;>field_simp [ha.ne',hb.ne'] <;>linear_combination -3*F*hab
theorem actual_pair {a b F η:ℝ}(ha:0<a)(hablt:a<b)(hb:b<1)(hab:a*b=1/3):
    (stress (wOf a) 0 (pOf F (F*momentumRatio a b) a) η 1 0=F ∧
      stress (wOf a) 0 (pOf F (F*momentumRatio a b) a) η 1 1=F*momentumRatio a b) ∧
    (stress (wOf b) 0 (pOf F (F*momentumRatio a b) b) η 1 0=F ∧
      stress (wOf b) 0 (pOf F (F*momentumRatio a b) b) η 1 1=F*momentumRatio a b):=by
  constructor
  · apply (flux_elimination ha (hablt.trans hb)).mpr
    exact ⟨rfl,by rw [drive_factored ha hab];ring⟩
  · apply (flux_elimination (ha.trans hablt) hb).mpr
    exact ⟨rfl,by rw [drive_factored (ha.trans hablt) hab];ring⟩
#print axioms flux_elimination
#print axioms positive_pressure
#print axioms actual_pair
end AdS5CFT4.Gauge.FluidShock
