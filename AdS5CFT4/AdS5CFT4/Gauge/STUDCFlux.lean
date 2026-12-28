import AdS5CFT4.Gauge.STUDCMetric
/-! Actual stationary EF electric perturbation for each independent STU
Cartan field, A_v=φ(r), A_y=ε(b(r)−E v). The background charge and
linearized spatial flux are obtained from literal original raised F
and scalar-dependent gauge kinetic measure. The metric shear is the
actual regular triangular-frame curve of the preceding module. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open Matrix
open scoped BigOperators

def field (a E B ε:ℝ):Mat:=!![0,-a,-ε*E,0,0;a,0,ε*B,0,0;ε*E,-ε*B,0,0,0;0,0,0,0,0;0,0,0,0,0]
def potential(φ b:ℝ→ℝ)(E ε:ℝ)(p:Ix→ℝ)(i:Ix):ℝ:=
  if i=0 then φ (p 1) else if i=2 then ε*(b (p 1)-E*p 0) else 0
def part(a B E ε:ℝ)(μ i:Ix):ℝ:=
  if μ=1∧i=0 then a else if μ=1∧i=2 then ε*B
  else if μ=0∧i=2 then -ε*E else 0
theorem actual_partial {φ b:ℝ→ℝ}{a B:ℝ}{p:Ix→ℝ}
    (hφ:HasDerivAt φ a (p 1))(hb:HasDerivAt b B (p 1))
    (E ε:ℝ)(μ i:Ix):
    HasDerivAt (fun r=>potential φ b E ε (Function.update p μ r) i)
      (part a B E ε μ i) (p μ):=by
  by_cases i0:i=0
  · by_cases μ1:μ=1
    · subst i;subst μ;simpa [potential,part,Function.update_self] using hφ
    · simpa [potential,part,i0,μ1,Function.update_of_ne (Ne.symm μ1)] using
        hasDerivAt_const (p μ) (φ (p 1))
  · by_cases i2:i=2
    · by_cases μ1:μ=1
      · subst i;subst μ
        simpa [potential,part,Function.update_self,Function.update_of_ne] using
          (hb.sub_const (E*p 0)).const_mul ε
      · by_cases μ0:μ=0
        · subst i;subst μ
          have J:=((hasDerivAt_id (p 0)).const_mul E)
          simpa [potential,part,Function.update_self,Function.update_of_ne] using
            (J.const_sub (b (p 1))).const_mul ε
        · simpa [potential,part,i0,i2,μ1,μ0,Function.update_of_ne (Ne.symm μ1),
            Function.update_of_ne (Ne.symm μ0)] using hasDerivAt_const (p μ) (ε*(b (p 1)-E*p 0))
    · simpa [potential,part,i0,i2] using hasDerivAt_const (p μ) (0:ℝ)
theorem actual_field(a B E ε:ℝ)(i j:Ix):
    part a B E ε i j-part a B E ε j i=field a E B ε i j:=by
  fin_cases i <;>fin_cases j <;>norm_num [part,field] <;>ring

def raise(f c x s t a E B ε:ℝ)(i j:Ix):ℝ:=
  ∑k:Ix,∑l:Ix,inverse f c x s t ε i k*inverse f c x s t ε j l*field a E B ε k l

theorem actual_raised_ry(f c x s t a E B ε:ℝ):
    raise f c x s t a E B ε 1 2=
      ε*(-E/(c*x)+f*B/(c^2*x)+s*a/c^2)-ε^3*s*(t*E+s*B)/c^2:=by
  obtain ⟨r0,r1,r2,r3,r4⟩:=inverse_row_r f c x s t ε
  obtain ⟨y0,y1,y2,y3,y4⟩:=inverse_row_y f c x s t ε
  simp [raise,field,Fin.sum_univ_succ,r0,r1,r2,r3,r4,y0,y1,y2,y3,y4]
  ring

theorem actual_raised_rv(f c x s t a E B ε:ℝ):
    raise f c x s t a E B ε 1 0= -a/c^2+ε^2*(t*E+s*B)/c^2:=by
  obtain ⟨r0,r1,r2,r3,r4⟩:=inverse_row_r f c x s t ε
  obtain ⟨v0,v1,v2,v3,v4⟩:=inverse_row_v f c x s t ε
  simp [raise,field,Fin.sum_univ_succ,r0,r1,r2,r3,r4,v0,v1,v2,v3,v4]
  ring

def sigmaH(K Z x:ℝ):ℝ:=K*Z*Real.sqrt x
def canCharge(K Z c x a:ℝ):ℝ:=K*Z*x*Real.sqrt x*a/c
def canCurrent(K Z f c x s a E B:ℝ):ℝ:=sigmaH K Z x*(E-f*B/c)-canCharge K Z c x a*s
def exactCurrent(K Z f c x s t a E B ε:ℝ):ℝ:=
  -K*Z*Real.sqrt (-(metric f c x s t ε).det)*raise f c x s t a E B ε 1 2
def cubicCurrent(K Z c x s t E B:ℝ):ℝ:=K*Z*volume c x*s*(t*E+s*B)/c^2
theorem actual_current_polynomial(K Z f c x s t a E B ε:ℝ)(hc:0<c)(hx:0<x):
    exactCurrent K Z f c x s t a E B ε=
    ε*canCurrent K Z f c x s a E B+ε^3*cubicCurrent K Z c x s t E B:=by
  unfold exactCurrent
  rw [actual_volume f c x s t ε hc hx,actual_raised_ry]
  unfold canCurrent sigmaH canCharge cubicCurrent volume
  field_simp [hc.ne',hx.ne']
  ring

theorem actual_current_jet(K Z f c x s t a E B:ℝ)(hc:0<c)(hx:0<x):
    HasDerivAt (fun ε=>exactCurrent K Z f c x s t a E B ε)
      (canCurrent K Z f c x s a E B) 0:=by
  simp_rw [actual_current_polynomial K Z f c x s t a E B _ hc hx]
  have A:=((hasDerivAt_id (0:ℝ)).mul_const (canCurrent K Z f c x s a E B)).fun_add
    ((hasDerivAt_pow 3 (0:ℝ)).mul_const (cubicCurrent K Z c x s t E B))
  simpa using A

theorem physical_horizon_current(K Z c x s a E B:ℝ):
    canCurrent K Z 0 c x s a E B=sigmaH K Z x*E+canCharge K Z c x a*(-s):=by
  unfold canCurrent
  simp
  ring
#print axioms actual_partial
#print axioms actual_raised_ry
#print axioms actual_raised_rv
#print axioms actual_current_jet
#print axioms physical_horizon_current
end AdS5CFT4.Gauge.STUDC
