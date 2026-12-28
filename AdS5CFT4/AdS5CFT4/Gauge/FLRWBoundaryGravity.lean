import AdS5CFT4.Gauge.FLRWBlackStress
/-! Optional **mixed boundary condition**: if the boundary metric
itself is made dynamical with a four-dimensional Einstein term
and independent matter density, the actual CFT stress produces
a quartic Friedmann correction. This is a consequence of the
specified classical mixed boundary equation, not standard N=4
SYM's prediction of physical four-dimensional gravity or observed
cosmology. See arXiv:0809.3505, 0905.2763 §5.1. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real

def anomalyCoupling(L G4 G5:ℝ):ℝ:=G4*L^3/(8*G5)
def radiationCoupling(L G4 G5:ℝ):ℝ:=G4*L^3/(2*G5)
def source(L G4 G5 Λ μ a matter:ℝ):ℝ:=
  Λ/3+(8*π*G4/3)*matter+radiationCoupling L G4 G5*μ/a^4

theorem actual_mixed_Friedmann(L G4 G5 Λ μ a v matter:ℝ)
    (gn:G5≠0)(an:a≠0):
    (3*(v/a)^2=Λ+8*π*G4*(matter+blackEnergy L G5 μ a v)) ↔
    (v/a)^2-anomalyCoupling L G4 G5*(v/a)^4=source L G4 G5 Λ μ a matter:=by
  have E:8*π*G4*blackEnergy L G5 μ a v=
      3*anomalyCoupling L G4 G5*(v/a)^4+3*radiationCoupling L G4 G5*μ/a^4:=by
    unfold blackEnergy energy radiation anomalyCoupling radiationCoupling
    field_simp [gn,an,pi_ne_zero]
    ring
  rw [mul_add,E]
  unfold source
  constructor
  · intro h;linear_combination h/3
  · intro h;linear_combination 3*h

def lowerBranch(β S:ℝ):ℝ:=(1-sqrt (1-4*β*S))/(2*β)
def upperBranch(β S:ℝ):ℝ:=(1+sqrt (1-4*β*S))/(2*β)

theorem actual_quadratic_discriminant {β S:ℝ}(bp:0<β)(x:ℝ)(eq:x-β*x^2=S):
    0≤1-4*β*S:=by
  have Q:1-4*β*S=(1-2*β*x)^2:=by linear_combination 4*β*eq
  rw [Q];exact sq_nonneg _

theorem actual_branches {β S:ℝ}(bp:0<β)(dis:0≤1-4*β*S)(x:ℝ):
    x-β*x^2=S↔x=lowerBranch β S∨x=upperBranch β S:=by
  have Q:((sqrt (1-4*β*S))^2)=1-4*β*S:=sq_sqrt dis
  have A:(lowerBranch β S)-(β)*(lowerBranch β S)^2=S:=by
    unfold lowerBranch
    field_simp [bp.ne']
    linear_combination -Q
  have B:(upperBranch β S)-(β)*(upperBranch β S)^2=S:=by
    unfold upperBranch
    field_simp [bp.ne']
    linear_combination -Q
  constructor
  · intro E
    have K:(2*β*x-1)^2=(sqrt (1-4*β*S))^2:=by
      rw [Q]
      linear_combination -4*β*E
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp K with h|h
    · right
      unfold upperBranch
      apply (eq_div_iff (mul_ne_zero (by norm_num) bp.ne')).mpr
      linarith only [h]
    · left
      unfold lowerBranch
      apply (eq_div_iff (mul_ne_zero (by norm_num) bp.ne')).mpr
      linarith only [h]
  · rintro (rfl|rfl) <;>assumption

theorem physical_branch_nonnegative {β S:ℝ}(bp:0<β)(sp:0≤S):
    0≤lowerBranch β S ∧ 0<upperBranch β S:=by
  have h:sqrt (1-4*β*S)≤1:=by
    have d:1-4*β*S≤1:=by nlinarith
    simpa using Real.sqrt_le_sqrt d
  constructor
  · unfold lowerBranch
    exact div_nonneg (sub_nonneg.mpr h) (by positivity)
  · unfold upperBranch
    positivity

theorem anomaly_driven_curvature {β H:ℝ}(bp:0<β):
    H^2-β*H^4=0↔H=0∨H^2=1/β:=by
  constructor
  · intro E
    have Q:H^2*(1-β*H^2)=0:=by linear_combination E
    rcases mul_eq_zero.mp Q with h|h
    · exact Or.inl (sq_eq_zero_iff.mp h)
    · right
      apply (eq_div_iff bp.ne').mpr
      linarith only [h]
  · rintro (rfl|h)
    · ring
    · rw [show H^4=(H^2)^2 by ring,h]
      field_simp [bp.ne'] <;>ring

theorem actual_Hubble_jet {a v:ℝ→ℝ}{t w:ℝ}(ap:a t≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t):
    HasDerivAt (fun y=>Hubble (a y) (v y)) (w/a t-(v t/a t)^2) t:=by
  unfold Hubble
  apply (dv.fun_div da ap).congr_deriv
  field_simp [ap]

theorem black_enthalpy(L μ v w:ℝ){G a:ℝ}(gn:G≠0)(an:a≠0):
    blackEnergy L G μ a v+blackPressure L G μ a v w=
      -(L^3/(16*π*G))*(v/a)^2*(w/a-(v/a)^2)+4*radiation L G μ a:=by
  unfold blackEnergy blackPressure energy pressure
  field_simp [gn,an,pi_ne_zero]
  ring

theorem actual_mixed_acceleration {G5 a:ℝ}(gn:G5≠0)(an:a≠0)
    (L G4 Λ μ v w ρ p:ℝ)
    (tt:mixedEinstein a v w 0+Λ= -(8*π*G4)*(ρ+blackEnergy L G5 μ a v))
    (xx:mixedEinstein a v w 1+Λ=8*π*G4*(p+blackPressure L G5 μ a v w)):
    (1-2*anomalyCoupling L G4 G5*(v/a)^2)*(w/a-(v/a)^2)=
      -4*π*G4*(ρ+p)-2*radiationCoupling L G4 G5*μ/a^4:=by
  rw [actual_Einstein_time] at tt
  rw [actual_Einstein_space _ _ _ 1 (by decide)] at xx
  have E: -2*(w/a-(v/a)^2)=8*π*G4*(ρ+p+(blackEnergy L G5 μ a v+blackPressure L G5 μ a v w)):=by
    linear_combination xx-tt
  have Q:8*π*G4*(blackEnergy L G5 μ a v+blackPressure L G5 μ a v w)=
      -4*anomalyCoupling L G4 G5*(v/a)^2*(w/a-(v/a)^2)+
        4*radiationCoupling L G4 G5*μ/a^4:=by
    rw [black_enthalpy L μ v w gn an]
    unfold anomalyCoupling radiationCoupling radiation
    field_simp [gn,an,pi_ne_zero]
    ring
  rw [mul_add,Q] at E
  linear_combination -E/2


#print axioms actual_mixed_Friedmann
#print axioms actual_branches
#print axioms physical_branch_nonnegative
#print axioms anomaly_driven_curvature
#print axioms actual_Hubble_jet
#print axioms actual_mixed_acceleration
end AdS5CFT4.Gauge.FLRW
