import AdS5CFT4.Perturbative.HagedornHarmonicMoments
import AdS5CFT4.Moduli.SphereThermalTrace
/-! # Genuine one-loop dilatation thermal trace of the two actual SYM singletons

Physical representation input: A⊗A=⊕_{j≥0}V_j, with D₂=h(j) on V_j,
and the full on-shell graded (by twice bare dimension) character of
V_j given by Spradlin–Volovich hep-th/0408178v3 (5.7),(5.8).
Let y=exp(-β/(2L)), x=y². V₀ drops out because h(0)=0.
The weighted infinite trace is summed using the independently measured
harmonic-action moment identities, not by assuming the published
closed result (5.14). The actual free on-shell letter trace and root
are imported from Moduli.SphereThermalTrace.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.Hagedorn
open Real
open HarmonicCut (harmonic)
open AdS5CFT4.Moduli.Letters (yH yH_range)

def characterNumer (y : ℝ) (n : ℕ) : ℝ :=
  (y^2)^(n+1)*(1+y)^7*
    ((n:ℝ)+(n+3:ℕ)*y)*((n:ℝ)+5*y-(n+3:ℕ)*y^2)

def physicalTraceTerm (y : ℝ) (n : ℕ) :=
  harmonic (n+1)*characterNumer y n/(1-y^2)^4

def physicalTrace (y : ℝ) := ∑' n,physicalTraceTerm y n

def A (y : ℝ) := (1+y)*(1-y^2)
def B (y : ℝ) := (1+y)*(5*y-2*y^2-1)+(2*y-1)*(1-y^2)
def C (y : ℝ) := (2*y-1)*(5*y-2*y^2-1)
def prefactor (y : ℝ) := (1+y)^7/(1-y^2)^4

def closedTrace (y : ℝ) :=
  (1+y)^2/(1-y)^6*
    (-(1-4*y+y^2)^2*Real.log (1-y^2)-y^2*(1-8*y+2*y^2))

theorem term_eq (y : ℝ) (n : ℕ) :
    physicalTraceTerm y n=prefactor y*
      (A y*hp (y^2) 2 n+B y*hp (y^2) 1 n+C y*hp (y^2) 0 n) := by
  unfold physicalTraceTerm characterNumer prefactor A B C hp
  push_cast
  ring

theorem actual_two_site_trace {y : ℝ} (hy : 0≤y) (h : y<1) :
    HasSum (physicalTraceTerm y) (closedTrace y) := by
  have hq : y^2<1 := pow_lt_one₀ hy h (by decide)
  obtain ⟨S0,S1,S2⟩ := harmonic_moments (sq_nonneg y) hq
  have G := ((((S2.mul_left (A y)).add (S1.mul_left (B y))).add (S0.mul_left (C y))).mul_left (prefactor y))
  convert G using 1
  · funext n
    exact term_eq y n
  · unfold closedTrace A B C prefactor
    field_simp [(sub_pos.mpr h).ne',(sub_pos.mpr hq).ne'] <;> ring

theorem trace_eq {y : ℝ} (hy : 0≤y) (h : y<1) :
    physicalTrace y=closedTrace y := (actual_two_site_trace hy h).tsum_eq

theorem root_equation : 1-4*yH+yH^2=0 := by
  unfold yH
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem actual_D2_at_H : physicalTrace yH=3/4 := by
  have R := yH_range
  rw [trace_eq R.1.le R.2,closedTrace,root_equation]
  norm_num
  field_simp [(sub_pos.mpr R.2).ne']
  linear_combination -(11*yH^4+10*yH^3+22*yH^2-6*yH+3)*root_equation

#print axioms actual_two_site_trace
#print axioms actual_D2_at_H
end AdS5CFT4.Perturbative.Hagedorn
