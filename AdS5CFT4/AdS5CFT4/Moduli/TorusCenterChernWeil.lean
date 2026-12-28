import AdS5CFT4.Moduli.TorusCenterConnection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The actual oriented Chern–Weil four-form on the selected torus
Cartan background. On the two orthogonal flux planes the wedge
coefficient is computed from the six pairings of original matrix
curvature components, then integrated over the real coordinate cube.
Projection to traceless curvature retains the genuine fractional
topological charge, not a stipulated theta phase. -/
noncomputable section
namespace AdS5CFT4.Moduli.TorusCenter
open Matrix Finset MeasureTheory
open scoped BigOperators Interval

def wedgeTop {N:ℕ}(G:Fin 4→Fin 4→Color N):Color N:=
    G 0 1*G 2 3+G 2 3*G 0 1-G 0 2*G 1 3-G 1 3*G 0 2+
    G 0 3*G 1 2+G 1 2*G 0 3
def chernDensity {N:ℕ}(u v:Charges N)(x:X):ℝ:=
  (wedgeTop (F u v x)).trace.re
def chargePair {N:ℕ}(u v:Charges N):ℝ:=∑a,u a*v a

theorem trace_charge_product {N:ℕ}(u v:Charges N):
    ((diagCharge u)*(diagCharge v)).trace=(chargePair u v:ℂ):=by
  unfold diagCharge chargePair
  simp [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.ofReal_mul]

theorem actual_wedge_density {N:ℕ}(u v:Charges N)(x:X):
    chernDensity u v x=8*Real.pi^2*chargePair u v:=by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=F_blocks u v x
  unfold chernDensity wedgeTop
  rw [h1,h2,h3,h4,h5,h6]
  simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_add,Matrix.trace_smul,
    trace_charge_product,Complex.real_smul,Complex.ofReal_mul,chargePair,Finset.sum_mul]
  have E:∑a,v a*u a=∑a,u a*v a:=by congr 1;funext a;ring
  rw [E]
  ring

def cubeIntegral(f:X→ℝ):ℝ :=
  ∫a in (0:ℝ)..1,∫b in (0:ℝ)..1,∫c in (0:ℝ)..1,∫d in (0:ℝ)..1,f ![a,b,c,d]

theorem actual_integral {N:ℕ}(u v:Charges N):
    cubeIntegral (chernDensity u v)=8*Real.pi^2*chargePair u v:=by
  unfold cubeIntegral
  simp_rw [actual_wedge_density]
  simp

def instantonNumber {N:ℕ}(u v:Charges N):ℝ:=
    cubeIntegral (chernDensity u v)/(8*Real.pi^2)

theorem actual_number {N:ℕ}(u v:Charges N):
    instantonNumber u v=chargePair u v:=by
  rw [instantonNumber,actual_integral]
  field_simp [Real.pi_ne_zero]

theorem centered_pair {N:ℕ}(hp:0<N)(u v:Charges N):
    chargePair (centered u) (centered v)=chargePair u v-(∑a,u a)*(∑a,v a)/(N:ℝ):=by
  have E(a:Fin N):(centered u a)*(centered v a)=u a*v a-u a*mean v-mean u*v a+mean u*mean v:=by
    unfold centered;ring
  unfold chargePair
  simp_rw [E]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←sum_mul,←mul_sum]
  simp [mean]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast hp.ne'] <;>ring

theorem projected_number {N:ℕ}(hp:0<N)(u v:Charges N):
    instantonNumber (centered u) (centered v)=
      instantonNumber u v-(∑a,u a)*(∑a,v a)/(N:ℝ):=by
  rw [actual_number,actual_number,centered_pair hp]

theorem shift_centered {N:ℕ}(hp:0<N)(u:Charges N)(c:ℝ):
    centered (fun a=>u a+c)=centered u:=by
  funext a
  unfold centered mean
  rw [sum_add_distrib]
  simp
  field_simp [show (N:ℝ)≠0 by exact_mod_cast hp.ne'] <;>ring

theorem lift_invariant {N:ℕ}(hp:0<N)(u v:Charges N)(c d:ℝ):
    instantonNumber (centered (fun a=>u a+c)) (centered (fun a=>v a+d))=
      instantonNumber (centered u) (centered v):=by
  rw [shift_centered hp,shift_centered hp]

#print axioms actual_wedge_density
#print axioms actual_integral
#print axioms projected_number
#print axioms lift_invariant
end AdS5CFT4.Moduli.TorusCenter
