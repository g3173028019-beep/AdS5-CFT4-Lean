import AdS5CFT4.Moduli.TorusD3DBI
import AdS5CFT4.Moduli.TorusCenterCPBackground

/-! Physical Wess–Zumino input for each Abelian Euclidean D3:
μ_3 ∫ ( C_4+(2πα′) C_2∧F+(2πα′)^2 C_0 F∧F/2 ).
Both measured curvature integrals are derived independently from
the actual torus gauge potential rather than defining a desired D1
or D(-1) charge. The full commuting U(N) flux carries integer RR
charges; the traceless projection alone can carry fractional Q in
a center background, and is not an isolated D(-1) brane. -/
noncomputable section
namespace AdS5CFT4.Moduli.TorusD3
open Matrix Real MeasureTheory Finset
open scoped BigOperators Interval
open TorusCenter
open D3BIon (mu3)
open Probe4 (tension3)

def muMinusOne:ℝ:=2*π
def muOne(α:ℝ):ℝ:=1/(2*π*α)

def planeFlux01 {N:ℕ}(u v:Charges N)(a:Fin N)(c d:ℝ):ℝ:=
    ∫s in (0:ℝ)..1,∫t in (0:ℝ)..1,(F u v ![s,t,c,d] 0 1 a a).re
def planeFlux23 {N:ℕ}(u v:Charges N)(a:Fin N)(c d:ℝ):ℝ:=
    ∫s in (0:ℝ)..1,∫t in (0:ℝ)..1,(F u v ![c,d,s,t] 2 3 a a).re

theorem actual_plane_fluxes {N:ℕ}(u v:Charges N)(a:Fin N)(c d:ℝ):
    planeFlux01 u v a c d=2*π*u a ∧ planeFlux23 u v a c d=2*π*v a:=by
  unfold planeFlux01 planeFlux23
  simp [actual_curvature,derivative,diagCharge,Complex.real_smul,Matrix.smul_apply,
    Complex.mul_re]

def wzOne01 {N:ℕ}(gs α:ℝ)(u v:Charges N)(a:Fin N)(c d:ℝ):ℝ:=
    mu3 gs α*stringScale α*planeFlux01 u v a c d
def wzOne23 {N:ℕ}(gs α:ℝ)(u v:Charges N)(a:Fin N)(c d:ℝ):ℝ:=
    mu3 gs α*stringScale α*planeFlux23 u v a c d

theorem actual_D1_charge {N:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m n:Fin N→ℤ)(a:Fin N)(c d:ℝ):
    wzOne01 gs α (integerCharges m) (integerCharges n) a c d=muOne α*(m a:ℝ) ∧
    wzOne23 gs α (integerCharges m) (integerCharges n) a c d=muOne α*(n a:ℝ):=by
  obtain ⟨M,P⟩:=actual_plane_fluxes (integerCharges m) (integerCharges n) a c d
  unfold wzOne01 wzOne23
  rw [M,P]
  unfold mu3 tension3 stringScale muOne integerCharges
  constructor <;> field_simp [gp.ne',ap.ne',pi_ne_zero] <;>ring

def wzMinusOne {N:ℕ}(gs α:ℝ)(u v:Charges N):ℝ:=
    mu3 gs α*(stringScale α)^2/2*cubeIntegral (chernDensity u v)

theorem actual_DminusOne_coefficient {N:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)(u v:Charges N):
    wzMinusOne gs α u v=muMinusOne*instantonNumber u v:=by
  rw [wzMinusOne,actual_integral,actual_number]
  unfold mu3 tension3 stringScale muMinusOne
  field_simp [gp.ne',ap.ne',pi_ne_zero] <;>ring

theorem full_integer_DminusOne {N:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)(m n:Fin N→ℤ):
    wzMinusOne gs α (integerCharges m) (integerCharges n)=muMinusOne*(pairInt m n:ℝ):=by
  rw [actual_DminusOne_coefficient gp ap,integer_number]

theorem center_completion {N:ℕ}{gs α:ℝ}(hp:0<N)(gp:0<gs)(ap:0<α)(m n:Fin N→ℤ):
    wzMinusOne gs α (integerCharges m) (integerCharges n)-
      wzMinusOne gs α (TorusCenter.centered (integerCharges m)) (TorusCenter.centered (integerCharges n))=
      muMinusOne*((total m:ℝ)*(total n:ℝ)/(N:ℝ)):=by
  rw [full_integer_DminusOne gp ap,actual_DminusOne_coefficient gp ap,←nonintegerNumber,
    actual_fractional_number hp]
  ring

/-- For the actual two unit fluxes at rank N+1>1, the projected term
is strictly between zero and one RR instanton unit. The full D3
WZ source is nevertheless one integer unit. -/
theorem projected_not_isolated {N:ℕ}(Np:0<N){gs α:ℝ}(gp:0<gs)(ap:0<α):
    wzMinusOne gs α (integerCharges (unitFlux N)) (integerCharges (unitFlux N))=muMinusOne ∧
    0<wzMinusOne gs α (TorusCenter.centered (integerCharges (unitFlux N))) (TorusCenter.centered (integerCharges (unitFlux N))) ∧
    wzMinusOne gs α (TorusCenter.centered (integerCharges (unitFlux N))) (TorusCenter.centered (integerCharges (unitFlux N)))<muMinusOne:=by
  rw [full_integer_DminusOne gp ap,unit_pair,Int.cast_one,mul_one,
    actual_DminusOne_coefficient gp ap,←nonintegerNumber,unit_fractional]
  have P:0<(N:ℝ):=by exact_mod_cast Np
  have M:0<muMinusOne:=by unfold muMinusOne;positivity
  have L:0<1-1/((N:ℝ)+1):=by
    apply sub_pos.mpr
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have H:1-1/((N:ℝ)+1)<1:=by
    linarith [show 0<1/((N:ℝ)+1) by positivity]
  exact ⟨rfl,mul_pos M L,by simpa using mul_lt_mul_of_pos_left H M⟩

/-- The Euclidean C₀ phase induced by the actual WZ coefficient agrees
with the independently measured theta weight, theta=2π C₀. -/
theorem axion_theta_dictionary {N:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (χ:ℝ)(u v:Charges N):
    Complex.exp (Complex.I*((χ*wzMinusOne gs α u v:ℝ):ℂ))=
      thetaWeight (2*π*χ) (instantonNumber u v):=by
  rw [actual_DminusOne_coefficient gp ap]
  unfold muMinusOne thetaWeight
  congr 1
  push_cast;ring

#print axioms actual_D1_charge
#print axioms full_integer_DminusOne
#print axioms center_completion
#print axioms projected_not_isolated
#print axioms axion_theta_dictionary
end AdS5CFT4.Moduli.TorusD3
