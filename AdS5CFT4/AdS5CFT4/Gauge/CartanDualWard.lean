import AdS5CFT4.Gauge.CartanDualActionBinding
import AdS5CFT4.Moduli.D3Newton
/-! Actual three Cartan source units: historical IIB CS
κ_sym=L³/(48πG5) per cyclic term, transferred to A by the
fresh actual Bardeen identity. C is gauged while A and B are
background symmetries. The magnetic two-form source is
b=2π B_dual in the explicit orientation +∫b∧f_C/(2π).
The local Ward condition follows from the ordinary source
variation/gauge invariance input. Global Spin-cover/large-gauge
and full finite-N dual dynamics are not asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanDual
open Real
open CartanChiral (Idx One Two wedge4)

def symmetricCoefficient(L G:ℝ):ℝ:=L^3/(48*π*G)
def signedCoefficient(L G:ℝ):ℝ:= -3*symmetricCoefficient L G
def magneticCoefficient(L G:ℝ):ℝ:=2*π*signedCoefficient L G

theorem physical_tree_coefficients {gs α L G10 G r:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)
    (ht:0<G10)(hG:0<G)(hr:0<r)(N:ℕ)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G):
    signedCoefficient L G= -(N:ℝ)^2/(8*π^2) ∧
    magneticCoefficient L G= -(N:ℝ)^2/(4*π):=by
  have H:=AdS5CFT4.Moduli.D3_five_newton_factor hg ha hl ht hG hr N flux iib red
  have A:signedCoefficient L G= -(N:ℝ)^2/(8*π^2):=by
    have E:signedCoefficient L G= -(π*L^3/(8*G))/(2*π^2):=by
      unfold signedCoefficient symmetricCoefficient
      field_simp [pi_ne_zero,hG.ne'] <;>ring
    rw [E,H]
    ring
  refine ⟨A,?_⟩
  unfold magneticCoefficient
  rw [A]
  field_simp [pi_ne_zero] <;>ring

/-- Independent physical KK vector normalization is supplied by
the already checked metric+F₅ massless vector reduction.
The CS coefficient is not used to define g5². -/
theorem kinetic_CS_units {L G g:ℝ}(Lp:0<L)(Gp:0<G)
    (kinetic:g=16*π*G/L^2):
    signedCoefficient L G= -L/g:=by
  rw [kinetic]
  unfold signedCoefficient symmetricCoefficient
  field_simp [Lp.ne',Gp.ne',pi_ne_zero] <;>ring

def magneticDual(F:Two):Two:=fun i j=>F i j/(2*π)
def magneticSource(B:Two):Two:=fun i j=>2*π*B i j

theorem true_boundary_pair(B F:Two)(i j k l:Idx):
    wedge4 (magneticSource B) (magneticDual F) i j k l=wedge4 B F i j k l:=by
  unfold wedge4 magneticSource magneticDual
  field_simp [pi_ne_zero] <;>ring

theorem actual_magnetic_gauge_shift(κ chi:ℝ)(B F:Two)(i j:Idx):
    magneticSource (fun a b=>B a b+κ*chi*F a b) i j=
      magneticSource B i j+(2*π*κ)*chi*F i j:=by unfold magneticSource;ring

theorem magnetic_bianchi(S:Three)(sym:∀i j k,S i j k=S j i k)(i j k:Idx):
    d2 (fun a b c=>d1Jet S a b c/(2*π)) i j k=0:=by
  have D:=dd_one S sym i j k
  unfold d2
  dsimp only
  field_simp [pi_ne_zero]
  simpa [d2] using D

def scalarJJet(chi:ℝ)(L:One)(J:Three)(R:Four):Four:=fun s i j k=>
  L s*J i j k+chi*R s i j k

theorem actual_exterior_scalarJ(chi:ℝ)(L:One)(J:Three)(R:Four)(i j k l:Idx):
    d3 (scalarJJet chi L J R) i j k l=w13 L J i j k l+chi*d3 R i j k l:=by
  unfold scalarJJet d3 w13;ring

theorem actual_scalarJ_jet {chi:ℝ→ℝ}{J:ℝ→Three}{t d:ℝ}{R:Three}
    (D:HasDerivAt chi d t)(K:∀i j k,HasDerivAt (fun q=>J q i j k) (R i j k) t)(i j k:Idx):
    HasDerivAt (fun q=>chi q*J q i j k) (d*J t i j k+chi t*R i j k) t:=by
  apply (D.mul (K i j k)).congr_deriv;ring

/-- The local Ward after subtracting the true exterior boundary
work d(χ*j). On the boundary indices 0,1,2,3, both currents
have their actual form degrees (j_A=*J_A is a 3-form and
j_m=*J_m is a 2-form). Invariance under the joint gauge source
variation is stated as a physical input, not inferred from
the classical bulk equations alone. -/
theorem joint_Ward_iff(κ:ℝ)(L:One)(jA:Three)(DA:Four)(FB jm:Two):
    (∀chi:ℝ,w13 L jA 0 1 2 3+
        κ*chi*wedge4 FB jm 0 1 2 3-
        d3 (scalarJJet chi L jA DA) 0 1 2 3=0) ↔
      d3 DA 0 1 2 3=κ*wedge4 FB jm 0 1 2 3:=by
  simp_rw [actual_exterior_scalarJ]
  constructor
  · intro h
    have E:=h 1
    linear_combination -E
  · intro h chi
    rw [h]
    ring

theorem actual_boundary_anomaly(κ:ℝ)(FB FC:Two):
    (2*π*κ)*wedge4 FB (magneticDual FC) 0 1 2 3=
      κ*wedge4 FB FC 0 1 2 3:=by
  unfold magneticDual wedge4
  field_simp [pi_ne_zero] <;>ring

theorem finite_coeff_gap(N:ℕ):
    -(N:ℝ)^2/(8*π^2)-(-((N:ℝ)^2-1)/(8*π^2))= -1/(8*π^2):=by ring
#print axioms physical_tree_coefficients
#print axioms true_boundary_pair
#print axioms magnetic_bianchi
#print axioms joint_Ward_iff
#print axioms actual_boundary_anomaly
end AdS5CFT4.Gauge.CartanDual
