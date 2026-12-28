import AdS5CFT4.Gauge.GPPZActiveCoefficients
/-! Actual elimination of the two given gauge-invariant linearized
Einstein constraints in the selected nonzero boundary momentum
spin-0 sector of GPPZ. Physical input: hep-th/0310129 Eqs.
(4.2),(4.5),(4.8), with φ=2φ_orig, U=4W, V=4V_orig.
Longitudinal constraint divided by a nonzero Fourier component.
c below already incorporates e^{-2A}. No assertion that these input
equations alone prove the entire ten-dimensional system. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZActive
open Real
open AdS5CFT4.Moduli.RGWall.GPPZ

def momentum(L u a b:ℝ):ℝ:=U L (phi L u)*b+U1 L (phi L u)*a
def hamiltonian(L u a a1 b c:ℝ):ℝ:=
  -U L (phi L u)*c+U1 L (phi L u)*a1-V1 L (phi L u)*a-2*V L (phi L u)*b
def scalar(L u massSq a a1 a2 b b1 c:ℝ):ℝ:=
  a2+4*D L u*a1+(massSq*exp (-2*warp L u)-V2 L (phi L u))*a
    -U1 L (phi L u)*c-U1 L (phi L u)*b1-2*V1 L (phi L u)*b

def lapse(L u a:ℝ):ℝ:= -beta L u*a
def shiftDiv(L u a a1:ℝ):ℝ:=beta L u*(a1+a/L)
def lapseD(L u a a1:ℝ):ℝ:=beta L u*a/L-beta L u*a1
def master(L u massSq a a1 a2:ℝ):ℝ:=
  a2+4*D L u*a1+(massSq*exp (-2*warp L u)+(Z L u^2+3)/(L^2*gap L u))*a

theorem solve_constraints {L u:ℝ}(hl:0<L)(hu:0<u)(a a1 b c:ℝ):
    momentum L u a b=0 ∧ hamiltonian L u a a1 b c=0 ↔
      b=lapse L u a ∧ c=shiftDiv L u a a1:=by
  obtain ⟨hn,H⟩:=actual_beta hl hu
  have K:=actual_constraint_coefficient hl hu
  constructor
  · rintro ⟨A,B⟩
    have bE:b=lapse L u a:=by
      unfold momentum at A
      rw [H] at A
      have E:U L (phi L u)*(b+beta L u*a)=0:=by linear_combination A
      unfold lapse
      have J: b+beta L u*a=0:=(mul_eq_zero.mp E).resolve_left hn
      linarith
    refine ⟨bE,?_⟩
    rw [bE] at B
    unfold hamiltonian lapse at B
    have C: -U L (phi L u)*c+U1 L (phi L u)*a1+
          (-V1 L (phi L u)+2*V L (phi L u)*beta L u)*a=0:=by linear_combination B
    rw [K,H] at C
    have E:U L (phi L u)*(c-shiftDiv L u a a1)=0:=by
      unfold shiftDiv
      linear_combination -C
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left hn)
  · rintro ⟨rfl,rfl⟩
    constructor
    · unfold momentum lapse
      rw [H];ring
    · unfold hamiltonian lapse shiftDiv
      have E: -U L (phi L u)*(beta L u*(a1+a/L))+U1 L (phi L u)*a1+
          (-V1 L (phi L u)+2*V L (phi L u)*beta L u)*a=0:=by rw [K,H];ring
      linear_combination E

theorem true_lapse_jet {L u:ℝ}{a:ℝ→ℝ}{da:ℝ}(h:HasDerivAt a da u):
    HasDerivAt (fun t=>lapse L t (a t)) (lapseD L u (a u) da) u:=by
  unfold lapse lapseD
  apply ((beta_jet L u).neg.fun_mul h).congr_deriv
  simp only [Pi.neg_apply]
  ring

theorem scalar_reduction {L u:ℝ}(hl:0<L)(hu:0<u)(massSq a a1 a2:ℝ):
    scalar L u massSq a a1 a2 (lapse L u a) (lapseD L u a a1) (shiftDiv L u a a1)
      =master L u massSq a a1 a2:=by
  have H:=active_mass hl hu
  unfold scalar master lapse lapseD shiftDiv
  linear_combination -a*H

/-- Conditional equivalence using the independent physical reduced
equations as input. In the chosen scalar sector the lapse and
longitudinal shift are uniquely fixed, so the surviving scalar
radial equation is not a test-field equation on a fixed metric. -/
theorem reduced_equivalence {L u:ℝ}(hl:0<L)(hu:0<u)(massSq a a1 a2 b c:ℝ):
    (momentum L u a b=0 ∧ hamiltonian L u a a1 b c=0 ∧
      scalar L u massSq a a1 a2 b (lapseD L u a a1) c=0) ↔
    b=lapse L u a ∧ c=shiftDiv L u a a1 ∧ master L u massSq a a1 a2=0:=by
  constructor
  · rintro ⟨A,B,C⟩
    obtain ⟨rfl,rfl⟩:=(solve_constraints hl hu a a1 b c).mp ⟨A,B⟩
    exact ⟨rfl,rfl,(scalar_reduction hl hu massSq a a1 a2) ▸ C⟩
  · rintro ⟨rfl,rfl,C⟩
    obtain ⟨A,B⟩:=(solve_constraints hl hu a a1 (lapse L u a) (shiftDiv L u a a1)).mpr ⟨rfl,rfl⟩
    rw [←scalar_reduction hl hu massSq a a1 a2] at C
    exact ⟨A,B,C⟩
#print axioms solve_constraints
#print axioms true_lapse_jet
#print axioms scalar_reduction
#print axioms reduced_equivalence
end AdS5CFT4.Gauge.GPPZActive
