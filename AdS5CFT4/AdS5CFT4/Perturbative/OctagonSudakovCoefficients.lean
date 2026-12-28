import AdS5CFT4.Perturbative.OctagonConnectedErrors
import Mathlib.NumberTheory.ZetaValues
/-! Connected Sudakov coefficients in the symmetric *external*
off-shell mass scheme. Source diagram weights and reduction
(2306.16859 Eqs.3.7–3.9, 4.1, 5.1) are explicit inputs here;
the scalar UD integrals and their controlled endpoint are proved
independently. The three-loop source reductions are asymptotic,
not claimed as exact identities of its unreduced scalar graphs. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Octagon
open Real Set Filter MeasureTheory
open AdS5CFT4.Perturbative.BES (zeta zTerm)
open scoped Topology

theorem zeta2val:zeta 2=π^2/6:=by
  have E:HasSum (zTerm 2) (π^2/6):=by
    unfold zTerm
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  exact E.tsum_eq

theorem zeta4val:zeta 4=π^4/90:=by
  have E:HasSum (zTerm 4) (π^4/90):=by
    unfold zTerm
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  exact E.tsum_eq

theorem zeta6val:zeta 6=π^6/945:=by
  have A:=hasSum_zeta_nat (k:=3) (by decide)
  norm_num [bernoulli_six,Nat.factorial] at A
  have B:HasSum (fun n:ℕ=>(1:ℝ)/(n:ℝ)^6) (π^6/945):=by
    convert A using 1 <;> ring
  have E:HasSum (zTerm 6) (π^6/945):=by
    unfold zTerm
    simpa using (hasSum_nat_add_iff' 1).mpr B
  exact E.tsum_eq

/-- The source's reduced graph-weight coefficients, not a new diagram calculation. -/
def ff1(t:ℝ):ℝ:=2*(-phi1 t)
def ff2(t:ℝ):ℝ:=4*(phi2 t+phi1 t^2/4)
def ff3Reduced(t:ℝ):ℝ:=8*(-phi3 t-phi3 t/4+
  (phi3 t-phi1 t*phi2 t)/4-phi1 t*phi2 t/2-phi3 t/2+phi1 t*phi2 t/4)

def connected1(t:ℝ):ℝ:=ff1 t
def connected2(t:ℝ):ℝ:=ff2 t-(ff1 t)^2/2
def connected3(t:ℝ):ℝ:=ff3Reduced t-ff1 t*ff2 t+(ff1 t)^3/3

theorem connected_reduce(t:ℝ):
    connected1 t= -2*phi1 t ∧
    connected2 t=4*phi2 t-phi1 t^2 ∧
    connected3 t= -12*phi3 t+4*phi1 t*phi2 t-(2/3)*phi1 t^3:=by
  unfold connected1 connected2 connected3 ff1 ff2 ff3Reduced
  constructor
  · ring
  constructor <;> ring

theorem connected1_poly(h:ℝ):-2*P1 h= -2*h^2-4*zeta 2:=by unfold P1;ring

theorem connected2_poly(h:ℝ):
    4*P2 h-P1 h^2=8*zeta 2*h^2+32*zeta 4:=by
  unfold P1 P2
  rw [zeta2val,zeta4val]
  ring

theorem connected3_poly(h:ℝ):
    -12*P3 h+4*P1 h*P2 h-(2/3)*P1 h^3= -128*zeta 4*h^2-(1024/3)*zeta 6:=by
  unfold P1 P2 P3
  rw [zeta2val,zeta4val,zeta6val]
  ring

theorem connected1_rapid:RapidZero (fun h=>connected1 (massRatio h)-(-2*h^2-4*zeta 2)):=by
  have A:=err1_rapid.const_mul (-2)
  convert A using 1
  funext h
  rw [(connected_reduce _).1,←connected1_poly]
  unfold err1
  ring

theorem connected2_rapid:RapidZero (fun h=>connected2 (massRatio h)-(8*zeta 2*h^2+32*zeta 4)):=by
  have A:RapidZero (fun h=>4*err2 h-(phi1 (massRatio h)^2-P1 h^2)):=
    (err2_rapid.const_mul 4).sub phi1sq_rapid
  convert A using 1
  funext h
  rw [(connected_reduce _).2.1,←connected2_poly]
  unfold err2
  ring

theorem connected3_rapid:RapidZero (fun h=>connected3 (massRatio h)-(-128*zeta 4*h^2-(1024/3)*zeta 6)):=by
  have A:RapidZero (fun h=> -12*err3 h+4*(phi1 (massRatio h)*phi2 (massRatio h)-P1 h*P2 h)-
    (2/3)*(phi1 (massRatio h)^3-P1 h^3)):=
    ((err3_rapid.const_mul (-12)).add (phi1phi2_rapid.const_mul 4)).sub (phi1cube_rapid.const_mul (2/3))
  convert A using 1
  funext h
  rw [(connected_reduce _).2.2,←connected3_poly]
  unfold err3
  ring

#print axioms connected1_rapid
#print axioms connected2_rapid
#print axioms connected3_rapid
end AdS5CFT4.Perturbative.Octagon
