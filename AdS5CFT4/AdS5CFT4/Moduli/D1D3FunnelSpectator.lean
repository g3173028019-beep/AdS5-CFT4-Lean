import AdS5CFT4.Moduli.D1D3FunnelEnergy
import AdS5CFT4.Localization.N1StarFuzzyBasis
/-! Constable–Myers–Tafjord hep-th/9911136v2 sec.4 (65)–(70).
Original selected nonabelian BI quadratic prescription physical input. -/
noncomputable section
open Matrix
namespace AdS5CFT4.Moduli.D1D3Funnel.Spectator
open Localization.RankJumpNahm Localization.N1StarFuzzyAlgebra Localization.N1StarFuzzyBasis
lemma rot4 {k:ℕ}(A B C D:M k): trace (A*B*C*D)=trace (D*A*B*C):=by
  calc
   _=trace (D*(A*B*C)):=trace_mul_comm _ _
   _=_:=by congr 1;noncomm_ring
def symPair {k:ℕ}(A B:M k):ℂ:=
  (trace (A*A*B*B)+trace (A*B*A*B)+trace (A*B*B*A)+
   trace (B*A*A*B)+trace (B*A*B*A)+trace (B*B*A*A))/6
theorem actual_symmetric_trace {k:ℕ}(A B:M k):
    symPair A B=trace (A*A*B*B)-trace (B*ad A (ad A B))/6:=by
  have h1:trace (A*B*B*A)=trace (A*A*B*B):=rot4 A B B A
  have h2:trace (B*A*A*B)=trace (A*A*B*B):=(rot4 A A B B).symm
  have h3:trace (B*B*A*A)=trace (A*A*B*B):=(rot4 B A A B).symm.trans h2
  have h4:trace (B*A*B*A)=trace (A*B*A*B):=(rot4 A B A B).symm
  have D:B*ad A (ad A B)=B*A*A*B-B*A*B*A-B*A*B*A+B*B*A*A:=by
    change B*Localization.RankJumpNahm.comm A (Localization.RankJumpNahm.comm A B)=_
    unfold Localization.RankJumpNahm.comm;noncomm_ring
  rw [symPair,D]
  simp only [trace_add,trace_sub,h1,h2,h3,h4]
  ring
def stKinetic {k:ℕ}(B:M k):ℂ:=symPair (X k) B+symPair (Y k) B+symPair (Z k) B
theorem actual_stKinetic {k:ℕ}(B:M k)(a:ℂ)(h:lap B=a•B):
    stKinetic B=(((k:ℂ)^2-1)/4-a/6)*trace (B*B):=by
  have C:trace (X k*X k*B*B)+trace (Y k*Y k*B*B)+trace (Z k*Z k*B*B)=
      (((k:ℂ)^2-1)/4)*trace (B*B):=by
    calc
      _=trace ((X k*X k+Y k*Y k+Z k*Z k)*B*B):=by simp [Matrix.add_mul,trace_add]
      _=_:=by rw [casimir];simp [Matrix.smul_mul,trace_smul,smul_eq_mul]
  have D:trace (B*ad (X k) (ad (X k) B))+trace (B*ad (Y k) (ad (Y k) B))+
      trace (B*ad (Z k) (ad (Z k) B))=a*trace (B*B):=by
    calc
      _=trace (B*physicalLap B):=by simp [physicalLap,Matrix.mul_add,trace_add]
      _=_:=by rw [actual_laplacian,h,Matrix.mul_smul,trace_smul,smul_eq_mul]
  simp only [stKinetic,actual_symmetric_trace]
  linear_combination C - (1/6:ℂ)*D
theorem actual_harmonic_trace {k:ℕ}(i:Index k):
    stKinetic (harmonics k i)=(((k:ℂ)^2-1)/4-(i.1.val:ℂ)*(i.1.val+1)/6)*
      trace (harmonics k i*harmonics k i):=actual_stKinetic _ _ (actual_basis k i)
def triple {k:ℕ}(A B C V:M k):M k:=ad A (ad A V)+ad B (ad B V)+ad C (ad C V)
lemma triple_scale {k:ℕ}(c:ℂ)(V:M k):
    triple (c•X k) (c•Y k) (c•Z k) V=c^2 • lap V:=by
  rw [←actual_laplacian]
  simp only [triple,ad_smul,map_smul,smul_smul,physicalLap,pow_two,smul_add]
theorem actual_funnel_lap {k:ℕ}(s:ℝ)(V:M k):
    triple (phi (X k) s) (phi (Y k) s) (phi (Z k) s) V=((s:ℂ)⁻¹)^2 • lap V:=by
  exact triple_scale _ _
theorem actual_funnel_velocity_lap {k:ℕ}{s:ℝ}(hs:0<s)(V:M k):
    triple (deriv (phi (X k)) s) (deriv (phi (Y k)) s) (deriv (phi (Z k)) s) V=
      ((s:ℂ)⁻¹)^4 • lap V:=by
  rw [phiJet YZ hs,phiJet ZX hs,phiJet XY hs,triple_scale]
  congr 1;ring
def H0(k:ℕ)(lam s:ℝ):ℂ:=1+(lam:ℂ)^2*((k:ℂ)^2-1)/(4*(s:ℂ)^4)
def Hmode(k:ℕ)(lam s:ℝ)(a:ℂ):ℂ:=H0 k lam s-(lam:ℂ)^2/6*((s:ℂ)⁻¹)^4*a
/-- Actual Eq66 selected time and radial second jets and scalar fluctuation. -/
def row {k:ℕ}(lam s:ℝ)(tt ss V:M k):M k:=
  H0 k lam s • tt-ss+triple (phi (X k) s) (phi (Y k) s) (phi (Z k) s) V-
    ((lam:ℂ)^2/6) • triple (deriv (phi (X k)) s) (deriv (phi (Y k)) s) (deriv (phi (Z k)) s) tt
theorem actual_mode_row {k:ℕ}{s:ℝ}(hs:0<s)(lam:ℝ)(i:Index k)(tt ss v:ℂ):
    let B:=harmonics k i
    let a:ℂ:=(i.1.val:ℂ)*(i.1.val+1)
    row lam s (tt•B) (ss•B) (v•B)=
      (Hmode k lam s a*tt-ss+((s:ℂ)⁻¹)^2*a*v)•B:=by
  dsimp only
  rw [row,actual_funnel_lap,actual_funnel_velocity_lap hs]
  simp only [map_smul,actual_basis,smul_smul,Hmode]
  module
#print axioms actual_symmetric_trace
#print axioms actual_harmonic_trace
#print axioms actual_funnel_velocity_lap
#print axioms actual_mode_row
end AdS5CFT4.Moduli.D1D3Funnel.Spectator
