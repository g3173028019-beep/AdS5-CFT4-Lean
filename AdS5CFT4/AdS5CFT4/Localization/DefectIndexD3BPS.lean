import AdS5CFT4.Localization.DefectIndexD3Radial
/-! # Exact BPS D3 probe action in the reduced black-hole chemical potentials
For t=i r₊, r_*²=χ=a+b+ab, a and b are the independent rotations.
Input the first-branch complex thermodynamic potentials (2.13,2.14)
of 2306.05463. Their apparent extremal poles cancel in the reduced
potentials; no zero-temperature limit of a singular Euclidean action
is taken. The following algebra works with arbitrary complex t on
the regular denominators, and connects the independently integrated
radial expression to the index phase of Eq.2.37.
-/
open Complex Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectIndexD3BPS
open DefectIndexD3Radial
def chi(a b:ℂ):ℂ:=a+b+a*b
def AA(a t:ℂ):ℂ:=a-t
def BB(b t:ℂ):ℂ:=b-t
def CC(a b t:ℂ):ℂ:=chi a b+t
def DD(a b t:ℂ):ℂ:=chi a b+3*t^2-2*(1+a+b)*t
def EE(a b t:ℂ):ℂ:= -t^2-chi a b
def charge(a b t:ℂ):ℂ:= -(AA a t)*(BB b t)*(1-t)
def betaReduced(a b t:ℂ):ℂ:= -(AA a t)*(BB b t)*CC a b t/(EE a b t*DD a b t)
def beta(a b t:ℂ):ℂ:=2*(Real.pi:ℂ)*Complex.I*betaReduced a b t
def phi(a b t:ℂ):ℂ:=3*t*(1-t)/(2*CC a b t)
def omega1(a b t:ℂ):ℂ:=(chi a b+a*t)*(1-t)/(CC a b t*AA a t)
def omega2(a b t:ℂ):ℂ:=(chi a b+b*t)*(1-t)/(CC a b t*BB b t)
def σ(a b t:ℂ):ℂ:=betaReduced a b t*(omega1 a b t-1)
def τ(a b t:ℂ):ℂ:=betaReduced a b t*(omega2 a b t-1)
def delta(a b t:ℂ):ℂ:=betaReduced a b t*(2*phi a b t/3-1)
theorem charge_form(a b t:ℂ):
    charge a b t= -a*b-(1+a+b)*t^2+t*(t^2+chi a b):=by
  unfold charge AA BB chi;ring
theorem sigma_formula(a b t:ℂ)(A:AA a t≠0)(C:CC a b t≠0)(D:DD a b t≠0)(E:EE a b t≠0):
    σ a b t=(1-a)*BB b t/DD a b t:=by
  have W:omega1 a b t-1= -(1-a)*EE a b t/(CC a b t*AA a t):=by
    unfold omega1
    field_simp [A,C]
    unfold AA CC EE chi;ring
  rw [σ,W]
  unfold betaReduced
  field_simp [A,C,D,E] <;>ring
theorem tau_formula(a b t:ℂ)(B:BB b t≠0)(C:CC a b t≠0)(D:DD a b t≠0)(E:EE a b t≠0):
    τ a b t=(1-b)*AA a t/DD a b t:=by
  have W:omega2 a b t-1= -(1-b)*EE a b t/(CC a b t*BB b t):=by
    unfold omega2
    field_simp [B,C]
    unfold BB CC EE chi;ring
  rw [τ,W]
  unfold betaReduced
  field_simp [B,C,D,E] <;>ring
theorem delta_formula(a b t:ℂ)(C:CC a b t≠0)(D:DD a b t≠0)(E:EE a b t≠0):
    delta a b t= -(AA a t)*BB b t/DD a b t:=by
  have W:2*phi a b t/3-1=EE a b t/CC a b t:=by
    unfold phi;field_simp [C];unfold CC EE;ring
  rw [delta,W];unfold betaReduced;field_simp [C,D,E] <;>ring
theorem constraint(a b t:ℂ)(A:AA a t≠0)(B:BB b t≠0)(C:CC a b t≠0)(D:DD a b t≠0)(E:EE a b t≠0):
    σ a b t+τ a b t-3*delta a b t=1:=by
  rw [sigma_formula a b t A C D E,tau_formula a b t B C D E,delta_formula a b t C D E]
  field_simp [D]
  unfold DD AA BB chi;ring
theorem bracket(a b t:ℂ)(C:CC a b t≠0)(Z:b^2-t^2≠0):
    (a^2-t^2)-charge a b t*(3*b+2*a*phi a b t)/(3*(-t^2+b^2))=
      -(1+a)*AA a t*EE a b t/CC a b t:=by
  have H:-t^2+b^2≠0:=by rw [show -t^2+b^2=b^2-t^2 by ring];exact Z
  unfold charge phi
  field_simp [C,H]
  unfold AA BB CC EE chi
  ring
theorem finite_BPS(N:ℕ)(a b t:ℂ)(A:AA a t≠0)(B:BB b t≠0)(C:CC a b t≠0)(D:DD a b t≠0)
    (E:EE a b t≠0)(U:a^2≠1)(Z:b^2-t^2≠0)(a1:1-a≠0):
    renExpr a b (-t^2) (charge a b t) (phi a b t) (beta a b t) N=
      -2*(Real.pi:ℂ)*Complex.I*(N:ℂ)*(σ a b t+τ a b t-1)^2/(9*σ a b t):=by
  have W:σ a b t+τ a b t-1= -(3*AA a t*BB b t)/DD a b t:=by
    have K:=constraint a b t A B C D E
    rw [delta_formula a b t C D E] at K
    linear_combination K
  have U':1-a^2≠0:=sub_ne_zero.mpr U.symm
  unfold renExpr
  rw [show a^2+ -t^2=a^2-t^2 by ring,bracket a b t C Z,W,sigma_formula a b t A C D E]
  unfold beta betaReduced
  field_simp [a1,B,C,D,E,U']
  ring
theorem square_t(h:ℝ): -((h:ℂ)*Complex.I)^2=(h:ℂ)^2:=by
  rw [mul_pow,Complex.I_sq];ring
theorem radial_BPS(N:ℕ){a b h:ℝ}(H:0 < h)(U:a^2≠1)
    (A:AA a ((h:ℂ)*Complex.I)≠0)(B:BB b ((h:ℂ)*Complex.I)≠0)
    (C:CC a b ((h:ℂ)*Complex.I)≠0)(D:DD a b ((h:ℂ)*Complex.I)≠0)
    (E:EE a b ((h:ℂ)*Complex.I)≠0):
    let t:ℂ:=(h:ℂ)*Complex.I
    Tendsto (fun R ↦action N a b h R (charge a b t) (phi a b t) (beta a b t))
      atTop (𝓝 (-2*(Real.pi:ℂ)*Complex.I*(N:ℂ)*(σ a b t+τ a b t-1)^2/(9*σ a b t))):=by
  let t:ℂ:=(h:ℂ)*Complex.I
  have Z:(b:ℂ)^2-t^2≠0:=by
    have Q:(b:ℂ)^2-t^2=(b:ℂ)^2+(h:ℂ)^2:=by have T:=square_t h;change -(t^2)=(h:ℂ)^2 at T;linear_combination T
    rw [Q];exact_mod_cast (show b^2+h^2≠0 by positivity)
  have U':(a:ℂ)^2≠1:=by exact_mod_cast U
  have K:1-(a:ℂ)≠0:=by
    intro X;have W:(a:ℂ)=1:=(sub_eq_zero.mp X).symm
    apply U';rw [W,one_pow]
  have V:=renormalized N (b:=b) U H (charge a b t) (phi a b t) (beta a b t)
  have T:-(t^2)=(h:ℂ)^2:=square_t h
  rw [←T,finite_BPS N a b t A B C D E U' Z K] at V
  exact V
#print axioms constraint
#print axioms finite_BPS
#print axioms radial_BPS
end AdS5CFT4.Localization.DefectIndexD3BPS
