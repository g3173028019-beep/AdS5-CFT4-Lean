import AdS5CFT4.Gauge.VectorShearKillingForm
import AdS5CFT4.Gauge.MaxwellCanonicalWork
/-! All nonzero real spatial wave numbers, not a small-k expansion.
The true horizontal Komar current of the perturbed Einstein metric
has radial/time coefficient (r/L)^5 and spatial coefficient (r/L)^3.
Complexification of the real sinusoidal polarization (Av cos kx,
Ax sin kx) permits a general Fourier-Laplace rate. Work first in
unit L=H=1, restoring q=s L²/H,k=K L²/H independently below. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorFull
open Complex Real Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency (exterior UP)
open AdS5CFT4.Moduli.Black
open scoped Topology
def B(r:ℝ):ℝ:=r^3
def Z(r:ℝ):ℝ:=r^5
def efield(q:ℂ)(k:ℝ)(V X:ℝ→ℂ)(r:ℝ):ℂ:=q*X r+k*V r
def charge(V:ℝ→ℂ)(r:ℝ):ℂ:=(Z r:ℂ)*deriv V r
def current(q:ℂ)(k:ℝ)(V X:ℝ→ℂ)(r:ℝ):ℂ:=
    (B r:ℂ)*((lapse 1 1 r:ℂ)*deriv X r+efield q k V X r)
/-- Real and imaginary parts satisfy the actual complexified Killing
Einstein equations. The second row is redundant from the constraint
and first row, but include it as measured original connection physics. -/
def Original(q:ℂ)(k:ℝ)(V X:ℝ→ℂ):Prop:=
  ∀r>1,HasDerivAt V (deriv V r) r∧HasDerivAt X (deriv X r) r∧
    HasDerivAt (charge V) (-(k:ℂ)*(B r:ℂ)*deriv X r) r∧
    HasDerivAt (current q k V X) (-q*(B r:ℂ)*deriv X r) r∧
    (k:ℂ)*current q k V X r=q*charge V r
def Q(V:ℝ→ℂ)(x:ℝ):ℂ:=charge V (1/x)
def E(q:ℂ)(k:ℝ)(V X:ℝ→ℂ)(x:ℝ):ℂ:=(k:ℂ)*efield q k V X (1/x)
theorem true_r_jet{x:ℝ}(xp:0<x):HasDerivAt (fun x:ℝ=>1/x) (-1/x^2) x:=by
  apply ((hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id x) xp.ne').congr_deriv
  simp
theorem physical_rescaling {L H x:ℝ}(hl:0<L)(hh:0<H)(hx:0<x)
    (q:ℂ)(k:ℝ)(Q D V X E:ℂ)
    (gauss:-(x:ℂ)^2/(H:ℂ)*D= -((k*H/L^2:ℝ):ℂ)*(((H/x)/L)^3:ℝ)*X)
    (rho:Q=(((H/x)/L)^5:ℝ)*V)
    (constraint:((k*H/L^2:ℝ):ℂ)*((((H/x)/L)^3:ℝ):ℂ)*
      ((lapse L H (H/x):ℂ)*X+E)=q*(H:ℂ)/(L:ℂ)^2*Q):
    (H:ℂ)^2/(L:ℂ)*((k*H/L^2:ℝ):ℂ)*E=(x:ℂ)^3*(q*Q-(black x:ℂ)*D)∧
    -(H:ℂ)^3/((L:ℂ)*(x:ℂ)^2)*
      ((q*(H:ℂ)/(L:ℂ)^2)*((k*H/L^2:ℝ):ℂ)*X+((k*H/L^2:ℝ):ℂ)^2*V)
      =-(x:ℂ)^3*(q*D+(k:ℂ)^2*Q):=by
  have nzL:=ofReal_ne_zero.mpr hl.ne'
  have nzH:=ofReal_ne_zero.mpr hh.ne'
  have nzX:=ofReal_ne_zero.mpr hx.ne'
  push_cast at gauss rho constraint ⊢
  have X0:(k:ℂ)*X=(x:ℂ)^5*(L:ℂ)^5/(H:ℂ)^5*D:=by
    field_simp [nzL,nzH,nzX] at gauss ⊢
    linear_combination gauss
  have V0:V=(x:ℂ)^5*(L:ℂ)^5/(H:ℂ)^5*Q:=by
    field_simp [nzL,nzH,nzX] at rho ⊢
    linear_combination -rho
  have C0:(k:ℂ)*E=(L:ℂ)^3*(x:ℂ)^3/(H:ℂ)^3*q*Q-(lapse L H (H/x):ℂ)*((k:ℂ)*X):=by
    field_simp [nzL,nzH,nzX] at constraint ⊢
    linear_combination constraint
  have FF:(lapse L H (H/x):ℂ)= (H:ℂ)^2/((L:ℂ)^2*(x:ℂ)^2)*(black x:ℂ):=by
    unfold lapse black
    push_cast
    field_simp [nzL,nzH,nzX]
    <;>ring
  refine ⟨?_,?_⟩
  · rw [show (H:ℂ)^2/(L:ℂ)*(↑k*↑H/↑L^2)*E=
         ((H:ℂ)^3/(L:ℂ)^3)*((k:ℂ)*E) by ring,C0,X0,FF]
    field_simp [nzL,nzH,nzX] <;>ring
  · rw [show q*(H:ℂ)/(L:ℂ)^2*((k:ℂ)*(H:ℂ)/(L:ℂ)^2)*X=
          q*(H:ℂ)^2/(L:ℂ)^4*((k:ℂ)*X) by ring,X0,V0]
    field_simp [nzL,nzH,nzX] <;>ring
theorem actual_original_compact {q:ℂ}{k:ℝ}{V X:ℝ→ℂ}(O:Original q k V X)
    {x:ℝ}(hx:x∈exterior):
    E q k V X x=(x:ℂ)^3*(q*Q V x-(black x:ℂ)*deriv (Q V) x) ∧
    HasDerivAt (E q k V X) (-(x:ℂ)^3*(q*deriv (Q V) x+(k:ℂ)^2*Q V x)) x∧
    DifferentiableAt ℝ (Q V) x:=by
  have R:1<1/x:=(lt_div_iff₀ hx.1).mpr (by simpa using hx.2)
  have ⟨vD,xD,cD,jD,K⟩:=O (1/x) R
  have Qd:=cD.scomp x (true_r_jet hx.1)
  have Ed:=(((xD.const_mul q).add (vD.const_mul (k:ℂ))).const_mul (k:ℂ)).scomp x (true_r_jet hx.1)
  have Qd0:HasDerivAt (Q V) (-(k:ℂ)*(B (1/x):ℂ)*deriv X (1/x)*(-1/x^2:ℝ)) x:=by
    apply Qd.congr_deriv
    rw [Complex.real_smul]
    ring
  have G:-(x:ℂ)^2/1*deriv (Q V) x= -((k*1/1^2:ℝ):ℂ)*(((1/x)/1)^3:ℝ)*deriv X (1/x):=by
    rw [Qd0.deriv]
    unfold B
    push_cast
    field_simp [ofReal_ne_zero.mpr hx.1.ne']
  have R0:Q V x=(((1/x)/1)^5:ℝ)*deriv V (1/x):=by simp [Q,charge,Z]
  have C:((k*1/1^2:ℝ):ℂ)*((((1/x)/1)^3:ℝ):ℂ)*
    ((lapse 1 1 (1/x):ℂ)*deriv X (1/x)+efield q k V X (1/x))=q*1/1^2*Q V x:=by
    simpa [Q,current,B,mul_assoc] using K
  have P:=physical_rescaling (L:=1) (H:=1) (by norm_num) (by norm_num) hx.1 q k
    (Q V x) (deriv (Q V) x) (deriv V (1/x)) (deriv X (1/x)) (efield q k V X (1/x)) G R0 C
  refine ⟨?_,?_,Qd0.differentiableAt⟩
  · simpa [E] using P.1
  · unfold E
    apply Ed.congr_deriv
    rw [Complex.real_smul]
    have P2:=P.2
    norm_num at P2
    simp only [neg_mul,one_div] at P2 ⊢
    push_cast
    linear_combination P2
#print axioms actual_original_compact
#print axioms physical_rescaling
end AdS5CFT4.Gauge.VectorFull
